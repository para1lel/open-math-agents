import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/- A sorted product of prime powers begins with 75. For each viable choice
of the next two primes a subset-sum mask and an interval extension certify
coverage on the prefix. The supplied gap bound then reduces the excess
to a short list of holes congruent to 2 modulo 4.

For a prefix n with divisor sum s the remaining product t must satisfy
s ∣ 2*n*t+z. The sieve combines that congruence with integral upper
bounds for the divisor ratios. In the last two slots it checks possible
odd bases in a bounded interval, then forces the repeated prime from the
deficiency and checks its geometric sum at successive exponents. -/
namespace OMA.RepeatedFive
open Finset ArithmeticFunction
private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)
private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem small_coprime {a p : ℕ} (hp : p.Prime) (hl : a < p) (ha : 0 < a) :
    a.Coprime p := by
  exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd ha d; omega)).symm
private def holes (c M z : ℕ) : Prop := z < c ∧ M.testBit z ≠ true
private instance (c M z : ℕ) : Decidable (holes c M z) := by unfold holes; infer_instance
private def Reach (n z : ℕ) : Prop := ∃ T ⊆ n.divisors, ∑ i ∈ T, i = z
private def Good (c M n : ℕ) : Prop := ∀ z, 5*z ≤ 3*n → ¬ holes c M z → Reach n z

/-- Every sum from c through n−c has a witness. -/
def Covers (c : ℕ) (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, c ≤ z → z + c ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {c : ℕ} {A B : Finset ℕ} {n : ℕ} (h : Covers c A n) (ab : A ⊆ B) : Covers c B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {c : ℕ} {A : Finset ℕ} {n d : ℕ} (h : Covers c A n) (hd : d ∉ A)
    (gap : d + 2*c ≤ n) : Covers c (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + c ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

private def mask : List ℕ → ℕ
  | [] => 1
  | x :: xs => let a := mask xs; a ||| (a <<< x)

private theorem witness {L : List ℕ} {z : ℕ} (hL : L.Nodup) (hz : (mask L).testBit z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    change (2^1-1 : ℕ).testBit z = true at hz
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hz
    exact ⟨∅, empty_subset _, by rw [sum_empty]; omega⟩
  | cons d L ih =>
    obtain ⟨hd,hl⟩ := List.nodup_cons.mp hL
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rw [List.toFinset_cons]
    rcases hz with h | ⟨h,hz⟩
    · obtain ⟨T,ht,e⟩ := ih hl h
      exact ⟨T, ht.trans (subset_insert ..), e⟩
    obtain ⟨T,ht,e⟩ := ih hl hz
    exact ⟨insert d T, insert_subset_insert d ht, by
      rw [sum_insert (fun hm => hd (List.mem_toFinset.mp (ht hm))), e]; omega⟩

private def growth (c : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 2*c ≤ n) && growth c (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n c : ℕ} (base : Covers c A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth c n L = true) :
    Covers c (A ∪ L.toFinset) (n+L.sum) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step := base.adjoin (dis d (by simp)) (by have := ok.1; omega)
    have hdis : ∀ v ∈ L, v ∉ insert d A := by
      intro v hv h
      rcases mem_insert.mp h with rfl|h
      · exact hd hv
      exact dis v (List.mem_cons_of_mem _ hv) h
    simpa [add_assoc] using ih step hn hdis ok.2

private def certify (c M n : ℕ) (L R : List ℕ) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∣ n) ∧ R.Nodup ∧ (∀ x ∈ R, x ∣ n ∧ x ∉ L.toFinset) ∧
  ((mask L >>> c) % 2^(L.sum-(2*c-1)) = 2^(L.sum-(2*c-1))-1) ∧
  (mask L % 2^c = M) ∧
  growth c L.sum R = true ∧ 3*n+5*c ≤ 5*(L.sum+R.sum)

private instance certDec (c M n : ℕ) (L R : List ℕ) : Decidable (certify c M n L R) := by unfold certify; infer_instance

private theorem good_of_cert {c M n : ℕ} {L R : List ℕ} (hc : 0 < c) (pos : 0 < n) (h : certify c M n L R) : Good c M n := by
  obtain ⟨hn,ds,nod,dis,bits,small,ok,lim⟩ := h
  have ha : Covers c L.toFinset L.sum := by
    intro z lo hi
    apply witness hn
    have hh := congrArg (fun t : ℕ => t.testBit (z-c)) bits
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      Nat.add_sub_of_le lo] at hh
    have hz : z-c < L.sum-(2*c-1) := by omega
    simpa only [decide_eq_true hz, Bool.true_and] using hh
  have cov := extend_list ha nod (fun v hv => (dis v hv).2) ok
  have inc : L.toFinset ⊆ n.divisors := fun v hv => Nat.mem_divisors.mpr ⟨ds v (List.mem_toFinset.mp hv),pos.ne'⟩
  intro z up nz
  by_cases lo : c ≤ z
  · refine (cov.mono (B := n.divisors) ?_) z lo (by omega)
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact inc h
    exact Nat.mem_divisors.mpr ⟨(dis d (List.mem_toFinset.mp h)).1,pos.ne'⟩
  have ok := not_not.mp (fun h => nz ⟨by omega,h⟩)
  rw [← small,Nat.testBit_mod_two_pow,decide_eq_true (show z < c by omega),Bool.true_and] at ok
  obtain ⟨T,ht,e⟩ := witness hn ok
  exact ⟨T,ht.trans inc,e⟩
private theorem reach_union {a b k r u : ℕ} (hb : 0 < b) (hk : 0 < k)
    (ab : a ∣ b) (left : ∃ T ⊆ a.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ d ∈ T, d = r)
    (right : Reach b u) : Reach (b*k) (r+u*k) := by
  obtain ⟨T,hT,dis,eq⟩ := left
  obtain ⟨U,hU,eu⟩ := right
  have hp := Nat.mul_pos hb hk
  have dj : Disjoint T (U.image (· * k)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hm
    exact dis _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset ?_ ?_, ?_⟩
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left ((Nat.mem_divisors.mp (hT hd)).1.trans ab) _,hp.ne'⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.mem_divisors.mp (hU hx)).1 _,hp.ne'⟩
  rw [sum_union dj,sum_image,eq]
  · rw [← sum_mul,eu]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hk e

private theorem no_gap {c M w : ℕ} (h : c ≤ w) : ¬ holes c M w := fun hw => (Nat.not_lt_of_ge h) hw.1

private theorem Good.grow {c M a k : ℕ} (h : Good c M a) (kp : 0 < k)
    (hc : 0 < c) (large : 5*(c+c*k) ≤ 3*a) : Good c M (a*k) := by
  have kl := Nat.le_mul_of_pos_left k hc
  intro z hi nz
  by_cases small : 5*z ≤ 3*a
  · obtain ⟨U,hU,e⟩ := h _ small nz
    exact ⟨U,fun x hx => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hx)).1 k,
      (Nat.mul_pos (by omega) kp).ne'⟩,e⟩
  let w := c+(z-c)%k
  let y := (z-c)/k
  have eq : w+y*k = z := by
    unfold w y
    rw [mul_comm _ k,add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)]
  have wu : w < c+k := Nat.add_lt_add_left (Nat.mod_lt _ kp) _
  have wl : c ≤ w := Nat.le_add_right ..
  obtain ⟨V,hV,eV⟩ := h w (by omega) (no_gap wl)
  have yl : c ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  let T := V.filter fun v => ¬ k ∣ v
  obtain ⟨u,hu⟩ : k ∣ ∑ x ∈ V with k ∣ x, x := dvd_sum fun x hx => (mem_filter.mp hx).2
  have sw : (∑ x ∈ T, x)+(y+u)*k = z := by
    have hs := sum_filter_add_sum_filter_not V (fun v => k ∣ v) id
    change (∑ x ∈ V with k ∣ x, x)+(∑ x ∈ T, x) = ∑ x ∈ V, x at hs
    rw [hu,eV] at hs
    rw [add_mul,mul_comm u k]; omega
  have yh : 5*(y+u) ≤ 3*a := by
    apply Nat.le_of_mul_le_mul_right _ kp
    rw [mul_assoc 5,mul_assoc 3]; omega
  rw [← sw]
  exact reach_union (by omega) kp dvd_rfl
    ⟨T,(filter_subset _ _).trans hV,fun _ hx => (mem_filter.mp hx).2,rfl⟩ (h _ yh (no_gap (by omega)))
private theorem Good.mul_power {c M n p : ℕ} (h : Good c M n) (hp : 0 < p)
    (hc : 0 < c) (b : 5*(c+c*p) ≤ 3*n) (e : ℕ) : Good c M (n*p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.grow hp hc (b.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right n (pow_pos hp e))))

private theorem small15 {a y : ℕ} (ap : 0 < a) (d : 15 ∣ a)
    (h : y = 0 ∨ y = 4 ∨ y = 9 ∨ y = 15 ∨ y = 20 ∨ y = 24) : Reach a y := by
  have ok : (mask [1,3,5,15]).testBit y = true := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨V,v,e⟩ := witness (by decide) ok
  have all : ∀ x ∈ ([1,3,5,15] : List ℕ), x ∣ 15 := by decide
  exact ⟨V,fun x hx => Nat.mem_divisors.mpr ⟨(all _ (List.mem_toFinset.mp (v hx))).trans d,ap.ne'⟩,e⟩

private theorem Good.wide {M a p : ℕ} (h : Good 30 M a) (pp : p.Prime)
    (cp : a.Coprime p) (da : 15 ∣ a) (large : 50+10*p ≤ a) : Good 30 M (a*p) := by
  have pos := pp.pos
  intro z hi nz
  by_cases small : 5*z ≤ 3*a
  · obtain ⟨U,hU,e⟩ := h _ small nz
    exact ⟨U,fun x hx => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hx)).1 p,
      (Nat.mul_pos (by omega) pos).ne'⟩,e⟩
  let t := (z-30)/p
  let y := if t < 4 then 0 else if t < 9 then 4 else if t < 15 then 9 else if t < 20 then 15 else if t < 24 then 20 else if t < 30 then 24 else t
  have ends : y ≤ t ∧ t < y+6 := by have ht := Nat.zero_le t; unfold y; split_ifs <;> omega
  have low : y*p ≤ z-30 := (Nat.le_div_iff_mul_le pos).mp ends.1
  have up : z-30 < (y+6)*p := (Nat.div_lt_iff_lt_mul pos).mp ends.2
  rw [add_mul] at up
  have rz : Reach a y := by
    by_cases big : 30 ≤ y
    · apply h _ _ (no_gap big)
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [mul_assoc 5,mul_assoc 3]; omega
    apply small15 (by omega) da
    unfold y at *; split_ifs at * <;> omega
  obtain ⟨V,hV,eV⟩ := h (z-y*p) (by omega) (no_gap (by omega))
  have dj : ∀ x ∈ V, ¬ p ∣ x := fun x hx d => pp.coprime_iff_not_dvd.mp cp.symm
    (d.trans (Nat.mem_divisors.mp (hV hx)).1)
  have w := reach_union (by omega) pos dvd_rfl ⟨V,hV,dj,eV⟩ rz
  rwa [Nat.sub_add_cancel (by omega : y*p ≤ z)] at w

private def Active (c M n z : ℕ) := Good c M n ∧ 75 ∣ n ∧ 9975 ≤ n ∧
    (c = 30 ∨ c = 102) ∧ ¬ holes c M z
private def Blocked (n z : ℕ) := 65000 ≤ n ∧ ∃ c M, Active c M n z

private def Ratio (q D x y : ℕ) : Prop := x ≤ y ∧ q*y ≤ q*x + D*y

private theorem ratio_one {q p : ℕ} (hp : q ≤ p) (i : ℕ) :
    Ratio q 1 (p^i) (geom p i) := by
  have id : p*geom p i + 1 = p*p^i + geom p i := by
    induction i with
    | zero => simp [geom]
    | succ i ih => rw [geom,mul_add,pow_succ' p i]; omega
  have le : p^i ≤ geom p i := by cases i <;> simp [geom]
  have h := Nat.mul_le_mul_right (geom p i-p^i) hp
  rw [Nat.mul_sub, Nat.mul_sub] at h
  exact ⟨le, by omega⟩

private theorem crude {p d x y : ℕ} (h : Ratio p d x y) :
    (p-d)*y ≤ p*x := by
  rw [Nat.sub_mul]
  have := h.2
  omega

private theorem join_le {a b c d u v x y : ℕ} (h : a*x ≤ b*y) (k : c*u ≤ d*v) :
    a*c*(x*u) ≤ b*d*(y*v) := by
  rw [mul_mul_mul_comm a c, mul_mul_mul_comm b d]
  exact Nat.mul_le_mul h k


private def first : List ℕ → ℕ
  | [] => 4001
  | p :: _ => p

private def sizeFloor : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | 1, ps => first ps * first ps
  | k+2, ps => first ps * sizeFloor (k+1) ps.tail

private def upper : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, n, s => decide (s ≤ 2*n)
  | k+1, ps, n, s => upper k ps.tail (n*(first ps - 1)) (s*first ps)

private def bez (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | l+1, a, b, u, v => if b = 0 then u else bez s l b (a%b) v ((u+s-(a/b*v)%s)%s)

private def rule (n s z : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  let L := (2*10^21-1)/n
  let w := u*z%s
  let bound := (g*L+w)/s
  decide (¬ g ∣ z) || (decide (u*n % s = g % s) &&
    (decide (bound = 0) || test bound w g))
private def branch (k : ℕ) (ps : List ℕ) (n s : ℕ) : Bool :=
  decide (2*n ≤ s) || decide (10^21 ≤ n * sizeFloor k ps) || upper k ps n s

private def powers (r p n s : ℕ) (test : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => decide (10^21 ≤ n*p^(i+1)*r)
  | e+1, i => decide (10^21 ≤ n*p^(i+1)*r) ||
    (test (n*p^(i+1)) (s*geom p (i+1)) && powers r p n s test e (i+1))

private def walk (k : ℕ) (test : ℕ → List ℕ → ℕ → ℕ → Bool) (n s : ℕ) : List ℕ → Bool
  | [] => branch k [] n s
  | p :: ps => branch k (p::ps) n s ||
      (powers ((p+1)^k) p n s (test p ps) 22 0 && walk k test n s ps)
private def deck : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989]
private inductive Tail (N S : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | last {l n s q : ℕ} (e : ℕ) (lo : l ≤ q) (pr : Nat.Prime q) (odd : q % 2 = 1)
      (defic : s < 2*n) (val : q = 2*n/(2*n-s))
      (en : N = n*q^(e+2)) (es : S = s*geom q (e+2))
      (bar : ¬ Blocked n (S-2*N)) : Tail N S 1 l n s
  | cons {k l n s p : ℕ} (e : ℕ) (lo : l ≤ p) (pr : Nat.Prime p)
      (rest : Tail N S k (p+1) (n*p^(e+1)) (s*geom p (e+1))) : Tail N S (k+1) l n s

private theorem Tail.ne {N S k l n s : ℕ} (T : Tail N S k l n s) : k ≠ 0 := by cases T <;> omega

private theorem Tail.divides {N S k l n s : ℕ} (T : Tail N S k l n s) : n ∣ N ∧ s ∣ S := by
  induction T with
  | last e lo pr odd de v en es bar => rw [en,es]; exact ⟨dvd_mul_right ..,dvd_mul_right ..⟩
  | cons e lo pr rest ih => exact ⟨(dvd_mul_right ..).trans ih.1,(dvd_mul_right ..).trans ih.2⟩

private theorem Tail.weight {N S k l n s : ℕ} (T : Tail N S k l n s) : n*l^(k+1) ≤ N := by
  induction T with
  | @last l n s q e lo pr odd de v en es bar =>
    rw [en]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left lo 2).trans (Nat.pow_le_pow_right pr.pos (by omega)))
  | @cons k l n s p e lo pr rest ih =>
    rw [pow_succ' l (k+1),← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left n (lo.trans (Nat.le_self_pow (Nat.succ_ne_zero e) p)))
      (Nat.pow_le_pow_left (by omega : l ≤ p+1) (k+1))).trans ih

/-- Check that there is no omitted prime between consecutive entries. -/
private def ordered : List ℕ → Bool
  | [] => true
  | p::ps => decide (7 ≤ p ∧ p ≤ 4001 ∧ first ps ≤ 4001 ∧ p ≤ first ps) &&
    (List.range' (p+1) (first ps-(p+1))).all (fun q => if q ≤ 97 then decide (¬ q.Prime) else decide (¬ q.Coprime (Nat.factorial 97))) && ordered ps

private theorem ordered_next {ps : List ℕ} (h : ordered ps = true) :
    7 ≤ first ps ∧ ordered ps.tail = true ∧ ∀ q : ℕ, q.Prime → first ps < q → first ps.tail ≤ q := by
  cases ps with
  | nil => exact ⟨by decide,rfl,fun _ _ le => le.le⟩
  | cons p ps =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1.1.1,h.2,?_⟩
    intro q pr lt
    change first ps ≤ q
    change p < q at lt
    by_contra! bad
    have mem : q ∈ List.range' (p+1) (first ps-(p+1)) :=
      List.mem_range'.mpr ⟨q-(p+1),by omega,by omega⟩
    have test := List.all_eq_true.mp h.1.2 q mem
    split at test
    · exact of_decide_eq_true test pr
    · exact of_decide_eq_true test (pr.coprime_iff_not_dvd.mpr (fun d => by have := pr.dvd_factorial.mp d; omega))

private theorem Tail.advance {N S k p n s : ℕ} {ps : List ℕ}
    (T : Tail N S k (p+1) n s) (h : ordered ps = true) (m : first ps ≤ p) :
    Tail N S k (first ps.tail) n s := by
  cases T with
  | last e lo pr odd de v en es bar => exact .last e ((ordered_next h).2.2 _ pr (by omega)) pr odd de v en es bar
  | cons e lo pr rest => exact .cons e ((ordered_next h).2.2 _ pr (by omega)) pr rest

private theorem Tail.deficient {N S k p n s : ℕ} (T : Tail N S k p n s) : s < 2*n := by
  induction T with
  | last e lo pr odd de v en es bar => exact de
  | @cons k l n s p e lo pr rest ih =>
    apply Nat.lt_of_mul_lt_mul_right (a := p^(e+1))
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left s (ratio_one (le_refl p) (e+1)).1).trans_lt ih

private theorem Tail.minSize {N S k n s : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true) : n*sizeFloor k ps ≤ N := by
  induction k generalizing ps n s with
  | zero => exact (T.ne rfl).elim
  | succ k ih => cases T with
  | @last _ _ _ q e lo pr odd de v en es bar =>
    rw [en,sizeFloor,← sq]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left lo 2).trans (Nat.pow_le_pow_right pr.pos (by omega)))
  | @cons _ _ _ _ p e lo pr rest =>
    have adv := rest.advance o lo
    have nk := rest.ne
    cases k with
    | zero => contradiction
    | succ k =>
      rw [sizeFloor,← mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lo.trans
        (Nat.le_self_pow (Nat.succ_ne_zero e) p)))).trans (ih adv (ordered_next o).2.1)

private theorem Tail.upper_bound {N S k n s a b : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (pa : 0 < a) (bound : a*s ≤ b*n) (u : upper k ps a b = true) : S ≤ 2*N := by
  induction k generalizing n s a b ps with
  | zero => exact (T.ne rfl).elim
  | succ k ih =>
    have lo := (ordered_next o).1
    have pp := Nat.mul_pos pa (show 0 < first ps-1 by omega)
    rw [upper] at u
    cases T with
    | @last _ _ _ q e le pr odd de v en es bar =>
      have cap : b*first ps ≤ 2*(a*(first ps-1)) := of_decide_eq_true u
      have hh := join_le bound (crude (ratio_one le (e+2)))
      rw [← en,← es] at hh
      apply Nat.le_of_mul_le_mul_left _ pp
      exact hh.trans (by rw [mul_left_comm _ 2]; exact (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ cap))
    | @cons _ _ _ _ p e le pr rest =>
      exact ih (rest.advance o le) (ordered_next o).2.1 pp (join_le bound (crude (ratio_one le (e+1)))) u

/-- Multiplying s*y = n*t+z by u satisfying u*n ≡ gcd(n,s) [MOD s]
    places the tail product in an explicitly bounded progression. -/
private theorem rule_sound {n s t y z : ℕ} {test : ℕ → ℕ → ℕ → Bool}
    (cert : rule n s z test = true) (hn : 0 < n) (hs : 0 < s) (ht : 0 < t)
    (sz : n*t < 2*10^21) (he : s*y = n*t+z) :
    ∃ B w g h, 0 < h ∧ h ≤ B ∧ (h*s-w)/g = t ∧ test B w g = true := by
  let g := Nat.gcd n s
  let u := bez s 92 s (n%s) 0 1
  have dg : g ∣ z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n s) t)).mpr
    (he ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right n s) y : g ∣ n*t + z)
  unfold rule at cert
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cert
  obtain ⟨hm,tab⟩ := cert.resolve_left (not_not.mpr dg)
  have aux : g*t + u*z%s ≡ u*n*t + u*z [MOD s] :=
    ((show u*n ≡ g [MOD s] from hm).symm.mul_right t).add (Nat.mod_mod _ _)
  rw [mul_assoc u n t, ← mul_add, ← he] at aux
  have dd := Nat.modEq_zero_iff_dvd.mp (aux.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right s y) u)))
  obtain ⟨h, eh⟩ := dd
  rw [mul_comm s] at eh
  have lim : t ≤ (2*10^21-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [mul_comm t n]; omega)
  have hlim : h ≤ (g*((2*10^21-1)/n)+u*z%s)/s := (Nat.le_div_iff_mul_le hs).mpr
    (eh ▸ Nat.add_le_add_right (Nat.mul_le_mul_left g lim) _)
  have et : (h*s-u*z%s)/g = t := by
    rw [← eh, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left s hn)]
  have hpos : 0 < h := by
    by_contra! hz
    rw [show h = 0 by omega, zero_mul] at eh
    have := Nat.mul_pos (Nat.gcd_pos_of_pos_left s hn) ht
    unfold g at eh
    omega
  exact ⟨_,_,_,h,hpos,hlim,et,tab.resolve_left (Nat.ne_of_gt (hpos.trans_le hlim))⟩
private theorem powers_sound {r p n s e i a : ℕ} {test : ℕ → ℕ → Bool} (pr : p.Prime)
    (lim : n*p^(a+1)*r < 10^21) (lo : i ≤ a) (ok : powers r p n s test e i = true) :
    test (n*p^(a+1)) (s*geom p (a+1)) = true := by
  induction e generalizing i with
  | zero =>
    have le := of_decide_eq_true ok
    exact absurd (le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right pr.pos (by omega : i+1 ≤ a+1))))) (not_le.mpr lim)
  | succ e ih =>
    rw [powers,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with bad | ⟨here,next⟩
    · exact absurd (bad.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pr.pos (by omega : i+1 ≤ a+1))))) (not_le.mpr lim)
    rcases lo.eq_or_lt with rfl | gt
    · exact here
    exact ih gt next

private theorem Tail.finish {N S k n s : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (ok : branch k ps n s = true) : False := by
  simp only [branch,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (bad | bad) | bad
  · exact not_le.mpr T.deficient bad
  · exact not_le.mpr sz (bad.trans (T.minSize o))
  · exact not_le.mpr ab (T.upper_bound o (by have := T.deficient; omega) (by exact (mul_comm n s).le) bad)

private theorem walk_sound {N S k n s : ℕ} {ps : List ℕ} {test : ℕ → List ℕ → ℕ → ℕ → Bool}
    (T : Tail N S (k+2) (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (ok : walk (k+2) test n s ps = true)
    (cont : ∀ (p : ℕ) (e : ℕ) (qs : List ℕ), p.Prime → first ps ≤ p → ordered qs = true →
      Tail N S (k+1) (p+1) (n*p^(e+1)) (s*geom p (e+1)) →
      Tail N S (k+1) (first qs) (n*p^(e+1)) (s*geom p (e+1)) →
      test p qs (n*p^(e+1)) (s*geom p (e+1)) = true → False) : False := by
  induction ps with
  | nil => exact T.finish o sz ab ok
  | cons p ps skip =>
    rw [walk,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with endNow | ⟨test,left⟩
    · exact T.finish o sz ab endNow
    have ord : ordered ps = true := (ordered_next o).2.1
    cases T with
    | @cons _ _ _ _ q e lo pr rest =>
      change p ≤ q at lo
      rcases lo.eq_or_lt with rfl | lt
      · apply cont p e ps pr le_rfl ord rest (rest.advance o le_rfl)
        exact powers_sound pr (rest.weight.trans_lt sz) (Nat.zero_le _) test
      · have v := (ordered_next o).2.2 _ pr lt
        apply skip (.cons e v pr rest) ord left
        intro r i rs rr ge
        simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at o
        exact cont r i rs rr (o.1.1.2.2.2.trans ge)

private def repeatPowers (gaps : List ℕ) (s q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, _ => decide (10^21 ≤ x)
  | k+1, x, y => decide (10^21 ≤ x) || decide (2*x+120 < y) ||
      ((decide (y ≤ 2*x) || decide (y-2*x ∉ gaps)) && repeatPowers gaps s q k (x*q) (y*q+s))

private def terminal (gaps : List ℕ) (n s : ℕ) : Bool :=
  let q := 2*n/(2*n-s)
  decide (2*n ≤ s) || decide (q%2 ≠ 1) ||
    repeatPowers gaps s q 24 (n*q^2) (s*geom q 2)

/-- Accumulate n*p^a and s*geom p a while p can still precede the largest prime. -/
private def pairPowers (gaps : List ℕ) (s p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, _ => decide (10^21 ≤ x*p^2)
  | e+1, x, y => decide (10^21 ≤ x*p^2) || (terminal gaps x y && pairPowers gaps s p e (x*p) (y*p+s))

private def interval (test : ℕ → Bool) (b : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (b < a) || test a
  | i+1, a => decide (b < a) || (interval test b i a && interval test b i (a+2^i))

private def pairs (gaps : List ℕ) (l n s : ℕ) : Bool :=
  let a := max l (s/(2*n-s)+1) / 2
  let b := 4*n/(2*n-s)/2
  let test := fun i => let p := 2*i+1;
    (decide (97 < p) && decide (¬ p.Coprime (Nat.factorial 97))) ||
      pairPowers gaps s p 24 (n*p) (s*(p+1))
  decide (10^21 ≤ n*(2*a+1)^3) || (decide (b < a + 2^19) && interval test b 19 a)

private def prune (gaps : List ℕ) (n s : ℕ) : Bool := gaps.all fun z => rule (2*n) s z (fun _ _ _ => false)
private def sieve (gaps : List ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, n, s => terminal gaps n s
  | 2, ps, n, s => branch 2 ps n s || prune gaps n s || pairs gaps (first ps) n s
  | k+3, ps, n, s => prune gaps n s || walk (k+3) (fun _ => sieve gaps (k+2)) n s ps
private def bound (c n : ℕ) := if c = 30 then (n-50)/10+1 else n/(5*c/3)
private def safe (k w n s : ℕ) := decide (10^21 ≤ n*w^(k+1)) || decide (s*w^k ≤ 2*n*(w-1)^k)
private def ready (c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | 1, n, _ => decide (65000 ≤ n)
  | k+2, n, l => decide (10^21 ≤ n*(n/(5*c/3))^(k+3)) && ready c (k+1) (n*l) l

/- Check each growth bound before the final prime. When the product
limit alone suffices for all later steps, ready finishes the check. -/
private def guardSteps (c : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, n, _ => decide (65000 ≤ n)
  | k+2, ps, n, s =>
    let lo := max (first ps) (s/(2*n-s)+1)
    branch (k+2) ps n s || (safe (k+2) (bound c n) n s &&
      (ready c (k+1) (n*lo) lo || walk (k+2) (fun _ => guardSteps c (k+1)) n s ps))

private def seeds : List (ℕ × ℕ × ℕ × List ℕ) := [
  (9975, 30, 1073594363, [2,14]),
  (12075, 30, 1073594363, [2,14]),
  (15225, 30, 1073594363, [2,14]),
  (16275, 30, 1073594363, [2,14]),
  (19425, 30, 1073594363, [2,14]),
  (21525, 30, 1073594363, [2,14]),
  (22575, 30, 1073594363, [2,14]),
  (24675, 30, 1073594363, [2,14]),
  (27825, 30, 1073594363, [2,14]),
  (30975, 30, 1073594363, [2,14]),
  (32025, 30, 1073594363, [2,14]),
  (35175, 30, 1073594363, [2,14]),
  (37275, 30, 1073594363, [2,14]),
  (38325, 30, 1073594363, [2,14]),
  (41475, 30, 1073594363, [2,14]),
  (43575, 30, 1073594363, [2,14]),
  (46725, 30, 1073594363, [2,14]),
  (50925, 30, 1073594363, [2,14]),
  (53025, 30, 1073594363, [2,14]),
  (54075, 30, 1073594363, [2,14]),
  (56175, 30, 1073594363, [2,14]),
  (57225, 30, 1073594363, [2,14]),
  (59325, 30, 1073594363, [2,14]),
  (66675, 30, 1073594363, [2,14]),
  (68775, 30, 1073594363, [2,14]),
  (71925, 30, 1073594363, [2,14]),
  (72975, 30, 1073594363, [2,14]),
  (78225, 30, 1073594363, [2,14]),
  (79275, 30, 1073594363, [2,14]),
  (10725, 30, 1073740667, [2,10]),
  (14025, 30, 1073732475, [2,10]),
  (15675, 30, 1073732475, [2,10]),
  (18975, 30, 1069538171, [2,10,22]),
  (23925, 30, 1069538171, [2,10,22]),
  (25575, 30, 1069538171, [2,10,22]),
  (30525, 30, 1069538171, [2,10,22]),
  (33825, 30, 1069538171, [2,10,22]),
  (35475, 30, 1069538171, [2,10,22]),
  (38775, 30, 1069538171, [2,10,22]),
  (43725, 30, 1069538171, [2,10,22]),
  (48675, 30, 1069538171, [2,10,22]),
  (50325, 30, 1069538171, [2,10,22]),
  (16575, 30, 939516795, [2,10]),
  (18525, 30, 1073734523, [2,10]),
  (22425, 102, 5070602400912916480052546233211, [2,10,50]),
  (28275, 102, 5070602400912917605986678596475, [2,10]),
  (30225, 102, 5070602400912917605986678596475, [2,10]),
  (36075, 102, 5070602400912917605952318858107, [2,10]),
  (39975, 102, 5070602400912915354152505172859, [2,10]),
  (41925, 102, 5070602400912916480052412015483, [2,10,50]),
  (45825, 102, 5070602400912917605952318858107, [2,10]),
  (51675, 102, 5070602400912914228252598330235, [2,10,50]),
  (57525, 102, 5070602400912914228252598330235, [2,10,50]),
  (24225, 102, 5070602400912917605986812789627, [2,10,14]),
  (29325, 102, 5070602400912917605986812789627, [2,10,14]),
  (36975, 102, 5070602400912917605436922758011, [2,10,14]),
  (39525, 102, 5070602400912917605986678571899, [2,10,14]),
  (47175, 102, 5070602400894470861363213206395, [2,10,14]),
  (52275, 102, 5070602400912908598237668017019, [2,10,14]),
  (54825, 102, 5070602400912908598237668017019, [2,10,14]),
  (32775, 102, 5070602400912881577121074217851, [2,10,14]),
  (41325, 102, 5070602400912917605918093181819, [2,10,14]),
  (44175, 102, 5070602400912917605986812658555, [2,10,14]),
  (52725, 102, 5070602400322601529356769395579, [2,10,14,54]),
  (58425, 102, 5070602400912861310918456083323, [2,10,14,54]),
  (61275, 102, 5070602400912791505124231840635, [2,10,14,54]),
  (50025, 102, 5070602400876024117770669884283, [2,10,14,22]),
  (53475, 102, 5070525029660462269719627268987, [2,10,14,22,86]),
  (63825, 102, 5070602400912340019231518983035, [2,10,14,22,50]),
  (70725, 102, 5070602400912593346573119619963, [2,10,14,22,58]),
  (67425, 102, 5070597565062065190482252497787, [2,10,14,22,42,82]),
  (80475, 102, 5070602400894468609494675719035, [2,10,14,22]),
  (89175, 102, 4912146075589238773201944544123, [2,10,14,22]),
  (86025, 102, 5070602400912917605986674246523, [2,10,14,22]),
  (95325, 102, 5070602400608249090920182285179, [2,10,14,22,38,58])]

private def second (k p r : ℕ) (ps : List ℕ) (n s : ℕ) : Bool :=
  branch k ps n s || (seeds.any fun t => decide (t.1 = 75*p*r) &&
    guardSteps t.2.1 k ps n s && sieve t.2.2.2 k ps n s)

private def allRuns (k : ℕ) : Bool :=
  walk (k+4) (fun p ps n s => walk (k+3) (second (k+2) p) n s ps) 75 124 deck
private theorem Tail.excess {gaps : List ℕ} {N S k l n s z : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z)
    (_np : 0 < N) (mem : z ∈ gaps) (_zsm : z < 120) (ok : prune gaps n s = true) : False := by
  unfold prune at ok
  have de := T.deficient
  obtain ⟨t,nt⟩ := T.divides.1
  obtain ⟨y,sy⟩ := T.divides.2
  have sp : 0 < s := Nat.pos_of_dvd_of_pos T.divides.2 (by omega)
  have tp : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,mul_zero] at nt
    omega
  rw [sy,nt,← mul_assoc] at eq
  obtain ⟨_,_,_,_,_,_,_,bad⟩ := rule_sound (List.all_eq_true.mp ok z mem) (sp.trans de) sp tp
    (by rw [mul_assoc,← nt]; omega) eq
  contradiction

private theorem geom_succ (p j : ℕ) : geom p (j+1) = geom p j * p + 1 := by
  induction j with
  | zero => simp [geom,add_comm]
  | succ j ih =>
    rw [geom,pow_succ p (j+1)]
    conv_rhs => rw [geom,add_mul]
    omega

private theorem repeatPowers_sound {gaps : List ℕ} {n s q z e i k : ℕ}
    (pr : q.Prime) (sz : n*q^(e+2) < 10^21)
    (eq : s*geom q (e+2) = 2*(n*q^(e+2))+z)
    (zp : 0 < z) (mem : z ∈ gaps) (zsm : z < 120) (lo : i ≤ e)
    (ok : repeatPowers gaps s q k (n*q^(i+2)) (s*geom q (i+2)) = true) : False := by
  induction k generalizing i with
  | zero => exact not_le.mpr sz ((of_decide_eq_true ok).trans
      (Nat.mul_le_mul_left n (Nat.pow_le_pow_right pr.pos (by omega))))
  | succ k ih =>
    have lim := (Nat.mul_le_mul_left n (Nat.pow_le_pow_right pr.pos (by omega : i+2 ≤ e+2))).trans_lt sz
    rw [repeatPowers,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with (bad | bad) | ⟨here,next⟩
    · exact not_le.mpr lim (of_decide_eq_true bad)
    · have big : 2*(n*q^(i+2))+120 < s*geom q (i+2) := of_decide_eq_true bad
      have large : ∀ a ≥ i, 2*(n*q^(a+2))+120 < s*geom q (a+2) := by
        intro a ha
        induction a,ha using Nat.le_induction with
        | base => exact big
        | succ a _ h =>
          have v := Nat.mul_lt_mul_of_pos_right h pr.pos
          have w := Nat.le_mul_of_pos_right 120 pr.pos
          rw [geom_succ q (a+2),mul_add,mul_one,pow_succ q (a+2),← mul_assoc,← mul_assoc,← mul_assoc]
          rw [add_mul,← mul_assoc 2 n] at v
          omega
      have := large e lo
      omega
    rcases lo.eq_or_lt with rfl | gt
    · simp only [Bool.or_eq_true,decide_eq_true_eq,eq,Nat.add_sub_cancel_left] at here
      rcases here with le | bad
      · omega
      · exact bad mem
    apply ih gt
    rw [geom_succ q (i+2),mul_add,mul_one,pow_succ q (i+2),← mul_assoc,← mul_assoc]
    exact next

private theorem Tail.final {gaps : List ℕ} {N S n s l z : ℕ} (T : Tail N S 1 l n s)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (mem : z ∈ gaps) (zsm : z < 120)
    (ok : terminal gaps n s = true) : False := by
  cases T with
  | cons e lo pr rest => exact rest.ne rfl
  | @last _ _ _ q e lo pr odd de v en es bar =>
    unfold terminal at ok
    rw [← v] at ok
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with (bad | bad) | here
    · omega
    · exact bad odd
    exact repeatPowers_sound (s := s) (i := 0) pr (en ▸ sz : n*q^(e+2) < 10^21)
      (by rw [← en,← es,eq]) (by omega : 0 < z) mem zsm (Nat.zero_le _) here

private theorem interval_sound {test : ℕ → Bool} {a b i t : ℕ}
    (ok : interval test b i a = true) (lo : a ≤ t) (hi : t ≤ b) (count : t < a+2^i) : test t = true := by
  induction i generalizing a with
  | zero =>
    rw [interval,Bool.or_eq_true,decide_eq_true_eq] at ok
    have := ok.resolve_left (by omega)
    rw [pow_zero] at count
    rwa [show t = a by omega]
  | succ i ih =>
    rw [interval,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    have h := ok.resolve_left (by omega)
    rw [pow_succ] at count
    rcases lt_or_ge t (a + 2^i) with lt | ge
    · exact ih h.1 lo lt
    · exact ih h.2 ge (by omega)

private theorem pairPowers_sound {gaps : List ℕ} {N S n s p a z i e : ℕ} (pr : p.Prime)
    (sz : N < 10^21) (ab : 2*N < S) (lim : n*p^(a+1)*p^2 < 10^21) (lo : i ≤ a)
    (T : Tail N S 1 (p+1) (n*p^(a+1)) (s*geom p (a+1)))
    (eq : S = 2*N+z) (mem : z ∈ gaps) (zsm : z < 120)
    (ok : pairPowers gaps s p e (n*p^(i+1)) (s*geom p (i+1)) = true) : False := by
  induction e generalizing i with
  | zero =>
    exact not_le.mpr lim ((of_decide_eq_true ok).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right pr.pos (by omega : i+1 ≤ a+1)))))
  | succ e ih =>
    rw [pairPowers,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with bad | ⟨here,next⟩
    · exact not_le.mpr lim (bad.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right pr.pos (by omega : i+1 ≤ a+1)))))
    rcases lo.eq_or_lt with rfl | gt
    · exact T.final sz ab eq mem zsm here
    apply ih gt
    rw [geom_succ p (i+1),mul_add,mul_one,pow_succ p (i+1),← mul_assoc,← mul_assoc]
    exact next

private theorem next_lower {N S k n s p a : ℕ} (de : s < 2*n)
    (T : Tail N S k (p+1) (n*p^(a+1)) (s*geom p (a+1))) : s/(2*n-s) < p := by
  have dp : 0 < 2*n-s := by omega
  have lb : (p+1)*p^a ≤ geom p (a+1) := by
    rw [add_mul,one_mul,← pow_succ',add_comm,geom]
    exact Nat.add_le_add_right (ratio_one le_rfl a).1 _
  have h := (Nat.mul_le_mul_left s lb).trans_lt T.deficient
  rw [← mul_assoc,pow_succ',← mul_assoc n,← mul_assoc 2] at h
  have v := Nat.lt_of_mul_lt_mul_right h
  rw [mul_add,mul_one,← mul_assoc 2] at v
  rw [Nat.div_lt_iff_lt_mul dp,mul_comm p,Nat.sub_mul]
  omega

private theorem pair_bounds {N S n s p a : ℕ}
    (pr : p.Prime) (de : s < 2*n) (ab : 2*N < S)
    (T : Tail N S 1 (p+1) (n*p^(a+1)) (s*geom p (a+1))) :
    s/(2*n-s) < p ∧ p ≤ 4*n/(2*n-s) := by
  have dp : 0 < 2*n-s := by omega
  constructor
  · exact next_lower de T
  · cases T with
    | cons e lo pr rest => exact (rest.ne rfl).elim
    | @last _ _ _ q j lo qr odd defic val en es bar =>
      have h := join_le (join_le (show n*s ≤ s*n from (mul_comm n s).le)
        (crude (ratio_one (le_refl p) (a+1)))) (crude (ratio_one (by omega : p ≤ q) (j+2)))
      rw [← en,← es] at h
      have pl := pr.two_le
      have pos : 0 < n*(p-1)*(p-1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have cap := (Nat.mul_lt_mul_of_pos_left ab pos).trans_le h
      rw [← mul_assoc] at cap
      have ub := Nat.lt_of_mul_lt_mul_right cap
      apply (Nat.le_div_iff_mul_le dp).mpr
      apply Nat.le_of_mul_le_mul_right _ pr.pos
      rw [mul_comm p (2*n-s),Nat.sub_mul,Nat.sub_mul]
      set w := p-1
      have pe : p = w+1 := by omega
      rw [pe] at ub ⊢
      apply Nat.sub_le_iff_le_add.mpr
      nlinarith

private theorem Tail.pair {gaps : List ℕ} {N S l n s z : ℕ} (T : Tail N S 2 l n s)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (mem : z ∈ gaps) (zsm : z < 120)
    (lo : 7 ≤ l) (ok : pairs gaps l n s = true) : False := by
  have de := T.deficient
  cases T with
  | @cons _ _ _ _ p e h pr rest =>
    obtain ⟨lb,ub⟩ := pair_bounds pr de ab rest
    have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    have pe : 2*(p/2)+1 = p := by omega
    have lim : n*p^(e+1)*p^2 < 10^21 := by
      have h := rest.weight.trans_lt sz
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 2)).trans_lt h
    unfold pairs at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with bad | ⟨count,test⟩
    · apply not_le.mpr lim
      apply bad.trans
      rw [pow_succ',← mul_assoc]
      have lt : 2*(max l (s/(2*n-s)+1)/2)+1 ≤ p := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (lt.trans (Nat.le_self_pow (Nat.succ_ne_zero e) p))) (Nat.pow_le_pow_left lt 2)
    · have h := interval_sound (t := p/2) test (by omega) (by omega) (by omega)
      rw [pe,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
      have h := h.resolve_left (fun ⟨lt,bad⟩ => bad (pr.coprime_iff_not_dvd.mpr
        (fun d => not_le.mpr lt (pr.dvd_factorial.mp d))))
      exact pairPowers_sound pr sz ab lim (Nat.zero_le e) rest eq mem zsm (by simpa only [zero_add,pow_one,geom,add_comm 1 p] using h)

private theorem Tail.sieve_sound {gaps : List ℕ} {N S k n s z : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (np : 0 < N)
    (mem : z ∈ gaps) (zsm : z < 120) (ok : sieve gaps k ps n s = true) : False := by
  induction k generalizing n s ps with
  | zero => exact T.ne rfl
  | succ k ih =>
    cases k with
    | zero => exact T.final sz ab eq mem zsm ok
    | succ k =>
      cases k with
      | zero =>
        rw [sieve,Bool.or_eq_true,Bool.or_eq_true] at ok
        rcases ok with ((b | b) | b)
        · exact T.finish o sz ab b
        · exact T.excess sz ab eq np mem zsm b
        · exact T.pair sz ab eq mem zsm (ordered_next o).1 b
      | succ k =>
        rw [sieve,Bool.or_eq_true] at ok
        rcases ok with bad | ok
        · exact T.excess sz ab eq np mem zsm bad
        apply walk_sound T o sz ab ok
        intro p e qs _ _ oq _ rest go
        exact ih rest oq go

private theorem Tail.uniform {N S k l n s : ℕ} (T : Tail N S k l n s)
    {w : ℕ} (hw : w ≤ l) (a b : ℕ) (h : a*s ≤ b*n) :
    a*(w-1)^k*S ≤ b*w^k*N := by
  induction T generalizing a b with
  | @last l n s q e lo pr odd de vq en es bar =>
    have v := join_le h (crude (ratio_one (hw.trans lo) (e+2)))
    rw [en,es,pow_one,pow_one]
    exact v
  | @cons k l n s p e lo pr rest ih =>
    rw [pow_succ',pow_succ' w,← mul_assoc,← mul_assoc b]
    exact ih (by omega) _ _ (join_le h (crude (ratio_one (hw.trans lo) (e+1))))

private theorem Tail.safe_bound {N S k p n s w : ℕ} (T : Tail N S k p n s)
    (sz : N < 10^21) (ab : 2*N < S) (h : 1 < w) (ok : safe k w n s = true) : p < w := by
  by_contra! le
  simp only [safe,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with bad | bad
  · exact not_le.mpr sz (bad.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)).trans T.weight))
  · have h1 := T.uniform le n s (mul_comm _ _).le
    have de := T.deficient
    have pos := Nat.mul_pos (by omega : 0 < n) (pow_pos (by omega : 0 < w-1) k)
    have ht := (Nat.mul_lt_mul_of_pos_left ab pos).trans_le h1
    apply not_le.mpr ht
    rw [← mul_assoc, mul_comm _ 2, ← mul_assoc]
    exact Nat.mul_le_mul_right _ bad


private theorem Active.extend {c M n z p e : ℕ} (h : Active c M n z)
    (pp : p.Prime) (g : Good c M (n*p^e)) : Active c M (n*p^e) z :=
  ⟨g,dvd_mul_of_dvd_left h.2.1 _,h.2.2.1.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos e)),h.2.2.2⟩

private theorem Active.mul {c M n z p : ℕ} (h : Active c M n z)
    (pp : p.Prime) (hp : p < n/(5*c/3)) (e : ℕ) : Active c M (n*p^e) z := by
  refine h.extend pp (h.1.mul_power pp.pos ?_ ?_ e)
  · rcases h.2.2.2.1 with rfl | rfl <;> decide
  · rcases h.2.2.2.1 with rfl | rfl <;> omega

private theorem Active.next {c M n z p : ℕ} (h : Active c M n z)
    (pp : p.Prime) (hp : p < bound c n) (e : ℕ) : Active c M (n*p^(e+1)) z := by
  by_cases easy : p < n/(5*c/3)
  · exact h.mul pp easy _
  unfold bound at hp
  split at hp
  · rename_i a
    subst c
    have size := h.2.2.1
    have cp : n.Coprime p := by
      obtain ⟨t,et⟩ := h.2.1
      rw [et]
      exact (small_coprime pp (by omega : 75 < p) (by decide)).mul_left
        (small_coprime pp (by omega) (by omega))
    have g := h.1.wide pp cp ((by decide : 15 ∣ 75).trans h.2.1) (by omega)
    apply h.extend pp
    rw [pow_succ',← mul_assoc]
    exact g.mul_power pp.pos (by decide) (by
      have v := Nat.mul_le_mul_right p size; omega) e
  exact (easy hp).elim

private theorem Active.safe {c M n z : ℕ} (h : Active c M n z) : 1 < bound c n := by
  have := h.2.2.1
  rcases h.2.2.2.1 with rfl | rfl <;> unfold bound <;> split <;> omega

private theorem Tail.readyFalse {N S k n s l c M a b : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (h : Active c M n (S-2*N)) (an : a ≤ n) (bl : b ≤ l)
    (ok : ready c k a b = true) : False := by
  induction k generalizing n s l a with
  | zero => exact T.ne rfl
  | succ k ih =>
    cases T with
    | last e lo pr odd de v en es bar => exact bar ⟨(of_decide_eq_true ok : 65000 ≤ a).trans an,c,M,h⟩
    | @cons _ _ _ _ p e lo pr rest =>
      cases k with
      | zero => exact rest.ne rfl
      | succ k =>
        rw [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
        have size := (Tail.cons e (le_refl p) pr rest).weight.trans_lt sz
        have cap : p < a/(5*c/3) := by
          by_contra! bad
          exact not_le.mpr size (ok.1.trans (Nat.mul_le_mul an (Nat.pow_le_pow_left bad _)))
        exact ih rest (h.mul pr (cap.trans_le (Nat.div_le_div_right an)) _)
          (Nat.mul_le_mul an ((bl.trans lo).trans (Nat.le_self_pow (Nat.succ_ne_zero e) p)))
          (by omega) ok.2

private theorem Tail.guard {N S k n s c M : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (h : Active c M n (S-2*N))
    (ok : guardSteps c k ps n s = true) : False := by
  induction k generalizing ps n s with
  | zero => exact T.ne rfl
  | succ k ih =>
    cases k with
    | zero =>
      cases T with
      | last e lo pr odd de v en es bar => exact bar ⟨of_decide_eq_true ok,c,M,h⟩
      | cons e lo pr rest => exact rest.ne rfl
    | succ k =>
      rw [guardSteps] at ok
      simp only [Bool.or_eq_true,Bool.and_eq_true] at ok
      rcases ok with bad | ⟨cap,go|go⟩
      · exact T.finish o sz ab bad
      · have de := T.deficient
        cases T with
        | @cons _ _ _ _ p e lo pr rest =>
          have pl := next_lower de rest
          have ph := (Tail.cons e (le_refl p) pr rest).safe_bound sz ab h.safe cap
          exact rest.readyFalse sz (h.next pr ph e)
            (Nat.mul_le_mul_left _ ((max_le lo pl).trans (Nat.le_self_pow (Nat.succ_ne_zero e) p)))
            (by omega) go
      · apply walk_sound T o sz ab go
        intro p e qs pr _ oq raw rest yes
        have ph := (Tail.cons e (le_refl p) pr raw).safe_bound sz ab h.safe cap
        exact ih rest oq (h.next pr ph e) yes

private theorem seed9975 : Good 30 1073594363 9975 :=
  good_of_cert (L := [1,3,5,7,15,19,21,25]) (R := [35,57,75,95,105,133,175,285,399,475,525,665,1425,1995]) (by decide) (by decide) (by decide +kernel)

private theorem seed12075 : Good 30 1073594363 12075 :=
  good_of_cert (L := [1,3,5,7,15,21,23,25]) (R := [35,69,75,105,115,161,175,345,483,525,575,805,1725,2415]) (by decide) (by decide) (by decide +kernel)

private theorem seed15225 : Good 30 1073594363 15225 :=
  good_of_cert (L := [1,3,5,7,15,21,25,29]) (R := [35,75,87,105,145,175,203,435,525,609,725,1015,2175,3045]) (by decide) (by decide) (by decide +kernel)

private theorem seed16275 : Good 30 1073594363 16275 :=
  good_of_cert (L := [1,3,5,7,15,21,25,31]) (R := [35,75,93,105,155,175,217,465,525,651,775,1085,2325,3255]) (by decide) (by decide) (by decide +kernel)

private theorem seed19425 : Good 30 1073594363 19425 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35]) (R := [37,75,105,111,175,185,259,525,555,777,925,1295,2775,3885]) (by decide) (by decide) (by decide +kernel)

private theorem seed21525 : Good 30 1073594363 21525 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35]) (R := [41,75,105,123,175,205,287,525,615,861,1025,1435,3075,4305]) (by decide) (by decide) (by decide +kernel)

private theorem seed22575 : Good 30 1073594363 22575 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35]) (R := [43,75,105,129,175,215,301,525,645,903,1075,1505,3225,4515,7525]) (by decide) (by decide) (by decide +kernel)

private theorem seed24675 : Good 30 1073594363 24675 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35]) (R := [47,75,105,141,175,235,329,525,705,987,1175,1645,3525,4935,8225]) (by decide) (by decide) (by decide +kernel)

private theorem seed27825 : Good 30 1073594363 27825 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,53]) (R := [75,105,159,175,265,371,525,795,1113,1325,1855,3975,5565,9275]) (by decide) (by decide) (by decide +kernel)

private theorem seed30975 : Good 30 1073594363 30975 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,59]) (R := [75,105,175,177,295,413,525,885,1239,1475,2065,4425,6195,10325]) (by decide) (by decide) (by decide +kernel)

private theorem seed32025 : Good 30 1073594363 32025 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,61]) (R := [75,105,175,183,305,427,525,915,1281,1525,2135,4575,6405,10675]) (by decide) (by decide) (by decide +kernel)

private theorem seed35175 : Good 30 1073594363 35175 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,67]) (R := [75,105,175,201,335,469,525,1005,1407,1675,2345,5025,7035,11725]) (by decide) (by decide) (by decide +kernel)

private theorem seed37275 : Good 30 1073594363 37275 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,71]) (R := [75,105,175,213,355,497,525,1065,1491,1775,2485,5325,7455,12425]) (by decide) (by decide) (by decide +kernel)

private theorem seed38325 : Good 30 1073594363 38325 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,73]) (R := [75,105,175,219,365,511,525,1095,1533,1825,2555,5475,7665,12775]) (by decide) (by decide) (by decide +kernel)

private theorem seed41475 : Good 30 1073594363 41475 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [79,105,175,237,395,525,553,1185,1659,1975,2765,5925,8295,13825]) (by decide) (by decide) (by decide +kernel)

private theorem seed43575 : Good 30 1073594363 43575 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [83,105,175,249,415,525,581,1245,1743,2075,2905,6225,8715,14525]) (by decide) (by decide) (by decide +kernel)

private theorem seed46725 : Good 30 1073594363 46725 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [89,105,175,267,445,525,623,1335,1869,2225,3115,6675,9345,15575]) (by decide) (by decide) (by decide +kernel)

private theorem seed50925 : Good 30 1073594363 50925 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [97,105,175,291,485,525,679,1455,2037,2425,3395,7275,10185,16975]) (by decide) (by decide) (by decide +kernel)

private theorem seed53025 : Good 30 1073594363 53025 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [101,105,175,303,505,525,707,1515,2121,2525,3535,7575,10605,17675]) (by decide) (by decide) (by decide +kernel)

private theorem seed54075 : Good 30 1073594363 54075 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [103,105,175,309,515,525,721,1545,2163,2575,3605,7725,10815,18025]) (by decide) (by decide) (by decide +kernel)

private theorem seed56175 : Good 30 1073594363 56175 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [105,107,175,321,525,535,749,1605,2247,2675,3745,8025,11235,18725]) (by decide) (by decide) (by decide +kernel)

private theorem seed57225 : Good 30 1073594363 57225 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [105,109,175,327,525,545,763,1635,2289,2725,3815,8175,11445,19075]) (by decide) (by decide) (by decide +kernel)

private theorem seed59325 : Good 30 1073594363 59325 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [105,113,175,339,525,565,791,1695,2373,2825,3955,8475,11865,19775]) (by decide) (by decide) (by decide +kernel)

private theorem seed66675 : Good 30 1073594363 66675 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [105,127,175,381,525,635,889,1905,2667,3175,4445,9525,13335,22225]) (by decide) (by decide) (by decide +kernel)

private theorem seed68775 : Good 30 1073594363 68775 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [105,131,175,393,525,655,917,1965,2751,3275,4585,9825,13755,22925]) (by decide) (by decide) (by decide +kernel)

private theorem seed71925 : Good 30 1073594363 71925 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [105,137,175,411,525,685,959,2055,2877,3425,4795,10275,14385,23975]) (by decide) (by decide) (by decide +kernel)

private theorem seed72975 : Good 30 1073594363 72975 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [105,139,175,417,525,695,973,2085,2919,3475,4865,10425,14595,24325]) (by decide) (by decide) (by decide +kernel)

private theorem seed78225 : Good 30 1073594363 78225 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [105,149,175,447,525,745,1043,2235,3129,3725,5215,11175,15645,26075]) (by decide) (by decide) (by decide +kernel)

private theorem seed79275 : Good 30 1073594363 79275 :=
  good_of_cert (L := [1,3,5,7,15,21,25,35,75]) (R := [105,151,175,453,525,755,1057,2265,3171,3775,5285,11325,15855,26425]) (by decide) (by decide) (by decide +kernel)

private theorem seed10725 : Good 30 1073740667 10725 :=
  good_of_cert (L := [1,3,5,11,13,15,25,33]) (R := [39,55,65,75,143,165,195,275,325,429,715,825,975,2145]) (by decide) (by decide) (by decide +kernel)

private theorem seed14025 : Good 30 1073732475 14025 :=
  good_of_cert (L := [1,3,5,11,15,17,25,33,51]) (R := [55,75,85,165,187,255,275,425,561,825,935,1275,2805,4675]) (by decide) (by decide) (by decide +kernel)

private theorem seed15675 : Good 30 1073732475 15675 :=
  good_of_cert (L := [1,3,5,11,15,19,25,33,55]) (R := [57,75,95,165,209,275,285,475,627,825,1045,1425,3135,5225]) (by decide) (by decide) (by decide +kernel)

private theorem seed18975 : Good 30 1069538171 18975 :=
  good_of_cert (L := [1,3,5,11,15,23,25,33]) (R := [55,69,75,115,165,253,275,345,575,759,825,1265,1725,3795,6325]) (by decide) (by decide) (by decide +kernel)

private theorem seed23925 : Good 30 1069538171 23925 :=
  good_of_cert (L := [1,3,5,11,15,25,29,33]) (R := [55,75,87,145,165,275,319,435,725,825,957,1595,2175,4785,7975]) (by decide) (by decide) (by decide +kernel)

private theorem seed25575 : Good 30 1069538171 25575 :=
  good_of_cert (L := [1,3,5,11,15,25,31,33]) (R := [55,75,93,155,165,275,341,465,775,825,1023,1705,2325,5115,8525]) (by decide) (by decide) (by decide +kernel)

private theorem seed30525 : Good 30 1069538171 30525 :=
  good_of_cert (L := [1,3,5,11,15,25,33,37]) (R := [55,75,111,165,185,275,407,555,825,925,1221,2035,2775,6105,10175]) (by decide) (by decide) (by decide +kernel)

private theorem seed33825 : Good 30 1069538171 33825 :=
  good_of_cert (L := [1,3,5,11,15,25,33,41]) (R := [55,75,123,165,205,275,451,615,825,1025,1353,2255,3075,6765,11275]) (by decide) (by decide) (by decide +kernel)

private theorem seed35475 : Good 30 1069538171 35475 :=
  good_of_cert (L := [1,3,5,11,15,25,33,43]) (R := [55,75,129,165,215,275,473,645,825,1075,1419,2365,3225,7095,11825]) (by decide) (by decide) (by decide +kernel)

private theorem seed38775 : Good 30 1069538171 38775 :=
  good_of_cert (L := [1,3,5,11,15,25,33,47]) (R := [55,75,141,165,235,275,517,705,825,1175,1551,2585,3525,7755,12925]) (by decide) (by decide) (by decide +kernel)

private theorem seed43725 : Good 30 1069538171 43725 :=
  good_of_cert (L := [1,3,5,11,15,25,33,53]) (R := [55,75,159,165,265,275,583,795,825,1325,1749,2915,3975,8745,14575]) (by decide) (by decide) (by decide +kernel)

private theorem seed48675 : Good 30 1069538171 48675 :=
  good_of_cert (L := [1,3,5,11,15,25,33,55]) (R := [59,75,165,177,275,295,649,825,885,1475,1947,3245,4425,9735,16225]) (by decide) (by decide) (by decide +kernel)

private theorem seed50325 : Good 30 1069538171 50325 :=
  good_of_cert (L := [1,3,5,11,15,25,33,55]) (R := [61,75,165,183,275,305,671,825,915,1525,2013,3355,4575,10065,16775]) (by decide) (by decide) (by decide +kernel)

private theorem seed16575 : Good 30 939516795 16575 :=
  good_of_cert (L := [1,3,5,13,15,17,25,39]) (R := [51,65,75,85,195,221,255,325,425,663,975,1105,1275,3315,5525]) (by decide) (by decide) (by decide +kernel)

private theorem seed18525 : Good 30 1073734523 18525 :=
  good_of_cert (L := [1,3,5,13,15,19,25,39]) (R := [57,65,75,95,195,247,285,325,475,741,975,1235,1425,3705,6175]) (by decide) (by decide) (by decide +kernel)

private theorem seed22425 : Good 102 5070602400912916480052546233211 22425 :=
  good_of_cert (L := [1,3,5,13,15,23,25,39,65,69,75]) (R := [115,195,299,325,345,575,897,975,1495,1725,4485,7475]) (by decide) (by decide) (by decide +kernel)

private theorem seed28275 : Good 102 5070602400912917605986678596475 28275 :=
  good_of_cert (L := [1,3,5,13,15,25,29,39,65,75,87]) (R := [145,195,325,377,435,725,975,1131,1885,2175,5655,9425]) (by decide) (by decide) (by decide +kernel)

private theorem seed30225 : Good 102 5070602400912917605986678596475 30225 :=
  good_of_cert (L := [1,3,5,13,15,25,31,39,65,75,93]) (R := [155,195,325,403,465,775,975,1209,2015,2325,6045,10075]) (by decide) (by decide) (by decide +kernel)

private theorem seed36075 : Good 102 5070602400912917605952318858107 36075 :=
  good_of_cert (L := [1,3,5,13,15,25,37,39,65,75,111]) (R := [185,195,325,481,555,925,975,1443,2405,2775,7215,12025]) (by decide) (by decide) (by decide +kernel)

private theorem seed39975 : Good 102 5070602400912915354152505172859 39975 :=
  good_of_cert (L := [1,3,5,13,15,25,39,41,65,75,123]) (R := [195,205,325,533,615,975,1025,1599,2665,3075,7995,13325]) (by decide) (by decide) (by decide +kernel)

private theorem seed41925 : Good 102 5070602400912916480052412015483 41925 :=
  good_of_cert (L := [1,3,5,13,15,25,39,43,65,75,129]) (R := [195,215,325,559,645,975,1075,1677,2795,3225,8385,13975]) (by decide) (by decide) (by decide +kernel)

private theorem seed45825 : Good 102 5070602400912917605952318858107 45825 :=
  good_of_cert (L := [1,3,5,13,15,25,39,47,65,75,141]) (R := [195,235,325,611,705,975,1175,1833,3055,3525,9165,15275]) (by decide) (by decide) (by decide +kernel)

private theorem seed51675 : Good 102 5070602400912914228252598330235 51675 :=
  good_of_cert (L := [1,3,5,13,15,25,39,53,65,75,159]) (R := [195,265,325,689,795,975,1325,2067,3445,3975,10335,17225]) (by decide) (by decide) (by decide +kernel)

private theorem seed57525 : Good 102 5070602400912914228252598330235 57525 :=
  good_of_cert (L := [1,3,5,13,15,25,39,59,65,75,177]) (R := [195,295,325,767,885,975,1475,2301,3835,4425,11505,19175]) (by decide) (by decide) (by decide +kernel)

private theorem seed24225 : Good 102 5070602400912917605986812789627 24225 :=
  good_of_cert (L := [1,3,5,15,17,19,25,51,57,75,85,95,255]) (R := [285,323,425,475,969,1275,1425,1615,4845,8075]) (by decide) (by decide) (by decide +kernel)

private theorem seed29325 : Good 102 5070602400912917605986812789627 29325 :=
  good_of_cert (L := [1,3,5,15,17,23,25,51,69,75,85]) (R := [115,255,345,391,425,575,1173,1275,1725,1955,5865,9775]) (by decide) (by decide) (by decide +kernel)

private theorem seed36975 : Good 102 5070602400912917605436922758011 36975 :=
  good_of_cert (L := [1,3,5,15,17,25,29,51,75,85]) (R := [87,145,255,425,435,493,725,1275,1479,2175,2465,7395,12325]) (by decide) (by decide) (by decide +kernel)

private theorem seed39525 : Good 102 5070602400912917605986678571899 39525 :=
  good_of_cert (L := [1,3,5,15,17,25,31,51,75,85]) (R := [93,155,255,425,465,527,775,1275,1581,2325,2635,7905,13175]) (by decide) (by decide) (by decide +kernel)

private theorem seed47175 : Good 102 5070602400894470861363213206395 47175 :=
  good_of_cert (L := [1,3,5,15,17,25,37,51,75,85,111]) (R := [185,255,425,555,629,925,1275,1887,2775,3145,9435,15725]) (by decide) (by decide) (by decide +kernel)

private theorem seed52275 : Good 102 5070602400912908598237668017019 52275 :=
  good_of_cert (L := [1,3,5,15,17,25,41,51,75,85,123]) (R := [205,255,425,615,697,1025,1275,2091,3075,3485,10455,17425]) (by decide) (by decide) (by decide +kernel)

private theorem seed54825 : Good 102 5070602400912908598237668017019 54825 :=
  good_of_cert (L := [1,3,5,15,17,25,43,51,75,85,129]) (R := [215,255,425,645,731,1075,1275,2193,3225,3655,10965,18275]) (by decide) (by decide) (by decide +kernel)

private theorem seed32775 : Good 102 5070602400912881577121074217851 32775 :=
  good_of_cert (L := [1,3,5,15,19,23,25,57,69,75,95]) (R := [115,285,345,437,475,575,1311,1425,1725,2185,6555,10925]) (by decide) (by decide) (by decide +kernel)

private theorem seed41325 : Good 102 5070602400912917605918093181819 41325 :=
  good_of_cert (L := [1,3,5,15,19,25,29,57,75,87]) (R := [95,145,285,435,475,551,725,1425,1653,2175,2755,8265,13775]) (by decide) (by decide) (by decide +kernel)

private theorem seed44175 : Good 102 5070602400912917605986812658555 44175 :=
  good_of_cert (L := [1,3,5,15,19,25,31,57,75,93]) (R := [95,155,285,465,475,589,775,1425,1767,2325,2945,8835,14725]) (by decide) (by decide) (by decide +kernel)

private theorem seed52725 : Good 102 5070602400322601529356769395579 52725 :=
  good_of_cert (L := [1,3,5,15,19,25,37,57,75,95]) (R := [111,185,285,475,555,703,925,1425,2109,2775,3515,10545,17575]) (by decide) (by decide) (by decide +kernel)

private theorem seed58425 : Good 102 5070602400912861310918456083323 58425 :=
  good_of_cert (L := [1,3,5,15,19,25,41,57,75,95]) (R := [123,205,285,475,615,779,1025,1425,2337,3075,3895,11685,19475]) (by decide) (by decide) (by decide +kernel)

private theorem seed61275 : Good 102 5070602400912791505124231840635 61275 :=
  good_of_cert (L := [1,3,5,15,19,25,43,57,75,95]) (R := [129,215,285,475,645,817,1075,1425,2451,3225,4085,12255,20425]) (by decide) (by decide) (by decide +kernel)

private theorem seed50025 : Good 102 5070602400876024117770669884283 50025 :=
  good_of_cert (L := [1,3,5,15,23,25,29,69,75,87]) (R := [115,145,345,435,575,667,725,1725,2001,2175,3335,10005,16675]) (by decide) (by decide) (by decide +kernel)

private theorem seed53475 : Good 102 5070525029660462269719627268987 53475 :=
  good_of_cert (L := [1,3,5,15,23,25,31,69,75,93]) (R := [115,155,345,465,575,713,775,1725,2139,2325,3565,10695,17825]) (by decide) (by decide) (by decide +kernel)

private theorem seed63825 : Good 102 5070602400912340019231518983035 63825 :=
  good_of_cert (L := [1,3,5,15,23,25,37,69,75,111]) (R := [115,185,345,555,575,851,925,1725,2553,2775,4255,12765,21275]) (by decide) (by decide) (by decide +kernel)

private theorem seed70725 : Good 102 5070602400912593346573119619963 70725 :=
  good_of_cert (L := [1,3,5,15,23,25,41,69,75,115]) (R := [123,205,345,575,615,943,1025,1725,2829,3075,4715,14145,23575]) (by decide) (by decide) (by decide +kernel)

private theorem seed67425 : Good 102 5070597565062065190482252497787 67425 :=
  good_of_cert (L := [1,3,5,15,25,29,31,75,87,93]) (R := [145,155,435,465,725,775,899,2175,2325,2697,4495,13485,22475]) (by decide) (by decide) (by decide +kernel)

private theorem seed80475 : Good 102 5070602400894468609494675719035 80475 :=
  good_of_cert (L := [1,3,5,15,25,29,37,75,87,111]) (R := [145,185,435,555,725,925,1073,2175,2775,3219,5365,16095,26825]) (by decide) (by decide) (by decide +kernel)

private theorem seed89175 : Good 102 4912146075589238773201944544123 89175 :=
  good_of_cert (L := [1,3,5,15,25,29,41,75,87,123]) (R := [145,205,435,615,725,1025,1189,2175,3075,3567,5945,17835,29725]) (by decide) (by decide) (by decide +kernel)

private theorem seed86025 : Good 102 5070602400912917605986674246523 86025 :=
  good_of_cert (L := [1,3,5,15,25,31,37,75,93,111]) (R := [155,185,465,555,775,925,1147,2325,2775,3441,5735,17205,28675]) (by decide) (by decide) (by decide +kernel)

private theorem seed95325 : Good 102 5070602400608249090920182285179 95325 :=
  good_of_cert (L := [1,3,5,15,25,31,41,75,93,123]) (R := [155,205,465,615,775,1025,1271,2325,3075,3813,6355,19065,31775]) (by decide) (by decide) (by decide +kernel)

private def ValidSeed (t : ℕ × ℕ × ℕ × List ℕ) : Prop :=
  Good t.2.1 t.2.2.1 t.1 ∧ 9975 ≤ t.1 ∧ (t.2.1 = 30 ∨ t.2.1 = 102) ∧
    ∀ i ∈ List.range t.2.1, i%4 = 2 → holes t.2.1 t.2.2.1 i → i ∈ t.2.2.2

set_option maxHeartbeats 8000000 in
private theorem seed_valid : ∀ t ∈ seeds, ValidSeed t := by
  unfold seeds
  refine List.forall_mem_cons.mpr ⟨⟨seed9975,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed12075,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed15225,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed16275,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed19425,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed21525,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed22575,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed24675,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed27825,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed30975,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed32025,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed35175,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed37275,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed38325,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed41475,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed43575,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed46725,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed50925,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed53025,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed54075,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed56175,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed57225,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed59325,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed66675,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed68775,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed71925,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed72975,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed78225,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed79275,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed10725,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed14025,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed15675,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed18975,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed23925,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed25575,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed30525,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed33825,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed35475,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed38775,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed43725,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed48675,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed50325,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed16575,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed18525,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed22425,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed28275,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed30225,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed36075,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed39975,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed41925,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed45825,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed51675,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed57525,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed24225,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed29325,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed36975,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed39525,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed47175,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed52275,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed54825,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed32775,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed41325,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed44175,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed52725,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed58425,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed61275,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed50025,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed53475,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed63825,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed70725,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed67425,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed80475,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed89175,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed86025,by decide +kernel⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨seed95325,by decide +kernel⟩,?_⟩
  simp

private theorem active_seed {p r c M z : ℕ} (pl : 7 ≤ p) (rl : 7 ≤ r)
    (pp : p.Prime) (rp : r.Prime) (e f : ℕ) (hole : ¬ holes c M z)
    (h : Good c M (75*p*r)) (lo : 9975 ≤ 75*p*r) (hc : c = 30 ∨ c = 102) :
    Active c M (75*p^(e+1)*r^(f+1)) z := by
  have ent : Active c M (75*p*r) z :=
    ⟨h,dvd_mul_of_dvd_left (dvd_mul_right ..) _,lo,hc,hole⟩
  have pp' := Nat.mul_le_mul_left (75*p) rl
  have rp' := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 75 pl)
  have v := ent.mul pp (by rcases hc with rfl | rfl <;> omega) e
  have h1 := Nat.le_mul_of_pos_right (75*p*r) (pow_pos pp.pos e)
  have v := v.mul rp (by rcases hc with rfl | rfl <;> omega) f
  rw [show 75*p^(e+1)*r^(f+1) = 75*p*r*p^e*r^f by rw [pow_succ,pow_succ r];ring]
  exact v

private theorem Tail.start_sound {N S k : ℕ} (T : Tail N S (k+4) 7 75 124)
    (sz : N < 10^21) (ab : 2*N < S) (np : 0 < N) (mod : (S-2*N)%4 = 2)
    (od : ordered deck = true) (ok : allRuns k = true) : False := by
  unfold allRuns at ok
  change Tail N S (k+4) (first deck) 75 124 at T
  apply walk_sound T od sz ab ok
  intro p e ps pp pl ord _ rest test
  change 7 ≤ p at pl
  apply walk_sound rest ord sz ab test
  intro r f qs rp rl orq _ endT check
  have rl' := (ordered_next ord).1.trans rl
  simp only [second,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at check
  rcases check with bad | ⟨⟨d,c,M,gaps⟩,mem,⟨ed,cap⟩,sieveOk⟩
  · exact endT.finish orq sz ab bad
  change d = 75*p*r at ed
  subst d
  obtain ⟨g,lo,hc,exc⟩ := seed_valid _ mem
  change c = 30 ∨ c = 102 at hc
  by_cases h : holes c M (S-2*N)
  · have m := exc _ (List.mem_range.mpr h.1) mod h
    exact endT.sieve_sound orq sz ab (by omega : S = 2*N+(S-2*N)) np m
      (h.1.trans_le (by omega)) sieveOk
  exact endT.guard orq sz ab (active_seed pl rl' pp rp e f h g lo hc) cap

private def total (n : ℕ) := ∑ x ∈ n.divisors, x

private theorem of_prefix {b q j : ℕ} (pr : q.Prime) (oq : q % 2 = 1)
    (de : total b < 2*b) (val : q = 2*b/(2*b-total b)) (cp : b.Coprime q)
    (bar : ¬Blocked b (total (b*q^(j+2))-2*(b*q^(j+2))))
    {L : List ℕ} {l n s : ℕ} (Q : l ≤ q) (sorted : L.Pairwise (· < ·))
    (ps : ∀ p ∈ L, Nat.Prime p ∧ l ≤ p ∧ p < q ∧ 0 < b.factorization p)
    (nc : ∀ p, Nat.Prime p → l ≤ p → n.Coprime p)
    (en : b = n*(L.map fun p => p ^ b.factorization p).prod)
    (es : total n = s) :
    Tail (b*q^(j+2)) (total (b*q^(j+2))) (L.length+1) l n s := by
  induction L generalizing l n s with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one] at en
    subst n s
    refine Tail.last j Q pr oq de val rfl ?_ bar
    unfold total
    rw [(cp.pow_right _).sum_divisors_mul,geom_eq pr]
  | cons p L ih =>
    obtain ⟨pp,lp,pq,ep⟩ := ps p (List.mem_cons_self ..)
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    obtain ⟨plt,ord⟩ := List.pairwise_cons.mp sorted
    refine Tail.cons e lp pp (ih pq ord ?_ ?_ ?_ ?_)
    · intro r hr
      obtain ⟨rr,_,rq,er⟩ := ps r (List.mem_cons_of_mem _ hr)
      exact ⟨rr,plt _ hr,rq,er⟩
    · intro r rr h
      exact (nc r rr (by omega)).mul_left ((small_coprime rr h pp.pos).pow_left _)
    · simpa only [List.map_cons,List.prod_cons,he,mul_assoc] using en
    · unfold total at es ⊢
      rw [((nc p pp lp).pow_right _).sum_divisors_mul,es,geom_eq pp]


private theorem build {b q j : ℕ} (pr : q.Prime) (ql : 7 ≤ q)
    (de : total b < 2*b) (v : q = 2*b/(2*b-total b)) (cp : b.Coprime q)
    (bar : ¬Blocked b (total (b*q^(j+2))-2*(b*q^(j+2)))) (bp : 0 < b) (three : 3 ∣ b)
    (five : 5 ∣ b) (ht : b.factorization 3 ≤ 1)
    (lower : ∀ p ∈ b.primeFactors, p ≠ 3 → p ≠ 5 → 7 ≤ p)
    (e5 : b.factorization 5 = 2) (upper : ∀ p ∈ b.primeFactors, p < q)
    (many : 5 < (b*q^(j+2)).primeFactors.card) :
    ∃ k, Tail (b*q^(j+2)) (total (b*q^(j+2))) (k+4) 7 75 124 := by
  let F := (b.primeFactors.erase 3).erase 5
  let L := F.sort (· ≤ ·)
  have m3 : 3 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,three,bp.ne'⟩
  have m5 : 5 ∈ b.primeFactors.erase 3 := Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,five,bp.ne'⟩⟩
  have lo := (by decide : Nat.Prime 3).factorization_pos_of_dvd bp.ne' three
  have e3 : b.factorization 3 = 1 := by omega
  have sorted : L.Pairwise (· < ·) := F.sortedLT_sort.pairwise
  have ps : ∀ p ∈ L, Nat.Prime p ∧ 7 ≤ p ∧ p < q ∧ 0 < b.factorization p := by
    intro p h
    have memF : p ∈ F := by simpa only [L,← List.mem_toFinset,Finset.sort_toFinset] using h
    obtain ⟨n5,t⟩ := Finset.mem_erase.mp memF
    obtain ⟨n3,m⟩ := Finset.mem_erase.mp t
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    exact ⟨pp,lower p m n3 n5,upper p m,pp.factorization_pos_of_dvd bp.ne' d⟩
  have en : b = 3*5^b.factorization 5*(L.map fun p => p^b.factorization p).prod := by
    rw [← List.prod_toFinset _ (F.sort_nodup _), F.sort_toFinset]
    have e := Nat.prod_factorization_pow_eq_self bp.ne'
    rw [Finsupp.prod,Nat.support_factorization] at e
    rw [← Finset.mul_prod_erase _ _ m3,← Finset.mul_prod_erase _ _ m5] at e
    simpa only [e3,pow_one,mul_assoc,F] using e.symm
  have nc : ∀ p, p.Prime → 7 ≤ p → (3*5^b.factorization 5).Coprime p := by
    intro p pp l
    exact (small_coprime pp (by omega : 3 < p) (by decide)).mul_left
      ((small_coprime pp (by omega : 5 < p) (by decide)).pow_left _)
  have card : (b*q^(j+2)).primeFactors.card ≤ b.primeFactors.card + 1 := by
    apply le_trans _ (Finset.card_insert_le q b.primeFactors)
    apply Finset.card_le_card
    intro p m
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    rw [Finset.mem_insert]
    rcases pp.dvd_mul.mp d with h | h
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨pp,h,bp.ne'⟩)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pp pr).mp (pp.dvd_of_dvd_pow h))
  have len : 3 ≤ L.length := by
    rw [show L.length = F.card by simp [L]]
    unfold F
    rw [Finset.card_erase_of_mem m5,Finset.card_erase_of_mem m3]
    omega
  have oddq := pr.eq_two_or_odd.resolve_left (by omega)
  have T := of_prefix (j := j) pr oddq de v cp bar ql sorted ps nc en rfl
  rw [e5] at T
  have v75 : total 75 = 124 := by unfold total; decide +kernel
  change Tail _ _ _ _ 75 (total 75) at T
  rw [v75] at T
  refine ⟨L.length-3,?_⟩
  rw [show L.length-3+4 = L.length+1 by omega]
  exact T

private theorem large {b q j : ℕ} (pr : q.Prime) (top : ∀ p ∈ b.primeFactors, p < q)
    (bp : 0 < b) (many : 5 < (b*q^(j+2)).primeFactors.card) : 13 ≤ q := by
  by_contra! small
  have inc : (b*q^(j+2)).primeFactors ⊆ {2,3,5,7,11} := by
    intro p m
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    have pq : p ≤ q := by
      rcases pp.dvd_mul.mp d with dv | dv
      · exact (top p (Nat.mem_primeFactors.mpr ⟨pp,dv,bp.ne'⟩)).le
      · exact ((Nat.prime_dvd_prime_iff_eq pp pr).mp (pp.dvd_of_dvd_pow dv)).le
    have smallPrimes : ∀ p ∈ List.range 13, p.Prime → p ∈ ({2,3,5,7,11} : Finset ℕ) := by decide
    exact smallPrimes p (List.mem_range.mpr (by omega)) pp
  exact not_le.mpr many ((Finset.card_le_card inc).trans (by decide))

private theorem quotient {b q : ℕ} {P D : ℤ} (psum : (total b : ℤ) = P+b)
    (den : D = b-P) (de : 0 < D) (val : (q:ℤ) = 2*P/D+2) :
    total b < 2*b ∧ q = 2*b/(2*b-total b) := by
  have h : total b < 2*b := by omega
  refine ⟨h,?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_ediv,Int.natCast_sub h.le]
  have d : ((2*b : ℕ):ℤ) - total b = D := by omega
  rw [d, val,← Int.add_mul_ediv_right _ _ de.ne']
  congr 1
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem orderedDeck : ordered deck = true := by decide +kernel
private theorem starts {N S k : ℕ}
    (T : Tail N S (k+4) 7 75 124) (sz : N < 10^21) (ab : 2*N < S)
    (np : 0 < N) (odd : Odd N) (accepted : ∀ i ∈ List.range 19, allRuns i = true) : False := by
  have bound : k < 19 := by
    by_contra! h
    have impossible := (Nat.mul_le_mul_left 75 (Nat.pow_le_pow_right
      (by decide : 0 < 7) (by omega : 24 ≤ k+4+1))).trans T.weight
    exact not_le.mpr sz ((by decide : 10^21 ≤ 75*7^24).trans impossible)
  have mod : (S-2*N)%4 = 2 := by
    obtain ⟨x,hx⟩ := T.divides.2
    obtain ⟨t,ht⟩ := odd
    omega
  exact T.start_sound sz ab np mod orderedDeck (accepted k (List.mem_range.mpr bound))

private def Witness (b : ℕ) (t : ℤ) :=
  ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = t

private theorem symm_sum (A : Finset ℕ) (x : ℤ)
    (h : ∃ s ⊆ A, (∑ d ∈ s, (d : ℤ)) = x) :
    ∃ s ⊆ A, (∑ d ∈ s, (d : ℤ)) = (∑ d ∈ A, (d : ℤ))-x := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨A \ s,Finset.sdiff_subset,by rw [Finset.sum_sdiff_eq_sub hs]⟩

private theorem Good.all {c M b : ℕ} (h : Good c M b) (bp : 0 < b)
    (hp : (∑ d ∈ b.properDivisors, (d : ℤ)) < b) :
    ∀ t : ℤ, c ≤ t → t ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - c → Witness b t := by
  let P := ∑ d ∈ b.properDivisors, (d : ℤ)
  change P < b at hp
  have low : ∀ v : ℤ, c ≤ v → 2*v ≤ P → Witness b v := by
    intro v lo hi
    obtain ⟨V,hV,eV⟩ := h v.toNat (by omega) (no_gap (by omega))
    refine ⟨V,?_,?_⟩
    · intro d hd
      have le : d ≤ ∑ i ∈ V, i := single_le_sum (fun i _ => Nat.zero_le i) hd
      exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hV hd)).1,by omega⟩
    · rw [← Nat.cast_sum,eV]; omega
  intro t lo hi
  change t ≤ P-c at hi
  by_cases left : 2*t ≤ P
  · exact low t lo left
  have h2 := symm_sum b.properDivisors (P-t) (low (P-t) (by omega) (by omega))
  change Witness b (P-(P-t)) at h2
  rwa [sub_sub_cancel] at h2

private theorem lowerP {b : ℕ} (bp : 0 < b) (db : 15 ∣ b) :
    3*(b:ℤ) ≤ 5*(∑ d ∈ b.properDivisors, (d : ℤ)) := by
  obtain ⟨x,rfl⟩ := db
  have ds : ({x,3*x,5*x} : Finset ℕ) ⊆ (15*x).properDivisors := by
    intro v m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl | rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨5,by omega⟩,by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨3,by omega⟩,by omega⟩
  have h := Finset.sum_le_sum_of_subset (f := fun i => i) ds
  rw [Finset.sum_insert (by simp; omega),Finset.sum_insert (by simp; omega),Finset.sum_singleton] at h
  rw [← Nat.cast_sum]
  omega

private theorem gap35 {b c : ℕ} (hb : 65000 ≤ b) (d : 75 ∣ b) (hc : c ≤ 102)
    (cov : ∀ t : ℤ, c ≤ t → t ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - c → Witness b t) :
    ∀ j : ℤ, 0 ≤ j → j < (∑ d ∈ b.properDivisors, (d : ℤ)) →
      ∃ i : ℤ, Witness b i ∧ j-35 < i ∧ i ≤ j := by
  have all : ({15,25,75} : Finset ℕ) ⊆ b.properDivisors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans (by decide) d,by omega⟩
  have w0 : Witness b 0 := ⟨∅,Subset.trans (by decide) all,by decide⟩
  have w15 : Witness b 15 := ⟨{15},Subset.trans (by decide) all,by decide⟩
  have w25 : Witness b 25 := ⟨{25},Subset.trans (by decide) all,by decide⟩
  have w40 : Witness b 40 := ⟨{15,25},Subset.trans (by decide) all,by decide⟩
  have w75 : Witness b 75 := ⟨{75},Subset.trans (by decide) all,by decide⟩
  have w100 : Witness b 100 := ⟨{25,75},Subset.trans (by decide) all,by decide⟩
  have w115 : Witness b 115 := ⟨{15,25,75},all,by decide⟩
  let P := ∑ d ∈ b.properDivisors, (d : ℤ)
  intro j hj lt
  change j < P at lt
  by_cases left : j < c
  · by_cases h0 : j < 15
    · exact ⟨_,w0,by omega,by omega⟩
    by_cases h1 : j < 25
    · exact ⟨_,w15,by omega,by omega⟩
    by_cases h2 : j < 40
    · exact ⟨_,w25,by omega,by omega⟩
    by_cases h3 : j < 75
    · exact ⟨_,w40,by omega,by omega⟩
    by_cases h4 : j < 100
    · exact ⟨_,w75,by omega,by omega⟩
    exact ⟨_,w100,by omega,by omega⟩
  by_cases mid : j ≤ P-c
  · exact ⟨j,cov _ (by omega) mid,by omega,le_rfl⟩
  have lift : ∀ y, Witness b y → P-j ≤ y → y < P-j+35 →
      ∃ i : ℤ, Witness b i ∧ j-35 < i ∧ i ≤ j := by
    intro y w h1 h2
    exact ⟨P-y,symm_sum _ _ w,by omega,by omega⟩
  by_cases h0 : P-j ≤ 15
  · exact lift _ w15 h0 (by omega)
  by_cases h1 : P-j ≤ 25
  · exact lift _ w25 h1 (by omega)
  by_cases h2 : P-j ≤ 40
  · exact lift _ w40 h2 (by omega)
  by_cases h3 : P-j ≤ 75
  · exact lift _ w75 h3 (by omega)
  by_cases h4 : P-j ≤ 100
  · exact lift _ w100 h4 (by omega)
  exact lift _ w115 (by omega) (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run0 : allRuns 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run1 : allRuns 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run2 : allRuns 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run3 : allRuns 3 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run4 : allRuns 4 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run5 : allRuns 5 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run6 : allRuns 6 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run7 : allRuns 7 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run8 : allRuns 8 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run9 : allRuns 9 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run10 : allRuns 10 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run11 : allRuns 11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run12 : allRuns 12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run13 : allRuns 13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run14 : allRuns 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run15 : allRuns 15 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run16 : allRuns 16 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run17 : allRuns 17 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
private theorem run18 : allRuns 18 = true := by decide +kernel

private theorem accepted : ∀ i ∈ List.range 19, allRuns i = true := by
  intro k hk
  have bound := List.mem_range.mp hk
  interval_cases k
  · exact run0
  · exact run1
  · exact run2
  · exact run3
  · exact run4
  · exact run5
  · exact run6
  · exact run7
  · exact run8
  · exact run9
  · exact run10
  · exact run11
  · exact run12
  · exact run13
  · exact run14
  · exact run15
  · exact run16
  · exact run17
  · exact run18

end OMA.RepeatedFive

set_option maxHeartbeats 1400000 in
open OMA.RepeatedFive ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro b q j ht hf h5 hb pr _ cp top n sz odd ab _ th many E P D _ _ _ de _ val _ _ noSum _ _ cert
  have bp : 0 < b := by omega
  have ql := large (j := j) pr top bp many
  have three : 3 ∣ b := by
    have h3 : Nat.Prime 3 := by decide
    rcases h3.dvd_mul.mp th with d | d
    · exact d
    · exact absurd ((Nat.prime_dvd_prime_iff_eq h3 pr).mp (h3.dvd_of_dvd_pow d)) (by omega)
  have low : ∀ p ∈ b.primeFactors, p ≠ 3 → p ≠ 5 → 7 ≤ p := by
    intro p m h3 e5
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    by_contra! sm
    have smallPrimes : ∀ p ∈ List.range 7, p.Prime → p = 2 ∨ p = 3 ∨ p = 5 := by decide
    rcases smallPrimes p (List.mem_range.mpr sm) pp with rfl | rfl | rfl
    · have bad : 2 ∣ n := d.trans (dvd_mul_right ..)
      exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr bad)
    · exact h3 rfl
    · exact e5 rfl
  have psum : (total b : ℤ) = P+b := by
    rw [total,Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.cast_add,Nat.cast_sum]
  obtain ⟨defb,v⟩ := quotient psum (show D = b-P by rfl) de val
  have abundant : 2*n < total n := by
    change n < ∑ x ∈ n.properDivisors, x at ab
    rw [total,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  let z := total n - 2*n
  have ee : (z:ℤ) = E := by
    change (z:ℤ) = (sigma 1 n : ℤ)-2*n
    rw [sigma_one_apply]
    change (z:ℤ) = (total n : ℤ)-2*n
    omega
  have bar : ¬Blocked b z := by
    rintro ⟨size,c,M,g,div,_,hc,ok⟩
    have lowP : 3*(b:ℤ) ≤ 5*P := lowerP bp ((by decide : 15 ∣ 75).trans div)
    have ceil : c ≤ 102 := by omega
    have cov := g.all bp (show P < b by omega)
    have bound := (cert c 35 (by omega) (by decide) (by omega) cov (gap35 size div ceil cov)).1
    obtain ⟨V,hV,ev⟩ := g z (by omega) ok
    exact noSum ⟨V,hV,by rw [← Nat.cast_sum,ev,ee]⟩
  obtain ⟨k,T⟩ := build (j := j) pr (by omega) defb v cp bar bp three hf ht low h5 top many
  exact (starts T sz abundant (Nat.mul_pos bp (pow_pos pr.pos _)) odd accepted).elim
