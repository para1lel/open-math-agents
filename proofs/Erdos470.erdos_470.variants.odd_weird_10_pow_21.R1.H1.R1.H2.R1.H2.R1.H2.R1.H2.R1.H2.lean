import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Starting with 9 times a power of 5, take the remaining prime factors
in order. The first two primes usually give enough divisors for a dense
interval of subset sums. For the sparse products with first prime 7, use
the third prime as well. A short list of attainable sums below the interval
bounds the gaps. Check the remaining possible excesses by congruences,
product and abundance bounds, and the forced value of the last prime. -/

namespace OMA.RepeatedFortyFive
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
private def Good (c M n : ℕ) : Prop := ∀ z, 4*z ≤ 3*n → ¬ holes c M z → Reach n z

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
  (mask L &&& M = M) ∧
  growth c L.sum R = true ∧ 3*n+4*c ≤ 4*(L.sum+R.sum)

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
  rw [← small,Nat.testBit_and,Bool.and_eq_true] at ok
  obtain ⟨T,ht,e⟩ := witness hn ok.1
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
    (hc : 0 < c) (large : 4*(c+c*k) ≤ 3*a) : Good c M (a*k) := by
  have kl := Nat.le_mul_of_pos_left k hc
  intro z hi nz
  by_cases small : 4*z ≤ 3*a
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
  have yh : 4*(y+u) ≤ 3*a := by
    apply Nat.le_of_mul_le_mul_right _ kp
    rw [mul_assoc 4,mul_assoc 3]; omega
  rw [← sw]
  exact reach_union (by omega) kp dvd_rfl
    ⟨T,(filter_subset _ _).trans hV,fun _ hx => (mem_filter.mp hx).2,rfl⟩ (h _ yh (no_gap (by omega)))
private theorem Good.mul_power {c M n p : ℕ} (h : Good c M n) (hp : 0 < p)
    (hc : 0 < c) (b : 4*(c+c*p) ≤ 3*n) (e : ℕ) : Good c M (n*p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.grow hp hc (b.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right n (pow_pos hp e))))

private def roundSmall (t : ℕ) := if (mask [1,3,5,9,15]).testBit t then t else t-1
private theorem Good.wide {M a p : ℕ} (h : Good 24 M a) (pp : p.Prime)
    (cp : a.Coprime p) (da : 45 ∣ a) (large : 96+8*p ≤ 3*a) : Good 24 M (a*p) := by
  have pos := pp.pos
  intro z hi nz
  by_cases small : 4*z ≤ 3*a
  · obtain ⟨U,hU,e⟩ := h _ small nz
    exact ⟨U,fun x hx => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hx)).1 p,
      (Nat.mul_pos (by omega) pos).ne'⟩,e⟩
  let t := (z-24)/p
  let y := if 24 ≤ t then t else roundSmall t
  have ok : ∀ i < 24, roundSmall i ≤ i ∧ i < roundSmall i+2 ∧
      (mask [1,3,5,9,15]).testBit (roundSmall i) = true := by decide +kernel
  have ends : y ≤ t ∧ t < y+2 := by
    unfold y; split
    · omega
    · have a := ok t (by omega); exact ⟨a.1,a.2.1⟩
  have low : y*p ≤ z-24 := (Nat.le_div_iff_mul_le pos).mp ends.1
  have up : z-24 < (y+2)*p := (Nat.div_lt_iff_lt_mul pos).mp ends.2
  rw [add_mul] at up
  have rz : Reach a y := by
    unfold y; split
    · rename_i big
      apply h _ _ (no_gap big)
      apply Nat.le_of_mul_le_mul_right _ pos
      have ty : t*p ≤ z-24 := Nat.div_mul_le_self _ _
      rw [mul_assoc 4,mul_assoc 3]; omega
    · obtain ⟨V,v,e⟩ := witness (by decide) (ok t (by omega)).2.2
      have all : ∀ x ∈ ([1,3,5,9,15] : List ℕ), x ∣ 45 := by decide
      exact ⟨V,fun x hx => Nat.mem_divisors.mpr ⟨(all _ (List.mem_toFinset.mp (v hx))).trans da,by omega⟩,e⟩
  obtain ⟨V,hV,eV⟩ := h (z-y*p) (by omega) (no_gap (by omega))
  have dj : ∀ x ∈ V, ¬ p ∣ x := fun x hx d => pp.coprime_iff_not_dvd.mp cp.symm
    (d.trans (Nat.mem_divisors.mp (hV hx)).1)
  have w := reach_union (by omega) pos dvd_rfl ⟨V,hV,dj,eV⟩ rz
  rwa [Nat.sub_add_cancel (by omega : y*p ≤ z)] at w

private def marks (c : ℕ) : List ℕ := if c ≤ 246 then [0,33,73,112,152,192,232,246] else [0,450,900,1350,1704]
private def landmarks (c M : ℕ) := ∀ y ∈ marks c, ¬ holes c M y
private instance (c M : ℕ) : Decidable (landmarks c M) := by unfold landmarks; infer_instance
private def Active (c M n z : ℕ) := Good c M n ∧ 45 ∣ n ∧ 9000 ≤ n ∧
    24 ≤ c ∧ c ≤ 1704 ∧ 3 ∣ c ∧ (246 < c → 30000000 ≤ n) ∧ landmarks c M ∧ ¬ holes c M z
private def Blocked (n z : ℕ) := 135000 ≤ n ∧ ∃ c M, Active c M n z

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
  | k+1, x, y => decide (10^21 ≤ x) || decide (2*x+1704 < y) ||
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
private def bound (c n : ℕ) := if c = 24 then (3*n-96)/8+1 else n/(4*c/3)
private def safe (k w n s : ℕ) := decide (10^21 ≤ n*w^(k+1)) || decide (s*w^k ≤ 2*n*(w-1)^k)
private def ready (c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | 1, a, _ => decide (135000 ≤ a)
  | k+2, n, l => decide (10^21 ≤ n*(n/(4*c/3))^(k+3)) && ready c (k+1) (n*l) l

/- Check each growth bound before the final prime. When the product
limit alone suffices for all later steps, ready finishes the check. -/
private def guardSteps (c : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, n, _ => decide (135000 ≤ n)
  | k+2, ps, n, s =>
    let lo := max (first ps) (s/(2*n-s)+1)
    branch (k+2) ps n s || (safe (k+2) (bound c n) n s &&
      (ready c (k+1) (n*lo) lo || walk (k+2) (fun _ => guardSteps c (k+1)) n s ps))
private theorem Tail.excess {gaps : List ℕ} {N S k l n s z : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z)
    (_np : 0 < N) (mem : z ∈ gaps) (_zsm : z < 1704) (ok : prune gaps n s = true) : False := by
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
    (zp : 0 < z) (mem : z ∈ gaps) (zsm : z < 1704) (lo : i ≤ e)
    (ok : repeatPowers gaps s q k (n*q^(i+2)) (s*geom q (i+2)) = true) : False := by
  induction k generalizing i with
  | zero => exact not_le.mpr sz ((of_decide_eq_true ok).trans
      (Nat.mul_le_mul_left n (Nat.pow_le_pow_right pr.pos (by omega))))
  | succ k ih =>
    have lim := (Nat.mul_le_mul_left n (Nat.pow_le_pow_right pr.pos (by omega : i+2 ≤ e+2))).trans_lt sz
    rw [repeatPowers,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with (bad | bad) | ⟨here,next⟩
    · exact not_le.mpr lim (of_decide_eq_true bad)
    · have big : 2*(n*q^(i+2))+1704 < s*geom q (i+2) := of_decide_eq_true bad
      have large : ∀ a ≥ i, 2*(n*q^(a+2))+1704 < s*geom q (a+2) := by
        intro a ha
        induction a,ha using Nat.le_induction with
        | base => exact big
        | succ a _ h =>
          have v := Nat.mul_lt_mul_of_pos_right h pr.pos
          have w := Nat.le_mul_of_pos_right 1704 pr.pos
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
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (mem : z ∈ gaps) (zsm : z < 1704)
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
    (eq : S = 2*N+z) (mem : z ∈ gaps) (zsm : z < 1704)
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
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (mem : z ∈ gaps) (zsm : z < 1704)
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
    (mem : z ∈ gaps) (zsm : z < 1704) (ok : sieve gaps k ps n s = true) : False := by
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
    (pp : p.Prime) (g : Good c M (n*p^e)) : Active c M (n*p^e) z := by
  have le := Nat.le_mul_of_pos_right n (pow_pos pp.pos e)
  obtain ⟨_,d,s,l,u,v,t,m,x⟩ := h
  exact ⟨g,dvd_mul_of_dvd_left d _,s.trans le,l,u,v,fun w => (t w).trans le,m,x⟩

private theorem Active.mul {c M n z p : ℕ} (h : Active c M n z)
    (pp : p.Prime) (hp : p < n/(4*c/3)) (e : ℕ) : Active c M (n*p^e) z := by
  have lo := h.2.2.2.1
  refine h.extend pp (h.1.mul_power pp.pos (by omega) ?_ e)
  have b := (Nat.le_div_iff_mul_le (by omega : 0 < 4*c/3)).mp (show p+1 ≤ n/(4*c/3) from hp)
  have v := Nat.mul_le_mul_left 3 b
  have dv := h.2.2.2.2.2.1
  rw [mul_left_comm, Nat.mul_div_cancel' (dvd_mul_of_dvd_right dv 4),add_mul,one_mul,mul_comm p,mul_assoc] at v
  omega

private theorem Active.next {c M n z p : ℕ} (h : Active c M n z)
    (pp : p.Prime) (hp : p < bound c n) (e : ℕ) : Active c M (n*p^(e+1)) z := by
  by_cases easy : p < n/(4*c/3)
  · exact h.mul pp easy _
  unfold bound at hp
  split at hp
  · rename_i a
    subst c
    have size := h.2.2.1
    have cp : n.Coprime p := by
      obtain ⟨t,et⟩ := h.2.1
      rw [et]
      exact (small_coprime pp (by omega : 45 < p) (by omega)).mul_left
        (small_coprime pp (by omega) (by omega))
    have g := h.1.wide pp cp h.2.1 (by omega)
    apply h.extend pp
    rw [pow_succ',← mul_assoc]
    have v := Nat.mul_le_mul_right p size
    exact g.mul_power pp.pos (by decide) (by omega) e
  exact (easy hp).elim

private theorem Active.safe {c M n z : ℕ} (h : Active c M n z) : 1 < bound c n := by
  have := h.2.2.1
  have l := h.2.2.2.1
  have u := h.2.2.2.2.1
  unfold bound; split
  · omega
  · exact (Nat.le_div_iff_mul_le (by omega : 0 < 4*c/3)).mpr (by omega : 2*(4*c/3) ≤ n)
private theorem Tail.readyFalse {N S k n s l c M a b : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (h : Active c M n (S-2*N)) (an : a ≤ n) (bl : b ≤ l)
    (ok : ready c k a b = true) : False := by
  induction k generalizing n s l a with
  | zero => exact T.ne rfl
  | succ k ih =>
    cases T with
    | last e lo pr odd de v en es bar => exact bar ⟨le_trans (of_decide_eq_true (show decide (135000 ≤ a) = true from ok)) an,c,M,h⟩
    | @cons _ _ _ _ p e lo pr rest =>
      cases k with
      | zero => exact rest.ne rfl
      | succ k =>
        rw [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
        have size := (Tail.cons e (le_refl p) pr rest).weight.trans_lt sz
        have cap : p < a/(4*c/3) := by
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
      | last e lo pr odd de v en es bar => exact bar ⟨of_decide_eq_true (show decide (135000 ≤ _) = true from ok),c,M,h⟩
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
private structure Entry where
  d : ℕ
  c : ℕ
  gaps : List ℕ
  L : List ℕ
  R : List ℕ

private def Entry.M (x : Entry) := mask x.L
private def Entry.ok (x : Entry) : Prop :=
  9000 ≤ x.d ∧ 24 ≤ x.c ∧ x.c ≤ 1704 ∧ 3 ∣ x.c ∧ (246 < x.c → 30000000 ≤ x.d) ∧
  landmarks x.c x.M ∧
    (if x.c ≤ 246 then ∀ v ∈ List.range x.c, holes x.c x.M v → v ∈ x.gaps
     else ∀ v ∈ List.range (x.c/12+1), holes x.c x.M (12*v+6) → 12*v+6 ∈ x.gaps) ∧
    certify x.c x.M x.d x.L x.R
private instance (x : Entry) : Decidable (x.ok) := by unfold Entry.ok;infer_instance

private inductive Lookup where
  | node (cut : ℕ) (l r : Lookup)
  | leaf (x : Entry)
private def Lookup.ok : Lookup → Bool
  | .node _ l r => l.ok && r.ok
  | .leaf x => decide x.ok
private def Lookup.find (n : ℕ) : Lookup → Entry
  | .node cut l r => if n ≤ cut then l.find n else r.find n
  | .leaf x => x
private theorem Lookup.valid {t : Lookup} (h : t.ok = true) (d : ℕ) : (t.find d).ok := by
  induction t with
  | leaf x => exact of_decide_eq_true h
  | node cut l r il ir =>
    rw [Lookup.ok,Bool.and_eq_true] at h
    rw [Lookup.find]
    split
    · exact il h.1
    exact ir h.2

set_option maxHeartbeats 16000000 in
private def leaves0 : Lookup :=
  .node 21645
   (.node 15345
    (.node 11385
     (.node 9945
      (.node 9405
       (.leaf ⟨9405,24,[2,7],[1,3,5,9,11,15,19,33],[45,55,57,95,99,165,171,209,285,495,627,855,1045,1881,3135]⟩)
       (.leaf ⟨9945,24,[2,7,11],[1,3,5,9,13,15,17,39],[45,51,65,85,117,153,195,221,255,585,663,765,1105,1989,3315]⟩))
      (.node 11115
       (.leaf ⟨11115,24,[2,7,11],[1,3,5,9,13,15,19,39],[45,57,65,95,117,171,195,247,285,585,741,855,1235,2223,3705]⟩)
       (.leaf ⟨11385,24,[2,7,22],[1,3,5,9,11,15,23,33],[45,55,69,99,115,165,207,253,345,495,759,1035,1265,2277,3795]⟩)))
     (.node 14355
      (.node 13455
       (.leaf ⟨13455,24,[2,7,11],[1,3,5,9,13,15,23,39],[45,65,69,115,117,195,207,299,345,585,897,1035,1495,2691,4485]⟩)
       (.leaf ⟨14355,24,[2,7,22],[1,3,5,9,11,15,29,33],[45,55,87,99,145,165,261,319,435,495,957,1305,1595,2871,4785]⟩))
      (.node 14535
       (.leaf ⟨14535,24,[2,7,11],[1,3,5,9,15,17,19,45],[51,57,85,95,153,171,255,285,323,765,855,969,1615,2907,4845]⟩)
       (.leaf ⟨15345,24,[2,7,22],[1,3,5,9,11,15,31,33],[45,55,93,99,155,165,279,341,465,495,1023,1395,1705,3069,5115]⟩))))
    (.node 18315
     (.node 17595
      (.node 16965
       (.leaf ⟨16965,24,[2,7,11],[1,3,5,9,13,15,29,39],[45,65,87,117,145,195,261,377,435,585,1131,1305,1885,3393,5655]⟩)
       (.leaf ⟨17595,24,[2,7,11],[1,3,5,9,15,17,23,45],[51,69,85,115,153,207,255,345,391,765,1035,1173,1955,3519,5865]⟩))
      (.node 18135
       (.leaf ⟨18135,24,[2,7,11],[1,3,5,9,13,15,31,39],[45,65,93,117,155,195,279,403,465,585,1209,1395,2015,3627,6045]⟩)
       (.leaf ⟨18315,24,[2,7,22],[1,3,5,9,11,15,33,37],[45,55,99,111,165,185,333,407,495,555,1221,1665,2035,3663,6105]⟩)))
     (.node 20295
      (.node 19665
       (.leaf ⟨19665,24,[2,7,11],[1,3,5,9,15,19,23,45],[57,69,95,115,171,207,285,345,437,855,1035,1311,2185,3933,6555]⟩)
       (.leaf ⟨20295,24,[2,7,22],[1,3,5,9,11,15,33,41],[45,55,99,123,165,205,369,451,495,615,1353,1845,2255,4059,6765]⟩))
      (.node 21285
       (.leaf ⟨21285,24,[2,7,22],[1,3,5,9,11,15,33,43],[45,55,99,129,165,215,387,473,495,645,1419,1935,2365,4257,7095]⟩)
       (.leaf ⟨21645,36,[2,7,11,35],[1,3,5,9,13,15,37,39],[45,65,111,117,185,195,333,481,555,585,1443,1665,2405,4329,7215]⟩)))))
   (.node 26505
    (.node 23985
     (.node 23265
      (.node 22185
       (.leaf ⟨22185,24,[2,7,11],[1,3,5,9,15,17,29,45],[51,85,87,145,153,255,261,435,493,765,1305,1479,2465,4437,7395]⟩)
       (.leaf ⟨23265,24,[2,7,22],[1,3,5,9,11,15,33,45],[47,55,99,141,165,235,423,495,517,705,1551,2115,2585,4653,7755]⟩))
      (.node 23715
       (.leaf ⟨23715,24,[2,7,11],[1,3,5,9,15,17,31,45],[51,85,93,153,155,255,279,465,527,765,1395,1581,2635,4743,7905]⟩)
       (.leaf ⟨23985,36,[2,7,11,35],[1,3,5,9,13,15,39,41],[45,65,117,123,195,205,369,533,585,615,1599,1845,2665,4797,7995]⟩)))
     (.node 25155
      (.node 24795
       (.leaf ⟨24795,27,[2,7,11,26],[1,3,5,9,15,19,29,45],[57,87,95,145,171,261,285,435,551,855,1305,1653,2755,4959,8265]⟩)
       (.leaf ⟨25155,36,[2,7,11,35],[1,3,5,9,13,15,39,43,45],[65,117,129,195,215,387,559,585,645,1677,1935,2795,5031,8385]⟩))
      (.node 26235
       (.leaf ⟨26235,24,[2,7,22],[1,3,5,9,11,15,33,45],[53,55,99,159,165,265,477,495,583,795,1749,2385,2915,5247,8745]⟩)
       (.leaf ⟨26505,27,[2,7,11,26],[1,3,5,9,15,19,31,45],[57,93,95,155,171,279,285,465,589,855,1395,1767,2945,5301,8835]⟩))))
    (.node 30015
     (.node 28305
      (.node 27495
       (.leaf ⟨27495,36,[2,7,11,35],[1,3,5,9,13,15,39,45],[47,65,117,141,195,235,423,585,611,705,1833,2115,3055,5499,9165]⟩)
       (.leaf ⟨28305,42,[2,7,11,39],[1,3,5,9,15,17,37,45,51],[85,111,153,185,255,333,555,629,765,1665,1887,3145,5661,9435]⟩))
      (.node 29205
       (.leaf ⟨29205,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,59,99,165,177,295,495,531,649,885,1947,2655,3245,5841,9735]⟩)
       (.leaf ⟨30015,24,[2,7,11,22],[1,3,5,9,15,23,29,45],[69,87,115,145,207,261,345,435,667,1035,1305,2001,3335,6003,10005]⟩)))
     (.node 31005
      (.node 30195
       (.leaf ⟨30195,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,61,99,165,183,305,495,549,671,915,2013,2745,3355,6039,10065]⟩)
       (.leaf ⟨31005,36,[2,7,11,35],[1,3,5,9,13,15,39,45],[53,65,117,159,195,265,477,585,689,795,2067,2385,3445,6201,10335]⟩))
      (.node 31365
       (.leaf ⟨31365,45,[2,7,11,39,43],[1,3,5,9,15,17,41,45,51],[85,123,153,205,255,369,615,697,765,1845,2091,3485,6273,10455]⟩)
       (.leaf ⟨31635,27,[2,7,11,26],[1,3,5,9,15,19,37,45],[57,95,111,171,185,285,333,555,703,855,1665,2109,3515,6327,10545]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves0Ok : leaves0.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves32 : Lookup :=
  .node 39195
   (.node 35145
    (.node 33705
     (.node 32895
      (.node 32085
       (.leaf ⟨32085,24,[2,7,11,22],[1,3,5,9,15,23,31,45],[69,93,115,155,207,279,345,465,713,1035,1395,2139,3565,6417,10695]⟩)
       (.leaf ⟨32895,42,[2,7,11,39],[1,3,5,9,15,17,43,45],[51,85,129,153,215,255,387,645,731,765,1935,2193,3655,6579,10965]⟩))
      (.node 33165
       (.leaf ⟨33165,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,67,99,165,201,335,495,603,737,1005,2211,3015,3685,6633,11055]⟩)
       (.leaf ⟨33705,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,107,315,321,535,749,963,1605,2247,3745,4815,6741,11235]⟩)))
     (.node 34515
      (.node 34335
       (.leaf ⟨34335,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,109,315,327,545,763,981,1635,2289,3815,4905,6867,11445]⟩)
       (.leaf ⟨34515,36,[2,7,11,35],[1,3,5,9,13,15,39,45,59],[65,117,177,195,295,531,585,767,885,2301,2655,3835,6903,11505]⟩))
      (.node 35055
       (.leaf ⟨35055,27,[2,7,11,26],[1,3,5,9,15,19,41,45],[57,95,123,171,205,285,369,615,779,855,1845,2337,3895,7011,11685]⟩)
       (.leaf ⟨35145,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,71,99,165,213,355,495,639,781,1065,2343,3195,3905,7029,11715]⟩))))
    (.node 36135
     (.node 35685
      (.node 35595
       (.leaf ⟨35595,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,113,315,339,565,791,1017,1695,2373,3955,5085,7119,11865]⟩)
       (.leaf ⟨35685,36,[2,7,11,35],[1,3,5,9,13,15,39,45,61],[65,117,183,195,305,549,585,793,915,2379,2745,3965,7137,11895]⟩))
      (.node 35955
       (.leaf ⟨35955,45,[2,7,11,39,43],[1,3,5,9,15,17,45,47],[51,85,141,153,235,255,423,705,765,799,2115,2397,3995,7191,11985]⟩)
       (.leaf ⟨36135,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,73,99,165,219,365,495,657,803,1095,2409,3285,4015,7227,12045]⟩)))
     (.node 38295
      (.node 36765
       (.leaf ⟨36765,42,[2,7,11,26,41],[1,3,5,9,15,19,43,45,57],[95,129,171,215,285,387,645,817,855,1935,2451,4085,7353,12255]⟩)
       (.leaf ⟨38295,36,[2,7,11,22,34],[1,3,5,9,15,23,37,45,69],[111,115,185,207,333,345,555,851,1035,1665,2553,4255,7659,12765]⟩))
      (.node 39105
       (.leaf ⟨39105,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,79,99,165,237,395,495,711,869,1185,2607,3555,4345,7821,13035]⟩)
       (.leaf ⟨39195,36,[2,7,11,35],[1,3,5,9,13,15,39,45,65],[67,117,195,201,335,585,603,871,1005,2613,3015,4355,7839,13065]⟩)))))
   (.node 42435
    (.node 40545
     (.node 40185
      (.node 40005
       (.leaf ⟨40005,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,127,315,381,635,889,1143,1905,2667,4445,5715,8001,13335]⟩)
       (.leaf ⟨40185,42,[2,7,11,26,41],[1,3,5,9,15,19,45,47],[57,95,141,171,235,285,423,705,855,893,2115,2679,4465,8037,13395]⟩))
      (.node 40455
       (.leaf ⟨40455,72,[2,7,11,22,26,67,71],[1,3,5,9,15,29,31,45,87,93],[145,155,261,279,435,465,899,1305,1395,2697,4495,8091,13485]⟩)
       (.leaf ⟨40545,45,[2,7,11,39,43],[1,3,5,9,15,17,45,51],[53,85,153,159,255,265,477,765,795,901,2385,2703,4505,8109,13515]⟩)))
     (.node 41265
      (.node 41085
       (.leaf ⟨41085,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,83,99,165,249,415,495,747,913,1245,2739,3735,4565,8217,13695]⟩)
       (.leaf ⟨41265,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,131,315,393,655,917,1179,1965,2751,4585,5895,8253,13755]⟩))
      (.node 41535
       (.leaf ⟨41535,36,[2,7,11,35],[1,3,5,9,13,15,39,45,65],[71,117,195,213,355,585,639,923,1065,2769,3195,4615,8307,13845]⟩)
       (.leaf ⟨42435,36,[2,7,11,22,34],[1,3,5,9,15,23,41,45],[69,115,123,205,207,345,369,615,943,1035,1845,2829,4715,8487,14145]⟩))))
    (.node 44055
     (.node 43155
      (.node 42705
       (.leaf ⟨42705,36,[2,7,11,35],[1,3,5,9,13,15,39,45,65],[73,117,195,219,365,585,657,949,1095,2847,3285,4745,8541,14235]⟩)
       (.leaf ⟨43155,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,137,315,411,685,959,1233,2055,2877,4795,6165,8631,14385]⟩))
      (.node 43785
       (.leaf ⟨43785,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,139,315,417,695,973,1251,2085,2919,4865,6255,8757,14595]⟩)
       (.leaf ⟨44055,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,89,99,165,267,445,495,801,979,1335,2937,4005,4895,8811,14685]⟩)))
     (.node 45135
      (.node 44505
       (.leaf ⟨44505,36,[2,7,11,22,34],[1,3,5,9,15,23,43,45],[69,115,129,207,215,345,387,645,989,1035,1935,2967,4945,8901,14835]⟩)
       (.leaf ⟨45135,45,[2,7,11,39,43],[1,3,5,9,15,17,45,51,59],[85,153,177,255,295,531,765,885,1003,2655,3009,5015,9027,15045]⟩))
      (.node 45315
       (.leaf ⟨45315,42,[2,7,11,26,41],[1,3,5,9,15,19,45,53],[57,95,159,171,265,285,477,795,855,1007,2385,3021,5035,9063,15105]⟩)
       (.leaf ⟨46215,36,[2,7,11,35],[1,3,5,9,13,15,39,45,65],[79,117,195,237,395,585,711,1027,1185,3081,3555,5135,9243,15405]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves32Ok : leaves32.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves64 : Lookup :=
  .node 52155
   (.node 49455
    (.node 48015
     (.node 46935
      (.node 46665
       (.leaf ⟨46665,45,[2,7,11,39,43],[1,3,5,9,15,17,45,51,61],[85,153,183,255,305,549,765,915,1037,2745,3111,5185,9333,15555]⟩)
       (.leaf ⟨46935,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,149,315,447,745,1043,1341,2235,3129,5215,6705,9387,15645]⟩))
      (.node 47565
       (.leaf ⟨47565,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,151,315,453,755,1057,1359,2265,3171,5285,6795,9513,15855]⟩)
       (.leaf ⟨48015,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,97,99,165,291,485,495,873,1067,1455,3201,4365,5335,9603,16005]⟩)))
     (.node 48555
      (.node 48285
       (.leaf ⟨48285,120,[2,7,11,22,26,31,36,113,118],[1,3,5,9,15,29,37,45,87,111,145],[185,261,333,435,555,1073,1305,1665,3219,5365,9657,16095]⟩)
       (.leaf ⟨48555,36,[2,7,11,35],[1,3,5,9,13,15,39,45,65],[83,117,195,249,415,585,747,1079,1245,3237,3735,5395,9711,16185]⟩))
      (.node 48645
       (.leaf ⟨48645,36,[2,7,11,22,34],[1,3,5,9,15,23,45,47],[69,115,141,207,235,345,423,705,1035,1081,2115,3243,5405,9729,16215]⟩)
       (.leaf ⟨49455,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,157,315,471,785,1099,1413,2355,3297,5495,7065,9891,16485]⟩))))
    (.node 51255
     (.node 50445
      (.node 49995
       (.leaf ⟨49995,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,99,101,165,303,495,505,909,1111,1515,3333,4545,5555,9999,16665]⟩)
       (.leaf ⟨50445,57,[2,7,11,26,41,56],[1,3,5,9,15,19,45,57,59],[95,171,177,285,295,531,855,885,1121,2655,3363,5605,10089,16815]⟩))
      (.node 50985
       (.leaf ⟨50985,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,99,103,165,309,495,515,927,1133,1545,3399,4635,5665,10197,16995]⟩)
       (.leaf ⟨51255,45,[2,7,11,39,43],[1,3,5,9,15,17,45,51,67],[85,153,201,255,335,603,765,1005,1139,3015,3417,5695,10251,17085]⟩)))
     (.node 51615
      (.node 51345
       (.leaf ⟨51345,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,163,315,489,815,1141,1467,2445,3423,5705,7335,10269,17115]⟩)
       (.leaf ⟨51615,27,[2,7,11,22,26],[1,3,5,9,15,31,37,45,93],[111,155,185,279,333,465,555,1147,1395,1665,3441,5735,10323,17205]⟩))
      (.node 52065
       (.leaf ⟨52065,36,[2,7,11,35],[1,3,5,9,13,15,39,45,65],[89,117,195,267,445,585,801,1157,1335,3471,4005,5785,10413,17355]⟩)
       (.leaf ⟨52155,57,[2,7,11,26,41,56],[1,3,5,9,15,19,45,57,61],[95,171,183,285,305,549,855,915,1159,2745,3477,5795,10431,17385]⟩)))))
   (.node 55845
    (.node 53955
     (.node 52965
      (.node 52605
       (.leaf ⟨52605,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,167,315,501,835,1169,1503,2505,3507,5845,7515,10521,17535]⟩)
       (.leaf ⟨52965,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,99,107,165,321,495,535,963,1177,1605,3531,4815,5885,10593,17655]⟩))
      (.node 53505
       (.leaf ⟨53505,84,[2,7,11,22,26,31,36,40,67,81],[1,3,5,9,15,29,41,45,87,123,145],[205,261,369,435,615,1189,1305,1845,3567,5945,10701,17835]⟩)
       (.leaf ⟨53955,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,99,109,165,327,495,545,981,1199,1635,3597,4905,5995,10791,17985]⟩)))
     (.node 54495
      (.node 54315
       (.leaf ⟨54315,45,[2,7,11,39,43],[1,3,5,9,15,17,45,51,71],[85,153,213,255,355,639,765,1065,1207,3195,3621,6035,10863,18105]⟩)
       (.leaf ⟨54495,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,173,315,519,865,1211,1557,2595,3633,6055,7785,10899,18165]⟩))
      (.node 54855
       (.leaf ⟨54855,36,[2,7,11,22,34],[1,3,5,9,15,23,45,53],[69,115,159,207,265,345,477,795,1035,1219,2385,3657,6095,10971,18285]⟩)
       (.leaf ⟨55845,45,[2,7,11,39,43],[1,3,5,9,15,17,45,51,73],[85,153,219,255,365,657,765,1095,1241,3285,3723,6205,11169,18615]⟩))))
    (.node 56745
     (.node 56115
      (.node 55935
       (.leaf ⟨55935,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,99,113,165,339,495,565,1017,1243,1695,3729,5085,6215,11187,18645]⟩)
       (.leaf ⟨56115,42,[2,7,11,22,26,31,36,40],[1,3,5,9,15,29,43,45,87],[129,145,215,261,387,435,645,1247,1305,1935,3741,6235,11223,18705]⟩))
      (.node 56385
       (.leaf ⟨56385,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,179,315,537,895,1253,1611,2685,3759,6265,8055,11277,18795]⟩)
       (.leaf ⟨56745,36,[2,7,11,35],[1,3,5,9,13,15,39,45,65],[97,117,195,291,485,585,873,1261,1455,3783,4365,6305,11349,18915]⟩)))
     (.node 57195
      (.node 57015
       (.leaf ⟨57015,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,181,315,543,905,1267,1629,2715,3801,6335,8145,11403,19005]⟩)
       (.leaf ⟨57195,84,[2,7,11,22,26,38,67,83],[1,3,5,9,15,31,41,45,93,123],[155,205,279,369,465,615,1271,1395,1845,3813,6355,11439,19065]⟩))
      (.node 57285
       (.leaf ⟨57285,57,[2,7,11,26,41,56],[1,3,5,9,15,19,45,57,67],[95,171,201,285,335,603,855,1005,1273,3015,3819,6365,11457,19095]⟩)
       (.leaf ⟨59985,45,[2,7,11,22,26,38,42],[1,3,5,9,15,31,43,45,93],[129,155,215,279,387,465,645,1333,1395,1935,3999,6665,11997,19995]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves64Ok : leaves64.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves96 : Lookup :=
  .node 71595
   (.node 62865
    (.node 61065
     (.node 60705
      (.node 60165
       (.leaf ⟨60165,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,191,315,573,955,1337,1719,2865,4011,6685,8595,12033,20055]⟩)
       (.leaf ⟨60705,57,[2,7,11,26,41,56],[1,3,5,9,15,19,45,57,71],[95,171,213,285,355,639,855,1065,1349,3195,4047,6745,12141,20235]⟩))
      (.node 60795
       (.leaf ⟨60795,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,193,315,579,965,1351,1737,2895,4053,6755,8685,12159,20265]⟩)
       (.leaf ⟨61065,36,[2,7,11,22,34],[1,3,5,9,15,23,45,59],[69,115,177,207,295,345,531,885,1035,1357,2655,4071,6785,12213,20355]⟩)))
     (.node 62055
      (.node 61335
       (.leaf ⟨61335,126,[2,7,11,22,26,31,36,40,118,123],[1,3,5,9,15,29,45,47,87,141,145],[235,261,423,435,705,1305,1363,2115,4089,6815,12267,20445]⟩)
       (.leaf ⟨62055,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,197,315,591,985,1379,1773,2955,4137,6895,8865,12411,20685]⟩))
      (.node 62685
       (.leaf ⟨62685,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,199,315,597,995,1393,1791,2985,4179,6965,8955,12537,20895]⟩)
       (.leaf ⟨62865,24,[2,7,22],[1,3,5,9,11,15,33,45],[55,99,127,165,381,495,635,1143,1397,1905,4191,5715,6985,12573,20955]⟩))))
    (.node 68265
     (.node 65565
      (.node 63135
       (.leaf ⟨63135,36,[2,7,11,22,34],[1,3,5,9,15,23,45,61],[69,115,183,207,305,345,549,915,1035,1403,2745,4209,7015,12627,21045]⟩)
       (.leaf ⟨65565,45,[2,7,11,22,26,38,42],[1,3,5,9,15,31,45,47,93],[141,155,235,279,423,465,705,1395,1457,2115,4371,7285,13113,21855]⟩))
      (.node 66465
       (.leaf ⟨66465,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,211,315,633,1055,1477,1899,3165,4431,7385,9495,13293,22155]⟩)
       (.leaf ⟨68265,147,[2,7,11,22,26,31,34,35,36,39,76,80,122,145],[1,3,5,9,15,37,41,45,111,123,185],[205,333,369,555,615,1517,1665,1845,4551,7585,13653,22755]⟩)))
     (.node 70245
      (.node 69165
       (.leaf ⟨69165,42,[2,7,11,22,26,31,36,40],[1,3,5,9,15,29,45,53,87],[145,159,261,265,435,477,795,1305,1537,2385,4611,7685,13833,23055]⟩)
       (.leaf ⟨70245,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,223,315,669,1115,1561,2007,3345,4683,7805,10035,14049,23415]⟩))
      (.node 71505
       (.leaf ⟨71505,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,227,315,681,1135,1589,2043,3405,4767,7945,10215,14301,23835]⟩)
       (.leaf ⟨71595,123,[2,7,11,22,26,31,34,35,36,39,79,122],[1,3,5,9,15,37,43,45,111,129,185],[215,333,387,555,645,1591,1665,1935,4773,7955,14319,23865]⟩)))))
   (.node 78255
    (.node 73935
     (.node 72675
      (.node 72135
       (.leaf ⟨72135,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,229,315,687,1145,1603,2061,3435,4809,8015,10305,14427,24045]⟩)
       (.leaf ⟨72675,24,[2,7,11],[1,3,5,9,15,17,19,25],[45,51,57,75,85,95,153,171,225,255,285,323,425,475,765,855,969,1275,1425,1615,2907,3825,4275,4845,8075,14535,24225]⟩))
      (.node 73395
       (.leaf ⟨73395,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,233,315,699,1165,1631,2097,3495,4893,8155,10485,14679,24465]⟩)
       (.leaf ⟨73935,45,[2,7,11,22,26,38,42],[1,3,5,9,15,31,45,53,93],[155,159,265,279,465,477,795,1395,1643,2385,4929,8215,14787,24645]⟩)))
     (.node 75915
      (.node 75285
       (.leaf ⟨75285,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,239,315,717,1195,1673,2151,3585,5019,8365,10755,15057,25095]⟩)
       (.leaf ⟨75915,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,241,315,723,1205,1687,2169,3615,5061,8435,10845,15183,25305]⟩))
      (.node 76995
       (.leaf ⟨76995,87,[2,7,11,22,26,31,36,40,81,85],[1,3,5,9,15,29,45,59,87,145],[177,261,295,435,531,885,1305,1711,2655,5133,8555,15399,25665]⟩)
       (.leaf ⟨78255,120,[2,7,11,22,26,31,34,35,36,39,44,81,118],[1,3,5,9,15,37,45,47,111,141,185],[235,333,423,555,705,1665,1739,2115,5217,8695,15651,26085]⟩))))
    (.node 82305
     (.node 79335
      (.node 79065
       (.leaf ⟨79065,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,251,315,753,1255,1757,2259,3765,5271,8785,11295,15813,26355]⟩)
       (.leaf ⟨79335,165,[2,7,11,22,26,31,34,35,36,37,38,39,40,79,80,81,82,83,122,125,160,163],[1,3,5,9,15,41,43,45,123,129,205],[215,369,387,615,645,1763,1845,1935,5289,8815,15867,26445]⟩))
      (.node 80955
       (.leaf ⟨80955,24,[2],[1,3,5,7,9,15,21,35],[45,63,105,257,315,771,1285,1799,2313,3855,5397,8995,11565,16191,26985]⟩)
       (.leaf ⟨82305,45,[2,7,11,22,26,38,42],[1,3,5,9,15,31,45,59,93],[155,177,279,295,465,531,885,1395,1829,2655,5487,9145,16461,27435]⟩)))
     (.node 84735
      (.node 82845
       (.leaf ⟨82845,24,[2],[1,3,5,7,9,15,21,35,45,63,105,263],[315,789,1315,1841,2367,3945,5523,9205,11835,16569,27615]⟩)
       (.leaf ⟨84735,24,[2],[1,3,5,7,9,15,21,35,45,63,105,269],[315,807,1345,1883,2421,4035,5649,9415,12105,16947,28245]⟩))
      (.node 84825
       (.leaf ⟨84825,24,[2,7,11],[1,3,5,9,13,15,25,29],[39,45,65,75,87,117,145,195,225,261,325,377,435,585,725,975,1131,1305,1885,2175,2925,3393,5655,6525,9425,16965,28275]⟩)
       (.leaf ⟨85365,24,[2],[1,3,5,7,9,15,21,35,45,63,105,271],[315,813,1355,1897,2439,4065,5691,9485,12195,17073,28455]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves96Ok : leaves96.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves128 : Lookup :=
  .node 116325
   (.node 90945
    (.node 88245
     (.node 87255
      (.node 86715
       (.leaf ⟨86715,132,[2,7,11,22,26,31,34,35,36,37,38,39,40,43,81,82,83,84,85,130],[1,3,5,9,15,41,45,47,123,141,205],[235,369,423,615,705,1845,1927,2115,5781,9635,17343,28905]⟩)
       (.leaf ⟨87255,24,[2],[1,3,5,7,9,15,21,35,45,63,105,277],[315,831,1385,1939,2493,4155,5817,9695,12465,17451,29085]⟩))
      (.node 87975
       (.leaf ⟨87975,24,[2,7,11],[1,3,5,9,15,17,23],[25,45,51,69,75,85,115,153,207,225,255,345,391,425,575,765,1035,1173,1275,1725,1955,3519,3825,5175,5865,9775,17595,29325]⟩)
       (.leaf ⟨88245,147,[2,7,11,22,26,31,34,35,36,39,44,79,84,89,133,137,142,146],[1,3,5,9,15,37,45,53,111,159,185],[265,333,477,555,795,1665,1961,2385,5883,9805,17649,29415]⟩)))
     (.node 89145
      (.node 88515
       (.leaf ⟨88515,24,[2],[1,3,5,7,9,15,21,35,45,63,105,281],[315,843,1405,1967,2529,4215,5901,9835,12645,17703,29505]⟩)
       (.leaf ⟨89145,24,[2],[1,3,5,7,9,15,21,35,45,63,105,283],[315,849,1415,1981,2547,4245,5943,9905,12735,17829,29715]⟩))
      (.node 90675
       (.leaf ⟨90675,24,[2,7,11],[1,3,5,9,13,15,25,31],[39,45,65,75,93,117,155,195,225,279,325,403,465,585,775,975,1209,1395,2015,2325,2925,3627,6045,6975,10075,18135,30225]⟩)
       (.leaf ⟨90945,132,[2,7,11,22,26,31,34,35,36,37,38,39,40,41,42,81,82,83,84,85,86,87,126,127,128,131],[1,3,5,9,15,43,45,47,129,141,215],[235,387,423,645,705,1935,2021,2115,6063,10105,18189,30315]⟩))))
    (.node 102555
     (.node 97785
      (.node 92295
       (.leaf ⟨92295,24,[2],[1,3,5,7,9,15,21,35,45,63,105,293,315,879],[1465,2051,2637,4395,6153,10255,13185,18459,30765]⟩)
       (.leaf ⟨97785,246,[2,7,11,22,26,31,34,35,36,37,38,39,40,43,52,79,84,88,93,120,134,161,202,243],[1,3,5,9,15,41,45,53,123,159,205,265],[369,477,615,795,1845,2173,2385,6519,10865,19557,32595]⟩))
      (.node 98325
       (.leaf ⟨98325,24,[2,7,11],[1,3,5,9,15,19,23],[25,45,57,69,75,95,115,171,207,225,285,345,437,475,575,855,1035,1311,1425,1725,2185,3933,4275,5175,6555,10925,19665,32775]⟩)
       (.leaf ⟨102555,141,[2,7,11,22,26,31,34,35,36,37,38,39,40,41,42,79,84,87,90,95,136,140],[1,3,5,9,15,43,45,53,129,159,215],[265,387,477,645,795,1935,2279,2385,6837,11395,20511,34185]⟩)))
     (.node 108225
      (.node 106425
       (.leaf ⟨106425,24,[2,7,22],[1,3,5,9,11,15,25,33],[43,45,55,75,99,129,165,215,225,275,387,473,495,645,825,1075,1419,1935,2365,2475,3225,4257,7095,9675,11825,21285,35475]⟩)
       (.leaf ⟨108225,24,[2,7,11],[1,3,5,9,13,15,25,37],[39,45,65,75,111,117,185,195,225,325,333,481,555,585,925,975,1443,1665,2405,2775,2925,4329,7215,8325,12025,21645,36075]⟩))
      (.node 110925
       (.leaf ⟨110925,24,[2,7,11],[1,3,5,9,15,17,25,29],[45,51,75,85,87,145,153,225,255,261,425,435,493,725,765,1275,1305,1479,2175,2465,3825,4437,6525,7395,12325,22185,36975]⟩)
       (.leaf ⟨116325,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,47,55,75,99,141,165,225,235,275,423,495,517,705,825,1175,1551,2115,2475,2585,3525,4653,7755,10575,12925,23265,38775]⟩)))))
   (.node 141525
    (.node 125775
     (.node 119925
      (.node 118575
       (.leaf ⟨118575,24,[2,7,11],[1,3,5,9,15,17,25,31],[45,51,75,85,93,153,155,225,255,279,425,465,527,765,775,1275,1395,1581,2325,2635,3825,4743,6975,7905,13175,23715,39525]⟩)
       (.leaf ⟨119925,24,[2,7,11],[1,3,5,9,13,15,25,39],[41,45,65,75,117,123,195,205,225,325,369,533,585,615,975,1025,1599,1845,2665,2925,3075,4797,7995,9225,13325,23985,39975]⟩))
      (.node 123975
       (.leaf ⟨123975,24,[2,7,11],[1,3,5,9,15,19,25],[29,45,57,75,87,95,145,171,225,261,285,435,475,551,725,855,1305,1425,1653,2175,2755,4275,4959,6525,8265,13775,24795,41325]⟩)
       (.leaf ⟨125775,24,[2,7,11],[1,3,5,9,13,15,25,39],[43,45,65,75,117,129,195,215,225,325,387,559,585,645,975,1075,1677,1935,2795,2925,3225,5031,8385,9675,13975,25155,41925]⟩)))
     (.node 132525
      (.node 131175
       (.leaf ⟨131175,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,53,55,75,99,159,165,225,265,275,477,495,583,795,825,1325,1749,2385,2475,2915,3975,5247,8745,11925,14575,26235,43725]⟩)
       (.leaf ⟨132525,24,[2,7,11],[1,3,5,9,15,19,25,31],[45,57,75,93,95,155,171,225,279,285,465,475,589,775,855,1395,1425,1767,2325,2945,4275,5301,6975,8835,14725,26505,44175]⟩))
      (.node 137475
       (.leaf ⟨137475,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,47,65,75,117,141,195,225,235,325,423,585,611,705,975,1175,1833,2115,2925,3055,3525,5499,9165,10575,15275,27495,45825]⟩)
       (.leaf ⟨141525,24,[2,7,11],[1,3,5,9,15,17,25,37],[45,51,75,85,111,153,185,225,255,333,425,555,629,765,925,1275,1665,1887,2775,3145,3825,5661,8325,9435,15725,28305,47175]⟩))))
    (.node 155025
     (.node 150075
      (.node 146025
       (.leaf ⟨146025,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,59,75,99,165,177,225,275,295,495,531,649,825,885,1475,1947,2475,2655,3245,4425,5841,9735,13275,16225,29205,48675]⟩)
       (.leaf ⟨150075,24,[2,7,11,22],[1,3,5,9,15,23,25],[29,45,69,75,87,115,145,207,225,261,345,435,575,667,725,1035,1305,1725,2001,2175,3335,5175,6003,6525,10005,16675,30015,50025]⟩))
      (.node 150975
       (.leaf ⟨150975,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,61,75,99,165,183,225,275,305,495,549,671,825,915,1525,2013,2475,2745,3355,4575,6039,10065,13725,16775,30195,50325]⟩)
       (.leaf ⟨155025,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,53,65,75,117,159,195,225,265,325,477,585,689,795,975,1325,2067,2385,2925,3445,3975,6201,10335,11925,17225,31005,51675]⟩)))
     (.node 158175
      (.node 156825
       (.leaf ⟨156825,24,[2,7,11],[1,3,5,9,15,17,25,41],[45,51,75,85,123,153,205,225,255,369,425,615,697,765,1025,1275,1845,2091,3075,3485,3825,6273,9225,10455,17425,31365,52275]⟩)
       (.leaf ⟨158175,24,[2,7,11],[1,3,5,9,15,19,25,37],[45,57,75,95,111,171,185,225,285,333,475,555,703,855,925,1425,1665,2109,2775,3515,4275,6327,8325,10545,17575,31635,52725]⟩))
      (.node 160425
       (.leaf ⟨160425,24,[2,7,11,22],[1,3,5,9,15,23,25],[31,45,69,75,93,115,155,207,225,279,345,465,575,713,775,1035,1395,1725,2139,2325,3565,5175,6417,6975,10695,17825,32085,53475]⟩)
       (.leaf ⟨164475,24,[2,7,11],[1,3,5,9,15,17,25,43],[45,51,75,85,129,153,215,225,255,387,425,645,731,765,1075,1275,1935,2193,3225,3655,3825,6579,9675,10965,18275,32895,54825]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves128Ok : leaves128.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves160 : Lookup :=
  .node 207675
   (.node 183825
    (.node 175725
     (.node 172575
      (.node 165825
       (.leaf ⟨165825,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,67,75,99,165,201,225,275,335,495,603,737,825,1005,1675,2211,2475,3015,3685,5025,6633,11055,15075,18425,33165,55275]⟩)
       (.leaf ⟨172575,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,59,65,75,117,177,195,225,295,325,531,585,767,885,975,1475,2301,2655,2925,3835,4425,6903,11505,13275,19175,34515,57525]⟩))
      (.node 175275
       (.leaf ⟨175275,24,[2,7,11],[1,3,5,9,15,19,25,41],[45,57,75,95,123,171,205,225,285,369,475,615,779,855,1025,1425,1845,2337,3075,3895,4275,7011,9225,11685,19475,35055,58425]⟩)
       (.leaf ⟨175725,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,71,75,99,165,213,225,275,355,495,639,781,825,1065,1775,2343,2475,3195,3905,5325,7029,11715,15975,19525,35145,58575]⟩)))
     (.node 179775
      (.node 178425
       (.leaf ⟨178425,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,61,65,75,117,183,195,225,305,325,549,585,793,915,975,1525,2379,2745,2925,3965,4575,7137,11895,13725,19825,35685,59475]⟩)
       (.leaf ⟨179775,24,[2,7,11],[1,3,5,9,15,17,25,45],[47,51,75,85,141,153,225,235,255,423,425,705,765,799,1175,1275,2115,2397,3525,3825,3995,7191,10575,11985,19975,35955,59925]⟩))
      (.node 180675
       (.leaf ⟨180675,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,73,75,99,165,219,225,275,365,495,657,803,825,1095,1825,2409,2475,3285,4015,5475,7227,12045,16425,20075,36135,60225]⟩)
       (.leaf ⟨183825,24,[2,7,11],[1,3,5,9,15,19,25,43],[45,57,75,95,129,171,215,225,285,387,475,645,817,855,1075,1425,1935,2451,3225,4085,4275,7353,9675,12255,20425,36765,61275]⟩))))
    (.node 200925
     (.node 195525
      (.node 191475
       (.leaf ⟨191475,24,[2,7,11,22],[1,3,5,9,15,23,25,37,45],[69,75,111,115,185,207,225,333,345,555,575,851,925,1035,1665,1725,2553,2775,4255,5175,7659,8325,12765,21275,38295,63825]⟩)
       (.leaf ⟨195525,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,79,99,165,225,237,275,395,495,711,825,869,1185,1975,2475,2607,3555,4345,5925,7821,13035,17775,21725,39105,65175]⟩))
      (.node 195975
       (.leaf ⟨195975,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,67,75,117,195,201,225,325,335,585,603,871,975,1005,1675,2613,2925,3015,4355,5025,7839,13065,15075,21775,39195,65325]⟩)
       (.leaf ⟨200925,24,[2,7,11],[1,3,5,9,15,19,25,45],[47,57,75,95,141,171,225,235,285,423,475,705,855,893,1175,1425,2115,2679,3525,4275,4465,8037,10575,13395,22325,40185,66975]⟩)))
     (.node 202725
      (.node 202275
       (.leaf ⟨202275,24,[2,7,11,22],[1,3,5,9,15,25,29,31],[45,75,87,93,145,155,225,261,279,435,465,725,775,899,1305,1395,2175,2325,2697,4495,6525,6975,8091,13485,22475,40455,67425]⟩)
       (.leaf ⟨202725,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,53,75,85,153,159,225,255,265,425,477,765,795,901,1275,1325,2385,2703,3825,3975,4505,8109,11925,13515,22525,40545,67575]⟩))
      (.node 205425
       (.leaf ⟨205425,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,83,99,165,225,249,275,415,495,747,825,913,1245,2075,2475,2739,3735,4565,6225,8217,13695,18675,22825,41085,68475]⟩)
       (.leaf ⟨207675,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,71,75,117,195,213,225,325,355,585,639,923,975,1065,1775,2769,2925,3195,4615,5325,8307,13845,15975,23075,41535,69225]⟩)))))
   (.node 233325
    (.node 222525
     (.node 213525
      (.node 212175
       (.leaf ⟨212175,24,[2,7,11,22],[1,3,5,9,15,23,25,41],[45,69,75,115,123,205,207,225,345,369,575,615,943,1025,1035,1725,1845,2829,3075,4715,5175,8487,9225,14145,23575,42435,70725]⟩)
       (.leaf ⟨213525,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,73,75,117,195,219,225,325,365,585,657,949,975,1095,1825,2847,2925,3285,4745,5475,8541,14235,16425,23725,42705,71175]⟩))
      (.node 220275
       (.leaf ⟨220275,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,89,99,165,225,267,275,445,495,801,825,979,1335,2225,2475,2937,4005,4895,6675,8811,14685,20025,24475,44055,73425]⟩)
       (.leaf ⟨222525,24,[2,7,11,22],[1,3,5,9,15,23,25,43],[45,69,75,115,129,207,215,225,345,387,575,645,989,1035,1075,1725,1935,2967,3225,4945,5175,8901,9675,14835,24725,44505,74175]⟩)))
     (.node 226575
      (.node 225675
       (.leaf ⟨225675,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,59,75,85,153,177,225,255,295,425,531,765,885,1003,1275,1475,2655,3009,3825,4425,5015,9027,13275,15045,25075,45135,75225]⟩)
       (.leaf ⟨226575,24,[2,7,11],[1,3,5,9,15,19,25,45],[53,57,75,95,159,171,225,265,285,475,477,795,855,1007,1325,1425,2385,3021,3975,4275,5035,9063,11925,15105,25175,45315,75525]⟩))
      (.node 231075
       (.leaf ⟨231075,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,79,117,195,225,237,325,395,585,711,975,1027,1185,1975,2925,3081,3555,5135,5925,9243,15405,17775,25675,46215,77025]⟩)
       (.leaf ⟨233325,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,61,75,85,153,183,225,255,305,425,549,765,915,1037,1275,1525,2745,3111,3825,4575,5185,9333,13725,15555,25925,46665,77775]⟩))))
    (.node 243225
     (.node 241425
      (.node 240075
       (.leaf ⟨240075,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,97,99,165,225,275,291,485,495,825,873,1067,1455,2425,2475,3201,4365,5335,7275,9603,16005,21825,26675,48015,80025]⟩)
       (.leaf ⟨241425,39,[2,7,11,22,36],[1,3,5,9,15,25,29,37],[45,75,87,111,145,185,225,261,333,435,555,725,925,1073,1305,1665,2175,2775,3219,5365,6525,8325,9657,16095,26825,48285,80475]⟩))
      (.node 242775
       (.leaf ⟨242775,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,83,117,195,225,249,325,415,585,747,975,1079,1245,2075,2925,3237,3735,5395,6225,9711,16185,18675,26975,48555,80925]⟩)
       (.leaf ⟨243225,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[47,69,75,115,141,207,225,235,345,423,575,705,1035,1081,1175,1725,2115,3243,3525,5175,5405,9729,10575,16215,27025,48645,81075]⟩)))
     (.node 252225
      (.node 249975
       (.leaf ⟨249975,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,101,165,225,275,303,495,505,825,909,1111,1515,2475,2525,3333,4545,5555,7575,9999,16665,22725,27775,49995,83325]⟩)
       (.leaf ⟨252225,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,59,75,95,171,177,225,285,295,475,531,855,885,1121,1425,1475,2655,3363,4275,4425,5605,10089,13275,16815,28025,50445,84075]⟩))
      (.node 254925
       (.leaf ⟨254925,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,103,165,225,275,309,495,515,825,927,1133,1545,2475,2575,3399,4635,5665,7725,10197,16995,23175,28325,50985,84975]⟩)
       (.leaf ⟨256275,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,67,75,85,153,201,225,255,335,425,603,765,1005,1139,1275,1675,3015,3417,3825,5025,5695,10251,15075,17085,28475,51255,85425]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves160Ok : leaves160.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves192 : Lookup :=
  .node 299925
   (.node 274275
    (.node 264825
     (.node 260325
      (.node 258075
       (.leaf ⟨258075,24,[2,7,11,22],[1,3,5,9,15,25,31],[37,45,75,93,111,155,185,225,279,333,465,555,775,925,1147,1395,1665,2325,2775,3441,5735,6975,8325,10323,17205,28675,51615,86025]⟩)
       (.leaf ⟨260325,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,89,117,195,225,267,325,445,585,801,975,1157,1335,2225,2925,3471,4005,5785,6675,10413,17355,20025,28925,52065,86775]⟩))
      (.node 260775
       (.leaf ⟨260775,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,61,75,95,171,183,225,285,305,475,549,855,915,1159,1425,1525,2745,3477,4275,4575,5795,10431,13725,17385,28975,52155,86925]⟩)
       (.leaf ⟨264825,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,107,165,225,275,321,495,535,825,963,1177,1605,2475,2675,3531,4815,5885,8025,10593,17655,24075,29425,52965,88275]⟩)))
     (.node 269775
      (.node 267525
       (.leaf ⟨267525,39,[2,7,11,22,36],[1,3,5,9,15,25,29,41],[45,75,87,123,145,205,225,261,369,435,615,725,1025,1189,1305,1845,2175,3075,3567,5945,6525,9225,10701,17835,29725,53505,89175]⟩)
       (.leaf ⟨269775,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,109,165,225,275,327,495,545,825,981,1199,1635,2475,2725,3597,4905,5995,8175,10791,17985,24525,29975,53955,89925]⟩))
      (.node 271575
       (.leaf ⟨271575,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,71,75,85,153,213,225,255,355,425,639,765,1065,1207,1275,1775,3195,3621,3825,5325,6035,10863,15975,18105,30175,54315,90525]⟩)
       (.leaf ⟨274275,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[53,69,75,115,159,207,225,265,345,477,575,795,1035,1219,1325,1725,2385,3657,3975,5175,6095,10971,11925,18285,30475,54855,91425]⟩))))
    (.node 283725
     (.node 279675
      (.node 279225
       (.leaf ⟨279225,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,73,75,85,153,219,225,255,365,425,657,765,1095,1241,1275,1825,3285,3723,3825,5475,6205,11169,16425,18615,31025,55845,93075]⟩)
       (.leaf ⟨279675,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,113,165,225,275,339,495,565,825,1017,1243,1695,2475,2825,3729,5085,6215,8475,11187,18645,25425,31075,55935,93225]⟩))
      (.node 280575
       (.leaf ⟨280575,39,[2,7,11,22,36],[1,3,5,9,15,25,29,43,45],[75,87,129,145,215,225,261,387,435,645,725,1075,1247,1305,1935,2175,3225,3741,6235,6525,9675,11223,18705,31175,56115,93525]⟩)
       (.leaf ⟨283725,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,97,117,195,225,291,325,485,585,873,975,1261,1455,2425,2925,3783,4365,6305,7275,11349,18915,21825,31525,56745,94575]⟩)))
     (.node 286425
      (.node 285975
       (.leaf ⟨285975,24,[2,7,11,22],[1,3,5,9,15,25,31],[41,45,75,93,123,155,205,225,279,369,465,615,775,1025,1271,1395,1845,2325,3075,3813,6355,6975,9225,11439,19065,31775,57195,95325]⟩)
       (.leaf ⟨286425,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,67,75,95,171,201,225,285,335,475,603,855,1005,1273,1425,1675,3015,3819,4275,5025,6365,11457,15075,19095,31825,57285,95475]⟩))
      (.node 295425
       (.leaf ⟨295425,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,101,117,195,225,303,325,505,585,909,975,1313,1515,2525,2925,3939,4545,6565,7575,11817,19695,22725,32825,59085,98475]⟩)
       (.leaf ⟨299925,24,[2,7,11,22],[1,3,5,9,15,25,31,43],[45,75,93,129,155,215,225,279,387,465,645,775,1075,1333,1395,1935,2325,3225,3999,6665,6975,9675,11997,19995,33325,59985,99975]⟩)))))
   (.node 314325
    (.node 305325
     (.node 302175
      (.node 301275
       (.leaf ⟨301275,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,103,117,195,225,309,325,515,585,927,975,1339,1545,2575,2925,4017,4635,6695,7725,12051,20085,23175,33475,60255,100425]⟩)
       (.leaf ⟨302175,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,75,79,85,153,225,237,255,395,425,711,765,1185,1275,1343,1975,3555,3825,4029,5925,6715,12087,17775,20145,33575,60435,100725]⟩))
      (.node 303525
       (.leaf ⟨303525,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,71,75,95,171,213,225,285,355,475,639,855,1065,1349,1425,1775,3195,4047,4275,5325,6745,12141,15975,20235,33725,60705,101175]⟩)
       (.leaf ⟨305325,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[59,69,75,115,177,207,225,295,345,531,575,885,1035,1357,1475,1725,2655,4071,4425,5175,6785,12213,13275,20355,33925,61065,101775]⟩)))
     (.node 312075
      (.node 306675
       (.leaf ⟨306675,39,[2,7,11,22,36],[1,3,5,9,15,25,29,45],[47,75,87,141,145,225,235,261,423,435,705,725,1175,1305,1363,2115,2175,3525,4089,6525,6815,10575,12267,20445,34075,61335,102225]⟩)
       (.leaf ⟨312075,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,73,75,95,171,219,225,285,365,475,657,855,1095,1387,1425,1825,3285,4161,4275,5475,6935,12483,16425,20805,34675,62415,104025]⟩))
      (.node 312975
       (.leaf ⟨312975,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,107,117,195,225,321,325,535,585,963,975,1391,1605,2675,2925,4173,4815,6955,8025,12519,20865,24075,34775,62595,104325]⟩)
       (.leaf ⟨314325,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,127,165,225,275,381,495,635,825,1143,1397,1905,2475,3175,4191,5715,6985,9525,12573,20955,28575,34925,62865,104775]⟩))))
    (.node 324225
     (.node 317475
      (.node 315675
       (.leaf ⟨315675,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[61,69,75,115,183,207,225,305,345,549,575,915,1035,1403,1525,1725,2745,4209,4575,5175,7015,12627,13725,21045,35075,63135,105225]⟩)
       (.leaf ⟨317475,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,75,83,85,153,225,249,255,415,425,747,765,1245,1275,1411,2075,3735,3825,4233,6225,7055,12699,18675,21165,35275,63495,105825]⟩))
      (.node 318825
       (.leaf ⟨318825,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,109,117,195,225,325,327,545,585,975,981,1417,1635,2725,2925,4251,4905,7085,8175,12753,21255,24525,35425,63765,106275]⟩)
       (.leaf ⟨324225,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,131,165,225,275,393,495,655,825,1179,1441,1965,2475,3275,4323,5895,7205,9825,12969,21615,29475,36025,64845,108075]⟩)))
     (.node 330525
      (.node 327825
       (.leaf ⟨327825,24,[2,7,11,22],[1,3,5,9,15,25,31,45,47],[75,93,141,155,225,235,279,423,465,705,775,1175,1395,1457,2115,2325,3525,4371,6975,7285,10575,13113,21855,36425,65565,109275]⟩)
       (.leaf ⟨330525,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,113,117,195,225,325,339,565,585,975,1017,1469,1695,2825,2925,4407,5085,7345,8475,13221,22035,25425,36725,66105,110175]⟩))
      (.node 337725
       (.leaf ⟨337725,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,75,79,95,171,225,237,285,395,475,711,855,1185,1425,1501,1975,3555,4275,4503,5925,7505,13509,17775,22515,37525,67545,112575]⟩)
       (.leaf ⟨339075,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,137,165,225,275,411,495,685,825,1233,1507,2055,2475,3425,4521,6165,7535,10275,13563,22605,30825,37675,67815,113025]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves192Ok : leaves192.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves224 : Lookup :=
  .node 383175
   (.node 367425
    (.node 345825
     (.node 341325
      (.node 340425
       (.leaf ⟨340425,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,75,85,89,153,225,255,267,425,445,765,801,1275,1335,1513,2225,3825,4005,4539,6675,7565,13617,20025,22695,37825,68085,113475]⟩)
       (.leaf ⟨341325,39,[2,7,11,22,36],[1,3,5,9,15,25,37,41],[45,75,111,123,185,205,225,333,369,555,615,925,1025,1517,1665,1845,2775,3075,4551,7585,8325,9225,13653,22755,37925,68265,113775]⟩))
      (.node 344025
       (.leaf ⟨344025,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,139,165,225,275,417,495,695,825,1251,1529,2085,2475,3475,4587,6255,7645,10425,13761,22935,31275,38225,68805,114675]⟩)
       (.leaf ⟨345825,39,[2,7,11,22,36],[1,3,5,9,15,25,29,45],[53,75,87,145,159,225,261,265,435,477,725,795,1305,1325,1537,2175,2385,3975,4611,6525,7685,11925,13833,23055,38425,69165,115275]⟩)))
     (.node 354825
      (.node 346725
       (.leaf ⟨346725,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[67,69,75,115,201,207,225,335,345,575,603,1005,1035,1541,1675,1725,3015,4623,5025,5175,7705,13869,15075,23115,38525,69345,115575]⟩)
       (.leaf ⟨354825,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,75,83,95,171,225,249,285,415,475,747,855,1245,1425,1577,2075,3735,4275,4731,6225,7885,14193,18675,23655,39425,70965,118275]⟩))
      (.node 357975
       (.leaf ⟨357975,39,[2,7,11,22,36],[1,3,5,9,15,25,37,43],[45,75,111,129,185,215,225,333,387,555,645,925,1075,1591,1665,1935,2775,3225,4773,7955,8325,9675,14319,23865,39775,71595,119325]⟩)
       (.leaf ⟨367425,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[69,71,75,115,207,213,225,345,355,575,639,1035,1065,1633,1725,1775,3195,4899,5175,5325,8165,14697,15975,24495,40825,73485,122475]⟩))))
    (.node 371475
     (.node 369675
      (.node 368775
       (.leaf ⟨368775,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,149,165,225,275,447,495,745,825,1341,1639,2235,2475,3725,4917,6705,8195,11175,14751,24585,33525,40975,73755,122925]⟩)
       (.leaf ⟨369675,24,[2,7,11,22],[1,3,5,9,15,25,31,45,53],[75,93,155,159,225,265,279,465,477,775,795,1325,1395,1643,2325,2385,3975,4929,6975,8215,11925,14787,24645,41075,73935,123225]⟩))
      (.node 371025
       (.leaf ⟨371025,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,75,85,97,153,225,255,291,425,485,765,873,1275,1455,1649,2425,3825,4365,4947,7275,8245,14841,21825,24735,41225,74205,123675]⟩)
       (.leaf ⟨371475,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,127,195,225,325,381,585,635,975,1143,1651,1905,2925,3175,4953,5715,8255,9525,14859,24765,28575,41275,74295,123825]⟩)))
     (.node 377775
      (.node 373725
       (.leaf ⟨373725,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,151,165,225,275,453,495,755,825,1359,1661,2265,2475,3775,4983,6795,8305,11325,14949,24915,33975,41525,74745,124575]⟩)
       (.leaf ⟨377775,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[69,73,75,115,207,219,225,345,365,575,657,1035,1095,1679,1725,1825,3285,5037,5175,5475,8395,15111,16425,25185,41975,75555,125925]⟩))
      (.node 380475
       (.leaf ⟨380475,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,75,89,95,171,225,267,285,445,475,801,855,1335,1425,1691,2225,4005,4275,5073,6675,8455,15219,20025,25365,42275,76095,126825]⟩)
       (.leaf ⟨383175,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,131,195,225,325,393,585,655,975,1179,1703,1965,2925,3275,5109,5895,8515,9825,15327,25545,29475,42575,76635,127725]⟩)))))
   (.node 400725
    (.node 391275
     (.node 386325
      (.node 384975
       (.leaf ⟨384975,39,[2,7,11,22,36],[1,3,5,9,15,25,29,45,59],[75,87,145,177,225,261,295,435,531,725,885,1305,1475,1711,2175,2655,4425,5133,6525,8555,13275,15399,25665,42775,76995,128325]⟩)
       (.leaf ⟨386325,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,75,85,101,153,225,255,303,425,505,765,909,1275,1515,1717,2525,3825,4545,5151,7575,8585,15453,22725,25755,42925,77265,128775]⟩))
      (.node 388575
       (.leaf ⟨388575,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,157,165,225,275,471,495,785,825,1413,1727,2355,2475,3925,5181,7065,8635,11775,15543,25905,35325,43175,77715,129525]⟩)
       (.leaf ⟨391275,39,[2,7,11,22,36],[1,3,5,9,15,25,37,45],[47,75,111,141,185,225,235,333,423,555,705,925,1175,1665,1739,2115,2775,3525,5217,8325,8695,10575,15651,26085,43475,78255,130425]⟩)))
     (.node 396675
      (.node 393975
       (.leaf ⟨393975,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,75,85,103,153,225,255,309,425,515,765,927,1275,1545,1751,2575,3825,4635,5253,7725,8755,15759,23175,26265,43775,78795,131325]⟩)
       (.leaf ⟨396675,39,[2,7,11,22,36],[1,3,5,9,15,25,41,43],[45,75,123,129,205,215,225,369,387,615,645,1025,1075,1763,1845,1935,3075,3225,5289,8815,9225,9675,15867,26445,44075,79335,132225]⟩))
      (.node 398025
       (.leaf ⟨398025,39,[2,7,11,22,36],[1,3,5,9,15,25,29,45,61],[75,87,145,183,225,261,305,435,549,725,915,1305,1525,1769,2175,2745,4575,5307,6525,8845,13725,15921,26535,44225,79605,132675]⟩)
       (.leaf ⟨400725,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,137,195,225,325,411,585,685,975,1233,1781,2055,2925,3425,5343,6165,8905,10275,16029,26715,30825,44525,80145,133575]⟩))))
    (.node 409275
     (.node 406575
      (.node 403425
       (.leaf ⟨403425,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,163,165,225,275,489,495,815,825,1467,1793,2445,2475,4075,5379,7335,8965,12225,16137,26895,36675,44825,80685,134475]⟩)
       (.leaf ⟨406575,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,139,195,225,325,417,585,695,975,1251,1807,2085,2925,3475,5421,6255,9035,10425,16263,27105,31275,45175,81315,135525]⟩))
      (.node 408825
       (.leaf ⟨408825,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[69,75,79,115,207,225,237,345,395,575,711,1035,1185,1725,1817,1975,3555,5175,5451,5925,9085,16353,17775,27255,45425,81765,136275]⟩)
       (.leaf ⟨409275,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,75,85,107,153,225,255,321,425,535,765,963,1275,1605,1819,2675,3825,4815,5457,8025,9095,16371,24075,27285,45475,81855,136425]⟩)))
     (.node 413325
      (.node 411525
       (.leaf ⟨411525,24,[2,7,11,22],[1,3,5,9,15,25,31,45,59],[75,93,155,177,225,279,295,465,531,775,885,1395,1475,1829,2325,2655,4425,5487,6975,9145,13275,16461,27435,45725,82305,137175]⟩)
       (.leaf ⟨413325,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,167,225,275,495,501,825,835,1503,1837,2475,2505,4175,5511,7515,9185,12525,16533,27555,37575,45925,82665,137775]⟩))
      (.node 414675
       (.leaf ⟨414675,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,75,95,97,171,225,285,291,475,485,855,873,1425,1455,1843,2425,4275,4365,5529,7275,9215,16587,21825,27645,46075,82935,138225]⟩)
       (.leaf ⟨416925,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,75,85,109,153,225,255,327,425,545,765,981,1275,1635,1853,2725,3825,4905,5559,8175,9265,16677,24525,27795,46325,83385,138975]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves224Ok : leaves224.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves256 : Lookup :=
  .node 459225
   (.node 437175
    (.node 431775
     (.node 428175
      (.node 425475
       (.leaf ⟨425475,24,[2,7,11,22],[1,3,5,9,15,25,31,45,61],[75,93,155,183,225,279,305,465,549,775,915,1395,1525,1891,2325,2745,4575,5673,6975,9455,13725,17019,28365,47275,85095,141825]⟩)
       (.leaf ⟨428175,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,173,225,275,495,519,825,865,1557,1903,2475,2595,4325,5709,7785,9515,12975,17127,28545,38925,47575,85635,142725]⟩))
      (.node 429525
       (.leaf ⟨429525,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[69,75,83,115,207,225,249,345,415,575,747,1035,1245,1725,1909,2075,3735,5175,5727,6225,9545,17181,18675,28635,47725,85905,143175]⟩)
       (.leaf ⟨431775,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,75,95,101,171,225,285,303,475,505,855,909,1425,1515,1919,2525,4275,4545,5757,7575,9595,17271,22725,28785,47975,86355,143925]⟩)))
     (.node 433575
      (.node 432225
       (.leaf ⟨432225,24,[2,7,11],[1,3,5,9,15,17,25,45],[51,75,85,113,153,225,255,339,425,565,765,1017,1275,1695,1921,2825,3825,5085,5763,8475,9605,17289,25425,28815,48025,86445,144075]⟩)
       (.leaf ⟨433575,39,[2,7,11,22,36],[1,3,5,9,15,25,41,45],[47,75,123,141,205,225,235,369,423,615,705,1025,1175,1845,1927,2115,3075,3525,5781,9225,9635,10575,17343,28905,48175,86715,144525]⟩))
      (.node 435825
       (.leaf ⟨435825,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,149,195,225,325,447,585,745,975,1341,1937,2235,2925,3725,5811,6705,9685,11175,17433,29055,33525,48425,87165,145275]⟩)
       (.leaf ⟨437175,39,[2,7,11,22,36],[1,3,5,9,15,25,29,45,67],[75,87,145,201,225,261,335,435,603,725,1005,1305,1675,1943,2175,3015,5025,5829,6525,9715,15075,17487,29145,48575,87435,145725]⟩))))
    (.node 443025
     (.node 441225
      (.node 440325
       (.leaf ⟨440325,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,75,95,103,171,225,285,309,475,515,855,927,1425,1545,1957,2575,4275,4635,5871,7725,9785,17613,23175,29355,48925,88065,146775]⟩)
       (.leaf ⟨441225,39,[2,7,11,22,36],[1,3,5,9,15,25,37,45],[53,75,111,159,185,225,265,333,477,555,795,925,1325,1665,1961,2385,2775,3975,5883,8325,9805,11925,17649,29415,49025,88245,147075]⟩))
      (.node 441675
       (.leaf ⟨441675,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,151,195,225,325,453,585,755,975,1359,1963,2265,2925,3775,5889,6795,9815,11325,17667,29445,33975,49075,88335,147225]⟩)
       (.leaf ⟨443025,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,179,225,275,495,537,825,895,1611,1969,2475,2685,4475,5907,8055,9845,13425,17721,29535,40275,49225,88605,147675]⟩)))
     (.node 454725
      (.node 447975
       (.leaf ⟨447975,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,181,225,275,495,543,825,905,1629,1991,2475,2715,4525,5973,8145,9955,13575,17919,29865,40725,49775,89595,149325]⟩)
       (.leaf ⟨454725,39,[2,7,11,22,36],[1,3,5,9,15,25,43,45],[47,75,129,141,215,225,235,387,423,645,705,1075,1175,1935,2021,2115,3225,3525,6063,9675,10105,10575,18189,30315,50525,90945,151575]⟩))
      (.node 457425
       (.leaf ⟨457425,24,[2,7,11],[1,3,5,9,15,19,25,45],[57,75,95,107,171,225,285,321,475,535,855,963,1425,1605,2033,2675,4275,4815,6099,8025,10165,18297,24075,30495,50825,91485,152475]⟩)
       (.leaf ⟨459225,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,157,195,225,325,471,585,785,975,1413,2041,2355,2925,3925,6123,7065,10205,11775,18369,30615,35325,51025,91845,153075]⟩)))))
   (.node 487575
    (.node 472725
     (.node 463275
      (.node 460575
       (.leaf ⟨460575,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[69,75,89,115,207,225,267,345,445,575,801,1035,1335,1725,2047,2225,4005,5175,6141,6675,10235,18423,20025,30705,51175,92115,153525]⟩)
       (.leaf ⟨463275,39,[2,7,11,22,36],[1,3,5,9,15,25,29,45,71],[75,87,145,213,225,261,355,435,639,725,1065,1305,1775,2059,2175,3195,5325,6177,6525,10295,15975,18531,30885,51475,92655,154425]⟩))
      (.node 467325
       (.leaf ⟨467325,24,[2,7,11,22],[1,3,5,9,15,25,31,45,67],[75,93,155,201,225,279,335,465,603,775,1005,1395,1675,2077,2325,3015,5025,6231,6975,10385,15075,18693,31155,51925,93465,155775]⟩)
       (.leaf ⟨472725,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,191,225,275,495,573,825,955,1719,2101,2475,2865,4775,6303,8595,10505,14325,18909,31515,42975,52525,94545,157575]⟩)))
     (.node 476775
      (.node 476325
       (.leaf ⟨476325,39,[2,7,11,22,36],[1,3,5,9,15,25,29,45,73],[75,87,145,219,225,261,365,435,657,725,1095,1305,1825,2117,2175,3285,5475,6351,6525,10585,16425,19053,31755,52925,95265,158775]⟩)
       (.leaf ⟨476775,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,163,195,225,325,489,585,815,975,1467,2119,2445,2925,4075,6357,7335,10595,12225,19071,31785,36675,52975,95355,158925]⟩))
      (.node 477675
       (.leaf ⟨477675,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,193,225,275,495,579,825,965,1737,2123,2475,2895,4825,6369,8685,10615,14475,19107,31845,43425,53075,95535,159225]⟩)
       (.leaf ⟨487575,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,197,225,275,495,591,825,985,1773,2167,2475,2955,4925,6501,8865,10835,14775,19503,32505,44325,54175,97515,162525]⟩))))
    (.node 492525
     (.node 488925
      (.node 488475
       (.leaf ⟨488475,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,167,195,225,325,501,585,835,975,1503,2171,2505,2925,4175,6513,7515,10855,12525,19539,32565,37575,54275,97695,162825]⟩)
       (.leaf ⟨488925,39,[2,7,11,22,36],[1,3,5,9,15,25,41,45],[53,75,123,159,205,225,265,369,477,615,795,1025,1325,1845,2173,2385,3075,3975,6519,9225,10865,11925,19557,32595,54325,97785,162975]⟩))
      (.node 491175
       (.leaf ⟨491175,39,[2,7,11,22,36],[1,3,5,9,15,25,37,45],[59,75,111,177,185,225,295,333,531,555,885,925,1475,1665,2183,2655,2775,4425,6549,8325,10915,13275,19647,32745,54575,98235,163725]⟩)
       (.leaf ⟨492525,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,199,225,275,495,597,825,995,1791,2189,2475,2985,4975,6567,8955,10945,14925,19701,32835,44775,54725,98505,164175]⟩)))
     (.node 501975
      (.node 495225
       (.leaf ⟨495225,69,[2,7,11,22,67],[1,3,5,9,15,25,31,45,71,75],[93,155,213,225,279,355,465,639,775,1065,1395,1775,2201,2325,3195,5325,6603,6975,11005,15975,19809,33015,55025,99045,165075]⟩)
       (.leaf ⟨501975,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[69,75,97,115,207,225,291,345,485,575,873,1035,1455,1725,2231,2425,4365,5175,6693,7275,11155,20079,21825,33465,55775,100395,167325]⟩))
      (.node 506025
       (.leaf ⟨506025,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,173,195,225,325,519,585,865,975,1557,2249,2595,2925,4325,6747,7785,11245,12975,20241,33735,38925,56225,101205,168675]⟩)
       (.leaf ⟨507825,39,[2,7,11,22,36],[1,3,5,9,15,25,37,45],[61,75,111,183,185,225,305,333,549,555,915,925,1525,1665,2257,2745,2775,4575,6771,8325,11285,13725,20313,33855,56425,101565,169275]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves256Ok : leaves256.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves288 : Lookup :=
  .node 562725
   (.node 541575
    (.node 522225
     (.node 512775
      (.node 509175
       (.leaf ⟨509175,69,[2,7,11,22,67],[1,3,5,9,15,25,31,45,73,75],[93,155,219,225,279,365,465,657,775,1095,1395,1825,2263,2325,3285,5475,6789,6975,11315,16425,20367,33945,56575,101835,169725]⟩)
       (.leaf ⟨512775,39,[2,7,11,22,36],[1,3,5,9,15,25,43,45],[53,75,129,159,215,225,265,387,477,645,795,1075,1325,1935,2279,2385,3225,3975,6837,9675,11395,11925,20511,34185,56975,102555,170925]⟩))
      (.node 515475
       (.leaf ⟨515475,39,[2,7,11,22,36],[1,3,5,9,15,25,29,45,75],[79,87,145,225,237,261,395,435,711,725,1185,1305,1975,2175,2291,3555,5925,6525,6873,11455,17775,20619,34365,57275,103095,171825]⟩)
       (.leaf ⟨522225,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,211,225,275,495,633,825,1055,1899,2321,2475,3165,5275,6963,9495,11605,15825,20889,34815,47475,58025,104445,174075]⟩)))
     (.node 523575
      (.node 522675
       (.leaf ⟨522675,24,[2,7,11,22],[1,3,5,9,15,23,25,45],[69,75,101,115,207,225,303,345,505,575,909,1035,1515,1725,2323,2525,4545,5175,6969,7575,11615,20907,22725,34845,58075,104535,174225]⟩)
       (.leaf ⟨523575,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,179,195,225,325,537,585,895,975,1611,2327,2685,2925,4475,6981,8055,11635,13425,20943,34905,40275,58175,104715,174525]⟩))
      (.node 529425
       (.leaf ⟨529425,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,181,195,225,325,543,585,905,975,1629,2353,2715,2925,4525,7059,8145,11765,13575,21177,35295,40725,58825,105885,176475]⟩)
       (.leaf ⟨541575,39,[2,7,11,22,36],[1,3,5,9,15,25,29,45,75],[83,87,145,225,249,261,415,435,725,747,1245,1305,2075,2175,2407,3735,6225,6525,7221,12035,18675,21663,36105,60175,108315,180525]⟩))))
    (.node 557775
     (.node 551025
      (.node 544275
       (.leaf ⟨544275,39,[2,7,11,22,36],[1,3,5,9,15,25,41,45],[59,75,123,177,205,225,295,369,531,615,885,1025,1475,1845,2419,2655,3075,4425,7257,9225,12095,13275,21771,36285,60475,108855,181425]⟩)
       (.leaf ⟨551025,69,[2,7,11,22,67],[1,3,5,9,15,25,31,45,75,79],[93,155,225,237,279,395,465,711,775,1185,1395,1975,2325,2449,3555,5925,6975,7347,12245,17775,22041,36735,61225,110205,183675]⟩))
      (.node 551925
       (.leaf ⟨551925,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,223,225,275,495,669,825,1115,2007,2453,2475,3345,5575,7359,10035,12265,16725,22077,36795,50175,61325,110385,183975]⟩)
       (.leaf ⟨557775,39,[2,7,11,22,36],[1,3,5,9,15,25,37,45,67],[75,111,185,201,225,333,335,555,603,925,1005,1665,1675,2479,2775,3015,5025,7437,8325,12395,15075,22311,37185,61975,111555,185925]⟩)))
     (.node 560475
      (.node 558675
       (.leaf ⟨558675,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,191,195,225,325,573,585,955,975,1719,2483,2865,2925,4775,7449,8595,12415,14325,22347,37245,42975,62075,111735,186225]⟩)
       (.leaf ⟨560475,39,[2,7,11,22,36],[1,3,5,9,15,25,45,47],[53,75,141,159,225,235,265,423,477,705,795,1175,1325,2115,2385,2491,3525,3975,7473,10575,11925,12455,22419,37365,62275,112095,186825]⟩))
      (.node 561825
       (.leaf ⟨561825,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,227,275,495,681,825,1135,2043,2475,2497,3405,5675,7491,10215,12485,17025,22473,37455,51075,62425,112365,187275]⟩)
       (.leaf ⟨562725,39,[2,7,11,22,36],[1,3,5,9,15,25,41,45],[61,75,123,183,205,225,305,369,549,615,915,1025,1525,1845,2501,2745,3075,4575,7503,9225,12505,13725,22509,37515,62525,112545,187575]⟩)))))
   (.node 591075
    (.node 576225
     (.node 566775
      (.node 564525
       (.leaf ⟨564525,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,193,195,225,325,579,585,965,975,1737,2509,2895,2925,4825,7527,8685,12545,14475,22581,37635,43425,62725,112905,188175]⟩)
       (.leaf ⟨566775,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,229,275,495,687,825,1145,2061,2475,2519,3435,5725,7557,10305,12595,17175,22671,37785,51525,62975,113355,188925]⟩))
      (.node 570825
       (.leaf ⟨570825,39,[2,7,11,22,36],[1,3,5,9,15,25,43,45],[59,75,129,177,215,225,295,387,531,645,885,1075,1475,1935,2537,2655,3225,4425,7611,9675,12685,13275,22833,38055,63425,114165,190275]⟩)
       (.leaf ⟨576225,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,195,197,225,325,585,591,975,985,1773,2561,2925,2955,4925,7683,8865,12805,14775,23049,38415,44325,64025,115245,192075]⟩)))
     (.node 582075
      (.node 576675
       (.leaf ⟨576675,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,233,275,495,699,825,1165,2097,2475,2563,3495,5825,7689,10485,12815,17475,23067,38445,52425,64075,115335,192225]⟩)
       (.leaf ⟨582075,24,[2,7,11],[1,3,5,9,13,15,25,39],[45,65,75,117,195,199,225,325,585,597,975,995,1791,2587,2925,2985,4975,7761,8955,12935,14925,23283,38805,44775,64675,116415,194025]⟩))
      (.node 590175
       (.leaf ⟨590175,39,[2,7,11,22,36],[1,3,5,9,15,25,43,45],[61,75,129,183,215,225,305,387,549,645,915,1075,1525,1935,2623,2745,3225,4575,7869,9675,13115,13725,23607,39345,65575,118035,196725]⟩)
       (.leaf ⟨591075,39,[2,7,11,22,36],[1,3,5,9,15,25,37,45,71],[75,111,185,213,225,333,355,555,639,925,1065,1665,1775,2627,2775,3195,5325,7881,8325,13135,15975,23643,39405,65675,118215,197025]⟩))))
    (.node 618075
     (.node 596475
      (.node 591525
       (.leaf ⟨591525,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,239,275,495,717,825,1195,2151,2475,2629,3585,5975,7887,10755,13145,17925,23661,39435,53775,65725,118305,197175]⟩)
       (.leaf ⟨596475,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,241,275,495,723,825,1205,2169,2475,2651,3615,6025,7953,10845,13255,18075,23859,39765,54225,66275,119295,198825]⟩))
      (.node 607725
       (.leaf ⟨607725,39,[2,7,11,22,36],[1,3,5,9,15,25,37,45,73],[75,111,185,219,225,333,365,555,657,925,1095,1665,1825,2701,2775,3285,5475,8103,8325,13505,16425,24309,40515,67525,121545,202575]⟩)
       (.leaf ⟨618075,39,[2,7,11,22,36],[1,3,5,9,15,25,41,45,67],[75,123,201,205,225,335,369,603,615,1005,1025,1675,1845,2747,3015,3075,5025,8241,9225,13735,15075,24723,41205,68675,123615,206025]⟩)))
     (.node 623925
      (.node 621225
       (.leaf ⟨621225,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,251,275,495,753,825,1255,2259,2475,2761,3765,6275,8283,11295,13805,18825,24849,41415,56475,69025,124245,207075]⟩)
       (.leaf ⟨623925,39,[2,7,11,22,36],[1,3,5,9,15,25,45,47],[59,75,141,177,225,235,295,423,531,705,885,1175,1475,2115,2655,2773,3525,4425,8319,10575,13275,13865,24957,41595,69325,124785,207975]⟩))
      (.node 636075
       (.leaf ⟨636075,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,257,275,495,771,825,1285,2313,2475,2827,3855,6425,8481,11565,14135,19275,25443,42405,57825,70675,127215,212025]⟩)
       (.leaf ⟨645075,39,[2,7,11,22,36],[1,3,5,9,15,25,45,47],[61,75,141,183,225,235,305,423,549,705,915,1175,1525,2115,2745,2867,3525,4575,8601,10575,13725,14335,25803,43005,71675,129015,215025]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves288Ok : leaves288.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves320 : Lookup :=
  .node 759825
   (.node 686925
    (.node 665775
     (.node 650925
      (.node 648225
       (.leaf ⟨648225,39,[2,7,11,22,36],[1,3,5,9,15,25,43,45],[67,75,129,201,215,225,335,387,603,645,1005,1075,1675,1935,2881,3015,3225,5025,8643,9675,14405,15075,25929,43215,72025,129645,216075]⟩)
       (.leaf ⟨650925,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,263,275,495,789,825,1315,2367,2475,2893,3945,6575,8679,11835,14465,19725,26037,43395,59175,72325,130185,216975]⟩))
      (.node 654975
       (.leaf ⟨654975,39,[2,7,11,22,36],[1,3,5,9,15,25,41,45,71],[75,123,205,213,225,355,369,615,639,1025,1065,1775,1845,2911,3075,3195,5325,8733,9225,14555,15975,26199,43665,72775,130995,218325]⟩)
       (.leaf ⟨665775,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,269,275,495,807,825,1345,2421,2475,2959,4035,6725,8877,12105,14795,20175,26631,44385,60525,73975,133155,221925]⟩)))
     (.node 673425
      (.node 670725
       (.leaf ⟨670725,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,271,275,495,813,825,1355,2439,2475,2981,4065,6775,8943,12195,14905,20325,26829,44715,60975,74525,134145,223575]⟩)
       (.leaf ⟨673425,39,[2,7,11,22,36],[1,3,5,9,15,25,41,45,73],[75,123,205,219,225,365,369,615,657,1025,1095,1825,1845,2993,3075,3285,5475,8979,9225,14965,16425,26937,44895,74825,134685,224475]⟩))
      (.node 685575
       (.leaf ⟨685575,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,277,495,825,831,1385,2475,2493,3047,4155,6925,9141,12465,15235,20775,27423,45705,62325,76175,137115,228525]⟩)
       (.leaf ⟨686925,39,[2,7,11,22,36],[1,3,5,9,15,25,43,45,71],[75,129,213,215,225,355,387,639,645,1065,1075,1775,1935,3053,3195,3225,5325,9159,9675,15265,15975,27477,45795,76325,137385,228975]⟩))))
    (.node 708525
     (.node 700425
      (.node 695475
       (.leaf ⟨695475,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,281,495,825,843,1405,2475,2529,3091,4215,7025,9273,12645,15455,21075,27819,46365,63225,77275,139095,231825]⟩)
       (.leaf ⟨700425,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,283,495,825,849,1415,2475,2547,3113,4245,7075,9339,12735,15565,21225,28017,46695,63675,77825,140085,233475]⟩))
      (.node 703575
       (.leaf ⟨703575,48,[2,7,11,22,36,47],[1,3,5,9,15,25,45,53],[59,75,159,177,225,265,295,477,531,795,885,1325,1475,2385,2655,3127,3975,4425,9381,11925,13275,15635,28143,46905,78175,140715,234525]⟩)
       (.leaf ⟨708525,39,[2,7,11,22,36],[1,3,5,9,15,25,45,47],[67,75,141,201,225,235,335,423,603,705,1005,1175,1675,2115,3015,3149,3525,5025,9447,10575,15075,15745,28341,47235,78725,141705,236175]⟩)))
     (.node 727425
      (.node 725175
       (.leaf ⟨725175,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,293,495,825,879,1465,2475,2637,3223,4395,7325,9669,13185,16115,21975,29007,48345,65925,80575,145035,241725]⟩)
       (.leaf ⟨727425,48,[2,7,11,22,36,47],[1,3,5,9,15,25,45,53,61],[75,159,183,225,265,305,477,549,795,915,1325,1525,2385,2745,3233,3975,4575,9699,11925,13725,16165,29097,48495,80825,145485,242475]⟩))
      (.node 750825
       (.leaf ⟨750825,39,[2,7,11,22,36],[1,3,5,9,15,25,45,47],[71,75,141,213,225,235,355,423,639,705,1065,1175,1775,2115,3195,3337,3525,5325,10011,10575,15975,16685,30033,50055,83425,150165,250275]⟩)
       (.leaf ⟨759825,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,307,495,825,921,1535,2475,2763,3377,4605,7675,10131,13815,16885,23025,30393,50655,69075,84425,151965,253275]⟩)))))
   (.node 846675
    (.node 798975
     (.node 774675
      (.node 769725
       (.leaf ⟨769725,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,311,495,825,933,1555,2475,2799,3421,4665,7775,10263,13995,17105,23325,30789,51315,69975,85525,153945,256575]⟩)
       (.leaf ⟨774675,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,313,495,825,939,1565,2475,2817,3443,4695,7825,10329,14085,17215,23475,30987,51645,70425,86075,154935,258225]⟩))
      (.node 784575
       (.leaf ⟨784575,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,317,495,825,951,1585,2475,2853,3487,4755,7925,10461,14265,17435,23775,31383,52305,71325,87175,156915,261525]⟩)
       (.leaf ⟨798975,48,[2,7,11,22,36,47],[1,3,5,9,15,25,45,53,67],[75,159,201,225,265,335,477,603,795,1005,1325,1675,2385,3015,3551,3975,5025,10653,11925,15075,17755,31959,53265,88775,159795,266325]⟩)))
     (.node 819225
      (.node 809775
       (.leaf ⟨809775,57,[2,7,11,22,36,47,56],[1,3,5,9,15,25,45,59,61],[75,177,183,225,295,305,531,549,885,915,1475,1525,2655,2745,3599,4425,4575,10797,13275,13725,17995,32391,53985,89975,161955,269925]⟩)
       (.leaf ⟨819225,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,331,495,825,993,1655,2475,2979,3641,4965,8275,10923,14895,18205,24825,32769,54615,74475,91025,163845,273075]⟩))
      (.node 834075
       (.leaf ⟨834075,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,337,495,825,1011,1685,2475,3033,3707,5055,8425,11121,15165,18535,25275,33363,55605,75825,92675,166815,278025]⟩)
       (.leaf ⟨846675,48,[2,7,11,22,36,47],[1,3,5,9,15,25,45,53,71],[75,159,213,225,265,355,477,639,795,1065,1325,1775,2385,3195,3763,3975,5325,11289,11925,15975,18815,33867,56445,94075,169335,282225]⟩))))
    (.node 888525
     (.node 863775
      (.node 858825
       (.leaf ⟨858825,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,347,495,825,1041,1735,2475,3123,3817,5205,8675,11451,15615,19085,26025,34353,57255,78075,95425,171765,286275]⟩)
       (.leaf ⟨863775,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,349,495,825,1047,1745,2475,3141,3839,5235,8725,11517,15705,19195,26175,34551,57585,78525,95975,172755,287925]⟩))
      (.node 873675
       (.leaf ⟨873675,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,353,495,825,1059,1765,2475,3177,3883,5295,8825,11649,15885,19415,26475,34947,58245,79425,97075,174735,291225]⟩)
       (.leaf ⟨888525,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,359,495,825,1077,1795,2475,3231,3949,5385,8975,11847,16155,19745,26925,35541,59235,80775,98725,177705,296175]⟩)))
     (.node 908325
      (.node 889425
       (.leaf ⟨889425,57,[2,7,11,22,36,47,56],[1,3,5,9,15,25,45,59,67],[75,177,201,225,295,335,531,603,885,1005,1475,1675,2655,3015,3953,4425,5025,11859,13275,15075,19765,35577,59295,98825,177885,296475]⟩)
       (.leaf ⟨908325,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,367,495,825,1101,1835,2475,3303,4037,5505,9175,12111,16515,20185,27525,36333,60555,82575,100925,181665,302775]⟩))
      (.node 919575
       (.leaf ⟨919575,57,[2,7,11,22,36,47,56],[1,3,5,9,15,25,45,61,67],[75,183,201,225,305,335,549,603,915,1005,1525,1675,2745,3015,4087,4575,5025,12261,13725,15075,20435,36783,61305,102175,183915,306525]⟩)
       (.leaf ⟨923175,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,373,495,825,1119,1865,2475,3357,4103,5595,9325,12309,16785,20515,27975,36927,61545,83925,102575,184635,307725]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves320Ok : leaves320.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves352 : Lookup :=
  .node 1145925
   (.node 1041975
    (.node 982575
     (.node 947925
      (.node 938025
       (.leaf ⟨938025,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,379,495,825,1137,1895,2475,3411,4169,5685,9475,12507,17055,20845,28425,37521,62535,85275,104225,187605,312675]⟩)
       (.leaf ⟨947925,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,383,495,825,1149,1915,2475,3447,4213,5745,9575,12639,17235,21065,28725,37917,63195,86175,105325,189585,315975]⟩))
      (.node 962775
       (.leaf ⟨962775,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,389,495,825,1167,1945,2475,3501,4279,5835,9725,12837,17505,21395,29175,38511,64185,87525,106975,192555,320925]⟩)
       (.leaf ⟨982575,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,397,495,825,1191,1985,2475,3573,4367,5955,9925,13101,17865,21835,29775,39303,65505,89325,109175,196515,327525]⟩)))
     (.node 1012275
      (.node 992475
       (.leaf ⟨992475,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,401,495,825,1203,2005,2475,3609,4411,6015,10025,13233,18045,22055,30075,39699,66165,90225,110275,198495,330825]⟩)
       (.leaf ⟨1012275,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,409,495,825,1227,2045,2475,3681,4499,6135,10225,13497,18405,22495,30675,40491,67485,92025,112475,202455,337425]⟩))
      (.node 1037025
       (.leaf ⟨1037025,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,419,495,825,1257,2095,2475,3771,4609,6285,10475,13827,18855,23045,31425,41481,69135,94275,115225,207405,345675]⟩)
       (.leaf ⟨1041975,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,421,495,825,1263,2105,2475,3789,4631,6315,10525,13893,18945,23155,31575,41679,69465,94725,115775,208395,347325]⟩))))
    (.node 1096425
     (.node 1071675
      (.node 1066725
       (.leaf ⟨1066725,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,431,495,825,1293,2155,2475,3879,4741,6465,10775,14223,19395,23705,32325,42669,71115,96975,118525,213345,355575]⟩)
       (.leaf ⟨1071675,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,433,495,825,1299,2165,2475,3897,4763,6495,10825,14289,19485,23815,32475,42867,71445,97425,119075,214335,357225]⟩))
      (.node 1086525
       (.leaf ⟨1086525,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,439,495,825,1317,2195,2475,3951,4829,6585,10975,14487,19755,24145,32925,43461,72435,98775,120725,217305,362175]⟩)
       (.leaf ⟨1096425,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,443,495,825,1329,2215,2475,3987,4873,6645,11075,14619,19935,24365,33225,43857,73095,99675,121825,219285,365475]⟩)))
     (.node 1131075
      (.node 1111275
       (.leaf ⟨1111275,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,449,495,825,1347,2245,2475,4041,4939,6735,11225,14817,20205,24695,33675,44451,74085,101025,123475,222255,370425]⟩)
       (.leaf ⟨1131075,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,457,495,825,1371,2285,2475,4113,5027,6855,11425,15081,20565,25135,34275,45243,75405,102825,125675,226215,377025]⟩))
      (.node 1140975
       (.leaf ⟨1140975,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,461,495,825,1383,2305,2475,4149,5071,6915,11525,15213,20745,25355,34575,45639,76065,103725,126775,228195,380325]⟩)
       (.leaf ⟨1145925,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,463,495,825,1389,2315,2475,4167,5093,6945,11575,15279,20835,25465,34725,45837,76395,104175,127325,229185,381975]⟩)))))
   (.node 1289475
    (.node 1215225
     (.node 1185525
      (.node 1155825
       (.leaf ⟨1155825,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,467,495,825,1401,2335,2475,4203,5137,7005,11675,15411,21015,25685,35025,46233,77055,105075,128425,231165,385275]⟩)
       (.leaf ⟨1185525,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,479,495,825,1437,2395,2475,4311,5269,7185,11975,15807,21555,26345,35925,47421,79035,107775,131725,237105,395175]⟩))
      (.node 1205325
       (.leaf ⟨1205325,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,487,495,825,1461,2435,2475,4383,5357,7305,12175,16071,21915,26785,36525,48213,80355,109575,133925,241065,401775]⟩)
       (.leaf ⟨1215225,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,491,495,825,1473,2455,2475,4419,5401,7365,12275,16203,22095,27005,36825,48609,81015,110475,135025,243045,405075]⟩)))
     (.node 1244925
      (.node 1235025
       (.leaf ⟨1235025,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,495,499,825,1497,2475,2495,4491,5489,7485,12475,16467,22455,27445,37425,49401,82335,112275,137225,247005,411675]⟩)
       (.leaf ⟨1244925,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,495,503,825,1509,2475,2515,4527,5533,7545,12575,16599,22635,27665,37725,49797,82995,113175,138325,248985,414975]⟩))
      (.node 1259775
       (.leaf ⟨1259775,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,495,509,825,1527,2475,2545,4581,5599,7635,12725,16797,22905,27995,38175,50391,83985,114525,139975,251955,419925]⟩)
       (.leaf ⟨1289475,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,495,521,825,1563,2475,2605,4689,5731,7815,13025,17193,23445,28655,39075,51579,85965,117225,143275,257895,429825]⟩))))
    (.node 30655485
     (.node 30075255
      (.node 1294425
       (.leaf ⟨1294425,24,[2,7,22],[1,3,5,9,11,15,25,33],[45,55,75,99,165,225,275,495,523,825,1569,2475,2615,4707,5753,7845,13075,17259,23535,28765,39225,51777,86295,117675,143825,258885,431475]⟩)
       (.leaf ⟨30075255,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,311,315,921,933,1535,1555],[2149,2177,2763,2799,4605,4665,6447,6531,10745,10885,13815,13995,19341,19593,32235,32655,95477,96705,97965,286431,477385,668339,859293,1432155,2005017,3341695,4296465,6015051,10025085]⟩))
      (.node 30268665
       (.leaf ⟨30268665,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,313,315,921,939,1535,1565],[2149,2191,2763,2817,4605,4695,6447,6573,10745,10955,13815,14085,19341,19719,32235,32865,96091,96705,98595,288273,480455,672637,864819,1441365,2017911,3363185,4324095,6053733,10089555]⟩)
       (.leaf ⟨30655485,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,317,921,951,1535,1585],[2149,2219,2763,2853,4605,4755,6447,6657,10745,11095,13815,14265,19341,19971,32235,33285,96705,97319,99855,291957,486595,681233,875871,1459785,2043699,3406165,4379355,6131097,10218495]⟩)))
     (.node 31054905
      (.node 30663045
       (.leaf ⟨30663045,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,313,315,933,939,1555,1565],[2177,2191,2799,2817,4665,4695,6531,6573,10885,10955,13995,14085,19593,19719,32655,32865,97343,97965,98595,292029,486715,681401,876087,1460145,2044203,3407005,4380435,6132609,10221015]⟩)
       (.leaf ⟨31054905,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,317,933,951,1555,1585],[2177,2219,2799,2853,4665,4755,6531,6657,10885,11095,13995,14265,19593,19971,32655,33285,97965,98587,99855,295761,492935,690109,887283,1478805,2070327,3450545,4436415,6210981,10351635]⟩))
      (.node 31254615
       (.leaf ⟨31254615,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,317,939,951,1565,1585],[2191,2219,2817,2853,4695,4755,6573,6657,10955,11095,14085,14265,19719,19971,32865,33285,98595,99221,99855,297663,496105,694547,892989,1488315,2083641,3472735,4464945,6250923,10418205]⟩)
       (.leaf ⟨32009355,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,331,921,993,1535,1655],[2149,2317,2763,2979,4605,4965,6447,6951,10745,11585,13815,14895,19341,20853,32235,34755,96705,101617,104265,304851,508085,711319,914553,1524255,2133957,3556595,4572765,6401871,10669785]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves352Ok : leaves352.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves384 : Lookup :=
  .node 34649685
   (.node 33651135
    (.node 33014205
     (.node 32589585
      (.node 32426415
       (.leaf ⟨32426415,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,331,933,993,1555,1655],[2177,2317,2799,2979,4665,4965,6531,6951,10885,11585,13995,14895,19593,20853,32655,34755,97965,102941,104265,308823,514705,720587,926469,1544115,2161761,3602935,4632345,6485283,10808805]⟩)
       (.leaf ⟨32589585,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,337,921,1011,1535,1685],[2149,2359,2763,3033,4605,5055,6447,7077,10745,11795,13815,15165,19341,21231,32235,35385,96705,103459,106155,310377,517295,724213,931131,1551885,2172639,3621065,4655655,6517917,10863195]⟩))
      (.node 32634945
       (.leaf ⟨32634945,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,331,939,993,1565,1655],[2191,2317,2817,2979,4695,4965,6573,6951,10955,11585,14085,14895,19719,20853,32865,34755,98595,103603,104265,310809,518015,725221,932427,1554045,2175663,3626105,4662135,6526989,10878315]⟩)
       (.leaf ⟨33014205,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,337,933,1011,1555,1685],[2177,2359,2799,3033,4665,5055,6531,7077,10885,11795,13995,15165,19593,21231,32655,35385,97965,104807,106155,314421,524035,733649,943263,1572105,2200947,3668245,4716315,6602841,11004735]⟩)))
     (.node 33226515
      (.node 33052005
       (.leaf ⟨33052005,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,331,951,993,1585,1655],[2219,2317,2853,2979,4755,4965,6657,6951,11095,11585,14265,14895,19971,20853,33285,34755,99855,104265,104927,314781,524635,734489,944343,1573905,2203467,3672445,4721715,6610401,11017335]⟩)
       (.leaf ⟨33226515,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,337,939,1011,1565,1685],[2191,2359,2817,3033,4695,5055,6573,7077,10955,11795,14085,15165,19719,21231,32865,35385,98595,105481,106155,316443,527405,738367,949329,1582215,2215101,3691835,4746645,6645303,11075505]⟩))
      (.node 33556635
       (.leaf ⟨33556635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,347,921,1041,1535,1735],[2149,2429,2763,3123,4605,5205,6447,7287,10745,12145,13815,15615,19341,21861,32235,36435,96705,106529,109305,319587,532645,745703,958761,1597935,2237109,3728515,4793805,6711327,11185545]⟩)
       (.leaf ⟨33651135,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,337,951,1011,1585,1685],[2219,2359,2853,3033,4755,5055,6657,7077,11095,11795,14265,15165,19971,21231,33285,35385,99855,106155,106829,320487,534145,747803,961461,1602435,2243409,3739015,4807305,6730227,11217045]⟩))))
    (.node 34189785
     (.node 33993855
      (.node 33750045
       (.leaf ⟨33750045,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,349,921,1047,1535,1745],[2149,2443,2763,3141,4605,5235,6447,7329,10745,12215,13815,15705,19341,21987,32235,36645,96705,107143,109935,321429,535715,750001,964287,1607145,2250003,3750005,4821435,6750009,11250015]⟩)
       (.leaf ⟨33993855,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,347,933,1041,1555,1735],[2177,2429,2799,3123,4665,5205,6531,7287,10885,12145,13995,15615,19593,21861,32655,36435,97965,107917,109305,323751,539585,755419,971253,1618755,2266257,3777095,4856265,6798771,11331285]⟩))
      (.node 34136865
       (.leaf ⟨34136865,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,353,921,1059,1535,1765],[2149,2471,2763,3177,4605,5295,6447,7413,10745,12355,13815,15885,19341,22239,32235,37065,96705,108371,111195,325113,541855,758597,975339,1625565,2275791,3792985,4876695,6827373,11378955]⟩)
       (.leaf ⟨34189785,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,349,933,1047,1555,1745],[2177,2443,2799,3141,4665,5235,6531,7329,10885,12215,13995,15705,19593,21987,32655,36645,97965,108539,109935,325617,542695,759773,976851,1628085,2279319,3798865,4884255,6837957,11396595]⟩)))
     (.node 34409655
      (.node 34212465
       (.leaf ⟨34212465,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,347,939,1041,1565,1735],[2191,2429,2817,3123,4695,5205,6573,7287,10955,12145,14085,15615,19719,21861,32865,36435,98595,108611,109305,325833,543055,760277,977499,1629165,2280831,3801385,4887495,6842493,11404155]⟩)
       (.leaf ⟨34409655,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,349,939,1047,1565,1745],[2191,2443,2817,3141,4695,5235,6573,7329,10955,12215,14085,15705,19719,21987,32865,36645,98595,109237,109935,327711,546185,764659,983133,1638555,2293977,3823295,4915665,6881931,11469885]⟩))
      (.node 34581645
       (.leaf ⟨34581645,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,353,933,1059,1555,1765],[2177,2471,2799,3177,4665,5295,6531,7413,10885,12355,13995,15885,19593,22239,32655,37065,97965,109783,111195,329349,548915,768481,988047,1646745,2305443,3842405,4940235,6916329,11527215]⟩)
       (.leaf ⟨34649685,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,347,951,1041,1585,1735],[2219,2429,2853,3123,4755,5205,6657,7287,11095,12145,14265,15615,19971,21861,33285,36435,99855,109305,109999,329997,549995,769993,989991,1649985,2309979,3849965,4949955,6929937,11549895]⟩)))))
   (.node 35490735
    (.node 35137305
     (.node 34804035
      (.node 34717095
       (.leaf ⟨34717095,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,359,921,1077,1535,1795],[2149,2513,2763,3231,4605,5385,6447,7539,10745,12565,13815,16155,19341,22617,32235,37695,96705,110213,113085,330639,551065,771491,991917,1653195,2314473,3857455,4959585,6943419,11572365]⟩)
       (.leaf ⟨34804035,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,353,939,1059,1565,1765],[2191,2471,2817,3177,4695,5295,6573,7413,10955,12355,14085,15885,19719,22239,32865,37065,98595,110489,111195,331467,552445,773423,994401,1657335,2320269,3867115,4972005,6960807,11601345]⟩))
      (.node 34849395
       (.leaf ⟨34849395,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,349,951,1047,1585,1745],[2219,2443,2853,3141,4755,5235,6657,7329,11095,12215,14265,15705,19971,21987,33285,36645,99855,109935,110633,331899,553165,774431,995697,1659495,2323293,3872155,4978485,6969879,11616465]⟩)
       (.leaf ⟨35137305,1704,[978],[1,3,5,7,9,15,21,35,45,63,105,315,331,337,993,1011,1655,1685],[2317,2359,2979,3033,4965,5055,6951,7077,11585,11795,14895,15165,20853,21231,34755,35385,104265,106155,111547,334641,557735,780829,1003923,1673205,2342487,3904145,5019615,7027461,11712435]⟩)))
     (.node 35248815
      (.node 35169435
       (.leaf ⟨35169435,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,359,933,1077,1555,1795],[2177,2513,2799,3231,4665,5385,6531,7539,10885,12565,13995,16155,19593,22617,32655,37695,97965,111649,113085,334947,558245,781543,1004841,1674735,2344629,3907715,5024205,7033887,11723145]⟩)
       (.leaf ⟨35248815,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,353,951,1059,1585,1765],[2219,2471,2853,3177,4755,5295,6657,7413,11095,12355,14265,15885,19971,22239,33285,37065,99855,111195,111901,335703,559505,783307,1007109,1678515,2349921,3916535,5035545,7049763,11749605]⟩))
      (.node 35395605
       (.leaf ⟨35395605,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,359,939,1077,1565,1795],[2191,2513,2817,3231,4695,5385,6573,7539,10955,12565,14085,16155,19719,22617,32865,37695,98595,112367,113085,337101,561835,786569,1011303,1685505,2359707,3932845,5056515,7079121,11798535]⟩)
       (.leaf ⟨35490735,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,367,921,1101,1535,1835],[2149,2569,2763,3303,4605,5505,6447,7707,10745,12845,13815,16515,19341,23121,32235,38535,96705,112669,115605,338007,563345,788683,1014021,1690035,2366049,3943415,5070105,7098147,11830245]⟩))))
    (.node 36179955
     (.node 35953155
      (.node 35847945
       (.leaf ⟨35847945,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,359,951,1077,1585,1795],[2219,2513,2853,3231,4755,5385,6657,7539,11095,12565,14265,16155,19971,22617,33285,37695,99855,113085,113803,341409,569015,796621,1024227,1707045,2389863,3983105,5121135,7169589,11949315]⟩)
       (.leaf ⟨35953155,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,367,933,1101,1555,1835],[2177,2569,2799,3303,4665,5505,6531,7707,10885,12845,13995,16515,19593,23121,32655,38535,97965,114137,115605,342411,570685,798959,1027233,1712055,2396877,3994795,5136165,7190631,11984385]⟩))
      (.node 36070965
       (.leaf ⟨36070965,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,373,921,1119,1535,1865],[2149,2611,2763,3357,4605,5595,6447,7833,10745,13055,13815,16785,19341,23499,32235,39165,96705,114511,117495,343533,572555,801577,1030599,1717665,2404731,4007885,5152995,7214193,12023655]⟩)
       (.leaf ⟨36179955,1704,[990],[1,3,5,7,9,15,21,35,45,63,105,315,331,347,993,1041,1655,1735],[2317,2429,2979,3123,4965,5205,6951,7287,11585,12145,14895,15615,20853,21861,34755,36435,104265,109305,114857,344571,574285,803999,1033713,1722855,2411997,4019995,5168565,7235991,12059985]⟩)))
     (.node 36388485
      (.node 36184365
       (.leaf ⟨36184365,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,367,939,1101,1565,1835],[2191,2569,2817,3303,4695,5505,6573,7707,10955,12845,14085,16515,19719,23121,32865,38535,98595,114871,115605,344613,574355,804097,1033839,1723065,2412291,4020485,5169195,7236873,12061455]⟩)
       (.leaf ⟨36388485,1704,[990],[1,3,5,7,9,15,21,35,45,63,105,315,331,349,993,1047,1655,1745],[2317,2443,2979,3141,4965,5235,6951,7329,11585,12215,14895,15705,20853,21987,34755,36645,104265,109935,115519,346557,577595,808633,1039671,1732785,2425899,4043165,5198355,7277697,12129495]⟩))
      (.node 36540945
       (.leaf ⟨36540945,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,373,933,1119,1555,1865],[2177,2611,2799,3357,4665,5595,6531,7833,10885,13055,13995,16785,19593,23499,32655,39165,97965,116003,117495,348009,580015,812021,1044027,1740045,2436063,4060105,5220135,7308189,12180315]⟩)
       (.leaf ⟨36646785,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,367,951,1101,1585,1835],[2219,2569,2853,3303,4755,5505,6657,7707,11095,12845,14265,16515,19971,23121,33285,38535,99855,115605,116339,349017,581695,814373,1047051,1745085,2443119,4071865,5235255,7329357,12215595]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves384Ok : leaves384.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves416 : Lookup :=
  .node 38108385
   (.node 37245915
    (.node 36835785
     (.node 36775935
      (.node 36651195
       (.leaf ⟨36651195,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,379,921,1137,1535,1895],[2149,2653,2763,3411,4605,5685,6447,7959,10745,13265,13815,17055,19341,23877,32235,39795,96705,116353,119385,349059,581765,814471,1047177,1745295,2443413,4072355,5235885,7330239,12217065]⟩)
       (.leaf ⟨36775935,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,373,939,1119,1565,1865],[2191,2611,2817,3357,4695,5595,6573,7833,10955,13055,14085,16785,19719,23499,32865,39165,98595,116749,117495,350247,583745,817243,1050741,1751235,2451729,4086215,5253705,7355187,12258645]⟩))
      (.node 36805545
       (.leaf ⟨36805545,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,353,993,1059,1655,1765],[2317,2471,2979,3177,4965,5295,6951,7413,11585,12355,14895,15885,20853,22239,34755,37065,104265,111195,116843,350529,584215,817901,1051587,1752645,2453703,4089505,5257935,7361109,12268515]⟩)
       (.leaf ⟨36835785,1704,[654],[1,3,5,7,9,15,21,35,45,63,105,315,337,347,1011,1041,1685,1735],[2359,2429,3033,3123,5055,5205,7077,7287,11795,12145,15165,15615,21231,21861,35385,36435,106155,109305,116939,350817,584695,818573,1052451,1754085,2455719,4092865,5262255,7367157,12278595]⟩)))
     (.node 37048095
      (.node 37038015
       (.leaf ⟨37038015,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,383,921,1149,1535,1915],[2149,2681,2763,3447,4605,5745,6447,8043,10745,13405,13815,17235,19341,24129,32235,40215,96705,117581,120645,352743,587905,823067,1058229,1763715,2469201,4115335,5291145,7407603,12346005]⟩)
       (.leaf ⟨37048095,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,349,1011,1047,1685,1745],[2359,2443,3033,3141,5055,5235,7077,7329,11795,12215,15165,15705,21231,21987,35385,36645,106155,109935,117613,352839,588065,823291,1058517,1764195,2469873,4116455,5292585,7409619,12349365]⟩))
      (.node 37128735
       (.leaf ⟨37128735,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,379,933,1137,1555,1895],[2177,2653,2799,3411,4665,5685,6531,7959,10885,13265,13995,17055,19593,23877,32655,39795,97965,117869,119385,353607,589345,825083,1060821,1768035,2475249,4125415,5304105,7425747,12376245]⟩)
       (.leaf ⟨37245915,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,373,951,1119,1585,1865],[2219,2611,2853,3357,4755,5595,6657,7833,11095,13055,14265,16785,19971,23499,33285,39165,99855,117495,118241,354723,591205,827687,1064169,1773615,2483061,4138435,5320845,7449183,12415305]⟩))))
    (.node 37520595
     (.node 37431135
      (.node 37367505
       (.leaf ⟨37367505,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,379,939,1137,1565,1895],[2191,2653,2817,3411,4695,5685,6573,7959,10955,13265,14085,17055,19719,23877,32865,39795,98595,118627,119385,355881,593135,830389,1067643,1779405,2491167,4151945,5338215,7473501,12455835]⟩)
       (.leaf ⟨37431135,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,359,993,1077,1655,1795],[2317,2513,2979,3231,4965,5385,6951,7539,11585,12565,14895,16155,20853,22617,34755,37695,104265,113085,118829,356487,594145,831803,1069461,1782435,2495409,4159015,5347305,7486227,12477045]⟩))
      (.node 37472715
       (.leaf ⟨37472715,1704,[1002],[1,3,5,7,9,15,21,35,45,63,105,315,337,353,1011,1059,1685,1765],[2359,2471,3033,3177,5055,5295,7077,7413,11795,12355,15165,15885,21231,22239,35385,37065,106155,111195,118961,356883,594805,832727,1070649,1784415,2498181,4163635,5353245,7494543,12490905]⟩)
       (.leaf ⟨37520595,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,383,933,1149,1555,1915],[2177,2681,2799,3447,4665,5745,6531,8043,10885,13405,13995,17235,19593,24129,32655,40215,97965,119113,120645,357339,595565,833791,1072017,1786695,2501373,4168955,5360085,7504119,12506865]⟩)))
     (.node 37761885
      (.node 37618245
       (.leaf ⟨37618245,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,389,921,1167,1535,1945],[2149,2723,2763,3501,4605,5835,6447,8169,10745,13615,13815,17505,19341,24507,32235,40845,96705,119423,122535,358269,597115,835961,1074807,1791345,2507883,4179805,5374035,7523649,12539415]⟩)
       (.leaf ⟨37761885,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,383,939,1149,1565,1915],[2191,2681,2817,3447,4695,5745,6573,8043,10955,13405,14085,17235,19719,24129,32865,40215,98595,119879,120645,359637,599395,839153,1078911,1798185,2517459,4195765,5394555,7552377,12587295]⟩))
      (.node 37845045
       (.leaf ⟨37845045,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,379,951,1137,1585,1895],[2219,2653,2853,3411,4755,5685,6657,7959,11095,13265,14265,17055,19971,23877,33285,39795,99855,119385,120143,360429,600715,841001,1081287,1802145,2523003,4205005,5406435,7569009,12615015]⟩)
       (.leaf ⟨38108385,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,389,933,1167,1555,1945],[2177,2723,2799,3501,4665,5835,6531,8169,10885,13615,13995,17505,19593,24507,32655,40845,97965,120979,122535,362937,604895,846853,1088811,1814685,2540559,4234265,5444055,7621677,12702795]⟩)))))
   (.node 38778705
    (.node 38265255
     (.node 38147445
      (.node 38109645
       (.leaf ⟨38109645,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,359,1011,1077,1685,1795],[2359,2513,3033,3231,5055,5385,7077,7539,11795,12565,15165,16155,21231,22617,35385,37695,106155,113085,120983,362949,604915,846881,1088847,1814745,2540643,4234405,5444235,7621929,12703215]⟩)
       (.leaf ⟨38147445,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,349,1041,1047,1735,1745,2429],[2443,3123,3141,5205,5235,7287,7329,12145,12215,15615,15705,21861,21987,36435,36645,109305,109935,121103,363309,605515,847721,1089927,1816545,2543163,4238605,5449635,7629489,12715815]⟩))
      (.node 38244465
       (.leaf ⟨38244465,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,383,951,1149,1585,1915],[2219,2681,2853,3447,4755,5745,6657,8043,11095,13405,14265,17235,19971,24129,33285,40215,99855,120645,121411,364233,607055,849877,1092699,1821165,2549631,4249385,5463495,7648893,12748155]⟩)
       (.leaf ⟨38265255,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,367,993,1101,1655,1835],[2317,2569,2979,3303,4965,5505,6951,7707,11585,12845,14895,16515,20853,23121,34755,38535,104265,115605,121477,364431,607385,850339,1093293,1822155,2551017,4251695,5466465,7653051,12755085]⟩)))
     (.node 38391885
      (.node 38353455
       (.leaf ⟨38353455,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,389,939,1167,1565,1945],[2191,2723,2817,3501,4695,5835,6573,8169,10955,13615,14085,17505,19719,24507,32865,40845,98595,121757,122535,365271,608785,852299,1095813,1826355,2556897,4261495,5479065,7670691,12784485]⟩)
       (.leaf ⟨38391885,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,397,921,1191,1535,1985],[2149,2763,2779,3573,4605,5955,6447,8337,10745,13815,13895,17865,19341,25011,32235,41685,96705,121879,125055,365637,609395,853153,1096911,1828185,2559459,4265765,5484555,7678377,12797295]⟩))
      (.node 38584665
       (.leaf ⟨38584665,1704,[1014],[1,3,5,7,9,15,21,35,45,63,105,315,347,353,1041,1059,1735,1765],[2429,2471,3123,3177,5205,5295,7287,7413,12145,12355,15615,15885,21861,22239,36435,37065,109305,111195,122491,367473,612455,857437,1102419,1837365,2572311,4287185,5512095,7716933,12861555]⟩)
       (.leaf ⟨38778705,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,401,921,1203,1535,2005],[2149,2763,2807,3609,4605,6015,6447,8421,10745,13815,14035,18045,19341,25263,32235,42105,96705,123107,126315,369321,615535,861749,1107963,1846605,2585247,4308745,5539815,7755741,12926235]⟩))))
    (.node 38892105
     (.node 38843595
      (.node 38807055
       (.leaf ⟨38807055,1704,[666,1014],[1,3,5,7,9,15,21,35,45,63,105,315,349,353,1047,1059,1745],[1765,2443,2471,3141,3177,5235,5295,7329,7413,12215,12355,15705,15885,21987,22239,36645,37065,109935,111195,123197,369591,615985,862379,1108773,1847955,2587137,4311895,5543865,7761411,12935685]⟩)
       (.leaf ⟨38843595,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,389,951,1167,1585,1945],[2219,2723,2853,3501,4755,5835,6657,8169,11095,13615,14265,17505,19971,24507,33285,40845,99855,122535,123313,369939,616565,863191,1109817,1849695,2589573,4315955,5549085,7768719,12947865]⟩))
      (.node 38890845
       (.leaf ⟨38890845,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,373,993,1119,1655,1865],[2317,2611,2979,3357,4965,5595,6951,7833,11585,13055,14895,16785,20853,23499,34755,39165,104265,117495,123463,370389,617315,864241,1111167,1851945,2592723,4321205,5555835,7778169,12963615]⟩)
       (.leaf ⟨38892105,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,397,933,1191,1555,1985],[2177,2779,2799,3573,4665,5955,6531,8337,10885,13895,13995,17865,19593,25011,32655,41685,97965,123467,125055,370401,617335,864269,1111203,1852005,2592807,4321345,5556015,7778421,12964035]⟩)))
     (.node 39142215
      (.node 38958885
       (.leaf ⟨38958885,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,367,1011,1101,1685,1835],[2359,2569,3033,3303,5055,5505,7077,7707,11795,12845,15165,16515,21231,23121,35385,38535,106155,115605,123679,371037,618395,865753,1113111,1855185,2597259,4328765,5565555,7791777,12986295]⟩)
       (.leaf ⟨39142215,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,397,939,1191,1565,1985],[2191,2779,2817,3573,4695,5955,6573,8337,10955,13895,14085,17865,19719,25011,32865,41685,98595,124261,125055,372783,621305,869827,1118349,1863915,2609481,4349135,5591745,7828443,13047405]⟩))
      (.node 39240495
       (.leaf ⟨39240495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,359,1041,1077,1735,1795],[2429,2513,3123,3231,5205,5385,7287,7539,12145,12565,15615,16155,21861,22617,36435,37695,109305,113085,124573,373719,622865,872011,1121157,1868595,2616033,4360055,5605785,7848099,13080165]⟩)
       (.leaf ⟨39283965,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,401,933,1203,1555,2005],[2177,2799,2807,3609,4665,6015,6531,8421,10885,13995,14035,18045,19593,25263,32655,42105,97965,124711,126315,374133,623555,872977,1122399,1870665,2618931,4364885,5611995,7856793,13094655]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves416Ok : leaves416.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves448 : Lookup :=
  .node 40559085
   (.node 39933495
    (.node 39552345
     (.node 39516435
      (.node 39466665
       (.leaf ⟨39466665,1704,[666],[1,3,5,7,9,15,21,35,45,63,105,315,349,359,1047,1077,1745,1795],[2443,2513,3141,3231,5235,5385,7329,7539,12215,12565,15705,16155,21987,22617,36645,37695,109935,113085,125291,375873,626455,877037,1127619,1879365,2631111,4385185,5638095,7893333,13155555]⟩)
       (.leaf ⟨39516435,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,379,993,1137,1655,1895],[2317,2653,2979,3411,4965,5685,6951,7959,11585,13265,14895,17055,20853,23877,34755,39795,104265,119385,125449,376347,627245,878143,1129041,1881735,2634429,4390715,5645205,7903287,13172145]⟩))
      (.node 39536595
       (.leaf ⟨39536595,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,401,939,1203,1565,2005],[2191,2807,2817,3609,4695,6015,6573,8421,10955,14035,14085,18045,19719,25263,32865,42105,98595,125513,126315,376539,627565,878591,1129617,1882695,2635773,4392955,5648085,7907319,13178865]⟩)
       (.leaf ⟨39552345,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,409,921,1227,1535,2045],[2149,2763,2863,3681,4605,6135,6447,8589,10745,13815,14315,18405,19341,25767,32235,42945,96705,125563,128835,376689,627815,878941,1130067,1883445,2636823,4394705,5650335,7910469,13184115]⟩)))
     (.node 39642435
      (.node 39595815
       (.leaf ⟨39595815,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,373,1011,1119,1685,1865],[2359,2611,3033,3357,5055,5595,7077,7833,11795,13055,15165,16785,21231,23499,35385,39165,106155,117495,125701,377103,628505,879907,1131309,1885515,2639721,4399535,5656545,7919163,13198605]⟩)
       (.leaf ⟨39642435,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,397,951,1191,1585,1985],[2219,2779,2853,3573,4755,5955,6657,8337,11095,13895,14265,17865,19971,25011,33285,41685,99855,125055,125849,377547,629245,880943,1132641,1887735,2642829,4404715,5663205,7928487,13214145]⟩))
      (.node 39919005
       (.leaf ⟨39919005,1704,[666,1026],[1,3,5,7,9,15,21,35,45,63,105,315,353,359,1059,1077,1765],[1795,2471,2513,3177,3231,5295,5385,7413,7539,12355,12565,15885,16155,22239,22617,37065,37695,111195,113085,126727,380181,633635,887089,1140543,1900905,2661267,4435445,5702715,7983801,13306335]⟩)
       (.leaf ⟨39933495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,383,993,1149,1655,1915],[2317,2681,2979,3447,4965,5745,6951,8043,11585,13405,14895,17235,20853,24129,34755,40215,104265,120645,126773,380319,633865,887411,1140957,1901595,2662233,4437055,5704785,7986699,13311165]⟩))))
    (.node 40232745
     (.node 40067685
      (.node 40041855
       (.leaf ⟨40041855,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,401,951,1203,1585,2005],[2219,2807,2853,3609,4755,6015,6657,8421,11095,14035,14265,18045,19971,25263,33285,42105,99855,126315,127117,381351,635585,889819,1144053,1906755,2669457,4449095,5720265,8008371,13347285]⟩)
       (.leaf ⟨40067685,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,409,933,1227,1555,2045],[2177,2799,2863,3681,4665,6135,6531,8589,10885,13995,14315,18405,19593,25767,32655,42945,97965,127199,128835,381597,635995,890393,1144791,1907985,2671179,4451965,5723955,8013537,13355895]⟩))
      (.node 40114935
       (.leaf ⟨40114935,1704,[1026],[1,3,5,7,9,15,21,35,45,63,105,315,347,367,1041,1101,1735,1835],[2429,2569,3123,3303,5205,5505,7287,7707,12145,12845,15615,16515,21861,23121,36435,38535,109305,115605,127349,382047,636745,891443,1146141,1910235,2674329,4457215,5730705,8022987,13371645]⟩)
       (.leaf ⟨40232745,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,379,1011,1137,1685,1895],[2359,2653,3033,3411,5055,5685,7077,7959,11795,13265,15165,17055,21231,23877,35385,39795,106155,119385,127723,383169,638615,894061,1149507,1915845,2682183,4470305,5747535,8046549,13410915]⟩)))
     (.node 40346145
      (.node 40325355
       (.leaf ⟨40325355,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,409,939,1227,1565,2045],[2191,2817,2863,3681,4695,6135,6573,8589,10955,14085,14315,18405,19719,25767,32865,42945,98595,128017,128835,384051,640085,896119,1152153,1920255,2688357,4480595,5760765,8065071,13441785]⟩)
       (.leaf ⟨40346145,1704,[1026],[1,3,5,7,9,15,21,35,45,63,105,315,349,367,1047,1101,1745,1835],[2443,2569,3141,3303,5235,5505,7329,7707,12215,12845,15705,16515,21987,23121,36645,38535,109935,115605,128083,384249,640415,896581,1152747,1921245,2689743,4482905,5763735,8069229,13448715]⟩))
      (.node 40519395
       (.leaf ⟨40519395,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,419,921,1257,1535,2095],[2149,2763,2933,3771,4605,6285,6447,8799,10745,13815,14665,18855,19341,26397,32235,43995,96705,128633,131985,385899,643165,900431,1157697,1929495,2701293,4502155,5788485,8103879,13506465]⟩)
       (.leaf ⟨40559085,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,389,993,1167,1655,1945],[2317,2723,2979,3501,4965,5835,6951,8169,11585,13615,14895,17505,20853,24507,34755,40845,104265,122535,128759,386277,643795,901313,1158831,1931385,2703939,4506565,5794155,8111817,13519695]⟩)))))
   (.node 41243265
    (.node 40808565
     (.node 40712805
      (.node 40657365
       (.leaf ⟨40657365,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,383,1011,1149,1685,1915],[2359,2681,3033,3447,5055,5745,7077,8043,11795,13405,15165,17235,21231,24129,35385,40215,106155,120645,129071,387213,645355,903497,1161639,1936065,2710491,4517485,5808195,8131473,13552455]⟩)
       (.leaf ⟨40712805,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,421,921,1263,1535,2105],[2149,2763,2947,3789,4605,6315,6447,8841,10745,13815,14735,18945,19341,26523,32235,44205,96705,129247,132615,387741,646235,904729,1163223,1938705,2714187,4523645,5816115,8142561,13570935]⟩))
      (.node 40770765
       (.leaf ⟨40770765,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,373,1041,1119,1735,1865],[2429,2611,3123,3357,5205,5595,7287,7833,12145,13055,15615,16785,21861,23499,36435,39165,109305,117495,129431,388293,647155,906017,1164879,1941465,2718051,4530085,5824395,8154153,13590255]⟩)
       (.leaf ⟨40808565,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,367,1059,1101,1765],[1835,2471,2569,3177,3303,5295,5505,7413,7707,12355,12845,15885,16515,22239,23121,37065,38535,111195,115605,129551,388653,647755,906857,1165959,1943265,2720571,4534285,5829795,8161713,13602855]⟩)))
     (.node 41005755
      (.node 40840695
       (.leaf ⟨40840695,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,409,951,1227,1585,2045],[2219,2853,2863,3681,4755,6135,6657,8589,11095,14265,14315,18405,19971,25767,33285,42945,99855,128835,129653,388959,648265,907571,1166877,1944795,2722713,4537855,5834385,8168139,13613565]⟩)
       (.leaf ⟨41005755,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,373,1047,1119,1745,1865],[2443,2611,3141,3357,5235,5595,7329,7833,12215,13055,15705,16785,21987,23499,36645,39165,109935,117495,130177,390531,650885,911239,1171593,1952655,2733717,4556195,5857965,8201151,13668585]⟩))
      (.node 41047335
       (.leaf ⟨41047335,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,419,933,1257,1555,2095],[2177,2799,2933,3771,4665,6285,6531,8799,10885,13995,14665,18855,19593,26397,32655,43995,97965,130309,131985,390927,651545,912163,1172781,1954635,2736489,4560815,5863905,8209467,13682445]⟩)
       (.leaf ⟨41243265,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,421,933,1263,1555,2105],[2177,2799,2947,3789,4665,6315,6531,8841,10885,13995,14735,18945,19593,26523,32655,44205,97965,130931,132615,392793,654655,916517,1178379,1963965,2749551,4582585,5891895,8248653,13747755]⟩))))
    (.node 41426595
     (.node 41311305
      (.node 41294295
       (.leaf ⟨41294295,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,389,1011,1167,1685,1945],[2359,2723,3033,3501,5055,5835,7077,8169,11795,13615,15165,17505,21231,24507,35385,40845,106155,122535,131093,393279,655465,917651,1179837,1966395,2752953,4588255,5899185,8258859,13764765]⟩)
       (.leaf ⟨41311305,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,419,939,1257,1565,2095],[2191,2817,2933,3771,4695,6285,6573,8799,10955,14085,14665,18855,19719,26397,32865,43995,98595,131147,131985,393441,655735,918029,1180323,1967205,2754087,4590145,5901615,8262261,13770435]⟩))
      (.node 41393205
       (.leaf ⟨41393205,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,397,993,1191,1655,1985],[2317,2779,2979,3573,4965,5955,6951,8337,11585,13895,14895,17865,20853,25011,34755,41685,104265,125055,131407,394221,657035,919849,1182663,1971105,2759547,4599245,5913315,8278641,13797735]⟩)
       (.leaf ⟨41426595,1704,[1038],[1,3,5,7,9,15,21,35,45,63,105,315,347,379,1041,1137,1735,1895],[2429,2653,3123,3411,5205,5685,7287,7959,12145,13265,15615,17055,21861,23877,36435,39795,109305,119385,131513,394539,657565,920591,1183617,1972695,2761773,4602955,5918085,8285319,13808865]⟩)))
     (.node 41502195
      (.node 41475735
       (.leaf ⟨41475735,1704,[1038],[1,3,5,7,9,15,21,35,45,63,105,315,353,373,1059,1119,1765],[1865,2471,2611,3177,3357,5295,5595,7413,7833,12355,13055,15885,16785,22239,23499,37065,39165,111195,117495,131669,395007,658345,921683,1185021,1975035,2765049,4608415,5925105,8295147,13825245]⟩)
       (.leaf ⟨41502195,1704,[1038],[1,3,5,7,9,15,21,35,45,63,105,315,359,367,1077,1101,1795],[1835,2513,2569,3231,3303,5385,5505,7539,7707,12565,12845,16155,16515,22617,23121,37695,38535,113085,115605,131753,395259,658765,922271,1185777,1976295,2766813,4611355,5928885,8300439,13834065]⟩))
      (.node 41508495
       (.leaf ⟨41508495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,421,939,1263,1565,2105],[2191,2817,2947,3789,4695,6315,6573,8841,10955,14085,14735,18945,19719,26523,32865,44205,98595,131773,132615,395319,658865,922411,1185957,1976595,2767233,4612055,5929785,8301699,13836165]⟩)
       (.leaf ⟨41665365,1704,[1038],[1,3,5,7,9,15,21,35,45,63,105,315,349,379,1047,1137,1745,1895],[2443,2653,3141,3411,5235,5685,7329,7959,12215,13265,15705,17055,21987,23877,36645,39795,109935,119385,132271,396813,661355,925897,1190439,1984065,2777691,4629485,5952195,8333073,13888455]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves448Ok : leaves448.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves480 : Lookup :=
  .node 42568155
   (.node 42142905
    (.node 41863815
     (.node 41810265
      (.node 41679855
       (.leaf ⟨41679855,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,431,921,1293,1535,2149],[2155,2763,3017,3879,4605,6447,6465,9051,10745,13815,15085,19341,19395,27153,32235,45255,96705,132317,135765,396951,661585,926219,1190853,1984755,2778657,4631095,5954265,8335971,13893285]⟩)
       (.leaf ⟨41810265,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,401,993,1203,1655,2005],[2317,2807,2979,3609,4965,6015,6951,8421,11585,14035,14895,18045,20853,25263,34755,42105,104265,126315,132731,398193,663655,929117,1194579,1990965,2787351,4645585,5972895,8362053,13936755]⟩))
      (.node 41839245
       (.leaf ⟨41839245,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,419,951,1257,1585,2095],[2219,2853,2933,3771,4755,6285,6657,8799,11095,14265,14665,18855,19971,26397,33285,43995,99855,131985,132823,398469,664115,929761,1195407,1992345,2789283,4648805,5977035,8367849,13946415]⟩)
       (.leaf ⟨41863815,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,383,1041,1149,1735,1915],[2429,2681,3123,3447,5205,5745,7287,8043,12145,13405,15615,17235,21861,24129,36435,40215,109305,120645,132901,398703,664505,930307,1196109,1993515,2790921,4651535,5980545,8372763,13954605]⟩)))
     (.node 42038955
      (.node 41873265
       (.leaf ⟨41873265,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,433,921,1299,1535,2149],[2165,2763,3031,3897,4605,6447,6495,9093,10745,13815,15155,19341,19485,27279,32235,45465,96705,132931,136395,398793,664655,930517,1196379,1993965,2791551,4652585,5981895,8374653,13957755]⟩)
       (.leaf ⟨42038955,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,421,951,1263,1585,2105],[2219,2853,2947,3789,4755,6315,6657,8841,11095,14265,14735,18945,19971,26523,33285,44205,99855,132615,133457,400371,667285,934199,1201113,2001855,2802597,4670995,6005565,8407791,14012985]⟩))
      (.node 42105105
       (.leaf ⟨42105105,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,383,1047,1149,1745,1915],[2443,2681,3141,3447,5235,5745,7329,8043,12215,13405,15705,17235,21987,24129,36645,40215,109935,120645,133667,401001,668335,935669,1203003,2005005,2807007,4678345,6015015,8421021,14035035]⟩)
       (.leaf ⟨42142905,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,379,1059,1137,1765],[1895,2471,2653,3177,3411,5295,5685,7413,7959,12355,13265,15885,17055,22239,23877,37065,39795,111195,119385,133787,401361,668935,936509,1204083,2006805,2809527,4682545,6020415,8428581,14047635]⟩))))
    (.node 42418845
     (.node 42180705
      (.node 42143535
       (.leaf ⟨42143535,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,397,1011,1191,1685,1985],[2359,2779,3033,3573,5055,5955,7077,8337,11795,13895,15165,17865,21231,25011,35385,41685,106155,125055,133789,401367,668945,936523,1204101,2006835,2809569,4682615,6020505,8428707,14047845]⟩)
       (.leaf ⟨42180705,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,373,1077,1119,1795],[1865,2513,2611,3231,3357,5385,5595,7539,7833,12565,13055,16155,16785,22617,23499,37695,39165,113085,117495,133907,401721,669535,937349,1205163,2008605,2812047,4686745,6025815,8436141,14060235]⟩))
      (.node 42222915
       (.leaf ⟨42222915,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,431,933,1293,1555,2155],[2177,2799,3017,3879,4665,6465,6531,9051,10885,13995,15085,19395,19593,27153,32655,45255,97965,134041,135765,402123,670205,938287,1206369,2010615,2814861,4691435,6031845,8444583,14074305]⟩)
       (.leaf ⟨42418845,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,433,933,1299,1555,2165],[2177,2799,3031,3897,4665,6495,6531,9093,10885,13995,15155,19485,19593,27279,32655,45465,97965,134663,136395,403989,673315,942641,1211967,2019945,2827923,4713205,6059835,8483769,14139615]⟩)))
     (.node 42494445
      (.node 42453495
       (.leaf ⟨42453495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,439,921,1317,1535,2149],[2195,2763,3073,3951,4605,6447,6585,9219,10745,13815,15365,19341,19755,27657,32235,46095,96705,134773,138285,404319,673865,943411,1212957,2021595,2830233,4717055,6064785,8490699,14151165]⟩)
       (.leaf ⟨42494445,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,431,939,1293,1565,2155],[2191,2817,3017,3879,4695,6465,6573,9051,10955,14085,15085,19395,19719,27153,32865,45255,98595,134903,135765,404709,674515,944321,1214127,2023545,2832963,4721605,6070635,8498889,14164815]⟩))
      (.node 42519645
       (.leaf ⟨42519645,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,389,1041,1167,1735,1945],[2429,2723,3123,3501,5205,5835,7287,8169,12145,13615,15615,17505,21861,24507,36435,40845,109305,122535,134983,404949,674915,944881,1214847,2024745,2834643,4724405,6074235,8503929,14173215]⟩)
       (.leaf ⟨42568155,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,401,1011,1203,1685,2005],[2359,2807,3033,3609,5055,6015,7077,8421,11795,14035,15165,18045,21231,25263,35385,42105,106155,126315,135137,405411,675685,945959,1216233,2027055,2837877,4729795,6081165,8513631,14189385]⟩)))))
   (.node 43037505
    (.node 42764715
     (.node 42644385
      (.node 42587685
       (.leaf ⟨42587685,1704,[1050],[1,3,5,7,9,15,21,35,45,63,105,315,353,383,1059,1149,1765],[1915,2471,2681,3177,3447,5295,5745,7413,8043,12355,13405,15885,17235,22239,24129,37065,40215,111195,120645,135199,405597,675995,946393,1216791,2027985,2839179,4731965,6083955,8517537,14195895]⟩)
       (.leaf ⟨42644385,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,409,993,1227,1655,2045],[2317,2863,2979,3681,4965,6135,6951,8589,11585,14315,14895,18405,20853,25767,34755,42945,104265,128835,135379,406137,676895,947653,1218411,2030685,2842959,4738265,6092055,8528877,14214795]⟩))
      (.node 42691635
       (.leaf ⟨42691635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,433,939,1299,1565,2165],[2191,2817,3031,3897,4695,6495,6573,9093,10955,14085,15155,19485,19719,27279,32865,45465,98595,135529,136395,406587,677645,948703,1219761,2032935,2846109,4743515,6098805,8538327,14230545]⟩)
       (.leaf ⟨42764715,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,389,1047,1167,1745,1945],[2443,2723,3141,3501,5235,5835,7329,8169,12215,13615,15705,17505,21987,24507,36645,40845,109935,122535,135761,407283,678805,950327,1221849,2036415,2850981,4751635,6109245,8552943,14254905]⟩)))
     (.node 42859215
      (.node 42840315
       (.leaf ⟨42840315,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,443,921,1329,1535,2149],[2215,2763,3101,3987,4605,6447,6645,9303,10745,13815,15505,19341,19935,27909,32235,46515,96705,136001,139545,408003,680005,952007,1224009,2040015,2856021,4760035,6120045,8568063,14280105]⟩)
       (.leaf ⟨42859215,1704,[1050],[1,3,5,7,9,15,21,35,45,63,105,315,359,379,1077,1137,1795],[1895,2513,2653,3231,3411,5385,5685,7539,7959,12565,13265,16155,17055,22617,23877,37695,39795,113085,119385,136061,408183,680305,952427,1224549,2040915,2857281,4762135,6122745,8571843,14286405]⟩))
      (.node 43006635
       (.leaf ⟨43006635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,439,933,1317,1555,2177],[2195,2799,3073,3951,4665,6531,6585,9219,10885,13995,15365,19593,19755,27657,32655,46095,97965,136529,138285,409587,682645,955703,1228761,2047935,2867109,4778515,6143805,8601327,14335545]⟩)
       (.leaf ⟨43037505,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,431,951,1293,1585,2155],[2219,2853,3017,3879,4755,6465,6657,9051,11095,14265,15085,19395,19971,27153,33285,45255,99855,135765,136627,409881,683135,956389,1229643,2049405,2869167,4781945,6148215,8607501,14345835]⟩))))
    (.node 43283205
     (.node 43237215
      (.node 43120665
       (.leaf ⟨43120665,1704,[1050],[1,3,5,7,9,15,21,35,45,63,105,315,367,373,1101,1119,1835],[1865,2569,2611,3303,3357,5505,5595,7707,7833,12845,13055,16515,16785,23121,23499,38535,39165,115605,117495,136891,410673,684455,958237,1232019,2053365,2874711,4791185,6160095,8624133,14373555]⟩)
       (.leaf ⟨43237215,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,433,951,1299,1585,2165],[2219,2853,3031,3897,4755,6495,6657,9093,11095,14265,15155,19485,19971,27279,33285,45465,99855,136395,137261,411783,686305,960827,1235349,2058915,2882481,4804135,6176745,8647443,14412405]⟩))
      (.node 43254855
       (.leaf ⟨43254855,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,389,1059,1167,1765],[1945,2471,2723,3177,3501,5295,5835,7413,8169,12355,13615,15885,17505,22239,24507,37065,40845,111195,122535,137317,411951,686585,961219,1235853,2059755,2883657,4806095,6179265,8650971,14418285]⟩)
       (.leaf ⟨43283205,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,439,939,1317,1565,2191],[2195,2817,3073,3951,4695,6573,6585,9219,10955,14085,15365,19719,19755,27657,32865,46095,98595,137407,138285,412221,687035,961849,1236663,2061105,2885547,4809245,6183315,8656641,14427735]⟩)))
     (.node 43394085
      (.node 43311555
       (.leaf ⟨43311555,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,383,1077,1149,1795],[1915,2513,2681,3231,3447,5385,5745,7539,8043,12565,13405,16155,17235,22617,24129,37695,40215,113085,120645,137497,412491,687485,962479,1237473,2062455,2887437,4812395,6187365,8662311,14437185]⟩)
       (.leaf ⟨43394085,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,397,1041,1191,1735,1985],[2429,2779,3123,3573,5205,5955,7287,8337,12145,13895,15615,17865,21861,25011,36435,41685,109305,125055,137759,413277,688795,964313,1239831,2066385,2892939,4821565,6199155,8678817,14464695]⟩))
      (.node 43398495
       (.leaf ⟨43398495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,443,933,1329,1555,2177],[2215,2799,3101,3987,4665,6531,6645,9303,10885,13995,15505,19593,19935,27909,32655,46515,97965,137773,139545,413319,688865,964411,1239957,2066595,2893233,4822055,6199785,8679699,14466165]⟩)
       (.leaf ⟨43417395,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,409,1011,1227,1685,2045],[2359,2863,3033,3681,5055,6135,7077,8589,11795,14315,15165,18405,21231,25767,35385,42945,106155,128835,137833,413499,689165,964831,1240497,2067495,2894493,4824155,6202485,8683479,14472465]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves480Ok : leaves480.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves512 : Lookup :=
  .node 44276715
   (.node 43895565
    (.node 43687035
     (.node 43644195
      (.node 43420545
       (.leaf ⟨43420545,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,449,921,1347,1535,2149],[2245,2763,3143,4041,4605,6447,6735,9429,10745,13815,15715,19341,20205,28287,32235,47145,96705,137843,141435,413529,689215,964901,1240587,2067645,2894703,4824505,6202935,8684109,14473515]⟩)
       (.leaf ⟨43644195,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,397,1047,1191,1745,1985],[2443,2779,3141,3573,5235,5955,7329,8337,12215,13895,15705,17865,21987,25011,36645,41685,109935,125055,138553,415659,692765,969871,1246977,2078295,2909613,4849355,6234885,8728839,14548065]⟩))
      (.node 43677585
       (.leaf ⟨43677585,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,443,939,1329,1565,2191],[2215,2817,3101,3987,4695,6573,6645,9303,10955,14085,15505,19719,19935,27909,32865,46515,98595,138659,139545,415977,693295,970613,1247931,2079885,2911839,4853065,6239655,8735517,14559195]⟩)
       (.leaf ⟨43687035,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,419,993,1257,1655,2095],[2317,2933,2979,3771,4965,6285,6951,8799,11585,14665,14895,18855,20853,26397,34755,43995,104265,131985,138689,416067,693445,970823,1248201,2080335,2912469,4854115,6241005,8737407,14562345]⟩)))
     (.node 43831305
      (.node 43814295
       (.leaf ⟨43814295,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,379,1101,1137,1835],[1895,2569,2653,3303,3411,5505,5685,7707,7959,12845,13265,16515,17055,23121,23877,38535,39795,115605,119385,139093,417279,695465,973651,1251837,2086395,2920953,4868255,6259185,8762859,14604765]⟩)
       (.leaf ⟨43831305,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,401,1041,1203,1735,2005],[2429,2807,3123,3609,5205,6015,7287,8421,12145,14035,15615,18045,21861,25263,36435,42105,109305,126315,139147,417441,695735,974029,1252323,2087205,2922087,4870145,6261615,8766261,14610435]⟩))
      (.node 43836345
       (.leaf ⟨43836345,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,439,951,1317,1585,2195],[2219,2853,3073,3951,4755,6585,6657,9219,11095,14265,15365,19755,19971,27657,33285,46095,99855,138285,139163,417489,695815,974141,1252467,2087445,2922423,4870705,6262335,8767269,14612115]⟩)
       (.leaf ⟨43895565,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,421,993,1263,1655,2105],[2317,2947,2979,3789,4965,6315,6951,8841,11585,14735,14895,18945,20853,26523,34755,44205,104265,132615,139351,418053,696755,975457,1254159,2090265,2926371,4877285,6270795,8779113,14631855]⟩))))
    (.node 44144415
     (.node 43990065
      (.node 43986285
       (.leaf ⟨43986285,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,449,933,1347,1555,2177],[2245,2799,3143,4041,4665,6531,6735,9429,10885,13995,15715,19593,20205,28287,32655,47145,97965,139639,141435,418917,698195,977473,1256751,2094585,2932419,4887365,6283755,8797257,14662095]⟩)
       (.leaf ⟨43990065,1704,[1062],[1,3,5,7,9,15,21,35,45,63,105,315,359,389,1077,1167,1795],[1945,2513,2723,3231,3501,5385,5835,7539,8169,12565,13615,16155,17505,22617,24507,37695,40845,113085,122535,139651,418953,698255,977557,1256859,2094765,2932671,4887785,6284295,8798013,14663355]⟩))
      (.node 44083935
       (.leaf ⟨44083935,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,401,1047,1203,1745,2005],[2443,2807,3141,3609,5235,6015,7329,8421,12215,14035,15705,18045,21987,25263,36645,42105,109935,126315,139949,419847,699745,979643,1259541,2099235,2938929,4898215,6297705,8816787,14694645]⟩)
       (.leaf ⟨44144415,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,397,1059,1191,1765,1985],[2471,2779,3177,3573,5295,5955,7413,8337,12355,13895,15885,17865,22239,25011,37065,41685,111195,125055,140141,420423,700705,980987,1261269,2102115,2942961,4904935,6306345,8828883,14714805]⟩)))
     (.node 44235765
      (.node 44194185
       (.leaf ⟨44194185,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,457,921,1371,1535,2149],[2285,2763,3199,4113,4605,6447,6855,9597,10745,13815,15995,19341,20565,28791,32235,47985,96705,140299,143955,420897,701495,982093,1262691,2104485,2946279,4910465,6313455,8838837,14731395]⟩)
       (.leaf ⟨44235765,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,443,951,1329,1585,2215],[2219,2853,3101,3987,4755,6645,6657,9303,11095,14265,15505,19935,19971,27909,33285,46515,99855,139545,140431,421293,702155,983017,1263879,2106465,2949051,4915085,6319395,8847153,14745255]⟩))
      (.node 44269155
       (.leaf ⟨44269155,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,449,939,1347,1565,2191],[2245,2817,3143,4041,4695,6573,6735,9429,10955,14085,15715,19719,20205,28287,32865,47145,98595,140537,141435,421611,702685,983759,1264833,2108055,2951277,4918795,6324165,8853831,14756385]⟩)
       (.leaf ⟨44276715,1704,[1062],[1,3,5,7,9,15,21,35,45,63,105,315,367,383,1101,1149,1835],[1915,2569,2681,3303,3447,5505,5745,7707,8043,12845,13405,16515,17235,23121,24129,38535,40215,115605,120645,140561,421683,702805,983927,1265049,2108415,2951781,4919635,6325245,8855343,14758905]⟩)))))
   (.node 44774415
    (.node 44589195
     (.node 44530605
      (.node 44478945
       (.leaf ⟨44478945,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,419,1011,1257,1685,2095],[2359,2933,3033,3771,5055,6285,7077,8799,11795,14665,15165,18855,21231,26397,35385,43995,106155,131985,141203,423609,706015,988421,1270827,2118045,2965263,4942105,6354135,8895789,14826315]⟩)
       (.leaf ⟨44530605,1704,[690,1062],[1,3,5,7,9,15,21,35,45,63,105,315,373,379,1119,1137,1865],[1895,2611,2653,3357,3411,5595,5685,7833,7959,13055,13265,16785,17055,23499,23877,39165,39795,117495,119385,141367,424101,706835,989569,1272303,2120505,2968707,4947845,6361515,8906121,14843535]⟩))
      (.node 44581005
       (.leaf ⟨44581005,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,461,921,1383,1535,2149],[2305,2763,3227,4149,4605,6447,6915,9681,10745,13815,16135,19341,20745,29043,32235,48405,96705,141527,145215,424581,707635,990689,1273743,2122905,2972067,4953445,6368715,8916201,14860335]⟩)
       (.leaf ⟨44589195,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,401,1059,1203,1765,2005],[2471,2807,3177,3609,5295,6015,7413,8421,12355,14035,15885,18045,22239,25263,37065,42105,111195,126315,141553,424659,707765,990871,1273977,2123295,2972613,4954355,6369885,8917839,14863065]⟩)))
     (.node 44705745
      (.node 44691255
       (.leaf ⟨44691255,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,421,1011,1263,1685,2105],[2359,2947,3033,3789,5055,6315,7077,8841,11795,14735,15165,18945,21231,26523,35385,44205,106155,132615,141877,425631,709385,993139,1276893,2128155,2979417,4965695,6384465,8938251,14897085]⟩)
       (.leaf ⟨44705745,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,409,1041,1227,1735,2045],[2429,2863,3123,3681,5205,6135,7287,8589,12145,14315,15615,18405,21861,25767,36435,42945,109305,128835,141923,425769,709615,993461,1277307,2128845,2980383,4967305,6386535,8941149,14901915]⟩))
      (.node 44770005
       (.leaf ⟨44770005,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,457,933,1371,1555,2177],[2285,2799,3199,4113,4665,6531,6855,9597,10885,13995,15995,19593,20565,28791,32655,47985,97965,142127,143955,426381,710635,994889,1279143,2131905,2984667,4974445,6395715,8954001,14923335]⟩)
       (.leaf ⟨44774415,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,463,921,1389,1535,2149],[2315,2763,3241,4167,4605,6447,6945,9723,10745,13815,16205,19341,20835,29169,32235,48615,96705,142141,145845,426423,710705,994987,1279269,2132115,2984961,4974935,6396345,8954883,14924805]⟩))))
    (.node 44963415
     (.node 44894745
      (.node 44834895
       (.leaf ⟨44834895,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,449,951,1347,1585,2219],[2245,2853,3143,4041,4755,6657,6735,9429,11095,14265,15715,19971,20205,28287,33285,47145,99855,141435,142333,426999,711665,996331,1280997,2134995,2988993,4981655,6404985,8966979,14944965]⟩)
       (.leaf ⟨44894745,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,397,1077,1191,1795],[1985,2513,2779,3231,3573,5385,5955,7539,8337,12565,13895,16155,17865,22617,25011,37695,41685,113085,125055,142523,427569,712615,997661,1282707,2137845,2992983,4988305,6413535,8978949,14964915]⟩))
      (.node 44938215
       (.leaf ⟨44938215,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,431,993,1293,1655,2155],[2317,2979,3017,3879,4965,6465,6951,9051,11585,14895,15085,19395,20853,27153,34755,45255,104265,135765,142661,427983,713305,998627,1283949,2139915,2995881,4993135,6419745,8987643,14979405]⟩)
       (.leaf ⟨44963415,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,409,1047,1227,1745,2045],[2443,2863,3141,3681,5235,6135,7329,8589,12215,14315,15705,18405,21987,25767,36645,42945,109935,128835,142741,428223,713705,999187,1284669,2141115,2997561,4995935,6423345,8992683,14987805]⟩)))
     (.node 45000585
      (.node 44970345
       (.leaf ⟨44970345,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,389,1101,1167,1835],[1945,2569,2723,3303,3501,5505,5835,7707,8169,12845,13615,16515,17505,23121,24507,38535,40845,115605,122535,142763,428289,713815,999341,1284867,2141445,2998023,4996705,6424335,8994069,14990115]⟩)
       (.leaf ⟨45000585,1704,[690],[1,3,5,7,9,15,21,35,45,63,105,315,373,383,1119,1149,1865],[1915,2611,2681,3357,3447,5595,5745,7833,8043,13055,13405,16785,17235,23499,24129,39165,40215,117495,120645,142859,428577,714295,1000013,1285731,2142885,3000039,5000065,6428655,9000117,15000195]⟩))
      (.node 45057915
       (.leaf ⟨45057915,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,457,939,1371,1565,2191],[2285,2817,3199,4113,4695,6573,6855,9597,10955,14085,15995,19719,20565,28791,32865,47985,98595,143041,143955,429123,715205,1001287,1287369,2145615,3003861,5006435,6436845,9011583,15019305]⟩)
       (.leaf ⟨45146745,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,433,993,1299,1655,2165],[2317,2979,3031,3897,4965,6495,6951,9093,11585,14895,15155,19485,20853,27279,34755,45465,104265,136395,143323,429969,716615,1003261,1289907,2149845,3009783,5016305,6449535,9029349,15048915]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves512Ok : leaves512.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves544 : Lookup :=
  .node 45965115
   (.node 45649485
    (.node 45357795
     (.node 45161865
      (.node 45161235
       (.leaf ⟨45161235,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,467,921,1401,1535,2149],[2335,2763,3269,4203,4605,6447,7005,9807,10745,13815,16345,19341,21015,29421,32235,49035,96705,143369,147105,430107,716845,1003583,1290321,2150535,3010749,5017915,6451605,9032247,15053745]⟩)
       (.leaf ⟨45161865,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,461,933,1383,1555,2177],[2305,2799,3227,4149,4665,6531,6915,9681,10885,13995,16135,19593,20745,29043,32655,48405,97965,143371,145215,430113,716855,1003597,1290339,2150565,3010791,5017985,6451695,9032373,15053955]⟩))
      (.node 45347085
       (.leaf ⟨45347085,1704,[1074],[1,3,5,7,9,15,21,35,45,63,105,315,359,401,1077,1203,1795],[2005,2513,2807,3231,3609,5385,6015,7539,8421,12565,14035,16155,18045,22617,25263,37695,42105,113085,126315,143959,431877,719795,1007713,1295631,2159385,3023139,5038565,6478155,9069417,15115695]⟩)
       (.leaf ⟨45357795,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,463,933,1389,1555,2177],[2315,2799,3241,4167,4665,6531,6945,9723,10885,13995,16205,19593,20835,29169,32655,48615,97965,143993,145845,431979,719965,1007951,1295937,2159895,3023853,5039755,6479685,9071559,15119265]⟩)))
     (.node 45478755
      (.node 45452295
       (.leaf ⟨45452295,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,461,939,1383,1565,2191],[2305,2817,3227,4149,4695,6573,6915,9681,10955,14085,16135,19719,20745,29043,32865,48405,98595,144293,145215,432879,721465,1010051,1298637,2164395,3030153,5050255,6493185,9090459,15150765]⟩)
       (.leaf ⟨45478755,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,409,1059,1227,1765,2045],[2471,2863,3177,3681,5295,6135,7413,8589,12355,14315,15885,18405,22239,25767,37065,42945,111195,128835,144377,433131,721885,1010639,1299393,2165655,3031917,5053195,6496965,9095751,15159585]⟩))
      (.node 45633735
       (.leaf ⟨45633735,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,457,951,1371,1585,2219],[2285,2853,3199,4113,4755,6657,6855,9597,11095,14265,15995,19971,20565,28791,33285,47985,99855,143955,144869,434607,724345,1014083,1303821,2173035,3042249,5070415,6519105,9126747,15211245]⟩)
       (.leaf ⟨45649485,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,463,939,1389,1565,2191],[2315,2817,3241,4167,4695,6573,6945,9723,10955,14085,16205,19719,20835,29169,32865,48615,98595,144919,145845,434757,724595,1014433,1304271,2173785,3043299,5072165,6521355,9129897,15216495]⟩))))
    (.node 45752805
     (.node 45724455
      (.node 45705555
       (.leaf ⟨45705555,1704,[1074],[1,3,5,7,9,15,21,35,45,63,105,315,373,389,1119,1167,1865],[1945,2611,2723,3357,3501,5595,5835,7833,8169,13055,13615,16785,17505,23499,24507,39165,40845,117495,122535,145097,435291,725485,1015679,1305873,2176455,3047037,5078395,6529365,9141111,15235185]⟩)
       (.leaf ⟨45724455,1704,[690,1074],[1,3,5,7,9,15,21,35,45,63,105,315,379,383,1137,1149,1895],[1915,2653,2681,3411,3447,5685,5745,7959,8043,13265,13405,17055,17235,23877,24129,39795,40215,119385,120645,145157,435471,725785,1016099,1306413,2177355,3048297,5080495,6532065,9144891,15241485]⟩))
      (.node 45749655
       (.leaf ⟨45749655,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,467,933,1401,1555,2177],[2335,2799,3269,4203,4665,6531,7005,9807,10885,13995,16345,19593,21015,29421,32655,49035,97965,145237,147105,435711,726185,1016659,1307133,2178555,3049977,5083295,6535665,9149931,15249885]⟩)
       (.leaf ⟨45752805,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,431,1011,1293,1685,2155],[2359,3017,3033,3879,5055,6465,7077,9051,11795,15085,15165,19395,21231,27153,35385,45255,106155,135765,145247,435741,726235,1016729,1307223,2178705,3050187,5083645,6536115,9150561,15250935]⟩)))
     (.node 45798795
      (.node 45772335
       (.leaf ⟨45772335,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,439,993,1317,1655,2195],[2317,2979,3073,3951,4965,6585,6951,9219,11585,14895,15365,19755,20853,27657,34755,46095,104265,138285,145309,435927,726545,1017163,1307781,2179635,3051489,5085815,6538905,9154467,15257445]⟩)
       (.leaf ⟨45798795,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,419,1041,1257,1735,2095],[2429,2933,3123,3771,5205,6285,7287,8799,12145,14665,15615,18855,21861,26397,36435,43995,109305,131985,145393,436179,726965,1017751,1308537,2180895,3053253,5088755,6542685,9159759,15266265]⟩))
      (.node 45895185
       (.leaf ⟨45895185,1704,[1074],[1,3,5,7,9,15,21,35,45,63,105,315,367,397,1101,1191,1835],[1985,2569,2779,3303,3573,5505,5955,7707,8337,12845,13895,16515,17865,23121,25011,38535,41685,115605,125055,145699,437097,728495,1019893,1311291,2185485,3059679,5099465,6556455,9179037,15298395]⟩)
       (.leaf ⟨45965115,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,433,1011,1299,1685,2165],[2359,3031,3033,3897,5055,6495,7077,9093,11795,15155,15165,19485,21231,27279,35385,45465,106155,136395,145921,437763,729605,1021447,1313289,2188815,3064341,5107235,6566445,9193023,15321705]⟩)))))
   (.node 46282635
    (.node 46062765
     (.node 46033155
      (.node 46017405
       (.leaf ⟨46017405,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,421,1041,1263,1735,2105],[2429,2947,3123,3789,5205,6315,7287,8841,12145,14735,15615,18945,21861,26523,36435,44205,109305,132615,146087,438261,730435,1022609,1314783,2191305,3067827,5113045,6573915,9203481,15339135]⟩)
       (.leaf ⟨46033155,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,461,951,1383,1585,2219],[2305,2853,3227,4149,4755,6657,6915,9681,11095,14265,16135,19971,20745,29043,33285,48405,99855,145215,146137,438411,730685,1022959,1315233,2192055,3068877,5114795,6576165,9206631,15344385]⟩))
      (.node 46043865
       (.leaf ⟨46043865,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,467,939,1401,1565,2191],[2335,2817,3269,4203,4695,6573,7005,9807,10955,14085,16345,19719,21015,29421,32865,49035,98595,146171,147105,438513,730855,1023197,1315539,2192565,3069591,5115985,6577695,9208773,15347955]⟩)
       (.leaf ⟨46062765,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,419,1047,1257,1745,2095],[2443,2933,3141,3771,5235,6285,7329,8799,12215,14665,15705,18855,21987,26397,36645,43995,109935,131985,146231,438693,731155,1023617,1316079,2193465,3070851,5118085,6580395,9212553,15354255]⟩)))
     (.node 46232865
      (.node 46189395
       (.leaf ⟨46189395,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,443,993,1329,1655,2215],[2317,2979,3101,3987,4965,6645,6951,9303,11585,14895,15505,19935,20853,27909,34755,46515,104265,139545,146633,439899,733165,1026431,1319697,2199495,3079293,5132155,6598485,9237879,15396465]⟩)
       (.leaf ⟨46232865,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,463,951,1389,1585,2219],[2315,2853,3241,4167,4755,6657,6945,9723,11095,14265,16205,19971,20835,29169,33285,48615,99855,145845,146771,440313,733855,1027397,1320939,2201565,3082191,5136985,6604695,9246573,15410955]⟩))
      (.node 46251765
       (.leaf ⟨46251765,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,409,1077,1227,1795],[2045,2513,2863,3231,3681,5385,6135,7539,8589,12565,14315,16155,18405,22617,25767,37695,42945,113085,128835,146831,440493,734155,1027817,1321479,2202465,3083451,5139085,6607395,9250353,15417255]⟩)
       (.leaf ⟨46282635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,421,1047,1263,1745,2105],[2443,2947,3141,3789,5235,6315,7329,8841,12215,14735,15705,18945,21987,26523,36645,44205,109935,132615,146929,440787,734645,1028503,1322361,2203935,3085509,5142515,6611805,9256527,15427545]⟩))))
    (.node 46590705
     (.node 46357605
      (.node 46321695
       (.leaf ⟨46321695,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,479,921,1437,1535,2149],[2395,2763,3353,4311,4605,6447,7185,10059,10745,13815,16765,19341,21555,30177,32235,50295,96705,147053,150885,441159,735265,1029371,1323477,2205795,3088113,5146855,6617385,9264339,15440565]⟩)
       (.leaf ⟨46357605,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,401,1101,1203,1835],[2005,2569,2807,3303,3609,5505,6015,7707,8421,12845,14035,16515,18045,23121,25263,38535,42105,115605,126315,147167,441501,735835,1030169,1324503,2207505,3090507,5150845,6622515,9271521,15452535]⟩))
      (.node 46440765
       (.leaf ⟨46440765,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,389,1137,1167,1895],[1945,2653,2723,3411,3501,5685,5835,7959,8169,13265,13615,17055,17505,23877,24507,39795,40845,119385,122535,147431,442293,737155,1032017,1326879,2211465,3096051,5160085,6634395,9288153,15480255]⟩)
       (.leaf ⟨46590705,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,419,1059,1257,1765,2095],[2471,2933,3177,3771,5295,6285,7413,8799,12355,14665,15885,18855,22239,26397,37065,43995,111195,131985,147907,443721,739535,1035349,1331163,2218605,3106047,5176745,6655815,9318141,15530235]⟩)))
     (.node 46632285
      (.node 46602045
       (.leaf ⟨46602045,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,439,1011,1317,1685,2195],[2359,3033,3073,3951,5055,6585,7077,9219,11795,15165,15365,19755,21231,27657,35385,46095,106155,138285,147943,443829,739715,1035601,1331487,2219145,3106803,5178005,6657435,9320409,15534015]⟩)
       (.leaf ⟨46632285,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,467,951,1401,1585,2219],[2335,2853,3269,4203,4755,6657,7005,9807,11095,14265,16345,19971,21015,29421,33285,49035,99855,147105,148039,444117,740195,1036273,1332351,2220585,3108819,5181365,6661755,9326457,15544095]⟩))
      (.node 46645515
       (.leaf ⟨46645515,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,397,1119,1191,1865],[1985,2611,2779,3357,3573,5595,5955,7833,8337,13055,13895,16785,17865,23499,25011,39165,41685,117495,125055,148081,444243,740405,1036567,1332729,2221215,3109701,5182835,6663645,9329103,15548505]⟩)
       (.leaf ⟨46813095,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,421,1059,1263,1765,2105],[2471,2947,3177,3789,5295,6315,7413,8841,12355,14735,15885,18945,22239,26523,37065,44205,111195,132615,148613,445839,743065,1040291,1337517,2229195,3120873,5201455,6687585,9362619,15604365]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves544Ok : leaves544.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves576 : Lookup :=
  .node 47608785
   (.node 47227005
    (.node 47026665
     (.node 46925235
      (.node 46814985
       (.leaf ⟨46814985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,449,993,1347,1655,2245],[2317,2979,3143,4041,4965,6735,6951,9429,11585,14895,15715,20205,20853,28287,34755,47145,104265,141435,148619,445857,743095,1040333,1337571,2229285,3120999,5201665,6687855,9362997,15604995]⟩)
       (.leaf ⟨46925235,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,479,933,1437,1555,2177],[2395,2799,3353,4311,4665,6531,7185,10059,10885,13995,16765,19593,21555,30177,32655,50295,97965,148969,150885,446907,744845,1042783,1340721,2234535,3128349,5213915,6703605,9385047,15641745]⟩))
      (.node 46930905
       (.leaf ⟨46930905,1704,[1086],[1,3,5,7,9,15,21,35,45,63,105,315,383,389,1149,1167,1915],[1945,2681,2723,3447,3501,5745,5835,8043,8169,13405,13615,17235,17505,24129,24507,40215,40845,120645,122535,148987,446961,744935,1042909,1340883,2234805,3128727,5214545,6704415,9386181,15643635]⟩)
       (.leaf ⟨47026665,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,443,1011,1329,1685,2215],[2359,3033,3101,3987,5055,6645,7077,9303,11795,15165,15505,19935,21231,27909,35385,46515,106155,139545,149291,447873,746455,1045037,1343619,2239365,3135111,5225185,6718095,9405333,15675555]⟩)))
     (.node 47110455
      (.node 47095335
       (.leaf ⟨47095335,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,487,921,1461,1535,2149],[2435,2763,3409,4383,4605,6447,7305,10227,10745,13815,17045,19341,21915,30681,32235,51135,96705,149509,153405,448527,747545,1046563,1345581,2242635,3139689,5232815,6727905,9419067,15698445]⟩)
       (.leaf ⟨47110455,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,431,1041,1293,1735,2155],[2429,3017,3123,3879,5205,6465,7287,9051,12145,15085,15615,19395,21861,27153,36435,45255,109305,135765,149557,448671,747785,1046899,1346013,2243355,3140697,5234495,6730065,9422091,15703485]⟩))
      (.node 47115495
       (.leaf ⟨47115495,1704,[1086],[1,3,5,7,9,15,21,35,45,63,105,315,373,401,1119,1203,1865],[2005,2611,2807,3357,3609,5595,6015,7833,8421,13055,14035,16785,18045,23499,25263,39165,42105,117495,126315,149573,448719,747865,1047011,1346157,2243595,3141033,5235055,6730785,9423099,15705165]⟩)
       (.leaf ⟨47227005,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,479,939,1437,1565,2191],[2395,2817,3353,4311,4695,6573,7185,10059,10955,14085,16765,19719,21555,30177,32865,50295,98595,149927,150885,449781,749635,1049489,1349343,2248905,3148467,5247445,6746715,9445401,15742335]⟩))))
    (.node 47382615
     (.node 47329065
      (.node 47282445
       (.leaf ⟨47282445,1704,[1086],[1,3,5,7,9,15,21,35,45,63,105,315,367,409,1101,1227,1835],[2045,2569,2863,3303,3681,5505,6135,7707,8589,12845,14315,16515,18405,23121,25767,38535,42945,115605,128835,150103,450309,750515,1050721,1350927,2251545,3152163,5253605,6754635,9456489,15760815]⟩)
       (.leaf ⟨47329065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,433,1041,1299,1735,2165],[2429,3031,3123,3897,5205,6495,7287,9093,12145,15155,15615,19485,21861,27279,36435,45465,109305,136395,150251,450753,751255,1051757,1352259,2253765,3155271,5258785,6761295,9465813,15776355]⟩))
      (.node 47381985
       (.leaf ⟨47381985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,431,1047,1293,1745,2155],[2443,3017,3141,3879,5235,6465,7329,9051,12215,15085,15705,19395,21987,27153,36645,45255,109935,135765,150419,451257,752095,1052933,1353771,2256285,3158799,5264665,6768855,9476397,15793995]⟩)
       (.leaf ⟨47382615,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,419,1077,1257,1795],[2095,2513,2933,3231,3771,5385,6285,7539,8799,12565,14665,16155,18855,22617,26397,37695,43995,113085,131985,150421,451263,752105,1052947,1353789,2256315,3158841,5264735,6768945,9476523,15794205]⟩)))
     (.node 47482155
      (.node 47395845
       (.leaf ⟨47395845,1704,[1086],[1,3,5,7,9,15,21,35,45,63,105,315,379,397,1137,1191,1895],[1985,2653,2779,3411,3573,5685,5955,7959,8337,13265,13895,17055,17865,23877,25011,39795,41685,119385,125055,150463,451389,752315,1053241,1354167,2256945,3159723,5266205,6770835,9479169,15798615]⟩)
       (.leaf ⟨47482155,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,491,921,1473,1535,2149],[2455,2763,3437,4419,4605,6447,7365,10311,10745,13815,17185,19341,22095,30933,32235,51555,96705,150737,154665,452211,753685,1055159,1356633,2261055,3165477,5275795,6783165,9496431,15827385]⟩))
      (.node 47601855
       (.leaf ⟨47601855,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,433,1047,1299,1745,2165],[2443,3031,3141,3897,5235,6495,7329,9093,12215,15155,15705,19485,21987,27279,36645,45465,109935,136395,151117,453351,755585,1057819,1360053,2266755,3173457,5289095,6800265,9520371,15867285]⟩)
       (.leaf ⟨47608785,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,421,1077,1263,1795],[2105,2513,2947,3231,3789,5385,6315,7539,8841,12565,14735,16155,18945,22617,26523,37695,44205,113085,132615,151139,453417,755695,1057973,1360251,2267085,3173919,5289865,6801255,9521757,15869595]⟩)))))
   (.node 47984895
    (.node 47830545
     (.node 47663595
      (.node 47649105
       (.leaf ⟨47649105,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,457,993,1371,1655,2285],[2317,2979,3199,4113,4965,6855,6951,9597,11585,14895,15995,20565,20853,28791,34755,47985,104265,143955,151267,453801,756335,1058869,1361403,2269005,3176607,5294345,6807015,9529821,15883035]⟩)
       (.leaf ⟨47663595,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,449,1011,1347,1685,2245],[2359,3033,3143,4041,5055,6735,7077,9429,11795,15165,15715,20205,21231,28287,35385,47145,106155,141435,151313,453939,756565,1059191,1361817,2269695,3177573,5295955,6809085,9532719,15887865]⟩))
      (.node 47708955
       (.leaf ⟨47708955,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,487,933,1461,1555,2177],[2435,2799,3409,4383,4665,6531,7305,10227,10885,13995,17045,19593,21915,30681,32655,51135,97965,151457,153405,454371,757285,1060199,1363113,2271855,3180597,5300995,6815565,9541791,15902985]⟩)
       (.leaf ⟨47830545,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,479,951,1437,1585,2219],[2395,2853,3353,4311,4755,6657,7185,10059,11095,14265,16765,19971,21555,30177,33285,50295,99855,150885,151843,455529,759215,1062901,1366587,2277645,3188703,5314505,6832935,9566109,15943515]⟩)))
     (.node 47896065
      (.node 47873385
       (.leaf ⟨47873385,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,401,1137,1203,1895],[2005,2653,2807,3411,3609,5685,6015,7959,8421,13265,14035,17055,18045,23877,25263,39795,42105,119385,126315,151979,455937,759895,1063853,1367811,2279685,3191559,5319265,6839055,9574677,15957795]⟩)
       (.leaf ⟨47896065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,397,1149,1191,1915],[1985,2681,2779,3447,3573,5745,5955,8043,8337,13405,13895,17235,17865,24129,25011,40215,41685,120645,125055,152051,456153,760255,1064357,1368459,2280765,3193071,5321785,6842295,9579213,15965355]⟩))
      (.node 47925045
       (.leaf ⟨47925045,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,431,1059,1293,1765,2155],[2471,3017,3177,3879,5295,6465,7413,9051,12355,15085,15885,19395,22239,27153,37065,45255,111195,135765,152143,456429,760715,1065001,1369287,2282145,3195003,5325005,6846435,9585009,15975015]⟩)
       (.leaf ⟨47984895,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,439,1041,1317,1735,2195],[2429,3073,3123,3951,5205,6585,7287,9219,12145,15365,15615,19755,21861,27657,36435,46095,109305,138285,152333,456999,761665,1066331,1370997,2284995,3198993,5331655,6854985,9596979,15994965]⟩))))
    (.node 48100815
     (.node 48055455
      (.node 48015765
       (.leaf ⟨48015765,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,487,939,1461,1565,2191],[2435,2817,3409,4383,4695,6573,7305,10227,10955,14085,17045,19719,21915,30681,32865,51135,98595,152431,153405,457293,762155,1067017,1371879,2286465,3201051,5335085,6859395,9603153,16005255]⟩)
       (.leaf ⟨48055455,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,409,1119,1227,1865],[2045,2611,2863,3357,3681,5595,6135,7833,8589,13055,14315,16785,18405,23499,25767,39165,42945,117495,128835,152557,457671,762785,1067899,1373013,2288355,3203697,5339495,6865065,9611091,16018485]⟩))
      (.node 48066165
       (.leaf ⟨48066165,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,461,993,1383,1655,2305],[2317,2979,3227,4149,4965,6915,6951,9681,11585,14895,16135,20745,20853,29043,34755,48405,104265,145215,152591,457773,762955,1068137,1373319,2288865,3204411,5340685,6866595,9613233,16022055]⟩)
       (.leaf ⟨48100815,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,491,933,1473,1555,2177],[2455,2799,3437,4419,4665,6531,7365,10311,10885,13995,17185,19593,22095,30933,32655,51555,97965,152701,154665,458103,763505,1068907,1374309,2290515,3206721,5344535,6871545,9620163,16033605]⟩)))
     (.node 48255795
      (.node 48147435
       (.leaf ⟨48147435,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,433,1059,1299,1765,2165],[2471,3031,3177,3897,5295,6495,7413,9093,12355,15155,15885,19485,22239,27279,37065,45465,111195,136395,152849,458547,764245,1069943,1375641,2292735,3209829,5349715,6878205,9629487,16049145]⟩)
       (.leaf ⟨48255795,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,499,921,1497,1535,2149],[2495,2763,3493,4491,4605,6447,7485,10479,10745,13815,17465,19341,22455,31437,32235,52395,96705,153193,157185,459579,765965,1072351,1378737,2297895,3217053,5361755,6893685,9651159,16085265]⟩))
      (.node 48261465
       (.leaf ⟨48261465,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,439,1047,1317,1745,2195],[2443,3073,3141,3951,5235,6585,7329,9219,12215,15365,15705,19755,21987,27657,36645,46095,109935,138285,153211,459633,766055,1072477,1378899,2298165,3217431,5362385,6894495,9652293,16087155]⟩)
       (.leaf ⟨48274695,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,463,993,1389,1655,2315],[2317,2979,3241,4167,4965,6945,6951,9723,11585,14895,16205,20835,20853,29169,34755,48615,104265,145845,153253,459759,766265,1072771,1379277,2298795,3218313,5363855,6896385,9654939,16091565]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves576Ok : leaves576.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves608 : Lookup :=
  .node 48937455
   (.node 48646395
    (.node 48438495
     (.node 48410145
      (.node 48378645
       (.leaf ⟨48378645,1704,[1098],[1,3,5,7,9,15,21,35,45,63,105,315,383,401,1149,1203,1915],[2005,2681,2807,3447,3609,5745,6015,8043,8421,13405,14035,17235,18045,24129,25263,40215,42105,120645,126315,153583,460749,767915,1075081,1382247,2303745,3225243,5375405,6911235,9675729,16126215]⟩)
       (.leaf ⟨48410145,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,491,939,1473,1565,2191],[2455,2817,3437,4419,4695,6573,7365,10311,10955,14085,17185,19719,22095,30933,32865,51555,98595,153683,154665,461049,768415,1075781,1383147,2305245,3227343,5378905,6915735,9682029,16136715]⟩))
      (.node 48422115
       (.leaf ⟨48422115,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,443,1041,1329,1735,2215],[2429,3101,3123,3987,5205,6645,7287,9303,12145,15505,15615,19935,21861,27909,36435,46515,109305,139545,153721,461163,768605,1076047,1383489,2305815,3228141,5380235,6917445,9684423,16140705]⟩)
       (.leaf ⟨48438495,1704,[1098],[1,3,5,7,9,15,21,35,45,63,105,315,367,419,1101,1257,1835],[2095,2569,2933,3303,3771,5505,6285,7707,8799,12845,14665,16515,18855,23121,26397,38535,43995,115605,131985,153773,461319,768865,1076411,1383957,2306595,3229233,5382055,6919785,9687699,16146165]⟩)))
     (.node 48629385
      (.node 48512835
       (.leaf ⟨48512835,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,457,1011,1371,1685,2285],[2359,3033,3199,4113,5055,6855,7077,9597,11795,15165,15995,20565,21231,28791,35385,47985,106155,143955,154009,462027,770045,1078063,1386081,2310135,3234189,5390315,6930405,9702567,16170945]⟩)
       (.leaf ⟨48629385,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,487,951,1461,1585,2219],[2435,2853,3409,4383,4755,6657,7305,10227,11095,14265,17045,19971,21915,30681,33285,51135,99855,153405,154379,463137,771895,1080653,1389411,2315685,3241959,5403265,6947055,9725877,16209795]⟩))
      (.node 48642615
       (.leaf ⟨48642615,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,503,921,1509,1535,2149],[2515,2763,3521,4527,4605,6447,7545,10563,10745,13815,17605,19341,22635,31689,32235,52815,96705,154421,158445,463263,772105,1080947,1389789,2316315,3242841,5404735,6948945,9728523,16214205]⟩)
       (.leaf ⟨48646395,1704,[1098],[1,3,5,7,9,15,21,35,45,63,105,315,389,397,1167,1191,1945],[1985,2723,2779,3501,3573,5835,5955,8169,8337,13615,13895,17505,17865,24507,25011,40845,41685,122535,125055,154433,463299,772165,1081031,1389897,2316495,3243093,5405155,6949485,9729279,16215465]⟩))))
    (.node 48739635
     (.node 48691755
      (.node 48669705
       (.leaf ⟨48669705,1704,[1098],[1,3,5,7,9,15,21,35,45,63,105,315,367,421,1101,1263,1835],[2105,2569,2947,3303,3789,5505,6315,7707,8841,12845,14735,16515,18945,23121,26523,38535,44205,115605,132615,154507,463521,772535,1081549,1390563,2317605,3244647,5407745,6952815,9733941,16223235]⟩)
       (.leaf ⟨48691755,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,467,993,1401,1655,2317],[2335,2979,3269,4203,4965,6951,7005,9807,11585,14895,16345,20853,21015,29421,34755,49035,104265,147105,154577,463731,772885,1082039,1391193,2318655,3246117,5410195,6955965,9738351,16230585]⟩))
      (.node 48701205
       (.leaf ⟨48701205,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,443,1047,1329,1745,2215],[2443,3101,3141,3987,5235,6645,7329,9303,12215,15505,15705,19935,21987,27909,36645,46515,109935,139545,154607,463821,773035,1082249,1391463,2319105,3246747,5411245,6957315,9740241,16233735]⟩)
       (.leaf ⟨48739635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,431,1077,1293,1795],[2155,2513,3017,3231,3879,5385,6465,7539,9051,12565,15085,16155,19395,22617,27153,37695,45255,113085,135765,154729,464187,773645,1083103,1392561,2320935,3249309,5415515,6962805,9747927,16246545]⟩)))
     (.node 48828465
      (.node 48814605
       (.leaf ⟨48814605,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,439,1059,1317,1765,2195],[2471,3073,3177,3951,5295,6585,7413,9219,12355,15365,15885,19755,22239,27657,37065,46095,111195,138285,154967,464901,774835,1084769,1394703,2324505,3254307,5423845,6973515,9762921,16271535]⟩)
       (.leaf ⟨48828465,1704,[1098],[1,3,5,7,9,15,21,35,45,63,105,315,379,409,1137,1227,1895],[2045,2653,2863,3411,3681,5685,6135,7959,8589,13265,14315,17055,18405,23877,25767,39795,42945,119385,128835,155011,465033,775055,1085077,1395099,2325165,3255231,5425385,6975495,9765693,16276155]⟩))
      (.node 48884535
       (.leaf ⟨48884535,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,499,933,1497,1555,2177],[2495,2799,3493,4491,4665,6531,7485,10479,10885,13995,17465,19593,22455,31437,32655,52395,97965,155189,157185,465567,775945,1086323,1396701,2327835,3258969,5431615,6983505,9776907,16294845]⟩)
       (.leaf ⟨48937455,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,461,1011,1383,1685,2305],[2359,3033,3227,4149,5055,6915,7077,9681,11795,15165,16135,20745,21231,29043,35385,48405,106155,145215,155357,466071,776785,1087499,1398213,2330355,3262497,5437495,6991065,9787491,16312485]⟩)))))
   (.node 49230405
    (.node 49136535
     (.node 49028805
      (.node 48965805
       (.leaf ⟨48965805,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,433,1077,1299,1795],[2165,2513,3031,3231,3897,5385,6495,7539,9093,12565,15155,16155,19485,22617,27279,37695,45465,113085,136395,155447,466341,777235,1088129,1399023,2331705,3264387,5440645,6995115,9793161,16321935]⟩)
       (.leaf ⟨49028805,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,491,951,1473,1585,2219],[2455,2853,3437,4419,4755,6657,7365,10311,11095,14265,17185,19971,22095,30933,33285,51555,99855,154665,155647,466941,778235,1089529,1400823,2334705,3268587,5447645,7004115,9805761,16342935]⟩))
      (.node 49077945
       (.leaf ⟨49077945,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,449,1041,1347,1735,2245],[2429,3123,3143,4041,5205,6735,7287,9429,12145,15615,15715,20205,21861,28287,36435,47145,109305,141435,155803,467409,779015,1090621,1402227,2337045,3271863,5453105,7011135,9815589,16359315]⟩)
       (.leaf ⟨49136535,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,401,1167,1203,1945],[2005,2723,2807,3501,3609,5835,6015,8169,8421,13615,14035,17505,18045,24507,25263,40845,42105,122535,126315,155989,467967,779945,1091923,1403901,2339835,3275769,5459615,7019505,9827307,16378845]⟩)))
     (.node 49198905
      (.node 49149765
       (.leaf ⟨49149765,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,463,1011,1389,1685,2315],[2359,3033,3241,4167,5055,6945,7077,9723,11795,15165,16205,20835,21231,29169,35385,48615,106155,145845,156031,468093,780155,1092217,1404279,2340465,3276651,5461085,7021395,9829953,16383255]⟩)
       (.leaf ⟨49198905,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,499,939,1497,1565,2191],[2495,2817,3493,4491,4695,6573,7485,10479,10955,14085,17465,19719,22455,31437,32865,52395,98595,156187,157185,468561,780935,1093309,1405683,2342805,3279927,5466545,7028415,9839781,16399635]⟩))
      (.node 49222845
       (.leaf ⟨49222845,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,509,921,1527,1535,2149],[2545,2763,3563,4581,4605,6447,7635,10689,10745,13815,17815,19341,22905,32067,32235,53445,96705,156263,160335,468789,781315,1093841,1406367,2343945,3281523,5469205,7031835,9844569,16407615]⟩)
       (.leaf ⟨49230405,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,419,1119,1257,1865],[2095,2611,2933,3357,3771,5595,6285,7833,8799,13055,14665,16785,18855,23499,26397,39165,43995,117495,131985,156287,468861,781435,1094009,1406583,2344305,3282027,5470045,7032915,9846081,16410135]⟩))))
    (.node 49360815
     (.node 49276395
      (.node 49259385
       (.leaf ⟨49259385,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,443,1059,1329,1765,2215],[2471,3101,3177,3987,5295,6645,7413,9303,12355,15505,15885,19935,22239,27909,37065,46515,111195,139545,156379,469137,781895,1094653,1407411,2345685,3283959,5473265,7037055,9851877,16419795]⟩)
       (.leaf ⟨49276395,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,503,933,1509,1555,2177],[2515,2799,3521,4527,4665,6531,7545,10563,10885,13995,17605,19593,22635,31689,32655,52815,97965,156433,158445,469299,782165,1095031,1407897,2346495,3285093,5475155,7039485,9855279,16425465]⟩))
      (.node 49343805
       (.leaf ⟨49343805,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,409,1149,1227,1915],[2045,2681,2863,3447,3681,5745,6135,8043,8589,13405,14315,17235,18405,24129,25767,40215,42945,120645,128835,156647,469941,783235,1096529,1409823,2349705,3289587,5482645,7049115,9868761,16447935]⟩)
       (.leaf ⟨49360815,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,449,1047,1347,1745,2245],[2443,3141,3143,4041,5235,6735,7329,9429,12215,15705,15715,20205,21987,28287,36645,47145,109935,141435,156701,470103,783505,1096907,1410309,2350515,3290721,5484535,7051545,9872163,16453605]⟩)))
     (.node 49574385
      (.node 49465395
       (.leaf ⟨49465395,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,421,1119,1263,1865],[2105,2611,2947,3357,3789,5595,6315,7833,8841,13055,14735,16785,18945,23499,26523,39165,44205,117495,132615,157033,471099,785165,1099231,1413297,2355495,3297693,5496155,7066485,9893079,16488465]⟩)
       (.leaf ⟨49574385,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,467,1011,1401,1685,2335],[2359,3033,3269,4203,5055,7005,7077,9807,11795,15165,16345,21015,21231,29421,35385,49035,106155,147105,157379,472137,786895,1101653,1416411,2360685,3304959,5508265,7082055,9914877,16524795]⟩))
      (.node 49593285
       (.leaf ⟨49593285,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,503,939,1509,1565,2191],[2515,2817,3521,4527,4695,6573,7545,10563,10955,14085,17605,19719,22635,31689,32865,52815,98595,157439,158445,472317,787195,1102073,1416951,2361585,3306219,5510365,7084755,9918657,16531095]⟩)
       (.leaf ⟨49644315,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,439,1077,1317,1795],[2195,2513,3073,3231,3951,5385,6585,7539,9219,12565,15365,16155,19755,22617,27657,37695,46095,113085,138285,157601,472803,788005,1103207,1418409,2364015,3309621,5516035,7092045,9928863,16548105]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves608Ok : leaves608.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves640 : Lookup :=
  .node 50383305
   (.node 50056965
    (.node 49926555
     (.node 49827645
      (.node 49825755
       (.leaf ⟨49825755,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,431,1101,1293,1835],[2155,2569,3017,3303,3879,5505,6465,7707,9051,12845,15085,16515,19395,23121,27153,38535,45255,115605,135765,158177,474531,790885,1107239,1423593,2372655,3321717,5536195,7117965,9965151,16608585]⟩)
       (.leaf ⟨49827645,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,499,951,1497,1585,2219],[2495,2853,3493,4491,4755,6657,7485,10479,11095,14265,17465,19971,22455,31437,33285,52395,99855,157185,158183,474549,790915,1107281,1423647,2372745,3321843,5536405,7118235,9965529,16609215]⟩))
      (.node 49864185
       (.leaf ⟨49864185,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,509,933,1527,1555,2177],[2545,2799,3563,4581,4665,6531,7635,10689,10885,13995,17815,19593,22905,32067,32655,53445,97965,158299,160335,474897,791495,1108093,1424691,2374485,3324279,5540465,7123455,9972837,16621395]⟩)
       (.leaf ⟨49926555,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,449,1059,1347,1765,2245],[2471,3143,3177,4041,5295,6735,7413,9429,12355,15715,15885,20205,22239,28287,37065,47145,111195,141435,158497,475491,792485,1109479,1426473,2377455,3328437,5547395,7132365,9985311,16642185]⟩)))
     (.node 49952385
      (.node 49942935
       (.leaf ⟨49942935,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,479,993,1437,1655,2317],[2395,2979,3353,4311,4965,6951,7185,10059,11585,14895,16765,20853,21555,30177,34755,50295,104265,150885,158549,475647,792745,1109843,1426941,2378235,3329529,5549215,7134705,9988587,16647645]⟩)
       (.leaf ⟨49952385,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,457,1041,1371,1735,2285],[2429,3123,3199,4113,5205,6855,7287,9597,12145,15615,15995,20565,21861,28791,36435,47985,109305,143955,158579,475737,792895,1110053,1427211,2378685,3330159,5550265,7136055,9990477,16650795]⟩))
      (.node 50022315
       (.leaf ⟨50022315,1704,[1110],[1,3,5,7,9,15,21,35,45,63,105,315,379,419,1137,1257,1895],[2095,2653,2933,3411,3771,5685,6285,7959,8799,13265,14665,17055,18855,23877,26397,39795,43995,119385,131985,158801,476403,794005,1111607,1429209,2382015,3334821,5558035,7146045,10004463,16674105]⟩)
       (.leaf ⟨50056965,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,433,1101,1299,1835],[2165,2569,3031,3303,3897,5505,6495,7707,9093,12845,15155,16515,19485,23121,27279,38535,45465,115605,136395,158911,476733,794555,1112377,1430199,2383665,3337131,5561885,7150995,10011393,16685655]⟩))))
    (.node 50184855
     (.node 50116815
      (.node 50096655
       (.leaf ⟨50096655,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,443,1077,1329,1795],[2215,2513,3101,3231,3987,5385,6645,7539,9303,12565,15505,16155,19935,22617,27909,37695,46515,113085,139545,159037,477111,795185,1113259,1431333,2385555,3339777,5566295,7156665,10019331,16698885]⟩)
       (.leaf ⟨50116815,1704,[1110],[1,3,5,7,9,15,21,35,45,63,105,315,389,409,1167,1227,1945],[2045,2723,2863,3501,3681,5835,6135,8169,8589,13615,14315,17505,18405,24507,25767,40845,42945,122535,128835,159101,477303,795505,1113707,1431909,2386515,3341121,5568535,7159545,10023363,16705605]⟩))
      (.node 50147055
       (.leaf ⟨50147055,1704,[714,1110],[1,3,5,7,9,15,21,35,45,63,105,315,397,401,1191,1203,1985],[2005,2779,2807,3573,3609,5955,6015,8337,8421,13895,14035,17865,18045,25011,25263,41685,42105,125055,126315,159197,477591,795985,1114379,1432773,2387955,3343137,5571895,7163865,10029411,16715685]⟩)
       (.leaf ⟨50184855,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,509,939,1527,1565,2191],[2545,2817,3563,4581,4695,6573,7635,10689,10955,14085,17815,19719,22905,32067,32865,53445,98595,159317,160335,477951,796585,1115219,1433853,2389755,3345657,5576095,7169265,10036971,16728285]⟩)))
     (.node 50240295
      (.node 50227065
       (.leaf ⟨50227065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,503,951,1509,1585,2219],[2515,2853,3521,4527,4755,6657,7545,10563,11095,14265,17605,19971,22635,31689,33285,52815,99855,158445,159451,478353,797255,1116157,1435059,2391765,3348471,5580785,7175295,10045413,16742355]⟩)
       (.leaf ⟨50240295,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,457,1047,1371,1745,2285],[2443,3141,3199,4113,5235,6855,7329,9597,12215,15705,15995,20565,21987,28791,36645,47985,109935,143955,159493,478479,797465,1116451,1435437,2392395,3349353,5582255,7177185,10048059,16746765]⟩))
      (.node 50261085
       (.leaf ⟨50261085,1704,[1110],[1,3,5,7,9,15,21,35,45,63,105,315,379,421,1137,1263,1895],[2105,2653,2947,3411,3789,5685,6315,7959,8841,13265,14735,17055,18945,23877,26523,39795,44205,119385,132615,159559,478677,797795,1116913,1436031,2393385,3350739,5584565,7180155,10052217,16753695]⟩)
       (.leaf ⟨50383305,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,521,921,1535,1563,2149],[2605,2763,3647,4605,4689,6447,7815,10745,10941,13815,18235,19341,23445,32235,32823,54705,96705,159947,164115,479841,799735,1119629,1439523,2399205,3358887,5598145,7197615,10076661,16794435]⟩)))))
   (.node 50775165
    (.node 50608215
     (.node 50550255
      (.node 50389605
       (.leaf ⟨50389605,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,461,1041,1383,1735,2305],[2429,3123,3227,4149,5205,6915,7287,9681,12145,15615,16135,20745,21861,29043,36435,48405,109305,145215,159967,479901,799835,1119769,1439703,2399505,3359307,5598845,7198515,10077921,16796535]⟩)
       (.leaf ⟨50550255,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,419,1149,1257,1915],[2095,2681,2933,3447,3771,5745,6285,8043,8799,13405,14665,17235,18855,24129,26397,40215,43995,120645,131985,160477,481431,802385,1123339,1444293,2407155,3370017,5616695,7221465,10110051,16850085]⟩))
      (.node 50576715
       (.leaf ⟨50576715,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,523,921,1535,1569,2149],[2615,2763,3661,4605,4707,6447,7845,10745,10983,13815,18305,19341,23535,32235,32949,54915,96705,160561,164745,481683,802805,1123927,1445049,2408415,3371781,5619635,7225245,10115343,16858905]⟩)
       (.leaf ⟨50608215,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,463,1041,1389,1735,2315],[2429,3123,3241,4167,5205,6945,7287,9723,12145,15615,16205,20835,21861,29169,36435,48615,109305,145845,160661,481983,803305,1124627,1445949,2409915,3373881,5623135,7229745,10121643,16869405]⟩)))
     (.node 50680035
      (.node 50640345
       (.leaf ⟨50640345,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,431,1119,1293,1865],[2155,2611,3017,3357,3879,5595,6465,7833,9051,13055,15085,16785,19395,23499,27153,39165,45255,117495,135765,160763,482289,803815,1125341,1446867,2411445,3376023,5626705,7234335,10128069,16880115]⟩)
       (.leaf ⟨50680035,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,461,1047,1383,1745,2305],[2443,3141,3227,4149,5235,6915,7329,9681,12215,15705,16135,20745,21987,29043,36645,48405,109935,145215,160889,482667,804445,1126223,1448001,2413335,3378669,5631115,7240005,10136007,16893345]⟩))
      (.node 50750595
       (.leaf ⟨50750595,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,439,1101,1317,1835],[2195,2569,3073,3303,3951,5505,6585,7707,9219,12845,15365,16515,19755,23121,27657,38535,46095,115605,138285,161113,483339,805565,1127791,1450017,2416695,3383373,5638955,7250085,10150119,16916865]⟩)
       (.leaf ⟨50775165,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,449,1077,1347,1795,2245],[2513,3143,3231,4041,5385,6735,7539,9429,12565,15715,16155,20205,22617,28287,37695,47145,113085,141435,161191,483573,805955,1128337,1450719,2417865,3385011,5641685,7253595,10155033,16925055]⟩))))
    (.node 50826195
     (.node 50791545
      (.node 50777055
       (.leaf ⟨50777055,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,487,993,1461,1655,2317],[2435,2979,3409,4383,4965,6951,7305,10227,11585,14895,17045,20853,21915,30681,34755,51135,104265,153405,161197,483591,805985,1128379,1450773,2417955,3385137,5641895,7253865,10155411,16925685]⟩)
       (.leaf ⟨50791545,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,421,1149,1263,1915],[2105,2681,2947,3447,3789,5745,6315,8043,8841,13405,14735,17235,18945,24129,26523,40215,44205,120645,132615,161243,483729,806215,1128701,1451187,2418645,3386103,5643505,7255935,10158309,16930515]⟩))
      (.node 50816115
       (.leaf ⟨50816115,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,457,1059,1371,1765,2285],[2471,3177,3199,4113,5295,6855,7413,9597,12355,15885,15995,20565,22239,28791,37065,47985,111195,143955,161321,483963,806605,1129247,1451889,2419815,3387741,5646235,7259445,10163223,16938705]⟩)
       (.leaf ⟨50826195,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,509,951,1527,1585,2219],[2545,2853,3563,4581,4755,6657,7635,10689,11095,14265,17815,19971,22905,32067,33285,53445,99855,160335,161353,484059,806765,1129471,1452177,2420295,3388413,5647355,7260885,10165239,16942065]⟩)))
     (.node 50875335
      (.node 50848245
       (.leaf ⟨50848245,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,479,1011,1437,1685,2359],[2395,3033,3353,4311,5055,7077,7185,10059,11795,15165,16765,21231,21555,30177,35385,50295,106155,150885,161423,484269,807115,1129961,1452807,2421345,3389883,5649805,7264035,10169649,16949415]⟩)
       (.leaf ⟨50875335,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,433,1119,1299,1865],[2165,2611,3031,3357,3897,5595,6495,7833,9093,13055,15155,16785,19485,23499,27279,39165,45465,117495,136395,161509,484527,807545,1130563,1453581,2422635,3391689,5652815,7267905,10175067,16958445]⟩))
      (.node 50899905
       (.leaf ⟨50899905,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,463,1047,1389,1745,2315],[2443,3141,3241,4167,5235,6945,7329,9723,12215,15705,16205,20835,21987,29169,36645,48615,109935,145845,161587,484761,807935,1131109,1454283,2423805,3393327,5655545,7271415,10179981,16966635]⟩)
       (.leaf ⟨51039765,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,521,933,1555,1563,2177],[2605,2799,3647,4665,4689,6531,7815,10885,10941,13995,18235,19593,23445,32655,32823,54705,97965,162031,164115,486093,810155,1134217,1458279,2430465,3402651,5671085,7291395,10207953,17013255]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves640Ok : leaves640.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves672 : Lookup :=
  .node 51679845
   (.node 51342165
    (.node 51213015
     (.node 51147495
      (.node 51045435
       (.leaf ⟨51045435,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,467,1041,1401,1735,2335],[2429,3123,3269,4203,5205,7005,7287,9807,12145,15615,16345,21015,21861,29421,36435,49035,109305,147105,162049,486147,810245,1134343,1458441,2430735,3403029,5671715,7292205,10209087,17015145]⟩)
       (.leaf ⟨51147495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,409,1191,1227,1985],[2045,2779,2863,3573,3681,5955,6135,8337,8589,13895,14315,17865,18405,25011,25767,41685,42945,125055,128835,162373,487119,811865,1136611,1461357,2435595,3409833,5683055,7306785,10229499,17049165]⟩))
      (.node 51194115
       (.leaf ⟨51194115,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,491,993,1473,1655,2317],[2455,2979,3437,4419,4965,6951,7365,10311,11585,14895,17185,20853,22095,30933,34755,51555,104265,154665,162521,487563,812605,1137647,1462689,2437815,3412941,5688235,7313445,10238823,17064705]⟩)
       (.leaf ⟨51213015,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,443,1101,1329,1835],[2215,2569,3101,3303,3987,5505,6645,7707,9303,12845,15505,16515,19935,23121,27909,38535,46515,115605,139545,162581,487743,812905,1138067,1463229,2438715,3414201,5690335,7316145,10242603,17071005]⟩)))
     (.node 51260895
      (.node 51235695
       (.leaf ⟨51235695,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,523,933,1555,1569,2177],[2615,2799,3661,4665,4707,6531,7845,10885,10983,13995,18305,19593,23535,32655,32949,54915,97965,162653,164745,487959,813265,1138571,1463877,2439795,3415713,5692855,7319385,10247139,17078565]⟩)
       (.leaf ⟨51260895,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,461,1059,1383,1765,2305],[2471,3177,3227,4149,5295,6915,7413,9681,12355,15885,16135,20745,22239,29043,37065,48405,111195,145215,162733,488199,813665,1139131,1464597,2440995,3417393,5695655,7322985,10252179,17086965]⟩))
      (.node 51339645
       (.leaf ⟨51339645,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,467,1047,1401,1745,2335],[2443,3141,3269,4203,5235,7005,7329,9807,12215,15705,16345,21015,21987,29421,36645,49035,109935,147105,162983,488949,814915,1140881,1466847,2444745,3422643,5704405,7334235,10267929,17113215]⟩)
       (.leaf ⟨51342165,1704,[1122],[1,3,5,7,9,15,21,35,45,63,105,315,389,419,1167,1257,1945],[2095,2723,2933,3501,3771,5835,6285,8169,8799,13615,14665,17505,18855,24507,26397,40845,43995,122535,131985,162991,488973,814955,1140937,1466919,2444865,3422811,5704685,7334595,10268433,17114055]⟩))))
    (.node 51565185
     (.node 51454935
      (.node 51367995
       (.leaf ⟨51367995,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,521,939,1563,1565,2191],[2605,2817,3647,4689,4695,6573,7815,10941,10955,14085,18235,19719,23445,32823,32865,54705,98595,163073,164115,489219,815365,1141511,1467657,2446095,3424533,5707555,7338285,10273599,17122665]⟩)
       (.leaf ⟨51454935,1704,[1122],[1,3,5,7,9,15,21,35,45,63,105,315,379,431,1137,1293,1895],[2155,2653,3017,3411,3879,5685,6465,7959,9051,13265,15085,17055,19395,23877,27153,39795,45255,119385,135765,163349,490047,816745,1143443,1470141,2450235,3430329,5717215,7350705,10290987,17151645]⟩))
      (.node 51483285
       (.leaf ⟨51483285,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,463,1059,1389,1765,2315],[2471,3177,3241,4167,5295,6945,7413,9723,12355,15885,16205,20835,22239,29169,37065,48615,111195,145845,163439,490317,817195,1144073,1470951,2451585,3432219,5720365,7354755,10296657,17161095]⟩)
       (.leaf ⟨51565185,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,523,939,1565,1569,2191],[2615,2817,3661,4695,4707,6573,7845,10955,10983,14085,18305,19719,23535,32865,32949,54915,98595,163699,164745,491097,818495,1145893,1473291,2455485,3437679,5729465,7366455,10313037,17188395]⟩)))
     (.node 51587235
      (.node 51580305
       (.leaf ⟨51580305,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,439,1119,1317,1865],[2195,2611,3073,3357,3951,5595,6585,7833,9219,13055,15365,16785,19755,23499,27657,39165,46095,117495,138285,163747,491241,818735,1146229,1473723,2456205,3438687,5731145,7368615,10316061,17193435]⟩)
       (.leaf ⟨51587235,1704,[1122],[1,3,5,7,9,15,21,35,45,63,105,315,389,421,1167,1263,1945],[2105,2723,2947,3501,3789,5835,6315,8169,8841,13615,14735,17505,18945,24507,26523,40845,44205,122535,132615,163769,491307,818845,1146383,1473921,2456535,3439149,5731915,7369605,10317447,17195745]⟩))
      (.node 51662835
       (.leaf ⟨51662835,1704,[1122],[1,3,5,7,9,15,21,35,45,63,105,315,401,409,1203,1227,2005],[2045,2807,2863,3609,3681,6015,6135,8421,8589,14035,14315,18045,18405,25263,25767,42105,42945,126315,128835,164009,492027,820045,1148063,1476081,2460135,3444189,5740315,7380405,10332567,17220945]⟩)
       (.leaf ⟨51679845,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,457,1077,1371,1795,2285],[2513,3199,3231,4113,5385,6855,7539,9597,12565,15995,16155,20565,22617,28791,37695,47985,113085,143955,164063,492189,820315,1148441,1476567,2460945,3445323,5742205,7382835,10335969,17226615]⟩)))))
   (.node 52050285
    (.node 51928065
     (.node 51697485
      (.node 51693705
       (.leaf ⟨51693705,1704,[1122],[1,3,5,7,9,15,21,35,45,63,105,315,379,433,1137,1299,1895],[2165,2653,3031,3411,3897,5685,6495,7959,9093,13265,15155,17055,19485,23877,27279,39795,45465,119385,136395,164107,492321,820535,1148749,1476963,2461605,3446247,5743745,7384815,10338741,17231235]⟩)
       (.leaf ⟨51697485,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,487,1011,1461,1685,2359],[2435,3033,3409,4383,5055,7077,7305,10227,11795,15165,17045,21231,21915,30681,35385,51135,106155,153405,164119,492357,820595,1148833,1477071,2461785,3446499,5744165,7385355,10339497,17232495]⟩))
      (.node 51906645
       (.leaf ⟨51906645,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,449,1101,1347,1835],[2245,2569,3143,3303,4041,5505,6735,7707,9429,12845,15715,16515,20205,23121,28287,38535,47145,115605,141435,164783,494349,823915,1153481,1483047,2471745,3460443,5767405,7415235,10381329,17302215]⟩)
       (.leaf ⟨51928065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,467,1059,1401,1765,2335],[2471,3177,3269,4203,5295,7005,7413,9807,12355,15885,16345,21015,22239,29421,37065,49035,111195,147105,164851,494553,824255,1153957,1483659,2472765,3461871,5769785,7418295,10385613,17309355]⟩)))
     (.node 52024455
      (.node 51997995
       (.leaf ⟨51997995,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,431,1149,1293,1915],[2155,2681,3017,3447,3879,5745,6465,8043,9051,13405,15085,17235,19395,24129,27153,40215,45255,120645,135765,165073,495219,825365,1155511,1485657,2476095,3466533,5777555,7428285,10399599,17332665]⟩)
       (.leaf ⟨52024455,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,521,951,1563,1585,2219],[2605,2853,3647,4689,4755,6657,7815,10941,11095,14265,18235,19971,23445,32823,33285,54705,99855,164115,165157,495471,825785,1156099,1486413,2477355,3468297,5780495,7432065,10404891,17341485]⟩))
      (.node 52028235
       (.leaf ⟨52028235,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,499,993,1497,1655,2317],[2495,2979,3493,4491,4965,6951,7485,10479,11585,14895,17465,20853,22455,31437,34755,52395,104265,157185,165169,495507,825845,1156183,1486521,2477535,3468549,5780915,7432605,10405647,17342745]⟩)
       (.leaf ⟨52050285,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,443,1119,1329,1865],[2215,2611,3101,3357,3987,5595,6645,7833,9303,13055,15505,16785,19935,23499,27909,39165,46515,117495,139545,165239,495717,826195,1156673,1487151,2478585,3470019,5783365,7435755,10410057,17350095]⟩))))
    (.node 52239285
     (.node 52132185
      (.node 52122105
       (.leaf ⟨52122105,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,491,1011,1473,1685,2359],[2455,3033,3437,4419,5055,7077,7365,10311,11795,15165,17185,21231,22095,30933,35385,51555,106155,154665,165467,496401,827335,1158269,1489203,2482005,3474807,5791345,7446015,10424421,17374035]⟩)
       (.leaf ⟨52132185,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,461,1077,1383,1795,2305],[2513,3227,3231,4149,5385,6915,7539,9681,12565,16135,16155,20745,22617,29043,37695,48405,113085,145215,165499,496497,827495,1158493,1489491,2482485,3475479,5792465,7447455,10426437,17377395]⟩))
      (.node 52224165
       (.leaf ⟨52224165,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,523,951,1569,1585,2219],[2615,2853,3661,4707,4755,6657,7845,10983,11095,14265,18305,19971,23535,32949,33285,54915,99855,164745,165791,497373,828955,1160537,1492119,2486865,3481611,5802685,7460595,10444833,17408055]⟩)
       (.leaf ⟨52239285,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,433,1149,1299,1915],[2165,2681,3031,3447,3897,5745,6495,8043,9093,13405,15155,17235,19485,24129,27279,40215,45465,120645,136395,165839,497517,829195,1160873,1492551,2487585,3482619,5804365,7462755,10447857,17413095]⟩)))
     (.node 52357095
      (.node 52317405
       (.leaf ⟨52317405,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,541,921,1535,1623,2149],[2705,2763,3787,4605,4869,6447,8115,10745,11361,13815,18935,19341,24345,32235,34083,56805,96705,166087,170415,498261,830435,1162609,1494783,2491305,3487827,5813045,7473915,10463481,17439135]⟩)
       (.leaf ⟨52357095,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,479,1041,1437,1735,2395],[2429,3123,3353,4311,5205,7185,7287,10059,12145,15615,16765,21555,21861,30177,36435,50295,109305,150885,166213,498639,831065,1163491,1495917,2493195,3490473,5817455,7479585,10471419,17452365]⟩))
      (.node 52358355
       (.leaf ⟨52358355,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,463,1077,1389,1795,2315],[2513,3231,3241,4167,5385,6945,7539,9723,12565,16155,16205,20835,22617,29169,37695,48615,113085,145845,166217,498651,831085,1163519,1495953,2493255,3490557,5817595,7479765,10471671,17452785]⟩)
       (.leaf ⟨52398045,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,419,1191,1257,1985],[2095,2779,2933,3573,3771,5955,6285,8337,8799,13895,14665,17865,18855,25011,26397,41685,43995,125055,131985,166343,499029,831715,1164401,1497087,2495145,3493203,5822005,7485435,10479609,17466015]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves672Ok : leaves672.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves704 : Lookup :=
  .node 53070885
   (.node 52831485
    (.node 52658865
     (.node 52445295
      (.node 52410015
       (.leaf ⟨52410015,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,439,1137,1317,1895],[2195,2653,3073,3411,3951,5685,6585,7959,9219,13265,15365,17055,19755,23877,27657,39795,46095,119385,138285,166381,499143,831905,1164667,1497429,2495715,3494001,5823335,7487145,10482003,17470005]⟩)
       (.leaf ⟨52445295,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,503,993,1509,1655,2317],[2515,2979,3521,4527,4965,6951,7545,10563,11585,14895,17605,20853,22635,31689,34755,52815,104265,158445,166493,499479,832465,1165451,1498437,2497395,3496353,5827255,7492185,10489059,17481765]⟩))
      (.node 52648155
       (.leaf ⟨52648155,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,421,1191,1263,1985],[2105,2779,2947,3573,3789,5955,6315,8337,8841,13895,14735,17865,18945,25011,26523,41685,44205,125055,132615,167137,501411,835685,1169959,1504233,2507055,3509877,5849795,7521165,10529631,17549385]⟩)
       (.leaf ⟨52658865,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,479,1047,1437,1745,2395],[2443,3141,3353,4311,5235,7185,7329,10059,12215,15705,16765,21555,21987,30177,36645,50295,109935,150885,167171,501513,835855,1170197,1504539,2507565,3510591,5850985,7522695,10531773,17552955]⟩)))
     (.node 52810695
      (.node 52755255
       (.leaf ⟨52755255,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,449,1119,1347,1865],[2245,2611,3143,3357,4041,5595,6735,7833,9429,13055,15715,16785,20205,23499,28287,39165,47145,117495,141435,167477,502431,837385,1172339,1507293,2512155,3517017,5861695,7536465,10551051,17585085]⟩)
       (.leaf ⟨52810695,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,467,1077,1401,1795,2335],[2513,3231,3269,4203,5385,7005,7539,9807,12565,16155,16345,21015,22617,29421,37695,49035,113085,147105,167653,502959,838265,1173571,1508877,2514795,3520713,5867855,7544385,10562139,17603565]⟩))
      (.node 52812585
       (.leaf ⟨52812585,1704,[1134],[1,3,5,7,9,15,21,35,45,63,105,315,389,431,1167,1293,1945],[2155,2723,3017,3501,3879,5835,6465,8169,9051,13615,15085,17505,19395,24507,27153,40845,45255,122535,135765,167659,502977,838295,1173613,1508931,2514885,3520839,5868065,7544655,10562517,17604195]⟩)
       (.leaf ⟨52831485,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,457,1101,1371,1835],[2285,2569,3199,3303,4113,5505,6855,7707,9597,12845,15995,16515,20565,23121,28791,38535,47985,115605,143955,167719,503157,838595,1174033,1509471,2515785,3522099,5870165,7547355,10566297,17610495]⟩))))
    (.node 52963155
     (.node 52897635
      (.node 52887555
       (.leaf ⟨52887555,1704,[1134],[1,3,5,7,9,15,21,35,45,63,105,315,379,443,1137,1329,1895],[2215,2653,3101,3411,3987,5685,6645,7959,9303,13265,15505,17055,19935,23877,27909,39795,46515,119385,139545,167897,503691,839485,1175279,1511073,2518455,3525837,5876395,7555365,10577511,17629185]⟩)
       (.leaf ⟨52897635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,547,921,1535,1641],[2149,2735,2763,3829,4605,4923,6447,8205,10745,11487,13815,19145,19341,24615,32235,34461,57435,96705,167929,172305,503787,839645,1175503,1511361,2518935,3526509,5877515,7556805,10579527,17632545]⟩))
      (.node 52925985
       (.leaf ⟨52925985,1704,[1134],[1,3,5,7,9,15,21,35,45,63,105,315,401,419,1203,1257,2005],[2095,2807,2933,3609,3771,6015,6285,8421,8799,14035,14665,18045,18855,25263,26397,42105,43995,126315,131985,168019,504057,840095,1176133,1512171,2520285,3528399,5880665,7560855,10585197,17641995]⟩)
       (.leaf ⟨52963155,1704,[1134],[1,3,5,7,9,15,21,35,45,63,105,315,383,439,1149,1317,1915],[2195,2681,3073,3447,3951,5745,6585,8043,9219,13405,15365,17235,19755,24129,27657,40215,46095,120645,138285,168137,504411,840685,1176959,1513233,2522055,3530877,5884795,7566165,10592631,17654385]⟩)))
     (.node 52999065
      (.node 52971345
       (.leaf ⟨52971345,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,499,1011,1497,1685,2359],[2495,3033,3493,4491,5055,7077,7485,10479,11795,15165,17465,21231,22455,31437,35385,52395,106155,157185,168163,504489,840815,1177141,1513467,2522445,3531423,5885705,7567335,10594269,17657115]⟩)
       (.leaf ⟨52999065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,541,933,1555,1623],[2177,2705,2799,3787,4665,4869,6531,8115,10885,11361,13995,18935,19593,24345,32655,34083,56805,97965,168251,170415,504753,841255,1177757,1514259,2523765,3533271,5888785,7571295,10599813,17666355]⟩))
      (.node 53057655
       (.leaf ⟨53057655,1704,[1134],[1,3,5,7,9,15,21,35,45,63,105,315,389,433,1167,1299,1945],[2165,2723,3031,3501,3897,5835,6495,8169,9093,13615,15155,17505,19485,24507,27279,40845,45465,122535,136395,168437,505311,842185,1179059,1515933,2526555,3537177,5895295,7579665,10611531,17685885]⟩)
       (.leaf ⟨53070885,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,509,993,1527,1655,2317],[2545,2979,3563,4581,4965,6951,7635,10689,11585,14895,17815,20853,22905,32067,34755,53445,104265,160335,168479,505437,842395,1179353,1516311,2527185,3538059,5896765,7581555,10614177,17690295]⟩)))))
   (.node 53525115
    (.node 53293905
     (.node 53231535
      (.node 53178615
       (.leaf ⟨53178615,1704,[1134],[1,3,5,7,9,15,21,35,45,63,105,315,401,421,1203,1263,2005],[2105,2807,2947,3609,3789,6015,6315,8421,8841,14035,14735,18045,18945,25263,26523,42105,44205,126315,132615,168821,506463,844105,1181747,1519389,2532315,3545241,5908735,7596945,10635723,17726205]⟩)
       (.leaf ⟨53231535,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,487,1041,1461,1735,2429],[2435,3123,3409,4383,5205,7287,7305,10227,12145,15615,17045,21861,21915,30681,36435,51135,109305,153405,168989,506967,844945,1182923,1520901,2534835,3548769,5914615,7604505,10646307,17743845]⟩))
      (.node 53262405
       (.leaf ⟨53262405,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,479,1059,1437,1765,2395],[2471,3177,3353,4311,5295,7185,7413,10059,12355,15885,16765,21555,22239,30177,37065,50295,111195,150885,169087,507261,845435,1183609,1521783,2536305,3550827,5918045,7608915,10652481,17754135]⟩)
       (.leaf ⟨53293905,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,461,1101,1383,1835],[2305,2569,3227,3303,4149,5505,6915,7707,9681,12845,16135,16515,20745,23121,29043,38535,48405,115605,145215,169187,507561,845935,1184309,1522683,2537805,3552927,5921545,7613415,10658781,17764635]⟩)))
     (.node 53395965
      (.node 53339895
       (.leaf ⟨53339895,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,541,939,1565,1623],[2191,2705,2817,3787,4695,4869,6573,8115,10955,11361,14085,18935,19719,24345,32865,34083,56805,98595,169333,170415,507999,846665,1185331,1523997,2539995,3555993,5926655,7619985,10667979,17779965]⟩)
       (.leaf ⟨53395965,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,503,1011,1509,1685,2359],[2515,3033,3521,4527,5055,7077,7545,10563,11795,15165,17605,21231,22635,31689,35385,52815,106155,158445,169511,508533,847555,1186577,1525599,2542665,3559731,5932885,7627995,10679193,17798655]⟩))
      (.node 53445735
       (.leaf ⟨53445735,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,443,1149,1329,1915],[2215,2681,3101,3447,3987,5745,6645,8043,9303,13405,15505,17235,19935,24129,27909,40215,46515,120645,139545,169669,509007,848345,1187683,1527021,2545035,3563049,5938415,7635105,10689147,17815245]⟩)
       (.leaf ⟨53525115,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,463,1101,1389,1835],[2315,2569,3241,3303,4167,5505,6945,7707,9723,12845,16205,16515,20835,23121,29169,38535,48615,115605,145845,169921,509763,849605,1189447,1529289,2548815,3568341,5947235,7646445,10705023,17841705]⟩))))
    (.node 53668755
     (.node 53586855
      (.node 53538345
       (.leaf ⟨53538345,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,487,1047,1461,1745,2435],[2443,3141,3409,4383,5235,7305,7329,10227,12215,15705,17045,21915,21987,30681,36645,51135,109935,153405,169963,509889,849815,1189741,1529667,2549445,3569223,5948705,7648335,10707669,17846115]⟩)
       (.leaf ⟨53586855,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,547,933,1555,1641],[2177,2735,2799,3829,4665,4923,6531,8205,10885,11487,13995,19145,19593,24615,32655,34461,57435,97965,170117,172305,510351,850585,1190819,1531053,2551755,3572457,5954095,7655265,10717371,17862285]⟩))
      (.node 53603865
       (.leaf ⟨53603865,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,449,1137,1347,1895],[2245,2653,3143,3411,4041,5685,6735,7959,9429,13265,15715,17055,20205,23877,28287,39795,47145,119385,141435,170171,510513,850855,1191197,1531539,2552565,3573591,5955985,7657695,10720773,17867955]⟩)
       (.leaf ⟨53668755,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,491,1041,1473,1735,2429],[2455,3123,3437,4419,5205,7287,7365,10311,12145,15615,17185,21861,22095,30933,36435,51555,109305,154665,170377,511131,851885,1192639,1533393,2555655,3577917,5963195,7666965,10733751,17889585]⟩)))
     (.node 53792865
      (.node 53695215
       (.leaf ⟨53695215,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,457,1119,1371,1865],[2285,2611,3199,3357,4113,5595,6855,7833,9597,13055,15995,16785,20565,23499,28791,39165,47985,117495,143955,170461,511383,852305,1193227,1534149,2556915,3579681,5966135,7670745,10739043,17898405]⟩)
       (.leaf ⟨53792865,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,439,1167,1317,1945],[2195,2723,3073,3501,3951,5835,6585,8169,9219,13615,15365,17505,19755,24507,27657,40845,46095,122535,138285,170771,512313,853855,1195397,1536939,2561565,3586191,5976985,7684695,10758573,17930955]⟩))
      (.node 53864685
       (.leaf ⟨53864685,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,557,921,1535,1671],[2149,2763,2785,3899,4605,5013,6447,8355,10745,11697,13815,19341,19495,25065,32235,35091,58485,96705,170999,175455,512997,854995,1196993,1538991,2564985,3590979,5984965,7694955,10772937,17954895]⟩)
       (.leaf ⟨53898705,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,431,1191,1293,1985],[2155,2779,3017,3573,3879,5955,6465,8337,9051,13895,15085,17865,19395,25011,27153,41685,45255,125055,135765,171107,513321,855535,1197749,1539963,2566605,3593247,5988745,7699815,10779741,17966235]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves704Ok : leaves704.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves736 : Lookup :=
  .node 54441765
   (.node 54151965
    (.node 53987535
     (.node 53978085
      (.node 53931465
       (.leaf ⟨53931465,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,547,939,1565,1641],[2191,2735,2817,3829,4695,4923,6573,8205,10955,11487,14085,19145,19719,24615,32865,34461,57435,98595,171211,172305,513633,856055,1198477,1540899,2568165,3595431,5992385,7704495,10786293,17977155]⟩)
       (.leaf ⟨53978085,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,491,1047,1473,1745,2443],[2455,3141,3437,4419,5235,7329,7365,10311,12215,15705,17185,21987,22095,30933,36645,51555,109935,154665,171359,514077,856795,1199513,1542231,2570385,3598539,5997565,7711155,10795617,17992695]⟩))
      (.node 53981865
       (.leaf ⟨53981865,1704,[726],[1,3,5,7,9,15,21,35,45,63,105,315,409,419,1227,1257,2045],[2095,2863,2933,3681,3771,6135,6285,8589,8799,14315,14665,18405,18855,25767,26397,42945,43995,128835,131985,171371,514113,856855,1199597,1542339,2570565,3598791,5997985,7711695,10796373,17993955]⟩)
       (.leaf ⟨53987535,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,467,1101,1401,1835],[2335,2569,3269,3303,4203,5505,7005,7707,9807,12845,16345,16515,21015,23121,29421,38535,49035,115605,147105,171389,514167,856945,1199723,1542501,2570835,3599169,5998615,7712505,10797507,17995845]⟩)))
     (.node 54032895
      (.node 54021555
       (.leaf ⟨54021555,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,541,951,1585,1623],[2219,2705,2853,3787,4755,4869,6657,8115,11095,11361,14265,18935,19971,24345,33285,34083,56805,99855,170415,171497,514491,857485,1200479,1543473,2572455,3601437,6002395,7717365,10804311,18007185]⟩)
       (.leaf ⟨54032895,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,509,1011,1527,1685,2359],[2545,3033,3563,4581,5055,7077,7635,10689,11795,15165,17815,21231,22905,32067,35385,53445,106155,160335,171533,514599,857665,1200731,1543797,2572995,3602193,6003655,7718985,10806579,18010965]⟩))
      (.node 54148815
       (.leaf ⟨54148815,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,433,1191,1299,1985],[2165,2779,3031,3573,3897,5955,6495,8337,9093,13895,15155,17865,19485,25011,27279,41685,45465,125055,136395,171901,515703,859505,1203307,1547109,2578515,3609921,6016535,7735545,10829763,18049605]⟩)
       (.leaf ⟨54151965,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,487,1059,1461,1765,2435],[2471,3177,3409,4383,5295,7305,7413,10227,12355,15885,17045,21915,22239,30681,37065,51135,111195,153405,171911,515733,859555,1203377,1547199,2578665,3610131,6016885,7735995,10830393,18050655]⟩))))
    (.node 54239535
     (.node 54167715
      (.node 54165195
       (.leaf ⟨54165195,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,461,1119,1383,1865],[2305,2611,3227,3357,4149,5595,6915,7833,9681,13055,16135,16785,20745,23499,29043,39165,48405,117495,145215,171953,515859,859765,1203671,1547577,2579295,3611013,6018355,7737885,10833039,18055065]⟩)
       (.leaf ⟨54167715,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,479,1077,1437,1795,2395],[2513,3231,3353,4311,5385,7185,7539,10059,12565,16155,16765,21555,22617,30177,37695,50295,113085,150885,171961,515883,859805,1203727,1547649,2579415,3611181,6018635,7738245,10833543,18055905]⟩))
      (.node 54169605
       (.leaf ⟨54169605,1704,[1146],[1,3,5,7,9,15,21,35,45,63,105,315,383,449,1149,1347,1915],[2245,2681,3143,3447,4041,5745,6735,8043,9429,13405,15715,17235,20205,24129,28287,40215,47145,120645,141435,171967,515901,859835,1203769,1547703,2579505,3611307,6018845,7738515,10833921,18056535]⟩)
       (.leaf ⟨54239535,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,421,1227,1263,2045],[2105,2863,2947,3681,3789,6135,6315,8589,8841,14315,14735,18405,18945,25767,26523,42945,44205,128835,132615,172189,516567,860945,1205323,1549701,2582835,3615969,6026615,7748505,10847907,18079845]⟩)))
     (.node 54322065
      (.node 54283005
       (.leaf ⟨54283005,1704,[1146],[1,3,5,7,9,15,21,35,45,63,105,315,389,443,1167,1329,1945],[2215,2723,3101,3501,3987,5835,6645,8169,9303,13615,15505,17505,19935,24507,27909,40845,46515,122535,139545,172327,516981,861635,1206289,1550943,2584905,3618867,6031445,7754715,10856601,18094335]⟩)
       (.leaf ⟨54322065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,521,993,1563,1655,2317],[2605,2979,3647,4689,4965,6951,7815,10941,11585,14895,18235,20853,23445,32823,34755,54705,104265,164115,172451,517353,862255,1207157,1552059,2586765,3621471,6035785,7760295,10864413,18107355]⟩))
      (.node 54400185
       (.leaf ⟨54400185,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,463,1119,1389,1865],[2315,2611,3241,3357,4167,5595,6945,7833,9723,13055,16205,16785,20835,23499,29169,39165,48615,117495,145845,172699,518097,863495,1208893,1554291,2590485,3626679,6044465,7771455,10880037,18133395]⟩)
       (.leaf ⟨54441765,1704,[1146],[1,3,5,7,9,15,21,35,45,63,105,315,401,431,1203,1293,2005],[2155,2807,3017,3609,3879,6015,6465,8421,9051,14035,15085,18045,19395,25263,27153,42105,45255,126315,135765,172831,518493,864155,1209817,1555479,2592465,3629451,6049085,7777395,10888353,18147255]⟩)))))
   (.node 54694395
    (.node 54558945
     (.node 54530595
      (.node 54444915
       (.leaf ⟨54444915,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,563,921,1535,1689],[2149,2763,2815,3941,4605,5067,6447,8445,10745,11823,13815,19341,19705,25335,32235,35469,59115,96705,172841,177345,518523,864205,1209887,1555569,2592615,3629661,6049435,7777845,10888983,18148305]⟩)
       (.leaf ⟨54530595,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,523,993,1569,1655,2317],[2615,2979,3661,4707,4965,6951,7845,10983,11585,14895,18305,20853,23535,32949,34755,54915,104265,164745,173113,519339,865565,1211791,1558017,2596695,3635373,6058955,7790085,10906119,18176865]⟩))
      (.node 54543195
       (.leaf ⟨54543195,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,499,1041,1497,1735,2429],[2495,3123,3493,4491,5205,7287,7485,10479,12145,15615,17465,21861,22455,31437,36435,52395,109305,157185,173153,519459,865765,1212071,1558377,2597295,3636213,6060355,7791885,10908639,18181065]⟩)
       (.leaf ⟨54558945,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,457,1137,1371,1895],[2285,2653,3199,3411,4113,5685,6855,7959,9597,13265,15995,17055,20565,23877,28791,39795,47985,119385,143955,173203,519609,866015,1212421,1558827,2598045,3637263,6062105,7794135,10911789,18186315]⟩)))
     (.node 54596745
      (.node 54566505
       (.leaf ⟨54566505,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,557,933,1555,1671],[2177,2785,2799,3899,4665,5013,6531,8355,10885,11697,13995,19495,19593,25065,32655,35091,58485,97965,173227,175455,519681,866135,1212589,1559043,2598405,3637767,6062945,7795215,10913301,18188835]⟩)
       (.leaf ⟨54596745,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,491,1059,1473,1765,2455],[2471,3177,3437,4419,5295,7365,7413,10311,12355,15885,17185,22095,22239,30933,37065,51555,111195,154665,173323,519969,866615,1213261,1559907,2599845,3639783,6066305,7799535,10919349,18198915]⟩))
      (.node 54620685
       (.leaf ⟨54620685,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,547,951,1585,1641],[2219,2735,2853,3829,4755,4923,6657,8205,11095,11487,14265,19145,19971,24615,33285,34461,57435,99855,172305,173399,520197,866995,1213793,1560591,2600985,3641379,6068965,7802955,10924137,18206895]⟩)
       (.leaf ⟨54694395,1704,[1146],[1,3,5,7,9,15,21,35,45,63,105,315,401,433,1203,1299,2005],[2165,2807,3031,3609,3897,6015,6495,8421,9093,14035,15155,18045,19485,25263,27279,42105,45465,126315,136395,173633,520899,868165,1215431,1562697,2604495,3646293,6077155,7813485,10938879,18231465]⟩))))
    (.node 54917415
     (.node 54870165
      (.node 54857565
       (.leaf ⟨54857565,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,499,1047,1497,1745,2443],[2495,3141,3493,4491,5235,7329,7485,10479,12215,15705,17465,21987,22455,31437,36645,52395,109935,157185,174151,522453,870755,1219057,1567359,2612265,3657171,6095285,7836795,10971513,18285855]⟩)
       (.leaf ⟨54870165,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,467,1119,1401,1865],[2335,2611,3269,3357,4203,5595,7005,7833,9807,13055,16345,16785,21015,23499,29421,39165,49035,117495,147105,174191,522573,870955,1219337,1567719,2612865,3658011,6096685,7838595,10974033,18290055]⟩))
      (.node 54899145
       (.leaf ⟨54899145,1704,[1146],[1,3,5,7,9,15,21,35,45,63,105,315,397,439,1191,1317,1985],[2195,2779,3073,3573,3951,5955,6585,8337,9219,13895,15365,17865,19755,25011,27657,41685,46095,125055,138285,174283,522849,871415,1219981,1568547,2614245,3659943,6099905,7842735,10979829,18299715]⟩)
       (.leaf ⟨54917415,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,557,939,1565,1671],[2191,2785,2817,3899,4695,5013,6573,8355,10955,11697,14085,19495,19719,25065,32865,35091,58485,98595,174341,175455,523023,871705,1220387,1569069,2615115,3661161,6101935,7845345,10983483,18305805]⟩)))
     (.node 55018215
      (.node 54980415
       (.leaf ⟨54980415,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,503,1041,1509,1735,2429],[2515,3123,3521,4527,5205,7287,7545,10563,12145,15615,17605,21861,22635,31689,36435,52815,109305,158445,174541,523623,872705,1221787,1570869,2618115,3665361,6108935,7854345,10996083,18326805]⟩)
       (.leaf ⟨55018215,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,449,1167,1347,1945],[2245,2723,3143,3501,4041,5835,6735,8169,9429,13615,15715,17505,20205,24507,28287,40845,47145,122535,141435,174661,523983,873305,1222627,1571949,2619915,3667881,6113135,7859745,11003643,18339405]⟩))
      (.node 55025145
       (.leaf ⟨55025145,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,569,921,1535,1707],[2149,2763,2845,3983,4605,5121,6447,8535,10745,11949,13815,19341,19915,25605,32235,35847,59745,96705,174683,179235,524049,873415,1222781,1572147,2620245,3668343,6113905,7860735,11005029,18341715]⟩)
       (.leaf ⟨55036485,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,461,1137,1383,1895],[2305,2653,3227,3411,4149,5685,6915,7959,9681,13265,16135,17055,20745,23877,29043,39795,48405,119385,145215,174719,524157,873595,1223033,1572471,2620785,3669099,6115165,7862355,11007297,18345495]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves736Ok : leaves736.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves768 : Lookup :=
  .node 55565685
   (.node 55374795
    (.node 55218555
     (.node 55134765
      (.node 55072395
       (.leaf ⟨55072395,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,487,1077,1461,1795,2435],[2513,3231,3409,4383,5385,7305,7539,10227,12565,16155,17045,21915,22617,30681,37695,51135,113085,153405,174833,524499,874165,1223831,1573497,2622495,3671493,6119155,7867485,11014479,18357465]⟩)
       (.leaf ⟨55134765,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,457,1149,1371,1915],[2285,2681,3199,3447,4113,5745,6855,8043,9597,13405,15995,17235,20565,24129,28791,40215,47985,120645,143955,175031,525093,875155,1225217,1575279,2625465,3675651,6126085,7876395,11026953,18378255]⟩))
      (.node 55154295
       (.leaf ⟨55154295,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,563,933,1555,1689],[2177,2799,2815,3941,4665,5067,6531,8445,10885,11823,13995,19593,19705,25335,32655,35469,59115,97965,175093,177345,525279,875465,1225651,1575837,2626395,3676953,6128255,7879185,11030859,18384765]⟩)
       (.leaf ⟨55218555,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,571,921,1535,1713],[2149,2763,2855,3997,4605,5139,6447,8565,10745,11991,13815,19341,19985,25695,32235,35973,59955,96705,175297,179865,525891,876485,1227079,1577673,2629455,3681237,6135395,7888365,11043711,18406185]⟩)))
     (.node 55297305
      (.node 55275255
       (.leaf ⟨55275255,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,463,1137,1389,1895],[2315,2653,3241,3411,4167,5685,6945,7959,9723,13265,16205,17055,20835,23877,29169,39795,48615,119385,145845,175477,526431,877385,1228339,1579293,2632155,3685017,6141695,7896465,11055051,18425085]⟩)
       (.leaf ⟨55297305,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,503,1047,1509,1745,2443],[2515,3141,3521,4527,5235,7329,7545,10563,12215,15705,17605,21987,22635,31689,36645,52815,109935,158445,175547,526641,877735,1228829,1579923,2633205,3686487,6144145,7899615,11059461,18432435]⟩))
      (.node 55306755
       (.leaf ⟨55306755,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,521,1011,1563,1685,2359],[2605,3033,3647,4689,5055,7077,7815,10941,11795,15165,18235,21231,23445,32823,35385,54705,106155,164115,175577,526731,877885,1229039,1580193,2633655,3687117,6145195,7900965,11061351,18435585]⟩)
       (.leaf ⟨55374795,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,479,1101,1437,1835],[2395,2569,3303,3353,4311,5505,7185,7707,10059,12845,16515,16765,21555,23121,30177,38535,50295,115605,150885,175793,527379,878965,1230551,1582137,2636895,3691653,6152755,7910685,11074959,18458265]⟩))))
    (.node 55508985
     (.node 55452285
      (.node 55399365
       (.leaf ⟨55399365,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,443,1191,1329,1985],[2215,2779,3101,3573,3987,5955,6645,8337,9303,13895,15505,17865,19935,25011,27909,41685,46515,125055,139545,175871,527613,879355,1231097,1582839,2638065,3693291,6155485,7914195,11079873,18466455]⟩)
       (.leaf ⟨55452285,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,439,1203,1317,2005],[2195,2807,3073,3609,3951,6015,6585,8421,9219,14035,15365,18045,19755,25263,27657,42105,46095,126315,138285,176039,528117,880195,1232273,1584351,2640585,3696819,6161365,7921755,11090457,18484095]⟩))
      (.node 55486305
       (.leaf ⟨55486305,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,499,1059,1497,1765,2471],[2495,3177,3493,4491,5295,7413,7485,10479,12355,15885,17465,22239,22455,31437,37065,52395,111195,157185,176147,528441,880735,1233029,1585323,2642205,3699087,6165145,7926615,11097261,18495435]⟩)
       (.leaf ⟨55508985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,563,939,1565,1689],[2191,2815,2817,3941,4695,5067,6573,8445,10955,11823,14085,19705,19719,25335,32865,35469,59115,98595,176219,177345,528657,881095,1233533,1585971,2643285,3700599,6167665,7929855,11101797,18502995]⟩)))
     (.node 55524735
      (.node 55519065
       (.leaf ⟨55519065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,523,1011,1569,1685,2359],[2615,3033,3661,4707,5055,7077,7845,10983,11795,15165,18305,21231,23535,32949,35385,54915,106155,164745,176251,528753,881255,1233757,1586259,2643765,3701271,6168785,7931295,11103813,18506355]⟩)
       (.leaf ⟨55524735,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,491,1077,1473,1795,2455],[2513,3231,3437,4419,5385,7365,7539,10311,12565,16155,17185,22095,22617,30933,37695,51555,113085,154665,176269,528807,881345,1233883,1586421,2644035,3701649,6169415,7932105,11104947,18508245]⟩))
      (.node 55527885
       (.leaf ⟨55527885,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,431,1227,1293,2045],[2155,2863,3017,3681,3879,6135,6465,8589,9051,14315,15085,18405,19395,25767,27153,42945,45255,128835,135765,176279,528837,881395,1233953,1586511,2644185,3701859,6169765,7932555,11105577,18509295]⟩)
       (.leaf ⟨55565685,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,419,421,1257,1263,2095,2105,2933],[2947,3771,3789,6285,6315,8799,8841,14665,14735,18855,18945,26397,26523,43995,44205,131985,132615,176399,529197,881995,1234793,1587591,2645985,3704379,6173965,7937955,11113137,18521895]⟩)))))
   (.node 55858635
    (.node 55742085
     (.node 55619235
      (.node 55617345
       (.leaf ⟨55617345,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,461,1149,1383,1915],[2305,2681,3227,3447,4149,5745,6915,8043,9681,13405,16135,17235,20745,24129,29043,40215,48405,120645,145215,176563,529689,882815,1235941,1589067,2648445,3707823,6179705,7945335,11123469,18539115]⟩)
       (.leaf ⟨55619235,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,557,951,1585,1671],[2219,2785,2853,3899,4755,5013,6657,8355,11095,11697,14265,19495,19971,25065,33285,35091,58485,99855,175455,176569,529707,882845,1235983,1589121,2648535,3707949,6179915,7945605,11123847,18539745]⟩))
      (.node 55636245
       (.leaf ⟨55636245,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,509,1041,1527,1735,2429],[2545,3123,3563,4581,5205,7287,7635,10689,12145,15615,17815,21861,22905,32067,36435,53445,109305,160335,176623,529869,883115,1236361,1589607,2649345,3709083,6181805,7948035,11127249,18545415]⟩)
       (.leaf ⟨55742085,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,569,933,1555,1707],[2177,2799,2845,3983,4665,5121,6531,8535,10885,11949,13995,19593,19915,25605,32655,35847,59745,97965,176959,179235,530877,884795,1238713,1592631,2654385,3716139,6193565,7963155,11148417,18580695]⟩)))
     (.node 55785555
      (.node 55752795
       (.leaf ⟨55752795,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,467,1137,1401,1895],[2335,2653,3269,3411,4203,5685,7005,7959,9807,13265,16345,17055,21015,23877,29421,39795,49035,119385,147105,176993,530979,884965,1238951,1592937,2654895,3716853,6194755,7964685,11150559,18584265]⟩)
       (.leaf ⟨55785555,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,433,1227,1299,2045],[2165,2863,3031,3681,3897,6135,6495,8589,9093,14315,15155,18405,19485,25767,27279,42945,45465,128835,136395,177097,531291,885485,1239679,1593873,2656455,3719037,6198395,7969365,11157111,18595185]⟩))
      (.node 55798785
       (.leaf ⟨55798785,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,577,921,1535,1731],[2149,2763,2885,4039,4605,5193,6447,8655,10745,12117,13815,19341,20195,25965,32235,36351,60585,96705,177139,181755,531417,885695,1239973,1594251,2657085,3719919,6199865,7971255,11159757,18599595]⟩)
       (.leaf ⟨55858635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,463,1149,1389,1915],[2315,2681,3241,3447,4167,5745,6945,8043,9723,13405,16205,17235,20835,24129,29169,40215,48615,120645,145845,177329,531987,886645,1241303,1595961,2659935,3723909,6206515,7979805,11171727,18619545]⟩))))
    (.node 55957545
     (.node 55938015
      (.node 55931085
       (.leaf ⟨55931085,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,503,1059,1509,1765,2471],[2515,3177,3521,4527,5295,7413,7545,10563,12355,15885,17605,22239,22635,31689,37065,52815,111195,158445,177559,532677,887795,1242913,1598031,2663385,3728739,6214565,7990155,11186217,18643695]⟩)
       (.leaf ⟨55938015,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,571,933,1555,1713],[2177,2799,2855,3997,4665,5139,6531,8565,10885,11991,13995,19593,19985,25695,32655,35973,59955,97965,177581,179865,532743,887905,1243067,1598229,2663715,3729201,6215335,7991145,11187603,18646005]⟩))
      (.node 55956915
       (.leaf ⟨55956915,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,509,1047,1527,1745,2443],[2545,3141,3563,4581,5235,7329,7635,10689,12215,15705,17815,21987,22905,32067,36645,53445,109935,160335,177641,532923,888205,1243487,1598769,2664615,3730461,6217435,7993845,11191383,18652305]⟩)
       (.leaf ⟨55957545,1704,[1158],[1,3,5,7,9,15,21,35,45,63,105,315,401,443,1203,1329,2005],[2215,2807,3101,3609,3987,6015,6645,8421,9303,14035,15505,18045,19935,25263,27909,42105,46515,126315,139545,177643,532929,888215,1243501,1598787,2664645,3730503,6217505,7993935,11191509,18652515]⟩)))
     (.node 56100555
      (.node 55998495
       (.leaf ⟨55998495,1704,[1158],[1,3,5,7,9,15,21,35,45,63,105,315,389,457,1167,1371,1945],[2285,2723,3199,3501,4113,5835,6855,8169,9597,13615,15995,17505,20565,24507,28791,40845,47985,122535,143955,177773,533319,888865,1244411,1599957,2666595,3733233,6222055,7999785,11199699,18666165]⟩)
       (.leaf ⟨56100555,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,569,939,1565,1707],[2191,2817,2845,3983,4695,5121,6573,8535,10955,11949,14085,19719,19915,25605,32865,35847,59745,98595,178097,179235,534291,890485,1246679,1602873,2671455,3740037,6233395,8014365,11220111,18700185]⟩))
      (.node 56149695
       (.leaf ⟨56149695,1704,[1158],[1,3,5,7,9,15,21,35,45,63,105,315,397,449,1191,1347,1985],[2245,2779,3143,3573,4041,5955,6735,8337,9429,13895,15715,17865,20205,25011,28287,41685,47145,125055,141435,178253,534759,891265,1247771,1604277,2673795,3743313,6238855,8021385,11229939,18716565]⟩)
       (.leaf ⟨56218365,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,563,951,1585,1689],[2219,2815,2853,3941,4755,5067,6657,8445,11095,11823,14265,19705,19971,25335,33285,35469,59115,99855,177345,178471,535413,892355,1249297,1606239,2677065,3747891,6246485,8031195,11243673,18739455]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves768Ok : leaves768.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves800 : Lookup :=
  .node 56881755
   (.node 56525805
    (.node 56341215
     (.node 56297745
      (.node 56280105
       (.leaf ⟨56280105,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,479,1119,1437,1865],[2395,2611,3353,3357,4311,5595,7185,7833,10059,13055,16765,16785,21555,23499,30177,39165,50295,117495,150885,178667,536001,893335,1250669,1608003,2680005,3752007,6253345,8040015,11256021,18760035]⟩)
       (.leaf ⟨56297745,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,571,939,1565,1713],[2191,2817,2855,3997,4695,5139,6573,8565,10955,11991,14085,19719,19985,25695,32865,35973,59955,98595,178723,179865,536169,893615,1251061,1608507,2680845,3753183,6255305,8042535,11259549,18765915]⟩))
      (.node 56299635
       (.leaf ⟨56299635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,487,1101,1461,1835],[2435,2569,3303,3409,4383,5505,7305,7707,10227,12845,16515,17045,21915,23121,30681,38535,51135,115605,153405,178729,536187,893645,1251103,1608561,2680935,3753309,6255515,8042805,11259927,18766545]⟩)
       (.leaf ⟨56341215,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,467,1149,1401,1915],[2335,2681,3269,3447,4203,5745,7005,8043,9807,13405,16345,17235,21015,24129,29421,40215,49035,120645,147105,178861,536583,894305,1252027,1609749,2682915,3756081,6260135,8048745,11268243,18780405]⟩)))
     (.node 56429415
      (.node 56407365
       (.leaf ⟨56407365,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,541,993,1623,1655],[2317,2705,2979,3787,4869,4965,6951,8115,11361,11585,14895,18935,20853,24345,34083,34755,56805,104265,170415,179071,537213,895355,1253497,1611639,2686065,3760491,6267485,8058195,11281473,18802455]⟩)
       (.leaf ⟨56429415,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,499,1077,1497,1795,2495],[2513,3231,3493,4491,5385,7485,7539,10479,12565,16155,17465,22455,22617,31437,37695,52395,113085,157185,179141,537423,895705,1253987,1612269,2687115,3761961,6269935,8061345,11285883,18809805]⟩))
      (.node 56488635
       (.leaf ⟨56488635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,461,1167,1383,1945],[2305,2723,3227,3501,4149,5835,6915,8169,9681,13615,16135,17505,20745,24507,29043,40845,48405,122535,145215,179329,537987,896645,1255303,1613961,2689935,3765909,6276515,8069805,11297727,18829545]⟩)
       (.leaf ⟨56525805,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,577,933,1555,1731],[2177,2799,2885,4039,4665,5193,6531,8655,10885,12117,13995,19593,20195,25965,32655,36351,60585,97965,179447,181755,538341,897235,1256129,1615023,2691705,3768387,6280645,8075115,11305161,18841935]⟩))))
    (.node 56733705
     (.node 56598255
      (.node 56558565
       (.leaf ⟨56558565,1704,[1158],[1,3,5,7,9,15,21,35,45,63,105,315,409,439,1227,1317,2045],[2195,2863,3073,3681,3951,6135,6585,8589,9219,14315,15365,18405,19755,25767,27657,42945,46095,128835,138285,179551,538653,897755,1256857,1615959,2693265,3770571,6284285,8079795,11311713,18852855]⟩)
       (.leaf ⟨56598255,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,509,1059,1527,1765,2471],[2545,3177,3563,4581,5295,7413,7635,10689,12355,15885,17815,22239,22905,32067,37065,53445,111195,160335,179677,539031,898385,1257739,1617093,2695155,3773217,6288695,8085465,11319651,18866085]⟩))
      (.node 56715435
       (.leaf ⟨56715435,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,449,1203,1347,2005],[2245,2807,3143,3609,4041,6015,6735,8421,9429,14035,15715,18045,20205,25263,28287,42105,47145,126315,141435,180049,540147,900245,1260343,1620441,2700735,3781029,6301715,8102205,11343087,18905145]⟩)
       (.leaf ⟨56733705,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,463,1167,1389,1945],[2315,2723,3241,3501,4167,5835,6945,8169,9723,13615,16205,17505,20835,24507,29169,40845,48615,122535,145845,180107,540321,900535,1260749,1620963,2701605,3782247,6303745,8104815,11346741,18911235]⟩)))
     (.node 56765835
      (.node 56762055
       (.leaf ⟨56762055,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,491,1101,1473,1835],[2455,2569,3303,3437,4419,5505,7365,7707,10311,12845,16515,17185,22095,23121,30933,38535,51555,115605,154665,180197,540591,900985,1261379,1621773,2702955,3784137,6306895,8108865,11352411,18920685]⟩)
       (.leaf ⟨56765835,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,587,921,1535,1761],[2149,2763,2935,4109,4605,5283,6447,8805,10745,12327,13815,19341,20545,26415,32235,36981,61635,96705,180209,184905,540627,901045,1261463,1621881,2703135,3784389,6307315,8109405,11353167,18921945]⟩))
      (.node 56817495
       (.leaf ⟨56817495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,569,951,1585,1707],[2219,2845,2853,3983,4755,5121,6657,8535,11095,11949,14265,19915,19971,25605,33285,35847,59745,99855,179235,180373,541119,901865,1262611,1623357,2705595,3787833,6313055,8116785,11363499,18939165]⟩)
       (.leaf ⟨56881755,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,503,1077,1509,1795,2513],[2515,3231,3521,4527,5385,7539,7545,10563,12565,16155,17605,22617,22635,31689,37695,52815,113085,158445,180577,541731,902885,1264039,1625193,2708655,3792117,6320195,8125965,11376351,18960585]⟩)))))
   (.node 57150135
    (.node 57017205
     (.node 56889315
      (.node 56885535
       (.leaf ⟨56885535,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,419,431,1257,1293,2095],[2155,2933,3017,3771,3879,6285,6465,8799,9051,14665,15085,18855,19395,26397,27153,43995,45255,131985,135765,180589,541767,902945,1264123,1625301,2708835,3792369,6320615,8126505,11377107,18961845]⟩)
       (.leaf ⟨56889315,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,577,939,1565,1731],[2191,2817,2885,4039,4695,5193,6573,8655,10955,12117,14085,19719,20195,25965,32865,36351,60585,98595,180601,181755,541803,903005,1264207,1625409,2709015,3792621,6321035,8127045,11377863,18963105]⟩))
      (.node 56947905
       (.leaf ⟨56947905,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,521,1041,1563,1735,2429],[2605,3123,3647,4689,5205,7287,7815,10941,12145,15615,18235,21861,23445,32823,36435,54705,109305,164115,180787,542361,903935,1265509,1627083,2711805,3796527,6327545,8135415,11389581,18982635]⟩)
       (.leaf ⟨57017205,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,571,951,1585,1713],[2219,2853,2855,3997,4755,5139,6657,8565,11095,11991,14265,19971,19985,25695,33285,35973,59955,99855,179865,181007,543021,905035,1267049,1629063,2715105,3801147,6335245,8145315,11403441,19005735]⟩)))
     (.node 57073905
      (.node 57032955
       (.leaf ⟨57032955,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,547,993,1641,1655],[2317,2735,2979,3829,4923,4965,6951,8205,11487,11585,14895,19145,20853,24615,34461,34755,57435,104265,172305,181057,543171,905285,1267399,1629513,2715855,3802197,6336995,8147565,11406591,19010985]⟩)
       (.leaf ⟨57073905,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,443,1227,1329,2045],[2215,2863,3101,3681,3987,6135,6645,8589,9303,14315,15505,18405,19935,25767,27909,42945,46515,128835,139545,181187,543561,905935,1268309,1630683,2717805,3804927,6341545,8153415,11414781,19024635]⟩))
      (.node 57149505
       (.leaf ⟨57149505,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,419,433,1257,1299,2095],[2165,2933,3031,3771,3897,6285,6495,8799,9093,14665,15155,18855,19485,26397,27279,43995,45465,131985,136395,181427,544281,907135,1269989,1632843,2721405,3809967,6349945,8164215,11429901,19049835]⟩)
       (.leaf ⟨57150135,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,457,1191,1371,1985],[2285,2779,3199,3573,4113,5955,6855,8337,9597,13895,15995,17865,20565,25011,28791,41685,47985,125055,143955,181429,544287,907145,1270003,1632861,2721435,3810009,6350015,8164305,11430027,19050045]⟩))))
    (.node 57220065
     (.node 57166515
      (.node 57157065
       (.leaf ⟨57157065,1704,[738],[1,3,5,7,9,15,21,35,45,63,105,315,421,431,1263,1293,2105],[2155,2947,3017,3789,3879,6315,6465,8841,9051,14735,15085,18945,19395,26523,27153,44205,45255,132615,135765,181451,544353,907255,1270157,1633059,2721765,3810471,6350785,8165295,11431413,19052355]⟩)
       (.leaf ⟨57166515,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,523,1041,1569,1735],[2429,2615,3123,3661,4707,5205,7287,7845,10983,12145,15615,18305,21861,23535,32949,36435,54915,109305,164745,181481,544443,907405,1270367,1633329,2722215,3811101,6351835,8166645,11433303,19055505]⟩))
      (.node 57185415
       (.leaf ⟨57185415,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,479,1137,1437,1895],[2395,2653,3353,3411,4311,5685,7185,7959,10059,13265,16765,17055,21555,23877,30177,39795,50295,119385,150885,181541,544623,907705,1270787,1633869,2723115,3812361,6353935,8169345,11437083,19061805]⟩)
       (.leaf ⟨57220065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,487,1119,1461,1865],[2435,2611,3357,3409,4383,5595,7305,7833,10227,13055,16785,17045,21915,23499,30681,39165,51135,117495,153405,181651,544953,908255,1271557,1634859,2724765,3814671,6357785,8174295,11444013,19073355]⟩)))
     (.node 57276135
      (.node 57223845
       (.leaf ⟨57223845,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,467,1167,1401,1945],[2335,2723,3269,3501,4203,5835,7005,8169,9807,13615,16345,17505,21015,24507,29421,40845,49035,122535,147105,181663,544989,908315,1271641,1634967,2724945,3814923,6358205,8174835,11444769,19074615]⟩)
       (.leaf ⟨57276135,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,521,1047,1563,1745,2443],[2605,3141,3647,4689,5235,7329,7815,10941,12215,15705,18235,21987,23445,32823,36645,54705,109935,164115,181829,545487,909145,1272803,1636461,2727435,3818409,6364015,8182305,11455227,19092045]⟩))
      (.node 57346065
       (.leaf ⟨57346065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,593,921,1535,1779],[2149,2763,2965,4151,4605,5337,6447,8895,10745,12453,13815,19341,20755,26685,32235,37359,62265,96705,182051,186795,546153,910255,1274357,1638459,2730765,3823071,6371785,8192295,11469213,19115355]⟩)
       (.leaf ⟨57422295,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,421,433,1263,1299,2105],[2165,2947,3031,3789,3897,6315,6495,8841,9093,14735,15155,18945,19485,26523,27279,44205,45465,132615,136395,182293,546879,911465,1276051,1640637,2734395,3828153,6380255,8203185,11484459,19140765]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves800Ok : leaves800.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves832 : Lookup :=
  .node 57941415
   (.node 57690045
    (.node 57560265
     (.node 57496005
      (.node 57429855
       (.leaf ⟨57429855,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,541,1011,1623,1685],[2359,2705,3033,3787,4869,5055,7077,8115,11361,11795,15165,18935,21231,24345,34083,35385,56805,106155,170415,182317,546951,911585,1276219,1640853,2734755,3828657,6381095,8204265,11485971,19143285]⟩)
       (.leaf ⟨57496005,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,523,1047,1569,1745],[2443,2615,3141,3661,4707,5235,7329,7845,10983,12215,15705,18305,21987,23535,32949,36645,54915,109935,164745,182527,547581,912635,1277689,1642743,2737905,3833067,6388445,8213715,11499201,19165335]⟩))
      (.node 57505455
       (.leaf ⟨57505455,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,587,933,1555,1761],[2177,2799,2935,4109,4665,5283,6531,8805,10885,12327,13995,19593,20545,26415,32655,36981,61635,97965,182557,184905,547671,912785,1277899,1643013,2738355,3833697,6389495,8215065,11501091,19168485]⟩)
       (.leaf ⟨57560265,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,509,1077,1527,1795,2513],[2545,3231,3563,4581,5385,7539,7635,10689,12565,16155,17815,22617,22905,32067,37695,53445,113085,160335,182731,548193,913655,1279117,1644579,2740965,3837351,6395585,8222895,11512053,19186755]⟩)))
     (.node 57650355
      (.node 57616335
       (.leaf ⟨57616335,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,577,951,1585,1731],[2219,2853,2885,4039,4755,5193,6657,8655,11095,12117,14265,19971,20195,25965,33285,36351,60585,99855,181755,182909,548727,914545,1280363,1646181,2743635,3841089,6401815,8230905,11523267,19205445]⟩)
       (.leaf ⟨57650355,1704,[1170],[1,3,5,7,9,15,21,35,45,63,105,315,397,461,1191,1383,1985],[2305,2779,3227,3573,4149,5955,6915,8337,9681,13895,16135,17865,20745,25011,29043,41685,48405,125055,145215,183017,549051,915085,1281119,1647153,2745255,3843357,6405595,8235765,11530071,19216785]⟩))
      (.node 57686895
       (.leaf ⟨57686895,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,499,1101,1497,1835],[2495,2569,3303,3493,4491,5505,7485,7707,10479,12845,16515,17465,22455,23121,31437,38535,52395,115605,157185,183133,549399,915665,1281931,1648197,2746995,3845793,6409655,8240985,11537379,19228965]⟩)
       (.leaf ⟨57690045,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,491,1119,1473,1865],[2455,2611,3357,3437,4419,5595,7365,7833,10311,13055,16785,17185,22095,23499,30933,39165,51555,117495,154665,183143,549429,915715,1282001,1648287,2747145,3846003,6410005,8241435,11538009,19230015]⟩))))
    (.node 57875265
     (.node 57788955
      (.node 57725955
       (.leaf ⟨57725955,1704,[1170],[1,3,5,7,9,15,21,35,45,63,105,315,401,457,1203,1371,2005],[2285,2807,3199,3609,4113,6015,6855,8421,9597,14035,15995,18045,20565,25263,28791,42105,47985,126315,143955,183257,549771,916285,1282799,1649313,2748855,3848397,6413995,8246565,11545191,19241985]⟩)
       (.leaf ⟨57788955,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,479,1149,1437,1915],[2395,2681,3353,3447,4311,5745,7185,8043,10059,13405,16765,17235,21555,24129,30177,40215,50295,120645,150885,183457,550371,917285,1284199,1651113,2751855,3852597,6420995,8255565,11557791,19262985]⟩))
      (.node 57846915
       (.leaf ⟨57846915,1704,[1170],[1,3,5,7,9,15,21,35,45,63,105,315,409,449,1227,1347,2045],[2245,2863,3143,3681,4041,6135,6735,8589,9429,14315,15715,18405,20205,25767,28287,42945,47145,128835,141435,183641,550923,918205,1285487,1652769,2754615,3856461,6427435,8263845,11569383,19282305]⟩)
       (.leaf ⟨57875265,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,587,939,1565,1761],[2191,2817,2935,4109,4695,5283,6573,8805,10955,12327,14085,19719,20545,26415,32865,36981,61635,98595,183731,184905,551193,918655,1286117,1653579,2755965,3858351,6430585,8267895,11575053,19291755]⟩)))
     (.node 57926295
      (.node 57900465
       (.leaf ⟨57900465,1704,[1170],[1,3,5,7,9,15,21,35,45,63,105,315,397,463,1191,1389,1985],[2315,2779,3241,3573,4167,5955,6945,8337,9723,13895,16205,17865,20835,25011,29169,41685,48615,125055,145845,183811,551433,919055,1286677,1654299,2757165,3860031,6433385,8271495,11580093,19300155]⟩)
       (.leaf ⟨57926295,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,599,921,1535,1797],[2149,2763,2995,4193,4605,5391,6447,8985,10745,12579,13815,19341,20965,26955,32235,37737,62895,96705,183893,188685,551679,919465,1287251,1655037,2758395,3861753,6436255,8275185,11585259,19308765]⟩))
      (.node 57932595
       (.leaf ⟨57932595,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,521,1059,1563,1765],[2471,2605,3177,3647,4689,5295,7413,7815,10941,12355,15885,18235,22239,23445,32823,37065,54705,111195,164115,183913,551739,919565,1287391,1655217,2758695,3862173,6436955,8276085,11586519,19310865]⟩)
       (.leaf ⟨57941415,1704,[1170],[1,3,5,7,9,15,21,35,45,63,105,315,419,439,1257,1317,2095],[2195,2933,3073,3771,3951,6285,6585,8799,9219,14665,15365,18855,19755,26397,27657,43995,46095,131985,138285,183941,551823,919705,1287587,1655469,2759115,3862761,6437935,8277345,11588283,19313805]⟩)))))
   (.node 58217985
    (.node 58119705
     (.node 58075605
      (.node 58066785
       (.leaf ⟨58066785,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,547,1011,1641,1685],[2359,2735,3033,3829,4923,5055,7077,8205,11487,11795,15165,19145,21231,24615,34461,35385,57435,106155,172305,184339,553017,921695,1290373,1659051,2765085,3871119,6451865,8295255,11613357,19355595]⟩)
       (.leaf ⟨58075605,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,557,993,1655,1671],[2317,2785,2979,3899,4965,5013,6951,8355,11585,11697,14895,19495,20853,25065,34755,35091,58485,104265,175455,184367,553101,921835,1290569,1659303,2765505,3871707,6452845,8296515,11615121,19358535]⟩))
      (.node 58093245
       (.leaf ⟨58093245,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,593,933,1555,1779],[2177,2799,2965,4151,4665,5337,6531,8895,10885,12453,13995,19593,20755,26685,32655,37359,62265,97965,184423,186795,553269,922115,1290961,1659807,2766345,3872883,6454805,8299035,11618649,19364415]⟩)
       (.leaf ⟨58119705,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,601,921,1535,1803],[2149,2763,3005,4207,4605,5409,6447,9015,10745,12621,13815,19341,21035,27045,32235,37863,63105,96705,184507,189315,553521,922535,1291549,1660563,2767605,3874647,6457745,8302815,11623941,19373235]⟩)))
     (.node 58149315
      (.node 58140495
       (.leaf ⟨58140495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,487,1137,1461,1895],[2435,2653,3409,3411,4383,5685,7305,7959,10227,13265,17045,17055,21915,23877,30681,39795,51135,119385,153405,184573,553719,922865,1292011,1661157,2768595,3876033,6460055,8305785,11628099,19380165]⟩)
       (.leaf ⟨58149315,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,503,1101,1509,1835],[2515,2569,3303,3521,4527,5505,7545,7707,10563,12845,16515,17605,22635,23121,31689,38535,52815,115605,158445,184601,553803,923005,1292207,1661409,2769015,3876621,6461035,8307045,11629863,19383105]⟩))
      (.node 58154985
       (.leaf ⟨58154985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,523,1059,1569,1765],[2471,2615,3177,3661,4707,5295,7413,7845,10983,12355,15885,18305,22239,23535,32949,37065,54915,111195,164745,184619,553857,923095,1292333,1661571,2769285,3876999,6461665,8307855,11630997,19384995]⟩)
       (.leaf ⟨58217985,1704,[1170],[1,3,5,7,9,15,21,35,45,63,105,315,421,439,1263,1317,2105],[2195,2947,3073,3789,3951,6315,6585,8841,9219,14735,15365,18945,19755,26523,27657,44205,46095,132615,138285,184819,554457,924095,1293733,1663371,2772285,3881199,6468665,8316855,11643597,19405995]⟩))))
    (.node 58469355
     (.node 58400685
      (.node 58231215
       (.leaf ⟨58231215,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,461,1203,1383,2005],[2305,2807,3227,3609,4149,6015,6915,8421,9681,14035,16135,18045,20745,25263,29043,42105,48405,126315,145215,184861,554583,924305,1294027,1663749,2772915,3882081,6470135,8318745,11646243,19410405]⟩)
       (.leaf ⟨58400685,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,467,1191,1401,1985],[2335,2779,3269,3573,4203,5955,7005,8337,9807,13895,16345,17865,21015,25011,29421,41685,49035,125055,147105,185399,556197,926995,1297793,1668591,2780985,3893379,6488965,8342955,11680137,19466895]⟩))
      (.node 58466835
       (.leaf ⟨58466835,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,593,939,1565,1779],[2191,2817,2965,4151,4695,5337,6573,8895,10955,12453,14085,19719,20755,26685,32865,37359,62265,98595,185609,186795,556827,928045,1299263,1670481,2784135,3897789,6496315,8352405,11693367,19488945]⟩)
       (.leaf ⟨58469355,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,419,443,1257,1329,2095],[2215,2933,3101,3771,3987,6285,6645,8799,9303,14665,15505,18855,19935,26397,27909,43995,46515,131985,139545,185617,556851,928085,1299319,1670553,2784255,3897957,6496595,8352765,11693871,19489785]⟩)))
     (.node 58614885
      (.node 58483845
       (.leaf ⟨58483845,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,463,1203,1389,2005],[2315,2807,3241,3609,4167,6015,6945,8421,9723,14035,16205,18045,20835,25263,29169,42105,48615,126315,145845,185663,556989,928315,1299641,1670967,2784945,3898923,6498205,8354835,11696769,19494615]⟩)
       (.leaf ⟨58614885,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,587,951,1585,1761],[2219,2853,2935,4109,4755,5283,6657,8805,11095,12327,14265,19971,20545,26415,33285,36981,61635,99855,184905,186079,558237,930395,1302553,1674711,2791185,3907659,6512765,8373555,11722977,19538295]⟩))
      (.node 58618035
       (.leaf ⟨58618035,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,491,1137,1473,1895],[2455,2653,3411,3437,4419,5685,7365,7959,10311,13265,17055,17185,22095,23877,30933,39795,51555,119385,154665,186089,558267,930445,1302623,1674801,2791335,3907869,6513115,8374005,11723607,19539345]⟩)
       (.leaf ⟨58630005,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,499,1119,1497,1865],[2495,2611,3357,3493,4491,5595,7485,7833,10479,13055,16785,17465,22455,23499,31437,39165,52395,117495,157185,186127,558381,930635,1302889,1675143,2791905,3908667,6514445,8375715,11726001,19543335]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves832Ok : leaves832.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves864 : Lookup :=
  .node 59134005
   (.node 58842945
    (.node 58701195
     (.node 58694265
      (.node 58681035
       (.leaf ⟨58681035,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,599,933,1555,1797],[2177,2799,2995,4193,4665,5391,6531,8985,10885,12579,13995,19593,20965,26955,32655,37737,62895,97965,186289,188685,558867,931445,1304023,1676601,2794335,3912069,6520115,8383005,11736207,19560345]⟩)
       (.leaf ⟨58694265,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,479,1167,1437,1945],[2395,2723,3353,3501,4311,5835,7185,8169,10059,13615,16765,17505,21555,24507,30177,40845,50295,122535,150885,186331,558993,931655,1304317,1676979,2794965,3912951,6521585,8384895,11738853,19564755]⟩))
      (.node 58699935
       (.leaf ⟨58699935,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,607,921,1535,1821],[2149,2763,3035,4249,4605,5463,6447,9105,10745,12747,13815,19341,21245,27315,32235,38241,63735,96705,186349,191205,559047,931745,1304443,1677141,2795235,3913329,6522215,8385705,11739987,19566645]⟩)
       (.leaf ⟨58701195,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,563,993,1655,1689],[2317,2815,2979,3941,4965,5067,6951,8445,11585,11823,14895,19705,20853,25335,34755,35469,59115,104265,177345,186353,559059,931765,1304471,1677177,2795295,3913413,6522355,8385885,11740239,19567065]⟩)))
     (.node 58754115
      (.node 58748445
       (.leaf ⟨58748445,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,421,443,1263,1329,2105],[2215,2947,3101,3789,3987,6315,6645,8841,9303,14735,15505,18945,19935,26523,27909,44205,46515,132615,139545,186503,559509,932515,1305521,1678527,2797545,3916563,6527605,8392635,11749689,19582815]⟩)
       (.leaf ⟨58754115,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,487,1149,1461,1915],[2435,2681,3409,3447,4383,5745,7305,8043,10227,13405,17045,17235,21915,24129,30681,40215,51135,120645,153405,186521,559563,932605,1305647,1678689,2797815,3916941,6528235,8393445,11750823,19584705]⟩))
      (.node 58786245
       (.leaf ⟨58786245,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,431,433,1293,1299,2155,2165,3017],[3031,3879,3897,6465,6495,9051,9093,15085,15155,19395,19485,27153,27279,45255,45465,135765,136395,186623,559869,933115,1306361,1679607,2799345,3919083,6531805,8398035,11757249,19595415]⟩)
       (.leaf ⟨58842945,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,509,1101,1527,1835],[2545,2569,3303,3563,4581,5505,7635,7707,10689,12845,16515,17815,22905,23121,32067,38535,53445,115605,160335,186803,560409,934015,1307621,1681227,2802045,3922863,6538105,8406135,11768589,19614315]⟩))))
    (.node 58989105
     (.node 58877595
      (.node 58876965
       (.leaf ⟨58876965,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,601,933,1555,1803],[2177,2799,3005,4207,4665,5409,6531,9015,10885,12621,13995,19593,21035,27045,32655,37863,63105,97965,186911,189315,560733,934555,1308377,1682199,2803665,3925131,6541885,8410995,11775393,19625655]⟩)
       (.leaf ⟨58877595,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,457,1227,1371,2045],[2285,2863,3199,3681,4113,6135,6855,8589,9597,14315,15995,18405,20565,25767,28791,42945,47985,128835,143955,186913,560739,934565,1308391,1682217,2803695,3925173,6541955,8411085,11775519,19625865]⟩))
      (.node 58917285
       (.leaf ⟨58917285,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,521,1077,1563,1795],[2513,2605,3231,3647,4689,5385,7539,7815,10941,12565,16155,18235,22617,23445,32823,37695,54705,113085,164115,187039,561117,935195,1309273,1683351,2805585,3927819,6546365,8416755,11783457,19639095]⟩)
       (.leaf ⟨58989105,1704,[1182],[1,3,5,7,9,15,21,35,45,63,105,315,401,467,1203,1401,2005],[2335,2807,3269,3609,4203,6015,7005,8421,9807,14035,16345,18045,21015,25263,29421,42105,49035,126315,147105,187267,561801,936335,1310869,1685403,2809005,3932607,6554345,8427015,11797821,19663035]⟩)))
     (.node 59099985
      (.node 59058405
       (.leaf ⟨59058405,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,599,939,1565,1797],[2191,2817,2995,4193,4695,5391,6573,8985,10955,12579,14085,19719,20965,26955,32865,37737,62895,98595,187487,188685,562461,937435,1312409,1687383,2812305,3937227,6562045,8436915,11811681,19686135]⟩)
       (.leaf ⟨59099985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,503,1119,1509,1865],[2515,2611,3357,3521,4527,5595,7545,7833,10563,13055,16785,17605,22635,23499,31689,39165,52815,117495,158445,187619,562857,938095,1313333,1688571,2814285,3939999,6566665,8442855,11819997,19699995]⟩))
      (.node 59128335
       (.leaf ⟨59128335,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,557,1011,1671,1685],[2359,2785,3033,3899,5013,5055,7077,8355,11697,11795,15165,19495,21231,25065,35091,35385,58485,106155,175455,187709,563127,938545,1313963,1689381,2815635,3941889,6569815,8446905,11825667,19709445]⟩)
       (.leaf ⟨59134005,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,541,1041,1623,1735],[2429,2705,3123,3787,4869,5205,7287,8115,11361,12145,15615,18935,21861,24345,34083,36435,56805,109305,170415,187727,563181,938635,1314089,1689543,2815905,3942267,6570445,8447715,11826801,19711335]⟩)))))
   (.node 59392935
    (.node 59255595
     (.node 59214015
      (.node 59143455
       (.leaf ⟨59143455,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,523,1077,1569,1795],[2513,2615,3231,3661,4707,5385,7539,7845,10983,12565,16155,18305,22617,23535,32949,37695,54915,113085,164745,187757,563271,938785,1314299,1689813,2816355,3942897,6571495,8449065,11828691,19714485]⟩)
       (.leaf ⟨59214015,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,593,951,1585,1779],[2219,2853,2965,4151,4755,5337,6657,8895,11095,12453,14265,19971,20755,26685,33285,37359,62265,99855,186795,187981,563943,939905,1315867,1691829,2819715,3947601,6579335,8459145,11842803,19738005]⟩))
      (.node 59236695
       (.leaf ⟨59236695,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,491,1149,1473,1915],[2455,2681,3437,3447,4419,5745,7365,8043,10311,13405,17185,17235,22095,24129,30933,40215,51555,120645,154665,188053,564159,940265,1316371,1692477,2820795,3949113,6581855,8462385,11847339,19745565]⟩)
       (.leaf ⟨59255595,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,601,939,1565,1803],[2191,2817,3005,4207,4695,5409,6573,9015,10955,12621,14085,19719,21035,27045,32865,37863,63105,98595,188113,189315,564339,940565,1316791,1693017,2821695,3950373,6583955,8465085,11851119,19751865]⟩)))
     (.node 59280165
      (.node 59261265
       (.leaf ⟨59261265,1704,[1182],[1,3,5,7,9,15,21,35,45,63,105,315,419,449,1257,1347,2095],[2245,2933,3143,3771,4041,6285,6735,8799,9429,14665,15715,18855,20205,26397,28287,43995,47145,131985,141435,188131,564393,940655,1316917,1693179,2821965,3950751,6584585,8465895,11852253,19753755]⟩)
       (.leaf ⟨59280165,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,613,921,1535,1839],[2149,2763,3065,4291,4605,5517,6447,9195,10745,12873,13815,19341,21455,27585,32235,38619,64365,96705,188191,193095,564573,940955,1317337,1693719,2822865,3952011,6586685,8468595,11856033,19760055]⟩))
      (.node 59326785
       (.leaf ⟨59326785,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,569,993,1655,1707],[2317,2845,2979,3983,4965,5121,6951,8535,11585,11949,14895,19915,20853,25605,34755,35847,59745,104265,179235,188339,565017,941695,1318373,1695051,2825085,3955119,6591865,8475255,11865357,19775595]⟩)
       (.leaf ⟨59392935,1704,[1182],[1,3,5,7,9,15,21,35,45,63,105,315,409,461,1227,1383,2045],[2305,2863,3227,3681,4149,6135,6915,8589,9681,14315,16135,18405,20745,25767,29043,42945,48405,128835,145215,188549,565647,942745,1319843,1696941,2828235,3959529,6599215,8484705,11878587,19797645]⟩))))
    (.node 59544135
     (.node 59474835
      (.node 59464755
       (.leaf ⟨59464755,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,607,933,1555,1821],[2177,2799,3035,4249,4665,5463,6531,9105,10885,12747,13995,19593,21245,27315,32655,38241,63735,97965,188777,191205,566331,943885,1321439,1698993,2831655,3964317,6607195,8494965,11892951,19821585]⟩)
       (.leaf ⟨59474835,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,541,1047,1623,1745],[2443,2705,3141,3787,4869,5235,7329,8115,11361,12215,15705,18935,21987,24345,34083,36645,56805,109935,170415,188809,566427,944045,1321663,1699281,2832135,3964989,6608315,8496405,11894967,19824945]⟩))
      (.node 59535315
       (.leaf ⟨59535315,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,571,993,1655,1713],[2317,2855,2979,3997,4965,5139,6951,8565,11585,11991,14895,19985,20853,25695,34755,35973,59955,104265,179865,189001,567003,945005,1323007,1701009,2835015,3969021,6615035,8505045,11907063,19845105]⟩)
       (.leaf ⟨59544135,1704,[1182],[1,3,5,7,9,15,21,35,45,63,105,315,421,449,1263,1347,2105],[2245,2947,3143,3789,4041,6315,6735,8841,9429,14735,15715,18945,20205,26523,28287,44205,47145,132615,141435,189029,567087,945145,1323203,1701261,2835435,3969609,6616015,8506305,11908827,19848045]⟩)))
     (.node 59600835
      (.node 59573115
       (.leaf ⟨59573115,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,499,1137,1497,1895],[2495,2653,3411,3493,4491,5685,7485,7959,10479,13265,17055,17465,22455,23877,31437,39795,52395,119385,157185,189121,567363,945605,1323847,1702089,2836815,3971541,6619235,8510445,11914623,19857705]⟩)
       (.leaf ⟨59600835,1704,[1182],[1,3,5,7,9,15,21,35,45,63,105,315,431,439,1293,1317,2155],[2195,3017,3073,3879,3951,6465,6585,9051,9219,15085,15365,19395,19755,27153,27657,45255,46095,135765,138285,189209,567627,946045,1324463,1702881,2838135,3973389,6622315,8514405,11920167,19866945]⟩))
      (.node 59650605
       (.leaf ⟨59650605,1704,[1182],[1,3,5,7,9,15,21,35,45,63,105,315,409,463,1227,1389,2045],[2315,2863,3241,3681,4167,6135,6945,8589,9723,14315,16205,18405,20835,25767,29169,42945,48615,128835,145845,189367,568101,946835,1325569,1704303,2840505,3976707,6627845,8521515,11930121,19883535]⟩)
       (.leaf ⟨59666985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,617,921,1535,1851],[2149,2763,3085,4319,4605,5553,6447,9255,10745,12957,13815,19341,21595,27765,32235,38871,64785,96705,189419,194355,568257,947095,1325933,1704771,2841285,3977799,6629665,8523855,11933397,19888995]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves864Ok : leaves864.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves896 : Lookup :=
  .node 60160905
   (.node 59877405
    (.node 59804955
     (.node 59765265
      (.node 59674545
       (.leaf ⟨59674545,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,487,1167,1461,1945],[2435,2723,3409,3501,4383,5835,7305,8169,10227,13615,17045,17505,21915,24507,30681,40845,51135,122535,153405,189443,568329,947215,1326101,1704987,2841645,3978303,6630505,8524935,11934909,19891515]⟩)
       (.leaf ⟨59765265,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,563,1011,1685,1689],[2359,2815,3033,3941,5055,5067,7077,8445,11795,11823,15165,19705,21231,25335,35385,35469,59115,106155,177345,189731,569193,948655,1328117,1707579,2845965,3984351,6640585,8537895,11953053,19921755]⟩))
      (.node 59789835
       (.leaf ⟨59789835,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,547,1041,1641,1735],[2429,2735,3123,3829,4923,5205,7287,8205,11487,12145,15615,19145,21861,24615,34461,36435,57435,109305,172305,189809,569427,949045,1328663,1708281,2847135,3985989,6643315,8541405,11957967,19929945]⟩)
       (.leaf ⟨59804955,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,509,1119,1527,1865],[2545,2611,3357,3563,4581,5595,7635,7833,10689,13055,16785,17815,22905,23499,32067,39165,53445,117495,160335,189857,569571,949285,1328999,1708713,2847855,3986997,6644995,8543565,11960991,19934985]⟩)))
     (.node 59847165
      (.node 59813145
       (.leaf ⟨59813145,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,599,951,1585,1797],[2219,2853,2995,4193,4755,5391,6657,8985,11095,12579,14265,19971,20965,26955,33285,37737,62895,99855,188685,189883,569649,949415,1329181,1708947,2848245,3987543,6645905,8544735,11962629,19937715]⟩)
       (.leaf ⟨59847165,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,607,939,1565,1821],[2191,2817,3035,4249,4695,5463,6573,9105,10955,12747,14085,19719,21245,27315,32865,38241,63735,98595,189991,191205,569973,949955,1329937,1709919,2849865,3989811,6649685,8549595,11969433,19949055]⟩))
      (.node 59860395
       (.leaf ⟨59860395,1704,[],[1,3,5,7,9,15,21,35,45,63,105,307,315,619,921,1535,1857],[2149,2763,3095,4333,4605,5571,6447,9285,10745,12999,13815,19341,21665,27855,32235,38997,64995,96705,190033,194985,570099,950165,1330231,1710297,2850495,3990693,6651155,8551485,11972079,19953465]⟩)
       (.leaf ⟨59877405,1704,[750,1182],[1,3,5,7,9,15,21,35,45,63,105,315,433,439,1299,1317,2165],[2195,3031,3073,3897,3951,6495,6585,9093,9219,15155,15365,19485,19755,27279,27657,45465,46095,136395,138285,190087,570261,950435,1330609,1710783,2851305,3991827,6653045,8553915,11975481,19959135]⟩))))
    (.node 60052545
     (.node 60012855
      (.node 59901345
       (.leaf ⟨59901345,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,479,1191,1437,1985],[2395,2779,3353,3573,4311,5955,7185,8337,10059,13895,16765,17865,21555,25011,30177,41685,50295,125055,150885,190163,570489,950815,1331141,1711467,2852445,3993423,6655705,8557335,11980269,19967115]⟩)
       (.leaf ⟨60012855,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,601,951,1585,1803],[2219,2853,3005,4207,4755,5409,6657,9015,11095,12621,14265,19971,21035,27045,33285,37863,63105,99855,189315,190517,571551,952585,1333619,1714653,2857755,4000857,6668095,8573265,12002571,20004285]⟩))
      (.node 60050655
       (.leaf ⟨60050655,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,503,1137,1509,1895],[2515,2653,3411,3521,4527,5685,7545,7959,10563,13265,17055,17605,22635,23877,31689,39795,52815,119385,158445,190637,571911,953185,1334459,1715733,2859555,4003377,6672295,8578665,12010131,20016885]⟩)
       (.leaf ⟨60052545,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,613,933,1555,1839],[2177,2799,3065,4291,4665,5517,6531,9195,10885,12873,13995,19593,21455,27585,32655,38619,64365,97965,190643,193095,571929,953215,1334501,1715787,2859645,4003503,6672505,8578935,12010509,20017515]⟩)))
     (.node 60143895
      (.node 60134445
       (.leaf ⟨60134445,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,547,1047,1641,1745],[2443,2735,3141,3829,4923,5235,7329,8205,11487,12215,15705,19145,21987,24615,34461,36645,57435,109935,172305,190903,572709,954515,1336321,1718127,2863545,4008963,6681605,8590635,12026889,20044815]⟩)
       (.leaf ⟨60143895,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,431,443,1293,1329,2155],[2215,3017,3101,3879,3987,6465,6645,9051,9303,15085,15505,19395,19935,27153,27909,45255,46515,135765,139545,190933,572799,954665,1336531,1718397,2863995,4009593,6682655,8591985,12028779,20047965]⟩))
      (.node 60156495
       (.leaf ⟨60156495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,541,1059,1623,1765],[2471,2705,3177,3787,4869,5295,7413,8115,11361,12355,15885,18935,22239,24345,34083,37065,56805,111195,170415,190973,572919,954865,1336811,1718757,2864595,4010433,6684055,8593785,12031299,20052165]⟩)
       (.leaf ⟨60160905,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,577,993,1655,1731],[2317,2885,2979,4039,4965,5193,6951,8655,11585,12117,14895,20195,20853,25965,34755,36351,60585,104265,181755,190987,572961,954935,1336909,1718883,2864805,4010727,6684545,8594415,12032181,20053635]⟩)))))
   (.node 60438735
    (.node 60230205
     (.node 60165945
      (.node 60164685
       (.leaf ⟨60164685,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,491,1167,1473,1945],[2455,2723,3437,3501,4419,5835,7365,8169,10311,13615,17185,17505,22095,24507,30933,40845,51555,122535,154665,190999,572997,954995,1336993,1718991,2864985,4010979,6684965,8594955,12032937,20054895]⟩)
       (.leaf ⟨60165945,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,467,1227,1401,2045],[2335,2863,3269,3681,4203,6135,7005,8589,9807,14315,16345,18405,21015,25767,29421,42945,49035,128835,147105,191003,573009,955015,1337021,1719027,2865045,4011063,6685105,8595135,12033189,20055315]⟩))
      (.node 60201855
       (.leaf ⟨60201855,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,499,1149,1497,1915],[2495,2681,3447,3493,4491,5745,7485,8043,10479,13405,17235,17465,22455,24129,31437,40215,52395,120645,157185,191117,573351,955585,1337819,1720053,2866755,4013457,6689095,8600265,12040371,20067285]⟩)
       (.leaf ⟨60230205,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,521,1101,1563,1835],[2569,2605,3303,3647,4689,5505,7707,7815,10941,12845,16515,18235,23121,23445,32823,38535,54705,115605,164115,191207,573621,956035,1338449,1720863,2868105,4015347,6692245,8604315,12046041,20076735]⟩)))
     (.node 60402195
      (.node 60317145
       (.leaf ⟨60317145,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,419,457,1257,1371,2095],[2285,2933,3199,3771,4113,6285,6855,8799,9597,14665,15995,18855,20565,26397,28791,43995,47985,131985,143955,191483,574449,957415,1340381,1723347,2872245,4021143,6701905,8616735,12063429,20105715]⟩)
       (.leaf ⟨60402195,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,569,1011,1685,1707],[2359,2845,3033,3983,5055,5121,7077,8535,11795,11949,15165,19915,21231,25605,35385,35847,59745,106155,179235,191753,575259,958765,1342271,1725777,2876295,4026813,6711355,8628885,12080439,20134065]⟩))
      (.node 60422985
       (.leaf ⟨60422985,1704,[750],[1,3,5,7,9,15,21,35,45,63,105,315,433,443,1299,1329,2165],[2215,3031,3101,3897,3987,6495,6645,9093,9303,15155,15505,19485,19935,27279,27909,45465,46515,136395,139545,191819,575457,959095,1342733,1726371,2877285,4028199,6713665,8631855,12084597,20140995]⟩)
       (.leaf ⟨60438735,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,613,939,1565,1839],[2191,2817,3065,4291,4695,5517,6573,9195,10955,12873,14085,19719,21455,27585,32865,38619,64365,98595,191869,193095,575607,959345,1343083,1726821,2878035,4029249,6715415,8634105,12087747,20146245]⟩))))
    (.node 60605055
     (.node 60461415
      (.node 60444405
       (.leaf ⟨60444405,1704,[],[1,3,5,7,9,15,21,35,45,63,105,311,315,617,933,1555,1851],[2177,2799,3085,4319,4665,5553,6531,9255,10885,12957,13995,19593,21595,27765,32655,38871,64785,97965,191887,194355,575661,959435,1343209,1726983,2878305,4029627,6716045,8634915,12088881,20148135]⟩)
       (.leaf ⟨60461415,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,523,1101,1569,1835],[2569,2615,3303,3661,4707,5505,7707,7845,10983,12845,16515,18305,23121,23535,32949,38535,54915,115605,164745,191941,575823,959705,1343587,1727469,2879115,4030761,6717935,8637345,12092283,20153805]⟩))
      (.node 60504885
       (.leaf ⟨60504885,1704,[1194],[1,3,5,7,9,15,21,35,45,63,105,315,401,479,1203,1437,2005],[2395,2807,3353,3609,4311,6015,7185,8421,10059,14035,16765,18045,21555,25263,30177,42105,50295,126315,150885,192079,576237,960395,1344553,1728711,2881185,4033659,6722765,8643555,12100977,20168295]⟩)
       (.leaf ⟨60605055,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,421,457,1263,1371,2105],[2285,2947,3199,3789,4113,6315,6855,8841,9597,14735,15995,18945,20565,26523,28791,44205,47985,132615,143955,192397,577191,961985,1346779,1731573,2885955,4040337,6733895,8657865,12121011,20201685]⟩)))
     (.node 60614505
      (.node 60611985
       (.leaf ⟨60611985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,607,951,1585,1821],[2219,2853,3035,4249,4755,5463,6657,9105,11095,12747,14265,19971,21245,27315,33285,38241,63735,99855,191205,192419,577257,962095,1346933,1731771,2886285,4040799,6734665,8658855,12122397,20203995]⟩)
       (.leaf ⟨60614505,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,571,1011,1685,1713],[2359,2855,3033,3997,5055,5139,7077,8565,11795,11991,15165,19985,21231,25695,35385,35973,59955,106155,179865,192427,577281,962135,1346989,1731843,2886405,4040967,6734945,8659215,12122901,20204835]⟩))
      (.node 60684435
       (.leaf ⟨60684435,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,503,1149,1509,1915],[2515,2681,3447,3521,4527,5745,7545,8043,10563,13405,17235,17605,22635,24129,31689,40215,52815,120645,158445,192649,577947,963245,1348543,1733841,2889735,4045629,6742715,8669205,12136887,20228145]⟩)
       (.leaf ⟨60766965,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,509,1137,1527,1895],[2545,2653,3411,3563,4581,5685,7635,7959,10689,13265,17055,17815,22905,23877,32067,39795,53445,119385,160335,192911,578733,964555,1350377,1736199,2893665,4051131,6751885,8680995,12153393,20255655]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves896Ok : leaves896.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves928 : Lookup :=
  .node 61251435
   (.node 61135515
    (.node 60882885
     (.node 60833115
      (.node 60823665
       (.leaf ⟨60823665,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,547,1059,1641,1765],[2471,2735,3177,3829,4923,5295,7413,8205,11487,12355,15885,19145,22239,24615,34461,37065,57435,111195,172305,193091,579273,965455,1351637,1737819,2896365,4054911,6758185,8689095,12164733,20274555]⟩)
       (.leaf ⟨60833115,1704,[],[1,3,5,7,9,15,21,35,45,63,105,313,315,617,939,1565,1851],[2191,2817,3085,4319,4695,5553,6573,9255,10955,12957,14085,19719,21595,27765,32865,38871,64785,98595,193121,194355,579363,965605,1351847,1738089,2896815,4055541,6759235,8690445,12166623,20277705]⟩))
      (.node 60845085
       (.leaf ⟨60845085,1704,[1194],[1,3,5,7,9,15,21,35,45,63,105,315,419,461,1257,1383,2095],[2305,2933,3227,3771,4149,6285,6915,8799,9681,14665,16135,18855,20745,26397,29043,43995,48405,131985,145215,193159,579477,965795,1352113,1738431,2897385,4056339,6760565,8692155,12169017,20281695]⟩)
       (.leaf ⟨60882885,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,557,1041,1671,1735],[2429,2785,3123,3899,5013,5205,7287,8355,11697,12145,15615,19495,21861,25065,35091,36435,58485,109305,175455,193279,579837,966395,1352953,1739511,2899185,4058859,6764765,8697555,12176577,20294295]⟩)))
     (.node 60958485
      (.node 60901785
       (.leaf ⟨60901785,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,487,1191,1461,1985],[2435,2779,3409,3573,4383,5955,7305,8337,10227,13895,17045,17865,21915,25011,30681,41685,51135,125055,153405,193339,580017,966695,1353373,1740051,2900085,4060119,6766865,8700255,12180357,20300595]⟩)
       (.leaf ⟨60958485,1704,[1194],[1,3,5,7,9,15,21,35,45,63,105,315,431,449,1293,1347,2155],[2245,3017,3143,3879,4041,6465,6735,9051,9429,15085,15715,19395,20205,27153,28287,45255,47145,135765,141435,193519,580557,967595,1354633,1741671,2902785,4063899,6773165,8708355,12191697,20319495]⟩))
      (.node 61109055
       (.leaf ⟨61109055,1704,[1194],[1,3,5,7,9,15,21,35,45,63,105,315,419,463,1257,1389,2095],[2315,2933,3241,3771,4167,6285,6945,8799,9723,14665,16205,18855,20835,26397,29169,43995,48615,131985,145845,193997,581991,969985,1357979,1745973,2909955,4073937,6789895,8729865,12221811,20369685]⟩)
       (.leaf ⟨61135515,1704,[1194],[1,3,5,7,9,15,21,35,45,63,105,315,421,461,1263,1383,2105],[2305,2947,3227,3789,4149,6315,6915,8841,9681,14735,16135,18945,20745,26523,29043,44205,48405,132615,145215,194081,582243,970405,1358567,1746729,2911215,4075701,6792835,8733645,12227103,20378505]⟩))))
    (.node 61211115
     (.node 61178985
      (.node 61144965
       (.leaf ⟨61144965,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,499,1167,1497,1945],[2495,2723,3493,3501,4491,5835,7485,8169,10479,13615,17465,17505,22455,24507,31437,40845,52395,122535,157185,194111,582333,970555,1358777,1746999,2911665,4076331,6793885,8734995,12228993,20381655]⟩)
       (.leaf ⟨61178985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,541,1077,1623,1795],[2513,2705,3231,3787,4869,5385,7539,8115,11361,12565,16155,18935,22617,24345,34083,37695,56805,113085,170415,194219,582657,971095,1359533,1747971,2913285,4078599,6797665,8739855,12235797,20392995]⟩))
      (.node 61203555
       (.leaf ⟨61203555,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,587,993,1655,1761],[2317,2935,2979,4109,4965,5283,6951,8805,11585,12327,14895,20545,20853,26415,34755,36981,61635,104265,184905,194297,582891,971485,1360079,1748673,2914455,4080237,6800395,8743365,12240711,20401185]⟩)
       (.leaf ⟨61211115,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,317,613,951,1585,1839],[2219,2853,3065,4291,4755,5517,6657,9195,11095,12873,14265,19971,21455,27585,33285,38619,64365,99855,193095,194321,582963,971605,1360247,1748889,2914815,4080741,6801235,8744445,12242223,20403705]⟩)))
     (.node 61233795
      (.node 61214895
       (.leaf ⟨61214895,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,521,1119,1563,1865],[2605,2611,3357,3647,4689,5595,7815,7833,10941,13055,16785,18235,23445,23499,32823,39165,54705,117495,164115,194333,582999,971665,1360331,1748997,2914995,4080993,6801655,8744985,12242979,20404965]⟩)
       (.leaf ⟨61233795,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,557,1047,1671,1745],[2443,2785,3141,3899,5013,5235,7329,8355,11697,12215,15705,19495,21987,25065,35091,36645,58485,109935,175455,194393,583179,971965,1360751,1749537,2915895,4082253,6803755,8747685,12246759,20411265]⟩))
      (.node 61241355
       (.leaf ⟨61241355,1704,[1194],[1,3,5,7,9,15,21,35,45,63,105,315,433,449,1299,1347,2165],[2245,3031,3143,3897,4041,6495,6735,9093,9429,15155,15715,19485,20205,27279,28287,45465,47145,136395,141435,194417,583251,972085,1360919,1749753,2916255,4082757,6804595,8748765,12248271,20413785]⟩)
       (.leaf ⟨61251435,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,577,1011,1685,1731],[2359,2885,3033,4039,5055,5193,7077,8655,11795,12117,15165,20195,21231,25965,35385,36351,60585,106155,181755,194449,583347,972245,1361143,1750041,2916735,4083429,6805715,8750205,12250287,20417145]⟩)))))
   (.node 61635105
    (.node 61408305
     (.node 61400745
      (.node 61260255
       (.leaf ⟨61260255,1704,[750,1194],[1,3,5,7,9,15,21,35,45,63,105,315,439,443,1317,1329,2195],[2215,3073,3101,3951,3987,6585,6645,9219,9303,15365,15505,19755,19935,27657,27909,46095,46515,138285,139545,194477,583431,972385,1361339,1750293,2917155,4084017,6806695,8751465,12252051,20420085]⟩)
       (.leaf ⟨61400745,1704,[1194],[1,3,5,7,9,15,21,35,45,63,105,315,421,463,1263,1389,2105],[2315,2947,3241,3789,4167,6315,6945,8841,9723,14735,16205,18945,20835,26523,29169,44205,48615,132615,145845,194923,584769,974615,1364461,1754307,2923845,4093383,6822305,8771535,12280149,20466915]⟩))
      (.node 61402005
       (.leaf ⟨61402005,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,491,1191,1473,1985],[2455,2779,3437,3573,4419,5955,7365,8337,10311,13895,17185,17865,22095,25011,30933,41685,51555,125055,154665,194927,584781,974635,1364489,1754343,2923905,4093467,6822445,8771715,12280401,20467335]⟩)
       (.leaf ⟨61408305,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,509,1149,1527,1915],[2545,2681,3447,3563,4581,5745,7635,8043,10689,13405,17235,17815,22905,24129,32067,40215,53445,120645,160335,194947,584841,974735,1364629,1754523,2924205,4093887,6823145,8772615,12281661,20469435]⟩)))
     (.node 61515405
      (.node 61449885
       (.leaf ⟨61449885,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,523,1119,1569,1865],[2611,2615,3357,3661,4707,5595,7833,7845,10983,13055,16785,18305,23499,23535,32949,39165,54915,117495,164745,195079,585237,975395,1365553,1755711,2926185,4096659,6827765,8778555,12289977,20483295]⟩)
       (.leaf ⟨61515405,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,487,1203,1461,2005],[2435,2807,3409,3609,4383,6015,7305,8421,10227,14035,17045,18045,21915,25263,30681,42105,51135,126315,153405,195287,585861,976435,1367009,1757583,2929305,4101027,6835045,8787915,12303081,20505135]⟩))
      (.node 61538715
       (.leaf ⟨61538715,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,563,1041,1689,1735],[2429,2815,3123,3941,5067,5205,7287,8445,11823,12145,15615,19705,21861,25335,35469,36435,59115,109305,177345,195361,586083,976805,1367527,1758249,2930415,4102581,6837635,8791245,12307743,20512905]⟩)
       (.leaf ⟨61635105,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,503,1167,1509,1945],[2515,2723,3501,3521,4527,5835,7545,8169,10563,13615,17505,17605,22635,24507,31689,40845,52815,122535,158445,195667,587001,978335,1369669,1761003,2935005,4109007,6848345,8805015,12327021,20545035]⟩))))
    (.node 61857495
     (.node 61711965
      (.node 61636995
       (.leaf ⟨61636995,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,419,467,1257,1401,2095],[2335,2933,3269,3771,4203,6285,7005,8799,9807,14665,16345,18855,21015,26397,29421,43995,49035,131985,147105,195673,587019,978365,1369711,1761057,2935095,4109133,6848555,8805285,12327399,20545665]⟩)
       (.leaf ⟨61711965,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,479,1227,1437,2045],[2395,2863,3353,3681,4311,6135,7185,8589,10059,14315,16765,18405,21555,25767,30177,42945,50295,128835,150885,195911,587733,979555,1371377,1763199,2938665,4114131,6856885,8815995,12342393,20570655]⟩))
      (.node 61829145
       (.leaf ⟨61829145,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,593,993,1655,1779],[2317,2965,2979,4151,4965,5337,6951,8895,11585,12453,14895,20755,20853,26685,34755,37359,62265,104265,186795,196283,588849,981415,1373981,1766547,2944245,4121943,6869905,8832735,12365829,20609715]⟩)
       (.leaf ⟨61857495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,547,1077,1641,1795],[2513,2735,3231,3829,4923,5385,7539,8205,11487,12565,16155,19145,22617,24615,34461,37695,57435,113085,172305,196373,589119,981865,1374611,1767357,2945595,4123833,6873055,8836785,12371499,20619165]⟩)))
     (.node 61931205
      (.node 61893405
       (.leaf ⟨61893405,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,563,1047,1689,1745],[2443,2815,3141,3941,5067,5235,7329,8445,11823,12215,15705,19705,21987,25335,35469,36645,59115,109935,177345,196487,589461,982435,1375409,1768383,2947305,4126227,6877045,8841915,12378681,20631135]⟩)
       (.leaf ⟨61931205,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,421,467,1263,1401,2105],[2335,2947,3269,3789,4203,6315,7005,8841,9807,14735,16345,18945,21015,26523,29421,44205,49035,132615,147105,196607,589821,983035,1376249,1769463,2949105,4128747,6881245,8847315,12386241,20643735]⟩))
      (.node 61935615
       (.leaf ⟨61935615,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,557,1059,1671,1765],[2471,2785,3177,3899,5013,5295,7413,8355,11697,12355,15885,19495,22239,25065,35091,37065,58485,111195,175455,196621,589863,983105,1376347,1769589,2949315,4129041,6881735,8847945,12387123,20645205]⟩)
       (.leaf ⟨62020665,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,491,1203,1473,2005],[2455,2807,3437,3609,4419,6015,7365,8421,10311,14035,17185,18045,22095,25263,30933,42105,51555,126315,154665,196891,590673,984455,1378237,1772019,2953365,4134711,6891185,8860095,12404133,20673555]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves928Ok : leaves928.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves960 : Lookup :=
  .node 62655705
   (.node 62402445
    (.node 62199585
     (.node 62089965
      (.node 62044605
       (.leaf ⟨62044605,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,431,457,1293,1371,2155],[2285,3017,3199,3879,4113,6465,6855,9051,9597,15085,15995,19395,20565,27153,28791,45255,47985,135765,143955,196967,590901,984835,1378769,1772703,2954505,4136307,6893845,8863515,12408921,20681535]⟩)
       (.leaf ⟨62089965,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,439,449,1317,1347,2195],[2245,3073,3143,3951,4041,6585,6735,9219,9429,15365,15715,19755,20205,27657,28287,46095,47145,138285,141435,197111,591333,985555,1379777,1773999,2956665,4139331,6898885,8869995,12417993,20696655]⟩))
      (.node 62194545
       (.leaf ⟨62194545,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,569,1041,1707,1735],[2429,2845,3123,3983,5121,5205,7287,8535,11949,12145,15615,19915,21861,25605,35847,36435,59745,109305,179235,197443,592329,987215,1382101,1776987,2961645,4146303,6910505,8884935,12438909,20731515]⟩)
       (.leaf ⟨62199585,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,521,1137,1563,1895],[2605,2653,3411,3647,4689,5685,7815,7959,10941,13265,17055,18235,23445,23877,32823,39795,54705,119385,164115,197459,592377,987295,1382213,1777131,2961885,4146639,6911065,8885655,12439917,20733195]⟩)))
     (.node 62332515
      (.node 62312985
       (.leaf ⟨62312985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,587,1011,1685,1761],[2359,2935,3033,4109,5055,5283,7077,8805,11795,12327,15165,20545,21231,26415,35385,36981,61635,106155,184905,197819,593457,989095,1384733,1780371,2967285,4154199,6923665,8901855,12462597,20770995]⟩)
       (.leaf ⟨62332515,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,433,457,1299,1371,2165],[2285,3031,3199,3897,4113,6495,6855,9093,9597,15155,15995,19485,20565,27279,28791,45465,47985,136395,143955,197881,593643,989405,1385167,1780929,2968215,4155501,6925835,8904645,12466503,20777505]⟩))
      (.node 62370315
       (.leaf ⟨62370315,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,509,1167,1527,1945],[2545,2723,3501,3563,4581,5835,7635,8169,10689,13615,17505,17815,22905,24507,32067,40845,53445,122535,160335,198001,594003,990005,1386007,1782009,2970015,4158021,6930035,8910045,12474063,20790105]⟩)
       (.leaf ⟨62402445,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,499,1191,1497,1985],[2495,2779,3493,3573,4491,5955,7485,8337,10479,13895,17465,17865,22455,25011,31437,41685,52395,125055,157185,198103,594309,990515,1386721,1782927,2971545,4160163,6933605,8914635,12480489,20800815]⟩))))
    (.node 62542305
     (.node 62438355
      (.node 62413155
       (.leaf ⟨62413155,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,571,1041,1713,1735],[2429,2855,3123,3997,5139,5205,7287,8565,11991,12145,15615,19985,21861,25695,35973,36435,59955,109305,179865,198137,594411,990685,1386959,1783233,2972055,4160877,6934795,8916165,12482631,20804385]⟩)
       (.leaf ⟨62438355,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,523,1137,1569,1895],[2615,2653,3411,3661,4707,5685,7845,7959,10983,13265,17055,18305,23535,23877,32949,39795,54915,119385,164745,198217,594651,991085,1387519,1783953,2973255,4162557,6937595,8919765,12487671,20812785]⟩))
      (.node 62454735
       (.leaf ⟨62454735,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,599,993,1655,1797],[2317,2979,2995,4193,4965,5391,6951,8985,11585,12579,14895,20853,20965,26955,34755,37737,62895,104265,188685,198269,594807,991345,1387883,1784421,2974035,4163649,6939415,8922105,12490947,20818245]⟩)
       (.leaf ⟨62542305,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,541,1101,1623,1835],[2569,2705,3303,3787,4869,5505,7707,8115,11361,12845,16515,18935,23121,24345,34083,38535,56805,115605,170415,198547,595641,992735,1389829,1786923,2978205,4169487,6949145,8934615,12508461,20847435]⟩)))
     (.node 62587665
      (.node 62553015
       (.leaf ⟨62553015,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,569,1047,1707,1745],[2443,2845,3141,3983,5121,5235,7329,8535,11949,12215,15705,19915,21987,25605,35847,36645,59745,109935,179235,198581,595743,992905,1390067,1787229,2978715,4170201,6950335,8936145,12510603,20851005]⟩)
       (.leaf ⟨62587665,1704,[1206],[1,3,5,7,9,15,21,35,45,63,105,315,431,461,1293,1383,2155],[2305,3017,3227,3879,4149,6465,6915,9051,9681,15085,16135,19395,20745,27153,29043,45255,48405,135765,145215,198691,596073,993455,1390837,1788219,2980365,4172511,6954185,8941095,12517533,20862555]⟩))
      (.node 62602785
       (.leaf ⟨62602785,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,563,1059,1689,1765],[2471,2815,3177,3941,5067,5295,7413,8445,11823,12355,15885,19705,22239,25335,35469,37065,59115,111195,177345,198739,596217,993695,1391173,1788651,2981085,4173519,6955865,8943255,12520557,20867595]⟩)
       (.leaf ⟨62655705,1704,[1206],[1,3,5,7,9,15,21,35,45,63,105,315,443,449,1329,1347,2215],[2245,3101,3143,3987,4041,6645,6735,9303,9429,15505,15715,19935,20205,27909,28287,46515,47145,139545,141435,198907,596721,994535,1392349,1790163,2983605,4177047,6961745,8950815,12531141,20885235]⟩)))))
   (.node 62949915
    (.node 62856045
     (.node 62742645
      (.node 62663265
       (.leaf ⟨62663265,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,331,601,993,1655,1803],[2317,2979,3005,4207,4965,5409,6951,9015,11585,12621,14895,20853,21035,27045,34755,37863,63105,104265,189315,198931,596793,994655,1392517,1790379,2983965,4177551,6962585,8951895,12532653,20887755]⟩)
       (.leaf ⟨62742645,1704,[1206],[1,3,5,7,9,15,21,35,45,63,105,315,409,487,1227,1461,2045],[2435,2863,3409,3681,4383,6135,7305,8589,10227,14315,17045,18405,21915,25767,30681,42945,51135,128835,153405,199183,597549,995915,1394281,1792647,2987745,4182843,6971405,8963235,12548529,20914215]⟩))
      (.node 62772885
       (.leaf ⟨62772885,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,571,1047,1713,1745],[2443,2855,3141,3997,5139,5235,7329,8565,11991,12215,15705,19985,21987,25695,35973,36645,59955,109935,179865,199279,597837,996395,1394953,1793511,2989185,4184859,6974765,8967555,12554577,20924295]⟩)
       (.leaf ⟨62856045,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,521,1149,1563,1915],[2605,2681,3447,3647,4689,5745,7815,8043,10941,13405,17235,18235,23445,24129,32823,40215,54705,120645,164115,199543,598629,997715,1396801,1795887,2993145,4190403,6984005,8979435,12571209,20952015]⟩)))
     (.node 62878095
      (.node 62859195
       (.leaf ⟨62859195,1704,[1206],[1,3,5,7,9,15,21,35,45,63,105,315,431,463,1293,1389,2155],[2315,3017,3241,3879,4167,6465,6945,9051,9723,15085,16205,19395,20835,27153,29169,45255,48615,135765,145845,199553,598659,997765,1396871,1795977,2993295,4190613,6984355,8979885,12571839,20953065]⟩)
       (.leaf ⟨62878095,1704,[1206],[1,3,5,7,9,15,21,35,45,63,105,315,433,461,1299,1383,2165],[2305,3031,3227,3897,4149,6495,6915,9093,9681,15155,16135,19485,20745,27279,29043,45465,48405,136395,145215,199613,598839,998065,1397291,1796517,2994195,4191873,6986455,8982585,12575619,20959365]⟩))
      (.node 62902665
       (.leaf ⟨62902665,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,503,1191,1509,1985],[2515,2779,3521,3573,4527,5955,7545,8337,10563,13895,17605,17865,22635,25011,31689,41685,52815,125055,158445,199691,599073,998455,1397837,1797219,2995365,4193511,6989185,8986095,12580533,20967555]⟩)
       (.leaf ⟨62949915,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,593,1011,1685,1779],[2359,2965,3033,4151,5055,5337,7077,8895,11795,12453,15165,20755,21231,26685,35385,37359,62265,106155,186795,199841,599523,999205,1398887,1798569,2997615,4196661,6994435,8992845,12589983,20983305]⟩))))
    (.node 63097335
     (.node 63031185
      (.node 62988345
       (.leaf ⟨62988345,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,557,1077,1671,1795],[2513,2785,3231,3899,5013,5385,7539,8355,11697,12565,16155,19495,22617,25065,35091,37695,58485,113085,175455,199963,599889,999815,1399741,1799667,2999445,4199223,6998705,8998335,12597669,20996115]⟩)
       (.leaf ⟨63031185,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,499,1203,1497,2005],[2495,2807,3493,3609,4491,6015,7485,8421,10479,14035,17465,18045,22455,25263,31437,42105,52395,126315,157185,200099,600297,1000495,1400693,1800891,3001485,4202079,7003465,9004455,12606237,21010395]⟩))
      (.node 63068985
       (.leaf ⟨63068985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,577,1041,1731,1735],[2429,2885,3123,4039,5193,5205,7287,8655,12117,12145,15615,20195,21861,25965,36351,36435,60585,109305,181755,200219,600657,1001095,1401533,1801971,3003285,4204599,7007665,9009855,12613797,21022995]⟩)
       (.leaf ⟨63097335,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,523,1149,1569,1915],[2615,2681,3447,3661,4707,5745,7845,8043,10983,13405,17235,18305,23535,24129,32949,40215,54915,120645,164745,200309,600927,1001545,1402163,1802781,3004635,4206489,7010815,9013905,12619467,21032445]⟩)))
     (.node 63196245
      (.node 63150885
       (.leaf ⟨63150885,1704,[1206],[1,3,5,7,9,15,21,35,45,63,105,315,433,463,1299,1389,2165],[2315,3031,3241,3897,4167,6495,6945,9093,9723,15155,16205,19485,20835,27279,29169,45465,48615,136395,145845,200479,601437,1002395,1403353,1804311,3007185,4210059,7016765,9021555,12630177,21050295]⟩)
       (.leaf ⟨63196245,1704,[1206],[1,3,5,7,9,15,21,35,45,63,105,315,439,457,1317,1371,2195],[2285,3073,3199,3951,4113,6585,6855,9219,9597,15365,15995,19755,20565,27657,28791,46095,47985,138285,143955,200623,601869,1003115,1404361,1805607,3009345,4213083,7021805,9028035,12639249,21065415]⟩))
      (.node 63220815
       (.leaf ⟨63220815,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,419,479,1257,1437,2095],[2395,2933,3353,3771,4311,6285,7185,8799,10059,14665,16765,18855,21555,26397,30177,43995,50295,131985,150885,200701,602103,1003505,1404907,1806309,3010515,4214721,7024535,9031545,12644163,21073605]⟩)
       (.leaf ⟨63235935,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,547,1101,1641,1835],[2569,2735,3303,3829,4923,5505,7707,8205,11487,12845,16515,19145,23121,24615,34461,38535,57435,115605,172305,200749,602247,1003745,1405243,1806741,3011235,4215729,7026215,9033705,12647187,21078645]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves960Ok : leaves960.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves992 : Lookup :=
  .node 64025955
   (.node 63564795
    (.node 63432495
     (.node 63269955
      (.node 63257985
       (.leaf ⟨63257985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,491,1227,1473,2045],[2455,2863,3437,3681,4419,6135,7365,8589,10311,14315,17185,18405,22095,25767,30933,42945,51555,128835,154665,200819,602457,1004095,1405733,1807371,3012285,4217199,7028665,9036855,12651597,21085995]⟩)
       (.leaf ⟨63269955,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,569,1059,1707,1765],[2471,2845,3177,3983,5121,5295,7413,8535,11949,12355,15885,19915,22239,25605,35847,37065,59745,111195,179235,200857,602571,1004285,1405999,1807713,3012855,4217997,7029995,9038565,12653991,21089985]⟩))
      (.node 63402255
       (.leaf ⟨63402255,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,431,467,1293,1401,2155],[2335,3017,3269,3879,4203,6465,7005,9051,9807,15085,16345,19395,21015,27153,29421,45255,49035,135765,147105,201277,603831,1006385,1408939,1811493,3019155,4226817,7044695,9057465,12680451,21134085]⟩)
       (.leaf ⟨63432495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,577,1047,1731,1745],[2443,2885,3141,4039,5193,5235,7329,8655,12117,12215,15705,20195,21987,25965,36351,36645,60585,109935,181755,201373,604119,1006865,1409611,1812357,3020595,4228833,7048055,9061785,12686499,21144165]⟩)))
     (.node 63522585
      (.node 63492345
       (.leaf ⟨63492345,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,571,1059,1713,1765],[2471,2855,3177,3997,5139,5295,7413,8565,11991,12355,15885,19985,22239,25695,35973,37065,59955,111195,179865,201563,604689,1007815,1410941,1814067,3023445,4232823,7054705,9070335,12698469,21164115]⟩)
       (.leaf ⟨63522585,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,421,479,1263,1437,2105],[2395,2947,3353,3789,4311,6315,7185,8841,10059,14735,16765,18945,21555,26523,30177,44205,50295,132615,150885,201659,604977,1008295,1411613,1814931,3024885,4234839,7058065,9074655,12704517,21174195]⟩))
      (.node 63536445
       (.leaf ⟨63536445,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,503,1203,1509,2005],[2515,2807,3521,3609,4527,6015,7545,8421,10563,14035,17605,18045,22635,25263,31689,42105,52815,126315,158445,201703,605109,1008515,1411921,1815327,3025545,4235763,7059605,9076635,12707289,21178815]⟩)
       (.leaf ⟨63564795,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,541,1119,1623,1865],[2611,2705,3357,3787,4869,5595,7833,8115,11361,13055,16785,18935,23499,24345,34083,39165,56805,117495,170415,201793,605379,1008965,1412551,1816137,3026895,4237653,7062755,9080685,12712959,21188265]⟩))))
    (.node 63696465
     (.node 63652995
      (.node 63586845
       (.leaf ⟨63586845,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,337,599,1011,1685,1797],[2359,2995,3033,4193,5055,5391,7077,8985,11795,12579,15165,20965,21231,26955,35385,37737,62895,106155,188685,201863,605589,1009315,1413041,1816767,3027945,4239123,7065205,9083835,12717369,21195615]⟩)
       (.leaf ⟨63652995,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,509,1191,1527,1985],[2545,2779,3563,3573,4581,5955,7635,8337,10689,13895,17815,17865,22905,25011,32067,41685,53445,125055,160335,202073,606219,1010365,1414511,1818657,3031095,4243533,7072555,9093285,12730599,21217665]⟩))
      (.node 63666855
       (.leaf ⟨63666855,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,563,1077,1689,1795],[2513,2815,3231,3941,5067,5385,7539,8445,11823,12565,16155,19705,22617,25335,35469,37695,59115,113085,177345,202117,606351,1010585,1414819,1819053,3031755,4244457,7074095,9095265,12733371,21222285]⟩)
       (.leaf ⟨63696465,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,433,467,1299,1401,2165],[2335,3031,3269,3897,4203,6495,7005,9093,9807,15155,16345,19485,21015,27279,29421,45465,49035,136395,147105,202211,606633,1011055,1415477,1819899,3033165,4246431,7077385,9099495,12739293,21232155]⟩)))
     (.node 63772065
      (.node 63749385
       (.leaf ⟨63749385,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,439,461,1317,1383,2195],[2305,3073,3227,3951,4149,6585,6915,9219,9681,15365,16135,19755,20745,27657,29043,46095,48405,138285,145215,202379,607137,1011895,1416653,1821411,3035685,4249959,7083265,9107055,12749877,21249795]⟩)
       (.leaf ⟨63772065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,443,457,1329,1371,2215],[2285,3101,3199,3987,4113,6645,6855,9303,9597,15505,15995,19935,20565,27909,28791,46515,47985,139545,143955,202451,607353,1012255,1417157,1822059,3036765,4251471,7085785,9110295,12754413,21257355]⟩))
      (.node 63840735
       (.leaf ⟨63840735,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,521,1167,1563,1945],[2605,2723,3501,3647,4689,5835,7815,8169,10941,13615,17505,18235,23445,24507,32823,40845,54705,122535,164115,202669,608007,1013345,1418683,1824021,3040035,4256049,7093415,9120105,12768147,21280245]⟩)
       (.leaf ⟨64025955,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,439,463,1317,1389,2195],[2315,3073,3241,3951,4167,6585,6945,9219,9723,15365,16205,19755,20835,27657,29169,46095,48615,138285,145845,203257,609771,1016285,1422799,1829313,3048855,4268397,7113995,9146565,12805191,21341985]⟩)))))
   (.node 64330245
    (.node 64269765
     (.node 64159515
      (.node 64085805
       (.leaf ⟨64085805,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,523,1167,1569,1945],[2615,2723,3501,3661,4707,5835,7845,8169,10983,13615,17505,18305,23535,24507,32949,40845,54915,122535,164745,203447,610341,1017235,1424129,1831023,3051705,4272387,7120645,9155115,12817161,21361935]⟩)
       (.leaf ⟨64159515,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,353,577,1059,1731,1765],[2471,2885,3177,4039,5193,5295,7413,8655,12117,12355,15885,20195,22239,25965,36351,37065,60585,111195,181755,203681,611043,1018405,1425767,1833129,3055215,4277301,7128835,9165645,12831903,21386505]⟩))
      (.node 64162035
       (.leaf ⟨64162035,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,347,587,1041,1735,1761],[2429,2935,3123,4109,5205,5283,7287,8805,12145,12327,15615,20545,21861,26415,36435,36981,61635,109305,184905,203689,611067,1018445,1425823,1833201,3055335,4277469,7129115,9166005,12832407,21387345]⟩)
       (.leaf ⟨64269765,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,547,1119,1641,1865],[2611,2735,3357,3829,4923,5595,7833,8205,11487,13055,16785,19145,23499,24615,34461,39165,57435,117495,172305,204031,612093,1020155,1428217,1836279,3060465,4284651,7141085,9181395,12853953,21423255]⟩)))
     (.node 64288665
      (.node 64276695
       (.leaf ⟨64276695,1704,[1218],[1,3,5,7,9,15,21,35,45,63,105,315,419,487,1257,1461,2095],[2435,2933,3409,3771,4383,6285,7305,8799,10227,14665,17045,18855,21915,26397,30681,43995,51135,131985,153405,204053,612159,1020265,1428371,1836477,3060795,4285113,7141855,9182385,12855339,21425565]⟩)
       (.leaf ⟨64288665,1704,[1218],[1,3,5,7,9,15,21,35,45,63,105,315,409,499,1227,1497,2045],[2495,2863,3493,3681,4491,6135,7485,8589,10479,14315,17465,18405,22455,25767,31437,42945,52395,128835,157185,204091,612273,1020455,1428637,1836819,3061365,4285911,7143185,9184095,12857733,21429555]⟩))
      (.node 64294335
       (.leaf ⟨64294335,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,509,1203,1527,2005],[2545,2807,3563,3609,4581,6015,7635,8421,10689,14035,17815,18045,22905,25263,32067,42105,53445,126315,160335,204109,612327,1020545,1428763,1836981,3061635,4286289,7143815,9184905,12858867,21431445]⟩)
       (.leaf ⟨64330245,1704,[1218],[1,3,5,7,9,15,21,35,45,63,105,315,443,461,1329,1383,2215],[2305,3101,3227,3987,4149,6645,6915,9303,9681,15505,16135,19935,20745,27909,29043,46515,48405,139545,145215,204223,612669,1021115,1429561,1838007,3063345,4288683,7147805,9190035,12866049,21443415]⟩))))
    (.node 64571535
     (.node 64391985
      (.node 64345365
       (.leaf ⟨64345365,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,569,1077,1707,1795],[2513,2845,3231,3983,5121,5385,7539,8535,11949,12565,16155,19915,22617,25605,35847,37695,59745,113085,179235,204271,612813,1021355,1429897,1838439,3064065,4289691,7149485,9192195,12869073,21448455]⟩)
       (.leaf ⟨64391985,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,557,1101,1671,1835],[2569,2785,3303,3899,5013,5505,7707,8355,11697,12845,16515,19495,23121,25065,35091,38535,58485,115605,175455,204419,613257,1022095,1430933,1839771,3066285,4292799,7154665,9198855,12878397,21463995]⟩))
      (.node 64531845
       (.leaf ⟨64531845,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,349,587,1047,1745,1761],[2443,2935,3141,4109,5235,5283,7329,8805,12215,12327,15705,20545,21987,26415,36645,36981,61635,109935,184905,204863,614589,1024315,1434041,1843767,3072945,4302123,7170205,9218835,12906369,21510615]⟩)
       (.leaf ⟨64571535,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,571,1077,1713,1795],[2513,2855,3231,3997,5139,5385,7539,8565,11991,12565,16155,19985,22617,25695,35973,37695,59955,113085,179865,204989,614967,1024945,1434923,1844901,3074835,4304769,7174615,9224505,12914307,21523845]⟩)))
     (.node 64583505
      (.node 64579095
       (.leaf ⟨64579095,1704,[1218],[1,3,5,7,9,15,21,35,45,63,105,315,439,467,1317,1401,2195],[2335,3073,3269,3951,4203,6585,7005,9219,9807,15365,16345,19755,21015,27657,29421,46095,49035,138285,147105,205013,615039,1025065,1435091,1845117,3075195,4305273,7175455,9225585,12915819,21526365]⟩)
       (.leaf ⟨64583505,1704,[1218],[1,3,5,7,9,15,21,35,45,63,105,315,421,487,1263,1461,2105],[2435,2947,3409,3789,4383,6315,7305,8841,10227,14735,17045,18945,21915,26523,30681,44205,51135,132615,153405,205027,615081,1025135,1435189,1845243,3075405,4305567,7175945,9226215,12916701,21527835]⟩))
      (.node 64587285
       (.leaf ⟨64587285,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,541,1137,1623,1895],[2653,2705,3411,3787,4869,5685,7959,8115,11361,13265,17055,18935,23877,24345,34083,39795,56805,119385,170415,205039,615117,1025195,1435273,1845351,3075585,4305819,7176365,9226755,12917457,21529095]⟩)
       (.leaf ⟨64609335,1704,[1218],[1,3,5,7,9,15,21,35,45,63,105,315,443,463,1329,1389,2215],[2315,3101,3241,3987,4167,6645,6945,9303,9723,15505,16205,19935,20835,27909,29169,46515,48615,139545,145845,205109,615327,1025545,1435763,1845981,3076635,4307289,7178815,9229905,12921867,21536445]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves992Ok : leaves992.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves1024 : Lookup :=
  .node 65484405
   (.node 65167515
    (.node 65031435
     (.node 64804005
      (.node 64635795
       (.leaf ⟨64635795,1704,[1218],[1,3,5,7,9,15,21,35,45,63,105,315,449,457,1347,1371,2245],[2285,3143,3199,4041,4113,6735,6855,9429,9597,15715,15995,20205,20565,28287,28791,47145,47985,141435,143955,205193,615579,1025965,1436351,1846737,3077895,4309053,7181755,9233685,12927159,21545265]⟩)
       (.leaf ⟨64804005,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,503,1227,1509,2045],[2515,2863,3521,3681,4527,6135,7545,8589,10563,14315,17605,18405,22635,25767,31689,42945,52815,128835,158445,205727,617181,1028635,1440089,1851543,3085905,4320267,7200445,9257715,12960801,21601335]⟩))
      (.node 64804635
       (.leaf ⟨64804635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,419,491,1257,1473,2095],[2455,2933,3437,3771,4419,6285,7365,8799,10311,14665,17185,18855,22095,26397,30933,43995,51555,131985,154665,205729,617187,1028645,1440103,1851561,3085935,4320309,7200515,9257805,12960927,21601545]⟩)
       (.leaf ⟨65031435,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,431,479,1293,1437,2155],[2395,3017,3353,3879,4311,6465,7185,9051,10059,15085,16765,19395,21555,27153,30177,45255,50295,135765,150885,206449,619347,1032245,1445143,1858041,3096735,4335429,7225715,9290205,13006287,21677145]⟩)))
     (.node 65113965
      (.node 65085615
       (.leaf ⟨65085615,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,563,1101,1689,1835],[2569,2815,3303,3941,5067,5505,7707,8445,11823,12845,16515,19705,23121,25335,35469,38535,59115,115605,177345,206621,619863,1033105,1446347,1859589,3099315,4339041,7231735,9297945,13017123,21695205]⟩)
       (.leaf ⟨65113965,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,421,491,1263,1473,2105],[2455,2947,3437,3789,4419,6315,7365,8841,10311,14735,17185,18945,22095,26523,30933,44205,51555,132615,154665,206711,620133,1033555,1446977,1860399,3100665,4340931,7234885,9301995,13022793,21704655]⟩))
      (.node 65153655
       (.leaf ⟨65153655,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,521,1191,1563,1985],[2605,2779,3573,3647,4689,5955,7815,8337,10941,13895,17865,18235,23445,25011,32823,41685,54705,125055,164115,206837,620511,1034185,1447859,1861533,3102555,4343577,7239295,9307665,13030731,21717885]⟩)
       (.leaf ⟨65167515,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,443,467,1329,1401,2215],[2335,3101,3269,3987,4203,6645,7005,9303,9807,15505,16345,19935,21015,27909,29421,46515,49035,139545,147105,206881,620643,1034405,1448167,1861929,3103215,4344501,7240835,9309645,13033503,21722505]⟩))))
    (.node 65303595
     (.node 65250045
      (.node 65201535
       (.leaf ⟨65201535,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,449,461,1347,1383,2245],[2305,3143,3227,4041,4149,6735,6915,9429,9681,15715,16135,20205,20745,28287,29043,47145,48405,141435,145215,206989,620967,1034945,1448923,1862901,3104835,4346769,7244615,9314505,13040307,21733845]⟩)
       (.leaf ⟨65250045,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,359,577,1077,1731,1795],[2513,2885,3231,4039,5193,5385,7539,8655,12117,12565,16155,20195,22617,25965,36351,37695,60585,113085,181755,207143,621429,1035715,1450001,1864287,3107145,4350003,7250005,9321435,13050009,21750015]⟩))
      (.node 65268945
       (.leaf ⟨65268945,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,541,1149,1623,1915],[2681,2705,3447,3787,4869,5745,8043,8115,11361,13405,17235,18935,24129,24345,34083,40215,56805,120645,170415,207203,621609,1036015,1450421,1864827,3108045,4351263,7252105,9324135,13053789,21756315]⟩)
       (.leaf ⟨65303595,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,547,1137,1641,1895],[2653,2735,3411,3829,4923,5685,7959,8205,11487,13265,17055,19145,23877,24615,34461,39795,57435,119385,172305,207313,621939,1036565,1451191,1865817,3109695,4353573,7255955,9329085,13060719,21767865]⟩)))
     (.node 65403765
      (.node 65333205
       (.leaf ⟨65333205,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,433,479,1299,1437,2165],[2395,3031,3353,3897,4311,6495,7185,9093,10059,15155,16765,19485,21555,27279,30177,45465,50295,136395,150885,207407,622221,1037035,1451849,1866663,3111105,4355547,7259245,9333315,13066641,21777735]⟩)
       (.leaf ⟨65403765,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,523,1191,1569,1985],[2615,2779,3573,3661,4707,5955,7845,8337,10983,13895,17865,18305,23535,25011,32949,41685,54915,125055,164745,207631,622893,1038155,1453417,1868679,3114465,4360251,7267085,9343395,13080753,21801255]⟩))
      (.node 65444715
       (.leaf ⟨65444715,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,557,1119,1671,1865],[2611,2785,3357,3899,5013,5595,7833,8355,11697,13055,16785,19495,23499,25065,35091,39165,58485,117495,175455,207761,623283,1038805,1454327,1869849,3116415,4362981,7271635,9349245,13088943,21814905]⟩)
       (.leaf ⟨65484405,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,449,463,1347,1389,2245],[2315,3143,3241,4041,4167,6735,6945,9429,9723,15715,16205,20205,20835,28287,29169,47145,48615,141435,145845,207887,623661,1039435,1455209,1870983,3118305,4365627,7276045,9354915,13096881,21828135]⟩)))))
   (.node 66062745
    (.node 65860515
     (.node 65779245
      (.node 65577015
       (.leaf ⟨65577015,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,509,1227,1527,2045],[2545,2863,3563,3681,4581,6135,7635,8589,10689,14315,17815,18405,22905,25767,32067,42945,53445,128835,160335,208181,624543,1040905,1457267,1873629,3122715,4371801,7286335,9368145,13115403,21859005]⟩)
       (.leaf ⟨65779245,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,569,1101,1707,1835],[2569,2845,3303,3983,5121,5505,7707,8535,11949,12845,16515,19915,23121,25605,35847,38535,59745,115605,179235,208823,626469,1044115,1461761,1879407,3132345,4385283,7308805,9397035,13155849,21926415]⟩))
      (.node 65810115
       (.leaf ⟨65810115,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,521,1203,1563,2005],[2605,2807,3609,3647,4689,6015,7815,8421,10941,14035,18045,18235,23445,25263,32823,42105,54705,126315,164115,208921,626763,1044605,1462447,1880289,3133815,4387341,7312235,9401445,13162023,21936705]⟩)
       (.leaf ⟨65860515,1704,[1230],[1,3,5,7,9,15,21,35,45,63,105,315,419,499,1257,1497,2095],[2495,2933,3493,3771,4491,6285,7485,8799,10479,14665,17465,18855,22455,26397,31437,43995,52395,131985,157185,209081,627243,1045405,1463567,1881729,3136215,4390701,7317835,9408645,13172103,21953505]⟩)))
     (.node 66010455
      (.node 65992815
       (.leaf ⟨65992815,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,547,1149,1641,1915],[2681,2735,3447,3829,4923,5745,8043,8205,11487,13405,17235,19145,24129,24615,34461,40215,57435,120645,172305,209501,628503,1047505,1466507,1885509,3142515,4399521,7332535,9427545,13198563,21997605]⟩)
       (.leaf ⟨66010455,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,367,571,1101,1713,1835],[2569,2855,3303,3997,5139,5505,7707,8565,11991,12845,16515,19985,23121,25695,35973,38535,59955,115605,179865,209557,628671,1047785,1466899,1886013,3143355,4400697,7334495,9430065,13202091,22003485]⟩))
      (.node 66050145
       (.leaf ⟨66050145,1704,[1230],[1,3,5,7,9,15,21,35,45,63,105,315,449,467,1347,1401,2245],[2335,3143,3269,4041,4203,6735,7005,9429,9807,15715,16345,20205,21015,28287,29421,47145,49035,141435,147105,209683,629049,1048415,1467781,1887147,3145245,4403343,7338905,9435735,13210029,22016715]⟩)
       (.leaf ⟨66062745,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,523,1203,1569,2005],[2615,2807,3609,3661,4707,6015,7845,8421,10983,14035,18045,18305,23535,25263,32949,42105,54915,126315,164745,209723,629169,1048615,1468061,1887507,3145845,4404183,7340305,9437535,13212549,22020915]⟩))))
    (.node 66238515
     (.node 66149685
      (.node 66117555
       (.leaf ⟨66117555,1704,[1230],[1,3,5,7,9,15,21,35,45,63,105,315,431,487,1293,1461,2155],[2435,3017,3409,3879,4383,6465,7305,9051,10227,15085,17045,19395,21915,27153,30681,45255,51135,135765,153405,209897,629691,1049485,1469279,1889073,3148455,4407837,7346395,9445365,13223511,22039185]⟩)
       (.leaf ⟨66149685,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,563,1119,1689,1865],[2611,2815,3357,3941,5067,5595,7833,8445,11823,13055,16785,19705,23499,25335,35469,39165,59115,117495,177345,209999,629997,1049995,1469993,1889991,3149985,4409979,7349965,9449955,13229937,22049895]⟩))
      (.node 66174885
       (.leaf ⟨66174885,1704,[1230],[1,3,5,7,9,15,21,35,45,63,105,315,421,499,1263,1497,2105],[2495,2947,3493,3789,4491,6315,7485,8841,10479,14735,17465,18945,22455,26523,31437,44205,52395,132615,157185,210079,630237,1050395,1470553,1890711,3151185,4411659,7352765,9453555,13234977,22058295]⟩)
       (.leaf ⟨66238515,1704,[1230],[1,3,5,7,9,15,21,35,45,63,105,315,439,479,1317,1437,2195],[2395,3073,3353,3951,4311,6585,7185,9219,10059,15365,16765,19755,21555,27657,30177,46095,50295,138285,150885,210281,630843,1051405,1471967,1892529,3154215,4415901,7359835,9462645,13247703,22079505]⟩)))
     (.node 66363255
      (.node 66291435
       (.leaf ⟨66291435,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,541,1167,1623,1945],[2705,2723,3501,3787,4869,5835,8115,8169,11361,13615,17505,18935,24345,24507,34083,40845,56805,122535,170415,210449,631347,1052245,1473143,1894041,3156735,4419429,7365715,9470205,13258287,22097145]⟩)
       (.leaf ⟨66363255,1704,[774,1230],[1,3,5,7,9,15,21,35,45,63,105,315,457,461,1371,1383,2285],[2305,3199,3227,4113,4149,6855,6915,9597,9681,15995,16135,20565,20745,28791,29043,47985,48405,143955,145215,210677,632031,1053385,1474739,1896093,3160155,4424217,7373695,9480465,13272651,22121085]⟩))
      (.node 66388455
       (.leaf ⟨66388455,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,419,503,1257,1509,2095],[2515,2933,3521,3771,4527,6285,7545,8799,10563,14665,17605,18855,22635,26397,31689,43995,52815,131985,158445,210757,632271,1053785,1475299,1896813,3161355,4425897,7376495,9484065,13277691,22129485]⟩)
       (.leaf ⟨66424365,1704,[1230],[1,3,5,7,9,15,21,35,45,63,105,315,433,487,1299,1461,2165],[2435,3031,3409,3897,4383,6495,7305,9093,10227,15155,17045,19485,21915,27279,30681,45465,51135,136395,153405,210871,632613,1054355,1476097,1897839,3163065,4428291,7380485,9489195,13284873,22141455]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves1024Ok : leaves1024.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves1056 : Lookup :=
  .node 67380705
   (.node 67026645
    (.node 66705345
     (.node 66651165
      (.node 66497445
       (.leaf ⟨66497445,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,557,1137,1671,1895],[2653,2785,3411,3899,5013,5685,7959,8355,11697,13265,17055,19495,23877,25065,35091,39795,58485,119385,175455,211103,633309,1055515,1477721,1899927,3166545,4433163,7388605,9499635,13299489,22165815]⟩)
       (.leaf ⟨66651165,1704,[774,1230],[1,3,5,7,9,15,21,35,45,63,105,315,457,463,1371,1389,2285],[2315,3199,3241,4113,4167,6855,6945,9597,9723,15995,16205,20565,20835,28791,29169,47985,48615,143955,145845,211591,634773,1057955,1481137,1904319,3173865,4443411,7405685,9521595,13330233,22217055]⟩))
      (.node 66660615
       (.leaf ⟨66660615,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,431,491,1293,1473,2155],[2455,3017,3437,3879,4419,6465,7365,9051,10311,15085,17185,19395,22095,27153,30933,45255,51555,135765,154665,211621,634863,1058105,1481347,1904589,3174315,4444041,7406735,9522945,13332123,22220205]⟩)
       (.leaf ⟨66705345,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,421,503,1263,1509,2105],[2515,2947,3521,3789,4527,6315,7545,8841,10563,14735,17605,18945,22635,26523,31689,44205,52815,132615,158445,211763,635289,1058815,1482341,1905867,3176445,4447023,7411705,9529335,13341069,22235115]⟩)))
     (.node 66854655
      (.node 66842055
       (.leaf ⟨66842055,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,443,479,1329,1437,2215],[2395,3101,3353,3987,4311,6645,7185,9303,10059,15505,16765,19935,21555,27909,30177,46515,50295,139545,150885,212197,636591,1060985,1485379,1909773,3182955,4456137,7426895,9548865,13368411,22280685]⟩)
       (.leaf ⟨66854655,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,373,569,1119,1707,1865],[2611,2845,3357,3983,5121,5595,7833,8535,11949,13055,16785,19915,23499,25605,35847,39165,59745,117495,179235,212237,636711,1061185,1485659,1910133,3183555,4456977,7428295,9550665,13370931,22284885]⟩))
      (.node 66969945
       (.leaf ⟨66969945,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,433,491,1299,1473,2165],[2455,3031,3437,3897,4419,6495,7365,9093,10311,15155,17185,19485,22095,27279,30933,45465,51555,136395,154665,212603,637809,1063015,1488221,1913427,3189045,4464663,7441105,9567135,13393989,22323315]⟩)
       (.leaf ⟨67026645,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,547,1167,1641,1945],[2723,2735,3501,3829,4923,5835,8169,8205,11487,13615,17505,19145,24507,24615,34461,40845,57435,122535,172305,212783,638349,1063915,1489481,1915047,3191745,4468443,7447405,9575235,13405329,22342215]⟩))))
    (.node 67213755
     (.node 67180365
      (.node 67123035
       (.leaf ⟨67123035,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,521,1227,1563,2045],[2605,2863,3647,3681,4689,6135,7815,8589,10941,14315,18235,18405,23445,25767,32823,42945,54705,128835,164115,213089,639267,1065445,1491623,1917801,3196335,4474869,7458115,9589005,13424607,22374345]⟩)
       (.leaf ⟨67180365,1704,[1242],[1,3,5,7,9,15,21,35,45,63,105,315,419,509,1257,1527,2095],[2545,2933,3563,3771,4581,6285,7635,8799,10689,14665,17815,18855,22905,26397,32067,43995,53445,131985,160335,213271,639813,1066355,1492897,1919439,3199065,4478691,7464485,9597195,13436073,22393455]⟩))
      (.node 67199265
       (.leaf ⟨67199265,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,557,1149,1671,1915],[2681,2785,3447,3899,5013,5745,8043,8355,11697,13405,17235,19495,24129,25065,35091,40215,58485,120645,175455,213331,639993,1066655,1493317,1919979,3199965,4479951,7466585,9599895,13439853,22399755]⟩)
       (.leaf ⟨67213755,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,563,1137,1689,1895],[2653,2815,3411,3941,5067,5685,7959,8445,11823,13265,17055,19705,23877,25335,35469,39795,59115,119385,177345,213377,640131,1066885,1493639,1920393,3200655,4480917,7468195,9601965,13442751,22404585]⟩)))
     (.node 67234545
      (.node 67226985
       (.leaf ⟨67226985,1704,[774],[1,3,5,7,9,15,21,35,45,63,105,315,457,467,1371,1401,2285],[2335,3199,3269,4113,4203,6855,7005,9597,9807,15995,16345,20565,21015,28791,29421,47985,49035,143955,147105,213419,640257,1067095,1493933,1920771,3201285,4481799,7469665,9603855,13445397,22408995]⟩)
       (.leaf ⟨67234545,1704,[774],[1,3,5,7,9,15,21,35,45,63,105,315,461,463,1383,1389,2305,2315,3227],[3241,4149,4167,6915,6945,9681,9723,16135,16205,20745,20835,29043,29169,48405,48615,145215,145845,213443,640329,1067215,1494101,1920987,3201645,4482303,7470505,9604935,13446909,22411515]⟩))
      (.node 67344795
       (.leaf ⟨67344795,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,439,487,1317,1461,2195],[2435,3073,3409,3951,4383,6585,7305,9219,10227,15365,17045,19755,21915,27657,30681,46095,51135,138285,153405,213793,641379,1068965,1496551,1924137,3206895,4489653,7482755,9620685,13468959,22448265]⟩)
       (.leaf ⟨67380705,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,523,1227,1569,2045],[2615,2863,3661,3681,4707,6135,7845,8589,10983,14315,18305,18405,23535,25767,32949,42945,54915,128835,164745,213907,641721,1069535,1497349,1925163,3208605,4492047,7486745,9625815,13476141,22460235]⟩)))))
   (.node 67930065
    (.node 67747365
     (.node 67654755
      (.node 67501035
       (.leaf ⟨67501035,1704,[1242],[1,3,5,7,9,15,21,35,45,63,105,315,421,509,1263,1527,2105],[2545,2947,3563,3789,4581,6315,7635,8841,10689,14735,17815,18945,22905,26523,32067,44205,53445,132615,160335,214289,642867,1071445,1500023,1928601,3214335,4500069,7500115,9643005,13500207,22500345]⟩)
       (.leaf ⟨67654755,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,541,1191,1623,1985],[2705,2779,3573,3787,4869,5955,8115,8337,11361,13895,17865,18935,24345,25011,34083,41685,56805,125055,170415,214777,644331,1073885,1503439,1932993,3221655,4510317,7517195,9664965,13530951,22551585]⟩))
      (.node 67746735
       (.leaf ⟨67746735,1704,[1242],[1,3,5,7,9,15,21,35,45,63,105,315,431,499,1293,1497,2155],[2495,3017,3493,3879,4491,6465,7485,9051,10479,15085,17465,19395,22455,27153,31437,45255,52395,135765,157185,215069,645207,1075345,1505483,1935621,3226035,4516449,7527415,9678105,13549347,22582245]⟩)
       (.leaf ⟨67747365,1704,[1242],[1,3,5,7,9,15,21,35,45,63,105,315,449,479,1347,1437,2245],[2395,3143,3353,4041,4311,6735,7185,9429,10059,15715,16765,20205,21555,28287,30177,47145,50295,141435,150885,215071,645213,1075355,1505497,1935639,3226065,4516491,7527485,9678195,13549473,22582455]⟩)))
     (.node 67897935
      (.node 67815405
       (.leaf ⟨67815405,1704,[774,1242],[1,3,5,7,9,15,21,35,45,63,105,315,461,467,1383,1401,2305],[2335,3227,3269,4149,4203,6915,7005,9681,9807,16135,16345,20745,21015,29043,29421,48405,49035,145215,147105,215287,645861,1076435,1507009,1937583,3229305,4521027,7535045,9687915,13563081,22605135]⟩)
       (.leaf ⟨67897935,1704,[1242],[1,3,5,7,9,15,21,35,45,63,105,315,439,491,1317,1473,2195],[2455,3073,3437,3951,4419,6585,7365,9219,10311,15365,17185,19755,22095,27657,30933,46095,51555,138285,154665,215549,646647,1077745,1508843,1939941,3233235,4526529,7544215,9699705,13579587,22632645]⟩))
      (.node 67923135
       (.leaf ⟨67923135,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,383,563,1149,1689,1915],[2681,2815,3447,3941,5067,5745,8043,8445,11823,13405,17235,19705,24129,25335,35469,40215,59115,120645,177345,215629,646887,1078145,1509403,1940661,3234435,4528209,7547015,9703305,13584627,22641045]⟩)
       (.leaf ⟨67930065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,379,569,1137,1707,1895],[2653,2845,3411,3983,5121,5685,7959,8535,11949,13265,17055,19915,23877,25605,35847,39795,59745,119385,179235,215651,646953,1078255,1509557,1940859,3234765,4528671,7547785,9704295,13586013,22643355]⟩))))
    (.node 68251995
     (.node 68061105
      (.node 67958415
       (.leaf ⟨67958415,1704,[1242],[1,3,5,7,9,15,21,35,45,63,105,315,443,487,1329,1461,2215],[2435,3101,3409,3987,4383,6645,7305,9303,10227,15505,17045,19935,21915,27909,30681,46515,51135,139545,153405,215741,647223,1078705,1510187,1941669,3236115,4530561,7550935,9708345,13591683,22652805]⟩)
       (.leaf ⟨68061105,1704,[1242],[1,3,5,7,9,15,21,35,45,63,105,315,433,499,1299,1497,2165],[2495,3031,3493,3897,4491,6495,7485,9093,10479,15155,17465,19485,22455,27279,31437,45465,52395,136395,157185,216067,648201,1080335,1512469,1944603,3241005,4537407,7562345,9723015,13612221,22687035]⟩))
      (.node 68109615
       (.leaf ⟨68109615,1704,[774,1242],[1,3,5,7,9,15,21,35,45,63,105,315,463,467,1389,1401,2315],[2335,3241,3269,4167,4203,6945,7005,9723,9807,16205,16345,20835,21015,29169,29421,48615,49035,145845,147105,216221,648663,1081105,1513547,1945989,3243315,4540641,7567735,9729945,13621923,22703205]⟩)
       (.leaf ⟨68251995,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,557,1167,1671,1945],[2723,2785,3501,3899,5013,5835,8169,8355,11697,13615,17505,19495,24507,25065,35091,40845,58485,122535,175455,216673,650019,1083365,1516711,1950057,3250095,4550133,7583555,9750285,13650399,22750665]⟩)))
     (.node 68336415
      (.node 68289795
       (.leaf ⟨68289795,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,431,503,1293,1509,2155],[2515,3017,3521,3879,4527,6465,7545,9051,10563,15085,17605,19395,22635,27153,31689,45255,52815,135765,158445,216793,650379,1083965,1517551,1951137,3251895,4552653,7587755,9755685,13657959,22763265]⟩)
       (.leaf ⟨68336415,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,541,1203,1623,2005],[2705,2807,3609,3787,4869,6015,8115,8421,11361,14035,18045,18935,24345,25263,34083,42105,56805,126315,170415,216941,650823,1084705,1518587,1952469,3254115,4555761,7592935,9762345,13667283,22778805]⟩))
      (.node 68405085
       (.leaf ⟨68405085,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,547,1191,1641,1985],[2735,2779,3573,3829,4923,5955,8205,8337,11487,13895,17865,19145,24615,25011,34461,41685,57435,125055,172305,217159,651477,1085795,1520113,1954431,3257385,4560339,7600565,9772155,13681017,22801695]⟩)
       (.leaf ⟨68516595,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,443,491,1329,1473,2215],[2455,3101,3437,3987,4419,6645,7365,9303,10311,15505,17185,19935,22095,27909,30933,46515,51555,139545,154665,217513,652539,1087565,1522591,1957617,3262695,4567773,7612955,9788085,13703319,22838865]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves1056Ok : leaves1056.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves1088 : Lookup :=
  .node 69632955
   (.node 69092415
    (.node 68954445
     (.node 68764185
      (.node 68606685
       (.leaf ⟨68606685,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,433,503,1299,1509,2165],[2515,3031,3521,3897,4527,6495,7545,9093,10563,15155,17605,19485,22635,27279,31689,45465,52815,136395,158445,217799,653397,1088995,1524593,1960191,3266985,4573779,7622965,9800955,13721337,22868895]⟩)
       (.leaf ⟨68764185,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,419,521,1257,1563,2095],[2605,2933,3647,3771,4689,6285,7815,8799,10941,14665,18235,18855,23445,26397,32823,43995,54705,131985,164115,218299,654897,1091495,1528093,1964691,3274485,4584279,7640465,9823455,13752837,22921395]⟩))
      (.node 68878845
       (.leaf ⟨68878845,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,449,487,1347,1461,2245],[2435,3143,3409,4041,4383,6735,7305,9429,10227,15715,17045,20205,21915,28287,30681,47145,51135,141435,153405,218663,655989,1093315,1530641,1967967,3279945,4591923,7653205,9839835,13775769,22959615]⟩)
       (.leaf ⟨68954445,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,457,479,1371,1437,2285],[2395,3199,3353,4113,4311,6855,7185,9597,10059,15995,16765,20565,21555,28791,30177,47985,50295,143955,150885,218903,656709,1094515,1532321,1970127,3283545,4596963,7661605,9850635,13790889,22984815]⟩)))
     (.node 69004215
      (.node 68987205
       (.leaf ⟨68987205,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,389,563,1167,1689,1945],[2723,2815,3501,3941,5067,5835,8169,8445,11823,13615,17505,19705,24507,25335,35469,40845,59115,122535,177345,219007,657021,1095035,1533049,1971063,3285105,4599147,7665245,9855315,13797441,22995735]⟩)
       (.leaf ⟨69004215,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,439,499,1317,1497,2195],[2495,3073,3493,3951,4491,6585,7485,9219,10479,15365,17465,19755,22455,27657,31437,46095,52395,138285,157185,219061,657183,1095305,1533427,1971549,3285915,4600281,7667135,9857745,13800843,23001405]⟩))
      (.node 69028155
       (.leaf ⟨69028155,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,419,523,1257,1569,2095],[2615,2933,3661,3771,4707,6285,7845,8799,10983,14665,18305,18855,23535,26397,32949,43995,54915,131985,164745,219137,657411,1095685,1533959,1972233,3287055,4601877,7669795,9861165,13805631,23009385]⟩)
       (.leaf ⟨69092415,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,421,521,1263,1563,2105],[2605,2947,3647,3789,4689,6315,7815,8841,10941,14735,18235,18945,23445,26523,32823,44205,54705,132615,164115,219341,658023,1096705,1535387,1974069,3290115,4606161,7676935,9870345,13818483,23030805]⟩))))
    (.node 69425055
     (.node 69104385
      (.node 69094305
       (.leaf ⟨69094305,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,547,1203,1641,2005],[2735,2807,3609,3829,4923,6015,8205,8421,11487,14035,18045,19145,24615,25263,34461,42105,57435,126315,172305,219347,658041,1096735,1535429,1974123,3290205,4606287,7677145,9870615,13818861,23031435]⟩)
       (.leaf ⟨69104385,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,431,509,1293,1527,2155],[2545,3017,3563,3879,4581,6465,7635,9051,10689,15085,17815,19395,22905,27153,32067,45255,53445,135765,160335,219379,658137,1096895,1535653,1974411,3290685,4606959,7678265,9872055,13820877,23034795]⟩))
      (.node 69357645
       (.leaf ⟨69357645,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,421,523,1263,1569,2105],[2615,2947,3661,3789,4707,6315,7845,8841,10983,14735,18305,18945,23535,26523,32949,44205,54915,132615,164745,220183,660549,1100915,1541281,1981647,3302745,4623843,7706405,9908235,13871529,23119215]⟩)
       (.leaf ⟨69425055,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,433,509,1299,1527,2165],[2545,3031,3563,3897,4581,6495,7635,9093,10689,15155,17815,19485,22905,27279,32067,45465,53445,136395,160335,220397,661191,1101985,1542779,1983573,3305955,4628337,7713895,9917865,13885011,23141685]⟩)))
     (.node 69557355
      (.node 69444585
       (.leaf ⟨69444585,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,449,491,1347,1473,2245],[2455,3143,3437,4041,4419,6735,7365,9429,10311,15715,17185,20205,22095,28287,30933,47145,51555,141435,154665,220459,661377,1102295,1543213,1984131,3306885,4629639,7716065,9920655,13888917,23148195]⟩)
       (.leaf ⟨69557355,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,439,503,1317,1509,2195],[2515,3073,3521,3951,4527,6585,7545,9219,10563,15365,17605,19755,22635,27657,31689,46095,52815,138285,158445,220817,662451,1104085,1545719,1987353,3312255,4637157,7728595,9936765,13911471,23185785]⟩))
      (.node 69557985
       (.leaf ⟨69557985,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,461,479,1383,1437,2305],[2395,3227,3353,4149,4311,6915,7185,9681,10059,16135,16765,20745,21555,29043,30177,48405,50295,145215,150885,220819,662457,1104095,1545733,1987371,3312285,4637199,7728665,9936855,13911597,23185995]⟩)
       (.leaf ⟨69632955,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,443,499,1329,1497,2215],[2495,3101,3493,3987,4491,6645,7485,9303,10479,15505,17465,19935,22455,27909,31437,46515,52395,139545,157185,221057,663171,1105285,1547399,1989513,3315855,4642197,7736995,9947565,13926591,23210985]⟩)))))
   (.node 70463295
    (.node 70106085
     (.node 69699735
      (.node 69655635
       (.leaf ⟨69655635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,397,557,1191,1671,1985],[2779,2785,3573,3899,5013,5955,8337,8355,11697,13895,17865,19495,25011,25065,35091,41685,58485,125055,175455,221129,663387,1105645,1547903,1990161,3316935,4643709,7739515,9950805,13931127,23218545]⟩)
       (.leaf ⟨69699735,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,541,1227,1623,2045],[2705,2863,3681,3787,4869,6135,8115,8589,11361,14315,18405,18935,24345,25767,34083,42945,56805,128835,170415,221269,663807,1106345,1548883,1991421,3319035,4646649,7744415,9957105,13939947,23233245]⟩))
      (.node 69859755
       (.leaf ⟨69859755,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,463,479,1389,1437,2315],[2395,3241,3353,4167,4311,6945,7185,9723,10059,16205,16765,20835,21555,29169,30177,48615,50295,145845,150885,221777,665331,1108885,1552439,1995993,3326655,4657317,7762195,9979965,13971951,23286585]⟩)
       (.leaf ⟨70106085,1704,[1254],[1,3,5,7,9,15,21,35,45,63,105,315,457,487,1371,1461,2285],[2435,3199,3409,4113,4383,6855,7305,9597,10227,15995,17045,20565,21915,28791,30681,47985,51135,143955,153405,222559,667677,1112795,1557913,2003031,3338385,4673739,7789565,10015155,14021217,23368695]⟩)))
     (.node 70357455
      (.node 70191135
       (.leaf ⟨70191135,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,443,503,1329,1509,2215],[2515,3101,3521,3987,4527,6645,7545,9303,10563,15505,17605,19935,22635,27909,31689,46515,52815,139545,158445,222829,668487,1114145,1559803,2005461,3342435,4679409,7799015,10027305,14038227,23397045]⟩)
       (.leaf ⟨70357455,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,401,557,1203,1671,2005],[2785,2807,3609,3899,5013,6015,8355,8421,11697,14035,18045,19495,25065,25263,35091,42105,58485,126315,175455,223357,670071,1116785,1563499,2010213,3350355,4690497,7817495,10051065,14071491,23452485]⟩))
      (.node 70387065
       (.leaf ⟨70387065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,439,509,1317,1527,2195],[2545,3073,3563,3951,4581,6585,7635,9219,10689,15365,17815,19755,22905,27657,32067,46095,53445,138285,160335,223451,670353,1117255,1564157,2011059,3351765,4692471,7820785,10055295,14077413,23462355]⟩)
       (.leaf ⟨70463295,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,467,479,1401,1437,2335],[2395,3269,3353,4203,4311,7005,7185,9807,10059,16345,16765,21015,21555,29421,30177,49035,50295,147105,150885,223693,671079,1118465,1565851,2013237,3355395,4697553,7829255,10066185,14092659,23487765]⟩))))
    (.node 70719705
     (.node 70576065
      (.node 70472745
       (.leaf ⟨70472745,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,409,547,1227,1641,2045],[2735,2863,3681,3829,4923,6135,8205,8589,11487,14315,18405,19145,24615,25767,34461,42945,57435,128835,172305,223723,671169,1118615,1566061,2013507,3355845,4698183,7830305,10067535,14094549,23490915]⟩)
       (.leaf ⟨70576065,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,449,499,1347,1497,2245],[2495,3143,3493,4041,4491,6735,7485,9429,10479,15715,17465,20205,22455,28287,31437,47145,52395,141435,157185,224051,672153,1120255,1568357,2016459,3360765,4705071,7841785,10082295,14115213,23525355]⟩))
      (.node 70681905
       (.leaf ⟨70681905,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,457,491,1371,1473,2285],[2455,3199,3437,4113,4419,6855,7365,9597,10311,15995,17185,20565,22095,28791,30933,47985,51555,143955,154665,224387,673161,1121935,1570709,2019483,3365805,4712127,7853545,10097415,14136381,23560635]⟩)
       (.leaf ⟨70719705,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,461,487,1383,1461,2305],[2435,3227,3409,4149,4383,6915,7305,9681,10227,16135,17045,20745,21915,29043,30681,48405,51135,145215,153405,224507,673521,1122535,1571549,2020563,3367605,4714647,7857745,10102815,14143941,23573235]⟩)))
     (.node 71005095
      (.node 70733565
       (.leaf ⟨70733565,1704,[1266],[1,3,5,7,9,15,21,35,45,63,105,315,431,521,1293,1563,2155],[2605,3017,3647,3879,4689,6465,7815,9051,10941,15085,18235,19395,23445,27153,32823,45255,54705,135765,164115,224551,673653,1122755,1571857,2020959,3368265,4715571,7859285,10104795,14146713,23577855]⟩)
       (.leaf ⟨71005095,1704,[1266],[1,3,5,7,9,15,21,35,45,63,105,315,431,523,1293,1569,2155],[2615,3017,3661,3879,4707,6465,7845,9051,10983,15085,18305,19395,23535,27153,32949,45255,54915,135765,164745,225413,676239,1127065,1577891,2028717,3381195,4733673,7889455,10143585,14201019,23668365]⟩))
      (.node 71026515
       (.leaf ⟨71026515,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,463,487,1389,1461,2315],[2435,3241,3409,4167,4383,6945,7305,9723,10227,16205,17045,20835,21915,29169,30681,48615,51135,145845,153405,225481,676443,1127405,1578367,2029329,3382215,4735101,7891835,10146645,14205303,23675505]⟩)
       (.leaf ⟨71028405,1704,[1266],[1,3,5,7,9,15,21,35,45,63,105,315,443,509,1329,1527,2215],[2545,3101,3563,3987,4581,6645,7635,9303,10689,15505,17815,19935,22905,27909,32067,46515,53445,139545,160335,225487,676461,1127435,1578409,2029383,3382305,4735227,7892045,10146915,14205681,23676135]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves1088Ok : leaves1088.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves1120 : Lookup :=
  .node 72702945
   (.node 71744715
    (.node 71334585
     (.node 71141805
      (.node 71061795
       (.leaf ⟨71061795,1704,[1266],[1,3,5,7,9,15,21,35,45,63,105,315,433,521,1299,1563,2165],[2605,3031,3647,3897,4689,6495,7815,9093,10941,15155,18235,19485,23445,27279,32823,45465,54705,136395,164115,225593,676779,1127965,1579151,2030337,3383895,4737453,7895755,10151685,14212359,23687265]⟩)
       (.leaf ⟨71141805,1704,[1266],[1,3,5,7,9,15,21,35,45,63,105,315,449,503,1347,1509,2245],[2515,3143,3521,4041,4527,6735,7545,9429,10563,15715,17605,20205,22635,28287,31689,47145,52815,141435,158445,225847,677541,1129235,1580929,2032623,3387705,4742787,7904645,10163115,14228361,23713935]⟩))
      (.node 71300565
       (.leaf ⟨71300565,1704,[1266],[1,3,5,7,9,15,21,35,45,63,105,315,461,491,1383,1473,2305],[2455,3227,3437,4149,4419,6915,7365,9681,10311,16135,17185,20745,22095,29043,30933,48405,51555,145215,154665,226351,679053,1131755,1584457,2037159,3395265,4753371,7922285,10185795,14260113,23766855]⟩)
       (.leaf ⟨71334585,1704,[1266],[1,3,5,7,9,15,21,35,45,63,105,315,433,523,1299,1569,2165],[2615,3031,3661,3897,4707,6495,7845,9093,10983,15155,18305,19485,23535,27279,32949,45465,54915,136395,164745,226459,679377,1132295,1585213,2038131,3396885,4755639,7926065,10190655,14266917,23778195]⟩)))
     (.node 71609895
      (.node 71403885
       (.leaf ⟨71403885,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,419,541,1257,1623,2095],[2705,2933,3771,3787,4869,6285,8115,8799,11361,14665,18855,18935,24345,26397,34083,43995,56805,131985,170415,226679,680037,1133395,1586753,2040111,3400185,4760259,7933765,10200555,14280777,23801295]⟩)
       (.leaf ⟨71609895,1704,[1266],[1,3,5,7,9,15,21,35,45,63,105,315,463,491,1389,1473,2315],[2455,3241,3437,4167,4419,6945,7365,9723,10311,16205,17185,20835,22095,29169,30933,48615,51555,145845,154665,227333,681999,1136665,1591331,2045997,3409995,4773993,7956655,10229985,14321979,23869965]⟩))
      (.node 71640135
       (.leaf ⟨71640135,1704,[1266],[1,3,5,7,9,15,21,35,45,63,105,315,467,487,1401,1461,2335],[2435,3269,3409,4203,4383,7005,7305,9807,10227,16345,17045,21015,21915,29421,30681,49035,51135,147105,153405,227429,682287,1137145,1592003,2046861,3411435,4776009,7960015,10234305,14328027,23880045]⟩)
       (.leaf ⟨71744715,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,421,541,1263,1623,2105],[2705,2947,3787,3789,4869,6315,8115,8841,11361,14735,18935,18945,24345,26523,34083,44205,56805,132615,170415,227761,683283,1138805,1594327,2049849,3416415,4782981,7971635,10249245,14348943,23914905]⟩))))
    (.node 72228555
     (.node 71990415
      (.node 71833545
       (.leaf ⟨71833545,1704,[1266],[1,3,5,7,9,15,21,35,45,63,105,315,457,499,1371,1497,2285],[2495,3199,3493,4113,4491,6855,7485,9597,10479,15995,17465,20565,22455,28791,31437,47985,52395,143955,157185,228043,684129,1140215,1596301,2052387,3420645,4788903,7981505,10261935,14366709,23944515]⟩)
       (.leaf ⟨71990415,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,449,509,1347,1527,2245],[2545,3143,3563,4041,4581,6735,7635,9429,10689,15715,17815,20205,22905,28287,32067,47145,53445,141435,160335,228541,685623,1142705,1599787,2056869,3428115,4799361,7998935,10284345,14398083,23996805]⟩))
      (.node 72046485
       (.leaf ⟨72046485,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,439,521,1317,1563,2195],[2605,3073,3647,3951,4689,6585,7815,9219,10941,15365,18235,19755,23445,27657,32823,46095,54705,138285,164115,228719,686157,1143595,1601033,2058471,3430785,4803099,8005165,10292355,14409297,24015495]⟩)
       (.leaf ⟨72228555,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,467,491,1401,1473,2335],[2455,3269,3437,4203,4419,7005,7365,9807,10311,16345,17185,21015,22095,29421,30933,49035,51555,147105,154665,229297,687891,1146485,1605079,2063673,3439455,4815237,8025395,10318365,14445711,24076185]⟩)))
     (.node 72409365
      (.node 72323055
       (.leaf ⟨72323055,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,439,523,1317,1569,2195],[2615,3073,3661,3951,4707,6585,7845,9219,10983,15365,18305,19755,23535,27657,32949,46095,54915,138285,164745,229597,688791,1147985,1607179,2066373,3443955,4821537,8035895,10331865,14464611,24107685]⟩)
       (.leaf ⟨72409365,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,457,503,1371,1509,2285],[2515,3199,3521,4113,4527,6855,7545,9597,10563,15995,17605,20565,22635,28791,31689,47985,52815,143955,158445,229871,689613,1149355,1609097,2068839,3448065,4827291,8045485,10344195,14481873,24136455]⟩))
      (.node 72462285
       (.leaf ⟨72462285,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,461,499,1383,1497,2305],[2495,3227,3493,4149,4491,6915,7485,9681,10479,16135,17465,20745,22455,29043,31437,48405,52395,145215,157185,230039,690117,1150195,1610273,2070351,3450585,4830819,8051365,10351755,14492457,24154095]⟩)
       (.leaf ⟨72702945,1704,[1278],[1,3,5,7,9,15,21,35,45,63,105,315,443,521,1329,1563,2215],[2605,3101,3647,3987,4689,6645,7815,9303,10941,15505,18235,19935,23445,27909,32823,46515,54705,139545,164115,230803,692409,1154015,1615621,2077227,3462045,4846863,8078105,10386135,14540589,24234315]⟩)))))
   (.node 73687635
    (.node 73273095
     (.node 72982035
      (.node 72776655
       (.leaf ⟨72776655,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,463,499,1389,1497,2315],[2495,3241,3493,4167,4491,6945,7485,9723,10479,16205,17465,20835,22455,29169,31437,48615,52395,145845,157185,231037,693111,1155185,1617259,2079333,3465555,4851777,8086295,10396665,14555331,24258885]⟩)
       (.leaf ⟨72982035,1704,[1278],[1,3,5,7,9,15,21,35,45,63,105,315,443,523,1329,1569,2215],[2615,3101,3661,3987,4707,6645,7845,9303,10983,15505,18305,19935,23535,27909,32949,46515,54915,139545,164745,231689,695067,1158445,1621823,2085201,3475335,4865469,8109115,10426005,14596407,24327345]⟩))
      (.node 73043145
       (.leaf ⟨73043145,1704,[1278],[1,3,5,7,9,15,21,35,45,63,105,315,461,503,1383,1509,2305],[2515,3227,3521,4149,4527,6915,7545,9681,10563,16135,17605,20745,22635,29043,31689,48405,52815,145215,158445,231883,695649,1159415,1623181,2086947,3478245,4869543,8115905,10434735,14608629,24347715]⟩)
       (.leaf ⟨73273095,1704,[1278],[1,3,5,7,9,15,21,35,45,63,105,315,457,509,1371,1527,2285],[2545,3199,3563,4113,4581,6855,7635,9597,10689,15995,17815,20565,22905,28791,32067,47985,53445,143955,160335,232613,697839,1163065,1628291,2093517,3489195,4884873,8141455,10467585,14654619,24424365]⟩)))
     (.node 73405395
      (.node 73360035
       (.leaf ⟨73360035,1704,[1278],[1,3,5,7,9,15,21,35,45,63,105,315,463,503,1389,1509,2315],[2515,3241,3521,4167,4527,6945,7545,9723,10563,16205,17605,20835,22635,29169,31689,48615,52815,145845,158445,232889,698667,1164445,1630223,2096001,3493335,4890669,8151115,10480005,14672007,24453345]⟩)
       (.leaf ⟨73405395,1704,[1278],[1,3,5,7,9,15,21,35,45,63,105,315,467,499,1401,1497,2335],[2495,3269,3493,4203,4491,7005,7485,9807,10479,16345,17465,21015,22455,29421,31437,49035,52395,147105,157185,233033,699099,1165165,1631231,2097297,3495495,4893693,8156155,10486485,14681079,24468465]⟩))
      (.node 73480995
       (.leaf ⟨73480995,1704,[1278],[1,3,5,7,9,15,21,35,45,63,105,315,479,487,1437,1461,2395],[2435,3353,3409,4311,4383,7185,7305,10059,10227,16765,17045,21555,21915,30177,30681,50295,51135,150885,153405,233273,699819,1166365,1632911,2099457,3499095,4898733,8164555,10497285,14696199,24493665]⟩)
       (.leaf ⟨73687635,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,449,521,1347,1563,2245],[2605,3143,3647,4041,4689,6735,7815,9429,10941,15715,18235,20205,23445,28287,32823,47145,54705,141435,164115,233929,701787,1169645,1637503,2105361,3508935,4912509,8187515,10526805,14737527,24562545]⟩))))
    (.node 74084535
     (.node 73970505
      (.node 73914435
       (.leaf ⟨73914435,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,461,509,1383,1527,2305],[2545,3227,3563,4149,4581,6915,7635,9681,10689,16135,17815,20745,22905,29043,32067,48405,53445,145215,160335,234649,703947,1173245,1642543,2111841,3519735,4927629,8212715,10559205,14782887,24638145]⟩)
       (.leaf ⟨73970505,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,449,523,1347,1569,2245],[2615,3143,3661,4041,4707,6735,7845,9429,10983,15715,18305,20205,23535,28287,32949,47145,54915,141435,164745,234827,704481,1174135,1643789,2113443,3522405,4931367,8218945,10567215,14794101,24656835]⟩))
      (.node 73993815
       (.leaf ⟨73993815,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,467,503,1401,1509,2335],[2515,3269,3521,4203,4527,7005,7545,9807,10563,16345,17605,21015,22635,29421,31689,49035,52815,147105,158445,234901,704703,1174505,1644307,2114109,3523515,4932921,8221535,10570545,14798763,24664605]⟩)
       (.leaf ⟨74084535,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,479,491,1437,1473,2395],[2455,3353,3437,4311,4419,7185,7365,10059,10311,16765,17185,21555,22095,30177,30933,50295,51555,150885,154665,235189,705567,1175945,1646323,2116701,3527835,4938969,8231615,10583505,14816907,24694845]⟩)))
     (.node 74876445
      (.node 74235105
       (.leaf ⟨74235105,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,463,509,1389,1527,2315],[2545,3241,3563,4167,4581,6945,7635,9723,10689,16205,17815,20835,22905,29169,32067,48615,53445,145845,160335,235667,707001,1178335,1649669,2121003,3535005,4949007,8248345,10605015,14847021,24745035]⟩)
       (.leaf ⟨74876445,1704,[1290],[1,3,5,7,9,15,21,35,45,63,105,315,467,509,1401,1527,2335],[2545,3269,3563,4203,4581,7005,7635,9807,10689,16345,17815,21015,22905,29421,32067,49035,53445,147105,160335,237703,713109,1188515,1663921,2139327,3565545,4991763,8319605,10696635,14975289,24958815]⟩))
      (.node 75000555
       (.leaf ⟨75000555,1704,[1290],[1,3,5,7,9,15,21,35,45,63,105,315,457,521,1371,1563,2285],[2605,3199,3647,4113,4689,6855,7815,9597,10941,15995,18235,20565,23445,28791,32823,47985,54705,143955,164115,238097,714291,1190485,1666679,2142873,3571455,5000037,8333395,10714365,15000111,25000185]⟩)
       (.leaf ⟨75288465,1704,[1290],[1,3,5,7,9,15,21,35,45,63,105,315,457,523,1371,1569,2285],[2615,3199,3661,4113,4707,6855,7845,9597,10983,15995,18305,20565,23535,28791,32949,47985,54915,143955,164745,239011,717033,1195055,1673077,2151099,3585165,5019231,8365385,10755495,15057693,25096155]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves1120Ok : leaves1120.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves1152 : Lookup :=
  .node 76800465
   (.node 75895155
    (.node 75321855
     (.node 75291615
      (.leaf ⟨75291615,1704,[1290],[1,3,5,7,9,15,21,35,45,63,105,315,479,499,1437,1497,2395],[2495,3353,3493,4311,4491,7185,7485,10059,10479,16765,17465,21555,22455,30177,31437,50295,52395,150885,157185,239021,717063,1195105,1673147,2151189,3585315,5019441,8365735,10755945,15058323,25097205]⟩)
      (.leaf ⟨75321855,1704,[798,1290],[1,3,5,7,9,15,21,35,45,63,105,315,487,491,1461,1473,2435],[2455,3409,3437,4383,4419,7305,7365,10227,10311,17045,17185,21915,22095,30681,30933,51135,51555,153405,154665,239117,717351,1195585,1673819,2152053,3586755,5021457,8369095,10760265,15064371,25107285]⟩))
     (.node 75657015
      (.leaf ⟨75657015,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,461,521,1383,1563,2305],[2605,3227,3647,4149,4689,6915,7815,9681,10941,16135,18235,20745,23445,29043,32823,48405,54705,145215,164115,240181,720543,1200905,1681267,2161629,3602715,5043801,8406335,10808145,15131403,25219005]⟩)
      (.leaf ⟨75895155,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,479,503,1437,1509,2395],[2515,3353,3521,4311,4527,7185,7545,10059,10563,16765,17605,21555,22635,30177,31689,50295,52815,150885,158445,240937,722811,1204685,1686559,2168433,3614055,5059677,8432795,10842165,15179031,25298385]⟩)))
    (.node 76549095
     (.node 75985245
      (.leaf ⟨75985245,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,463,521,1389,1563,2315],[2605,3241,3647,4167,4689,6945,7815,9723,10941,16205,18235,20835,23445,29169,32823,48615,54705,145845,164115,241223,723669,1206115,1688561,2171007,3618345,5065683,8442805,10855035,15197049,25328415]⟩)
      (.leaf ⟨76549095,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,487,499,1461,1497,2435],[2495,3409,3493,4383,4491,7305,7485,10227,10479,17045,17465,21915,22455,30681,31437,51135,52395,153405,157185,243013,729039,1215065,1701091,2187117,3645195,5103273,8505455,10935585,15309819,25516365]⟩))
     (.node 76641705
      (.leaf ⟨76641705,1704,[1302],[1,3,5,7,9,15,21,35,45,63,105,315,467,521,1401,1563,2335],[2605,3269,3647,4203,4689,7005,7815,9807,10941,16345,18235,21015,23445,29421,32823,49035,54705,147105,164115,243307,729921,1216535,1703149,2189763,3649605,5109447,8515745,10948815,15328341,25547235]⟩)
      (.leaf ⟨76800465,1704,[1302],[1,3,5,7,9,15,21,35,45,63,105,315,479,509,1437,1527,2395],[2545,3353,3563,4311,4581,7185,7635,10059,10689,16765,17815,21555,22905,30177,32067,50295,53445,150885,160335,243811,731433,1219055,1706677,2194299,3657165,5120031,8533385,10971495,15360093,25600155]⟩))))
   (.node 78083145
    (.node 77177835
     (.node 77162715
      (.leaf ⟨77162715,1704,[1302],[1,3,5,7,9,15,21,35,45,63,105,315,487,503,1461,1509,2435],[2515,3409,3521,4383,4527,7305,7545,10227,10563,17045,17605,21915,22635,30681,31689,51135,52815,153405,158445,244961,734883,1224805,1714727,2204649,3674415,5144181,8573635,11023245,15432543,25720905]⟩)
      (.leaf ⟨77177835,1704,[1302],[1,3,5,7,9,15,21,35,45,63,105,315,491,499,1473,1497,2455],[2495,3437,3493,4419,4491,7365,7485,10311,10479,17185,17465,22095,22455,30933,31437,51555,52395,154665,157185,245009,735027,1225045,1715063,2205081,3675135,5145189,8575315,11025405,15435567,25725945]⟩))
     (.node 77796495
      (.leaf ⟨77796495,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,491,503,1473,1509,2455],[2515,3437,3521,4419,4527,7365,7545,10311,10563,17185,17605,22095,22635,30933,31689,51555,52815,154665,158445,246973,740919,1234865,1728811,2222757,3704595,5186433,8644055,11113785,15559299,25932165]⟩)
      (.leaf ⟨78083145,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,487,509,1461,1527,2435],[2545,3409,3563,4383,4581,7305,7635,10227,10689,17045,17815,21915,22905,30681,32067,51135,53445,153405,160335,247883,743649,1239415,1735181,2230947,3718245,5205543,8675905,11154735,15616629,26027715]⟩)))
    (.node 78724485
     (.node 78611085
      (.leaf ⟨78611085,1704,[1314],[1,3,5,7,9,15,21,35,45,63,105,315,479,521,1437,1563,2395],[2605,3353,3647,4311,4689,7185,7815,10059,10941,16765,18235,21555,23445,30177,32823,50295,54705,150885,164115,249559,748677,1247795,1746913,2246031,3743385,5240739,8734565,11230155,15722217,26203695]⟩)
      (.leaf ⟨78724485,1704,[1314],[1,3,5,7,9,15,21,35,45,63,105,315,491,509,1473,1527,2455],[2545,3437,3563,4419,4581,7365,7635,10311,10689,17185,17815,22095,22905,30933,32067,51555,53445,154665,160335,249919,749757,1249595,1749433,2249271,3748785,5248299,8747165,11246355,15744897,26241495]⟩))
     (.node 79064055
      (.leaf ⟨79064055,1704,[810,1314],[1,3,5,7,9,15,21,35,45,63,105,315,499,503,1497,1509,2495],[2515,3493,3521,4491,4527,7485,7545,10479,10563,17465,17605,22455,22635,31437,31689,52395,52815,157185,158445,250997,752991,1254985,1756979,2258973,3764955,5270937,8784895,11294865,15812811,26354685]⟩)
      (.node 80007165
       (.leaf ⟨80007165,1704,[],[1,3,5,7,9,15,21,35,45,63,105,315,499,509,1497,1527,2495],[2545,3493,3563,4491,4581,7485,7635,10479,10689,17465,17815,22455,22905,31437,32067,52395,53445,157185,160335,253991,761973,1269955,1777937,2285919,3809865,5333811,8889685,11429595,16001433,26669055]⟩)
       (.leaf ⟨80648505,1704,[1326],[1,3,5,7,9,15,21,35,45,63,105,315,503,509,1509,1527,2515],[2545,3521,3563,4527,4581,7545,7635,10563,10689,17605,17815,22635,22905,31689,32067,52815,53445,158445,160335,256027,768081,1280135,1792189,2304243,3840405,5376567,8960945,11521215,16129701,26882835]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves1152Ok : leaves1152.ok = true := by decide +kernel

private def table : Lookup :=
  .node 46813095
   (.node 507825
    (.node 85365
     (.node 46215
      (.node 31635
       (leaves0)
       (leaves32))
      (.node 59985
       (leaves64)
       (leaves96)))
     (.node 256275
      (.node 164475
       (leaves128)
       (leaves160))
      (.node 339075
       (leaves192)
       (.node 416925
        (leaves224)
        (leaves256)))))
    (.node 36646785
     (.node 923175
      (.node 645075
       (leaves288)
       (leaves320))
      (.node 32009355
       (leaves352)
       (leaves384)))
     (.node 41665365
      (.node 39283965
       (leaves416)
       (leaves448))
      (.node 43417395
       (leaves480)
       (.node 45146745
        (leaves512)
        (leaves544))))))
   (.node 58630005
    (.node 52398045
     (.node 49644315
      (.node 48274695
       (leaves576)
       (leaves608))
      (.node 51039765
       (leaves640)
       (leaves672)))
     (.node 55036485
      (.node 53898705
       (leaves704)
       (leaves736))
      (.node 56218365
       (leaves768)
       (.node 57422295
        (leaves800)
        (leaves832)))))
    (.node 64609335
     (.node 60766965
      (.node 59666985
       (leaves864)
       (leaves896))
      (.node 62020665
       (leaves928)
       (.node 63235935
        (leaves960)
        (leaves992))))
     (.node 68516595
      (.node 66424365
       (leaves1024)
       (leaves1056))
      (.node 71028405
       (leaves1088)
       (.node 75288465
        (leaves1120)
        (leaves1152))))))
private theorem tableOk : table.ok = true := by
  simp only [table,Lookup.ok,leaves0Ok,leaves32Ok,leaves64Ok,leaves96Ok,leaves128Ok,leaves160Ok,leaves192Ok,leaves224Ok,leaves256Ok,leaves288Ok,leaves320Ok,leaves352Ok,leaves384Ok,leaves416Ok,leaves448Ok,leaves480Ok,leaves512Ok,leaves544Ok,leaves576Ok,leaves608Ok,leaves640Ok,leaves672Ok,leaves704Ok,leaves736Ok,leaves768Ok,leaves800Ok,leaves832Ok,leaves864Ok,leaves896Ok,leaves928Ok,leaves960Ok,leaves992Ok,leaves1024Ok,leaves1056Ok,leaves1088Ok,leaves1120Ok,leaves1152Ok,Bool.and_true]

private def verify (k d u : ℕ) (ps : List ℕ) (n s : ℕ) :=
  let x := table.find d
  branch k ps n s || (decide (x.d = d ∧ u < d/(4*x.c/3) ∧ (246 < x.c → 12 ∣ s)) &&
    guardSteps x.c k ps n s && sieve x.gaps k ps n s)

private def second (k v p r : ℕ) (ps : List ℕ) (n s : ℕ) :=
  if p = 7 ∧ 307 ≤ r then
    walk (k+2) (fun t qs => verify (k+1) (v*p*r*t) (max (max p r) t) qs) n s ps
  else verify (k+2) (v*p*r) (max p r) ps n s

private def base (n : ℕ) := if n = 45 then 45 else 225
private def allRuns (k : ℕ) : Bool :=
  powers (7^(k+5)) 5 9 13 (fun n s =>
    walk (k+4) (fun p ps a b => walk (k+3) (second k (base n) p) a b ps) n s deck) 24 0

private theorem Tail.verified {N S n s k d u : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (np : 0 < N) (odd : Odd N)
    (dv : 45 ∣ d) (dn : d ∣ n) (ok : verify k d u ps n s = true)
    (lift : ∀ {c M}, Active c M d (S-2*N) → u < d/(4*c/3) → Active c M n (S-2*N)) : False := by
  simp only [verify,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with bad | ⟨⟨⟨eq,cap,md⟩,guardOk⟩,sieveOk⟩
  · exact T.finish o sz ab bad
  generalize he : table.find d = x at eq cap md guardOk sieveOk
  have valid : x.ok := by rw [←he]; exact Lookup.valid tableOk _
  obtain ⟨lo,lc,hc,dc,hn,m,exc,cert⟩ := valid
  rw [eq] at lo hn cert
  by_cases h : holes x.c x.M (S-2*N)
  · have mem : S-2*N ∈ x.gaps := by
      split at exc
      · exact exc _ (List.mem_range.mpr h.1) h
      have div := (md (by omega)).trans T.divides.2
      have d3 := (show 3 ∣ 45 by decide).trans (dv.trans (dn.trans T.divides.1))
      obtain ⟨a,ha⟩ := odd
      have val : S-2*N = 12*((S-2*N)/12)+6 := by omega
      have l : (S-2*N)/12 < x.c/12+1 := by have := h.1; omega
      exact val.symm ▸ exc _ (List.mem_range.mpr l) (by rwa [←val])
    exact T.sieve_sound o sz ab (by omega : S = 2*N+(S-2*N)) np mem (h.1.trans_le hc) sieveOk
  have g := good_of_cert (L:=x.L) (R:=x.R) (by omega : 0 < x.c) (by omega : 0 < d) (M:=x.M) cert
  exact T.guard o sz ab (lift ⟨g,dv,lo,lc,hc,dc,hn,m,h⟩ cap) guardOk

private theorem Active.addPower {c M n d u z p : ℕ} (h : Active c M n z) (le : d ≤ n)
    (pp : p.Prime) (cap : u < d/(4*c/3)) (pu : p ≤ u) (e : ℕ) : Active c M (n*p^e) z :=
  h.mul pp ((pu.trans_lt cap).trans_le (Nat.div_le_div_right le)) e

private theorem baseEq (a : ℕ) : 9*5^(a+1) = base (9*5^(a+1))*5^(a-1) := by
  cases a with
  | zero => decide
  | succ a =>
    have hi := Nat.pow_le_pow_right (show 0 < 5 by decide) (show 2 ≤ a+1+1 by omega)
    unfold base
    rw [if_neg (by norm_num at hi;omega),Nat.add_sub_cancel,pow_succ,pow_succ]
    ring

set_option maxHeartbeats 2400000 in
private theorem Tail.start_sound {N S k a : ℕ}
    (T : Tail N S (k+4) 7 (9*5^(a+1)) (13*geom 5 (a+1)))
    (sz : N < 10^21) (ab : 2*N < S) (np : 0 < N) (odd : Odd N)
    (od : ordered deck = true) (ok : allRuns k = true) : False := by
  unfold allRuns at ok
  have seed := powers_sound (by decide : Nat.Prime 5) (T.weight.trans_lt sz) (Nat.zero_le a) ok
  change Tail N S (k+4) (first deck) _ _ at T
  apply walk_sound T od sz ab seed
  intro p e ps pp pl ord _ rest test
  change 7 ≤ p at pl
  apply walk_sound rest ord sz ab test
  intro r f qs rp rl orq _ nextT go
  unfold second at go
  split at go
  · apply walk_sound nextT orq sz ab go
    intro t g ts tp tl ort _ endT go
    have eq : 9*5^(a+1)*p^(e+1)*r^(f+1)*t^(g+1) = base (9*5^(a+1))*p*r*t*5^(a-1)*p^e*r^f*t^g := by
      conv => lhs; rw [baseEq a,pow_succ p,pow_succ r,pow_succ t]
      ring
    have dv : 45 ∣ base (9*5^(a+1))*p*r*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by unfold base;split <;> decide) _) _) _
    have dn : base (9*5^(a+1))*p*r*t ∣ 9*5^(a+1)*p^(e+1)*r^(f+1)*t^(g+1) := by
      rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    apply endT.verified ort sz ab np odd dv dn go
    intro c M h cap
    rw [eq]
    have l : 5 ≤ max (max p r) t := by omega
    have lp : base (9*5^(a+1))*p*r*t ≤ base (9*5^(a+1))*p*r*t*5^(a-1) := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
    have v := h.addPower (le_refl _) (by decide : Nat.Prime 5) cap l (a-1)
    have v := v.addPower lp pp cap (by omega) e
    have lp := lp.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos e))
    have v := v.addPower lp rp cap (by omega) f
    have lp := lp.trans (Nat.le_mul_of_pos_right _ (pow_pos rp.pos f))
    exact v.addPower lp tp cap (by omega) g
  · have eq : 9*5^(a+1)*p^(e+1)*r^(f+1) = base (9*5^(a+1))*p*r*5^(a-1)*p^e*r^f := by
      conv => lhs; rw [baseEq a,pow_succ p,pow_succ r]
      ring
    have dv : 45 ∣ base (9*5^(a+1))*p*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by unfold base;split <;> decide) _) _
    have dn : base (9*5^(a+1))*p*r ∣ 9*5^(a+1)*p^(e+1)*r^(f+1) := by
      rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
    apply nextT.verified orq sz ab np odd dv dn go
    intro c M h cap
    rw [eq]
    have l : 5 ≤ max p r := by omega
    have lp : base (9*5^(a+1))*p*r ≤ base (9*5^(a+1))*p*r*5^(a-1) := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
    have v := h.addPower (le_refl _) (by decide : Nat.Prime 5) cap l (a-1)
    have v := v.addPower lp pp cap (by omega) e
    have lp := lp.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos e))
    exact v.addPower lp rp cap (by omega) f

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


private theorem build {a b q j : ℕ} (pr : q.Prime) (ql : 7 ≤ q)
    (de : total b < 2*b) (v : q = 2*b/(2*b-total b)) (cp : b.Coprime q)
    (bar : ¬Blocked b (total (b*q^(j+2))-2*(b*q^(j+2)))) (bp : 0 < b) (three : 3 ∣ b)
    (five : 5 ∣ b) (e3 : b.factorization 3 = 2)
    (lower : ∀ p ∈ b.primeFactors, p ≠ 3 → p ≠ 5 → 7 ≤ p)
    (e5 : b.factorization 5 = a+1) (upper : ∀ p ∈ b.primeFactors, p < q)
    (many : 5 < (b*q^(j+2)).primeFactors.card) :
    ∃ k, Tail (b*q^(j+2)) (total (b*q^(j+2))) (k+4) 7 (9*5^(a+1)) (13*geom 5 (a+1)) := by
  let F := (b.primeFactors.erase 3).erase 5
  let L := F.sort (· ≤ ·)
  have m3 : 3 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,three,bp.ne'⟩
  have m5 : 5 ∈ b.primeFactors.erase 3 := Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,five,bp.ne'⟩⟩
  have sorted : L.Pairwise (· < ·) := F.sortedLT_sort.pairwise
  have ps : ∀ p ∈ L, Nat.Prime p ∧ 7 ≤ p ∧ p < q ∧ 0 < b.factorization p := by
    intro p h
    have memF : p ∈ F := by simpa only [L,← List.mem_toFinset,Finset.sort_toFinset] using h
    obtain ⟨n5,t⟩ := Finset.mem_erase.mp memF
    obtain ⟨n3,m⟩ := Finset.mem_erase.mp t
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    exact ⟨pp,lower p m n3 n5,upper p m,pp.factorization_pos_of_dvd bp.ne' d⟩
  have en : b = 9*5^b.factorization 5*(L.map fun p => p^b.factorization p).prod := by
    rw [← List.prod_toFinset _ (F.sort_nodup _), F.sort_toFinset]
    have e := Nat.prod_factorization_pow_eq_self bp.ne'
    rw [Finsupp.prod,Nat.support_factorization] at e
    rw [← Finset.mul_prod_erase _ _ m3,← Finset.mul_prod_erase _ _ m5] at e
    simpa only [e3,show (3:ℕ)^2 = 9 by decide,mul_assoc,F] using e.symm
  have nc : ∀ p, p.Prime → 7 ≤ p → (9*5^b.factorization 5).Coprime p := by
    intro p pp l
    exact ((small_coprime pp (by omega : 3 < p) (by decide)).pow_left 2).mul_left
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
  have sum9 : total 9 = 13 := by unfold total; decide +kernel
  have sum : total (9*5^(a+1)) = 13*geom 5 (a+1) := by
    unfold total at sum9 ⊢
    rw [((by decide : Nat.Coprime 9 5).pow_right _).sum_divisors_mul,sum9,geom_eq (by decide : Nat.Prime 5)]
  rw [sum] at T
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
private theorem starts {N S k a : ℕ}
    (T : Tail N S (k+4) 7 (9*5^(a+1)) (13*geom 5 (a+1))) (sz : N < 10^21) (ab : 2*N < S)
    (np : 0 < N) (odd : Odd N) (accepted : ∀ i ∈ List.range 19, allRuns i = true) : False := by
  have bound : k < 19 := by
    by_contra! h
    have lo := Nat.pow_le_pow_right (show 0 < 5 by decide) (show 1 ≤ a+1 by omega)
    have impossible := (Nat.mul_le_mul (by omega : 15 ≤ 9*5^(a+1)) (Nat.pow_le_pow_right
      (by decide : 0 < 7) (by omega : 24 ≤ k+4+1))).trans T.weight
    exact not_le.mpr sz ((by decide : 10^21 ≤ 15*7^24).trans impossible)
  exact T.start_sound sz ab np odd orderedDeck (accepted k (List.mem_range.mpr bound))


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


private theorem gap40 {b c M : ℕ} (hb : 135000 ≤ b) (g : Good c M b)
    (m : landmarks c M) (hc : c ≤ 246)
    (cov : ∀ t : ℤ, c ≤ t → t ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - c → Witness b t) :
    ∀ j : ℤ, 0 ≤ j → j < (∑ d ∈ b.properDivisors, (d : ℤ)) →
      ∃ i : ℤ, Witness b i ∧ j-40 < i ∧ i ≤ j := by
  simp only [landmarks,marks,if_pos hc] at m
  have wit : ∀ y ∈ ([0,33,73,112,152,192,232,246] : List ℕ), Witness b y := by
    intro y mem
    have small : y ≤ 246 := by simp at mem; omega
    obtain ⟨V,hV,v⟩ := g y (by omega) (m _ mem)
    refine ⟨V,?_,by rw [← Nat.cast_sum,v]⟩
    intro x h
    have a : x ≤ ∑ i ∈ V, i := single_le_sum (fun i _ => Nat.zero_le i) h
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hV h)).1,by omega⟩
  let P := ∑ d ∈ b.properDivisors, (d : ℤ)
  intro j hj lt
  change j < P at lt
  by_cases left : j < c
  · by_cases h0 : j < 33
    · exact ⟨_,wit 0 (by decide),by omega,by omega⟩
    by_cases h1 : j < 73
    · exact ⟨_,wit 33 (by decide),by omega,by omega⟩
    by_cases h2 : j < 112
    · exact ⟨_,wit 73 (by decide),by omega,by omega⟩
    by_cases h3 : j < 152
    · exact ⟨_,wit 112 (by decide),by omega,by omega⟩
    by_cases h4 : j < 192
    · exact ⟨_,wit 152 (by decide),by omega,by omega⟩
    by_cases h5 : j < 232
    · exact ⟨_,wit 192 (by decide),by omega,by omega⟩
    by_cases h6 : j < 246
    · exact ⟨_,wit 232 (by decide),by omega,by omega⟩
    omega
  by_cases mid : j ≤ P-c
  · exact ⟨j,cov _ (by omega) mid,by omega,le_rfl⟩
  have lift : ∀ y, Witness b y → P-j ≤ y → y < P-j+40 →
      ∃ i : ℤ, Witness b i ∧ j-40 < i ∧ i ≤ j := by
    intro y w h1 h2
    exact ⟨P-y,symm_sum _ _ w,by omega,by omega⟩
  by_cases h0 : P-j ≤ 33
  · exact lift _ (wit 33 (by decide)) h0 (by omega)
  by_cases h1 : P-j ≤ 73
  · exact lift _ (wit 73 (by decide)) h1 (by omega)
  by_cases h2 : P-j ≤ 112
  · exact lift _ (wit 112 (by decide)) h2 (by omega)
  by_cases h3 : P-j ≤ 152
  · exact lift _ (wit 152 (by decide)) h3 (by omega)
  by_cases h4 : P-j ≤ 192
  · exact lift _ (wit 192 (by decide)) h4 (by omega)
  by_cases h5 : P-j ≤ 232
  · exact lift _ (wit 232 (by decide)) h5 (by omega)
  exact lift _ (wit 246 (by decide)) (by omega) (by omega)

private theorem gap450 {b c M : ℕ} (hb : 135000 ≤ b) (g : Good c M b)
    (m : landmarks c M) (hc : c ≤ 1704) (big : 246 < c)
    (cov : ∀ t : ℤ, c ≤ t → t ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - c → Witness b t) :
    ∀ j : ℤ, 0 ≤ j → j < (∑ d ∈ b.properDivisors, (d : ℤ)) →
      ∃ i : ℤ, Witness b i ∧ j-450 < i ∧ i ≤ j := by
  simp only [landmarks,marks,if_neg (not_le.mpr big)] at m
  have wit : ∀ y ∈ ([0,450,900,1350,1704] : List ℕ), Witness b y := by
    intro y mem
    have small : y ≤ 1704 := by simp at mem; omega
    obtain ⟨V,hV,v⟩ := g y (by omega) (m _ mem)
    refine ⟨V,?_,by rw [← Nat.cast_sum,v]⟩
    intro x h
    have a : x ≤ ∑ i ∈ V, i := single_le_sum (fun i _ => Nat.zero_le i) h
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hV h)).1,by omega⟩
  let P := ∑ d ∈ b.properDivisors, (d : ℤ)
  intro j hj lt
  change j < P at lt
  by_cases left : j < c
  · by_cases h0 : j < 450
    · exact ⟨_,wit 0 (by decide),by omega,by omega⟩
    by_cases h1 : j < 900
    · exact ⟨_,wit 450 (by decide),by omega,by omega⟩
    by_cases h2 : j < 1350
    · exact ⟨_,wit 900 (by decide),by omega,by omega⟩
    by_cases h3 : j < 1704
    · exact ⟨_,wit 1350 (by decide),by omega,by omega⟩
    omega
  by_cases mid : j ≤ P-c
  · exact ⟨j,cov _ (by omega) mid,by omega,le_rfl⟩
  have lift : ∀ y, Witness b y → P-j ≤ y → y < P-j+450 →
      ∃ i : ℤ, Witness b i ∧ j-450 < i ∧ i ≤ j := by
    intro y w h1 h2
    exact ⟨P-y,symm_sum _ _ w,by omega,by omega⟩
  by_cases h0 : P-j ≤ 450
  · exact lift _ (wit 450 (by decide)) h0 (by omega)
  by_cases h1 : P-j ≤ 900
  · exact lift _ (wit 900 (by decide)) h1 (by omega)
  by_cases h2 : P-j ≤ 1350
  · exact lift _ (wit 1350 (by decide)) h2 (by omega)
  exact lift _ (wit 1704 (by decide)) (by omega) (by omega)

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

end OMA.RepeatedFortyFive

set_option maxHeartbeats 1400000 in
open OMA.RepeatedFortyFive ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro b q j ht hf hb pr _ cp top n sz odd ab _ th many E P D _ _ _ de _ val _ _ noSum _ _ cert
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
  obtain ⟨a,e5⟩ := Nat.exists_eq_succ_of_ne_zero
    ((by decide : Nat.Prime 5).factorization_pos_of_dvd bp.ne' hf).ne'
  exfalso
  have bar : ¬ Blocked b z := by
    rintro ⟨size,c,M,g,div,_,lo,hi,_,large,marks,ok⟩
    have lowP : 3*(b:ℤ) ≤ 5*P := lowerP bp ((show 15 ∣ 45 by decide).trans div)
    have cov := g.all bp (show P < b by omega)
    have bound : E < c := by
      by_cases hc : c ≤ 246
      · exact (cert c 40 (by omega) (by decide) (by omega) cov (gap40 size g marks hc cov)).1
      have big := large (by omega)
      exact (cert c 450 (by omega) (by decide) (by omega) cov (gap450 size g marks hi (by omega) cov)).1
    obtain ⟨V,hV,ev⟩ := g z (by omega) ok
    exact noSum ⟨V,hV,by rw [← Nat.cast_sum,ev,ee]⟩
  obtain ⟨k,T⟩ := build (j := j) pr (by omega) defb v cp bar bp three hf ht low e5 top many
  exact starts T sz abundant (Nat.mul_pos bp (pow_pos pr.pos _)) odd accepted
