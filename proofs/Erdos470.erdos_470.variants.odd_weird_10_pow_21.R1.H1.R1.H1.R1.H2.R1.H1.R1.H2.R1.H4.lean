import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/- The two least primes after 3 and 5 give a divisor of b of the form 75*p*r.
The lookup certifies the attainable sums for each such seed. Extend its full
interval (up to three fifths of the product) through the remaining factors of b,
then apply the gap hypothesis using the sums in marks and their complements.

For the missing small sums, let n be a product of initial prime powers and s
its sum of divisors. The remaining product t obeys 2*s ∣ 2*n*t + z because
q occurs once and is odd. The final factor q also obeys (2*n-s)*q = s-z.
All prime windows, subset sums and arithmetic checks below reduce in the kernel. -/

namespace OMA.Linear75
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


private def roundSmall (t : ℕ) := if (mask [1,3,5,7,15]).testBit t then t else t-1
private theorem Good.wide {M a p : ℕ} (h : Good 18 M a) (pp : p.Prime)
    (cp : a.Coprime p) (da : 525 ∣ a) (large : 90+10*p ≤ 3*a) : Good 18 M (a*p) := by
  have pos := pp.pos
  intro z hi nz
  by_cases small : 5*z ≤ 3*a
  · obtain ⟨U,hU,e⟩ := h _ small nz
    exact ⟨U,fun x hx => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hx)).1 p,
      (Nat.mul_pos (by omega) pos).ne'⟩,e⟩
  let t := (z-18)/p
  let y := if 18 ≤ t then t else roundSmall t
  have ok : ∀ i < 18, roundSmall i ≤ i ∧ i < roundSmall i+2 ∧
      (mask [1,3,5,7,15]).testBit (roundSmall i) = true := by decide +kernel
  have ends : y ≤ t ∧ t < y+2 := by
    unfold y; split
    · omega
    · have a := ok t (by omega); exact ⟨a.1,a.2.1⟩
  have low : y*p ≤ z-18 := (Nat.le_div_iff_mul_le pos).mp ends.1
  have up : z-18 < (y+2)*p := (Nat.div_lt_iff_lt_mul pos).mp ends.2
  rw [add_mul] at up
  have rz : Reach a y := by
    unfold y; split
    · rename_i big
      apply h _ _ (no_gap big)
      apply Nat.le_of_mul_le_mul_right _ pos
      have ty : t*p ≤ z-18 := Nat.div_mul_le_self _ _
      rw [mul_assoc 5,mul_assoc 3]; omega
    · obtain ⟨V,v,e⟩ := witness (by decide) (ok t (by omega)).2.2
      have all : ∀ x ∈ ([1,3,5,7,15] : List ℕ), x ∣ 525 := by decide
      exact ⟨V,fun x hx => Nat.mem_divisors.mpr ⟨(all _ (List.mem_toFinset.mp (v hx))).trans da,by omega⟩,e⟩
  obtain ⟨V,hV,eV⟩ := h (z-y*p) (by omega) (no_gap (by omega))
  have dj : ∀ x ∈ V, ¬ p ∣ x := fun x hx d => pp.coprime_iff_not_dvd.mp cp.symm
    (d.trans (Nat.mem_divisors.mp (hV hx)).1)
  have w := reach_union (by omega) pos dvd_rfl ⟨V,hV,dj,eV⟩ rz
  rwa [Nat.sub_add_cancel (by omega : y*p ≤ z)] at w


private def marks : List ℕ := [0,16,31,46,62,78,94,111]
private def landmarks (c M : ℕ) := ∀ y ∈ marks, ¬ holes c M y
private instance (c M : ℕ) : Decidable (landmarks c M) := by unfold landmarks; infer_instance
private def Active (c M n z : ℕ) := Good c M n ∧ 75 ∣ n ∧ 9000 ≤ n ∧
    18 ≤ c ∧ c ≤ 111 ∧ 3 ∣ c ∧ (c = 18 → 525 ∣ n) ∧ landmarks c M ∧ ¬ holes c M z
private def Blocked (n z : ℕ) := 22000 ≤ n ∧ ∃ c M, Active c M n z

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
  | [] => 16001
  | p :: _ => p

private def sizeFloor : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k+1, ps => first ps * sizeFloor k ps.tail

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
      (powers ((p+1)^(k-1)) p n s (test p ps) 22 0 && walk k test n s ps)
private def deck : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991]
private inductive Tail (N S : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | last {l n s q : ℕ} (lo : l ≤ q) (pr : Nat.Prime q)
      (defic : s < 2*n) (en : N = n*q) (es : S = s*(q+1))
      (bar : ¬Blocked n (S-2*N)) : Tail N S 1 l n s
  | cons {k l n s p : ℕ} (e : ℕ) (lo : l ≤ p) (pr : Nat.Prime p)
      (rest : Tail N S k (p+1) (n*p^(e+1)) (s*geom p (e+1))) : Tail N S (k+1) l n s

private theorem Tail.ne {N S k l n s : ℕ} (T : Tail N S k l n s) : k ≠ 0 := by cases T <;> omega

private theorem Tail.divides {N S k l n s : ℕ} (T : Tail N S k l n s) : n ∣ N ∧ s ∣ S := by
  induction T with
  | last lo pr de en es bar => rw [en,es]; exact ⟨dvd_mul_right ..,dvd_mul_right ..⟩
  | cons e lo pr rest ih => exact ⟨(dvd_mul_right ..).trans ih.1,(dvd_mul_right ..).trans ih.2⟩

private theorem Tail.weight {N S k l n s : ℕ} (T : Tail N S k l n s) : n*l^k ≤ N := by
  induction T with
  | last lo pr de en es bar =>
    rw [en,pow_one]
    exact Nat.mul_le_mul_left _ lo
  | @cons k l n s p e lo pr rest ih =>
    rw [pow_succ' l k,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left n (lo.trans (Nat.le_self_pow (Nat.succ_ne_zero e) p)))
      (Nat.pow_le_pow_left (by omega : l ≤ p+1) k)).trans ih

/-- Check that there is no omitted prime between consecutive entries. -/
private def ordered : List ℕ → Bool
  | [] => true
  | p::ps => decide (7 ≤ p ∧ p ≤ 16001 ∧ first ps ≤ 16001 ∧ p ≤ first ps) &&
    (List.range' (p+1) (first ps-(p+1))).all (fun q => if q ≤ 127 then decide (¬ q.Prime) else decide (¬ q.Coprime (Nat.factorial 127))) && ordered ps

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
  | last lo pr de en es bar => exact .last ((ordered_next h).2.2 _ pr (by omega)) pr de en es bar
  | cons e lo pr rest => exact .cons e ((ordered_next h).2.2 _ pr (by omega)) pr rest

private theorem Tail.deficient {N S k p n s : ℕ} (T : Tail N S k p n s) : s < 2*n := by
  induction T with
  | last lo pr de en es bar => exact de
  | @cons k l n s p e lo pr rest ih =>
    apply Nat.lt_of_mul_lt_mul_right (a := p^(e+1))
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left s (ratio_one (le_refl p) (e+1)).1).trans_lt ih

private theorem Tail.minSize {N S k n s : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true) : n*sizeFloor k ps ≤ N := by
  induction k generalizing ps n s with
  | zero => exact (T.ne rfl).elim
  | succ k ih => cases T with
  | last lo pr de en es bar =>
    rw [en,sizeFloor,sizeFloor,mul_one]
    exact Nat.mul_le_mul_left _ lo
  | @cons _ _ _ _ p e lo pr rest =>
    have adv := rest.advance o lo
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
    | @last _ _ _ q le pr de en es bar =>
      have cap : b*first ps ≤ 2*(a*(first ps-1)) := of_decide_eq_true u
      have hh := join_le bound (crude (ratio_one le 1))
      simp only [geom,zero_add,pow_one,add_comm 1 q] at hh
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


private def bound (c n : ℕ) := if c = 18 then (3*n-90)/10+1 else n/(5*c/3)
private def safe (k w n s : ℕ) := decide (10^21 ≤ n*w^k) || decide (s*w^k ≤ 2*n*(w-1)^k)
private def ready (c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | 1, a, _ => decide (22000 ≤ a)
  | k+2, n, l => decide (10^21 ≤ n*(n/(5*c/3))^(k+2)) && ready c (k+1) (n*l) l

/- Check each growth bound before the final prime. When the product
limit alone suffices for all later steps, ready finishes the check. -/
private def guardSteps (c : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, n, _ => decide (22000 ≤ n)
  | k+2, ps, n, s =>
    let lo := max (first ps) (s/(2*n-s)+1)
    branch (k+2) ps n s || (safe (k+2) (bound c n) n s &&
      (ready c (k+1) (n*lo) lo || walk (k+2) (fun _ => guardSteps c (k+1)) n s ps))


private theorem Tail.uniform {N S k l n s : ℕ} (T : Tail N S k l n s)
    {w : ℕ} (hw : w ≤ l) (a b : ℕ) (h : a*s ≤ b*n) :
    a*(w-1)^k*S ≤ b*w^k*N := by
  induction T generalizing a b with
  | @last l n s q lo pr de en es bar =>
    have v := join_le h (crude (ratio_one (hw.trans lo) 1))
    rw [en,es,pow_one,pow_one]
    simpa only [geom,zero_add,pow_one,add_comm 1 q] using v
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
  exact ⟨g,dvd_mul_of_dvd_left d _,s.trans le,l,u,v,fun w => dvd_mul_of_dvd_left (t w) _,m,x⟩

private theorem Active.mul {c M n z p : ℕ} (h : Active c M n z)
    (pp : p.Prime) (hp : p < n/(5*c/3)) (e : ℕ) : Active c M (n*p^e) z := by
  have lo := h.2.2.2.1
  refine h.extend pp (h.1.mul_power pp.pos (by omega) ?_ e)
  have b := (Nat.le_div_iff_mul_le (by omega : 0 < 5*c/3)).mp (show p+1 ≤ n/(5*c/3) from hp)
  have v := Nat.mul_le_mul_left 3 b
  have dv := h.2.2.2.2.2.1
  rw [mul_left_comm, Nat.mul_div_cancel' (dvd_mul_of_dvd_right dv 5),add_mul,one_mul,mul_comm p,mul_assoc 5] at v
  omega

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
      exact (small_coprime pp (by omega : 75 < p) (by omega)).mul_left
        (small_coprime pp (by omega) (by omega))
    have g := h.1.wide pp cp (h.2.2.2.2.2.2.1 rfl) (by omega)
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
  · exact (Nat.le_div_iff_mul_le (by omega : 0 < 5*c/3)).mpr (by omega : 2*(5*c/3) ≤ n)
private theorem Tail.readyFalse {N S k n s l c M a b : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (h : Active c M n (S-2*N)) (an : a ≤ n) (bl : b ≤ l)
    (ok : ready c k a b = true) : False := by
  induction k generalizing n s l a with
  | zero => exact T.ne rfl
  | succ k ih =>
    cases T with
    | last lo pr de en es bar => exact bar ⟨le_trans (of_decide_eq_true (show decide (22000 ≤ a) = true from ok)) an,c,M,h⟩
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
      | last lo pr de en es bar => exact bar ⟨of_decide_eq_true (show decide (22000 ≤ _) = true from ok),c,M,h⟩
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

private def Entry.M (x : Entry) := mask x.L % 2^x.c
private def Entry.ok (x : Entry) : Prop :=
  9000 ≤ x.d ∧ 18 ≤ x.c ∧ x.c ≤ 111 ∧ 3 ∣ x.c ∧ (x.c = 18 → 525 ∣ x.d) ∧
  landmarks x.c x.M ∧
    (∀ v ∈ List.range x.c, v%4 = 2 → holes x.c x.M v → v ∈ x.gaps) ∧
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
  .node 24225
   (.node 16575
    (.node 14025
     (.node 10725
      (.node 9975
       (.leaf ⟨9975,18,[2,14],[1,3,5,7,15,19,21],[25,35,57,75,95,105,133,175,285,399,475,525,665,1425,1995]⟩)
       (.leaf ⟨10725,24,[2,10],[1,3,5,11,13,15,25,33],[39,55,65,75,143,165,195,275,325,429,715,825,975,2145]⟩))
      (.node 12075
       (.leaf ⟨12075,18,[2,14],[1,3,5,7,15,21,23],[25,35,69,75,105,115,161,175,345,483,525,575,805,1725,2415]⟩)
       (.leaf ⟨14025,24,[2,10],[1,3,5,11,15,17,25,33],[51,55,75,85,165,187,255,275,425,561,825,935,1275,2805,4675]⟩)))
     (.node 15675
      (.node 15225
       (.leaf ⟨15225,24,[2,14],[1,3,5,7,15,21,25],[29,35,75,87,105,145,175,203,435,525,609,725,1015,2175,3045]⟩)
       (.leaf ⟨15675,24,[2,10],[1,3,5,11,15,19,25,33],[55,57,75,95,165,209,275,285,475,627,825,1045,1425,3135,5225]⟩))
      (.node 16275
       (.leaf ⟨16275,24,[2,14],[1,3,5,7,15,21,25,31],[35,75,93,105,155,175,217,465,525,651,775,1085,2325,3255]⟩)
       (.leaf ⟨16575,30,[2,10],[1,3,5,13,15,17,25,39],[51,65,75,85,195,221,255,325,425,663,975,1105,1275,3315,5525]⟩))))
    (.node 21525
     (.node 18975
      (.node 18525
       (.leaf ⟨18525,24,[2,10],[1,3,5,13,15,19,25,39],[57,65,75,95,195,247,285,325,475,741,975,1235,1425,3705,6175]⟩)
       (.leaf ⟨18975,24,[2,10,22],[1,3,5,11,15,23,25],[33,55,69,75,115,165,253,275,345,575,759,825,1265,1725,3795,6325]⟩))
      (.node 19425
       (.leaf ⟨19425,24,[2,14],[1,3,5,7,15,21,25,35],[37,75,105,111,175,185,259,525,555,777,925,1295,2775,3885]⟩)
       (.leaf ⟨21525,24,[2,14],[1,3,5,7,15,21,25,35],[41,75,105,123,175,205,287,525,615,861,1025,1435,3075,4305]⟩)))
     (.node 22575
      (.node 22425
       (.leaf ⟨22425,51,[2,10,50],[1,3,5,13,15,23,25,39,65],[69,75,115,195,299,325,345,575,897,975,1495,1725,4485,7475]⟩)
       (.leaf ⟨22575,24,[2,14],[1,3,5,7,15,21,25,35],[43,75,105,129,175,215,301,525,645,903,1075,1505,3225,4515,7525]⟩))
      (.node 23925
       (.leaf ⟨23925,24,[2,10,22],[1,3,5,11,15,25,29],[33,55,75,87,145,165,275,319,435,725,825,957,1595,2175,4785,7975]⟩)
       (.leaf ⟨24225,24,[2,10,14],[1,3,5,15,17,19,25,51],[57,75,85,95,255,285,323,425,475,969,1275,1425,1615,4845,8075]⟩)))))
   (.node 30975
    (.node 28275
     (.node 25575
      (.node 24675
       (.leaf ⟨24675,24,[2,14],[1,3,5,7,15,21,25,35],[47,75,105,141,175,235,329,525,705,987,1175,1645,3525,4935,8225]⟩)
       (.leaf ⟨25575,24,[2,10,22],[1,3,5,11,15,25,31,33],[55,75,93,155,165,275,341,465,775,825,1023,1705,2325,5115,8525]⟩))
      (.node 27825
       (.leaf ⟨27825,24,[2,14],[1,3,5,7,15,21,25,35],[53,75,105,159,175,265,371,525,795,1113,1325,1855,3975,5565,9275]⟩)
       (.leaf ⟨28275,30,[2,10],[1,3,5,13,15,25,29,39],[65,75,87,145,195,325,377,435,725,975,1131,1885,2175,5655,9425]⟩)))
     (.node 30225
      (.node 29325
       (.leaf ⟨29325,24,[2,10,14],[1,3,5,15,17,23,25,51],[69,75,85,115,255,345,391,425,575,1173,1275,1725,1955,5865,9775]⟩)
       (.leaf ⟨30225,30,[2,10],[1,3,5,13,15,25,31,39,65],[75,93,155,195,325,403,465,775,975,1209,2015,2325,6045,10075]⟩))
      (.node 30525
       (.leaf ⟨30525,24,[2,10,22],[1,3,5,11,15,25,33],[37,55,75,111,165,185,275,407,555,825,925,1221,2035,2775,6105,10175]⟩)
       (.leaf ⟨30975,24,[2,14],[1,3,5,7,15,21,25,35],[59,75,105,175,177,295,413,525,885,1239,1475,2065,4425,6195,10325]⟩))))
    (.node 35175
     (.node 32775
      (.node 32025
       (.leaf ⟨32025,24,[2,14],[1,3,5,7,15,21,25,35],[61,75,105,175,183,305,427,525,915,1281,1525,2135,4575,6405,10675]⟩)
       (.leaf ⟨32775,57,[2,10,14],[1,3,5,15,19,23,25,57,69],[75,95,115,285,345,437,475,575,1311,1425,1725,2185,6555,10925]⟩))
      (.node 33825
       (.leaf ⟨33825,24,[2,10,22],[1,3,5,11,15,25,33],[41,55,75,123,165,205,275,451,615,825,1025,1353,2255,3075,6765,11275]⟩)
       (.leaf ⟨35175,24,[2,14],[1,3,5,7,15,21,25,35,67],[75,105,175,201,335,469,525,1005,1407,1675,2345,5025,7035,11725]⟩)))
     (.node 36075
      (.node 35475
       (.leaf ⟨35475,24,[2,10,22],[1,3,5,11,15,25,33],[43,55,75,129,165,215,275,473,645,825,1075,1419,2365,3225,7095,11825]⟩)
       (.leaf ⟨36075,36,[2,10],[1,3,5,13,15,25,37,39],[65,75,111,185,195,325,481,555,925,975,1443,2405,2775,7215,12025]⟩))
      (.node 36975
       (.leaf ⟨36975,42,[2,10,14],[1,3,5,15,17,25,29,51,75],[85,87,145,255,425,435,493,725,1275,1479,2175,2465,7395,12325]⟩)
       (.leaf ⟨37275,24,[2,14],[1,3,5,7,15,21,25,35,71],[75,105,175,213,355,497,525,1065,1491,1775,2485,5325,7455,12425]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves0Ok : leaves0.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves32 : Lookup :=
  .node 50325
   (.node 43575
    (.node 39975
     (.node 38775
      (.node 38325
       (.leaf ⟨38325,24,[2,14],[1,3,5,7,15,21,25,35,73],[75,105,175,219,365,511,525,1095,1533,1825,2555,5475,7665,12775]⟩)
       (.leaf ⟨38775,24,[2,10,22],[1,3,5,11,15,25,33,47],[55,75,141,165,235,275,517,705,825,1175,1551,2585,3525,7755,12925]⟩))
      (.node 39525
       (.leaf ⟨39525,30,[2,10,14],[1,3,5,15,17,25,31,51],[75,85,93,155,255,425,465,527,775,1275,1581,2325,2635,7905,13175]⟩)
       (.leaf ⟨39975,54,[2,10],[1,3,5,13,15,25,39,41,65],[75,123,195,205,325,533,615,975,1025,1599,2665,3075,7995,13325]⟩)))
     (.node 41475
      (.node 41325
       (.leaf ⟨41325,39,[2,10,14],[1,3,5,15,19,25,29,57],[75,87,95,145,285,435,475,551,725,1425,1653,2175,2755,8265,13775]⟩)
       (.leaf ⟨41475,24,[2,14],[1,3,5,7,15,21,25,35,75],[79,105,175,237,395,525,553,1185,1659,1975,2765,5925,8295,13825]⟩))
      (.node 41925
       (.leaf ⟨41925,51,[2,10,50],[1,3,5,13,15,25,39,43,65],[75,129,195,215,325,559,645,975,1075,1677,2795,3225,8385,13975]⟩)
       (.leaf ⟨43575,24,[2,14],[1,3,5,7,15,21,25,35,75],[83,105,175,249,415,525,581,1245,1743,2075,2905,6225,8715,14525]⟩))))
    (.node 46725
     (.node 44175
      (.node 43725
       (.leaf ⟨43725,24,[2,10,22],[1,3,5,11,15,25,33,53],[55,75,159,165,265,275,583,795,825,1325,1749,2915,3975,8745,14575]⟩)
       (.leaf ⟨44175,24,[2,10,14],[1,3,5,15,19,25,31,57],[75,93,95,155,285,465,475,589,775,1425,1767,2325,2945,8835,14725]⟩))
      (.node 45825
       (.leaf ⟨45825,36,[2,10],[1,3,5,13,15,25,39,47,65],[75,141,195,235,325,611,705,975,1175,1833,3055,3525,9165,15275]⟩)
       (.leaf ⟨46725,24,[2,14],[1,3,5,7,15,21,25,35,75],[89,105,175,267,445,525,623,1335,1869,2225,3115,6675,9345,15575]⟩)))
     (.node 48675
      (.node 47175
       (.leaf ⟨47175,66,[2,10,14],[1,3,5,15,17,25,37,51,75],[85,111,185,255,425,555,629,925,1275,1887,2775,3145,9435,15725]⟩)
       (.leaf ⟨48675,24,[2,10,22],[1,3,5,11,15,25,33,55],[59,75,165,177,275,295,649,825,885,1475,1947,3245,4425,9735,16225]⟩))
      (.node 50025
       (.leaf ⟨50025,66,[2,10,14,22],[1,3,5,15,23,25,29,69,75],[87,115,145,345,435,575,667,725,1725,2001,2175,3335,10005,16675]⟩)
       (.leaf ⟨50325,24,[2,10,22],[1,3,5,11,15,25,33,55],[61,75,165,183,275,305,671,825,915,1525,2013,3355,4575,10065,16775]⟩)))))
   (.node 54825
    (.node 52725
     (.node 51675
      (.node 50925
       (.leaf ⟨50925,24,[2,14],[1,3,5,7,15,21,25,35,75],[97,105,175,291,485,525,679,1455,2037,2425,3395,7275,10185,16975]⟩)
       (.leaf ⟨51675,54,[2,10,50],[1,3,5,13,15,25,39,53,65],[75,159,195,265,325,689,795,975,1325,2067,3445,3975,10335,17225]⟩))
      (.node 52275
       (.leaf ⟨52275,54,[2,10,14],[1,3,5,15,17,25,41,51,75],[85,123,205,255,425,615,697,1025,1275,2091,3075,3485,10455,17425]⟩)
       (.leaf ⟨52725,72,[2,10,14,54],[1,3,5,15,19,25,37,57,75,95],[111,185,285,475,555,703,925,1425,2109,2775,3515,10545,17575]⟩)))
     (.node 53475
      (.node 53025
       (.leaf ⟨53025,24,[2,14],[1,3,5,7,15,21,25,35,75],[101,105,175,303,505,525,707,1515,2121,2525,3535,7575,10605,17675]⟩)
       (.leaf ⟨53475,87,[2,10,14,22,86],[1,3,5,15,23,25,31,69,75,93],[115,155,345,465,575,713,775,1725,2139,2325,3565,10695,17825]⟩))
      (.node 54075
       (.leaf ⟨54075,24,[2,14],[1,3,5,7,15,21,25,35,75],[103,105,175,309,515,525,721,1545,2163,2575,3605,7725,10815,18025]⟩)
       (.leaf ⟨54825,54,[2,10,14],[1,3,5,15,17,25,43,51,75],[85,129,215,255,425,645,731,1075,1275,2193,3225,3655,10965,18275]⟩))))
    (.node 57525
     (.node 56175
      (.node 55275
       (.leaf ⟨55275,24,[2,10,22],[1,3,5,11,15,25,33,55],[67,75,165,201,275,335,737,825,1005,1675,2211,3685,5025,11055,18425]⟩)
       (.leaf ⟨56175,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,107,175,321,525,535,749,1605,2247,2675,3745,8025,11235,18725]⟩))
      (.node 57225
       (.leaf ⟨57225,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,109,175,327,525,545,763,1635,2289,2725,3815,8175,11445,19075]⟩)
       (.leaf ⟨57525,54,[2,10,50],[1,3,5,13,15,25,39,59,65],[75,177,195,295,325,767,885,975,1475,2301,3835,4425,11505,19175]⟩)))
     (.node 58575
      (.node 58425
       (.leaf ⟨58425,57,[2,10,14,54],[1,3,5,15,19,25,41,57,75,95],[123,205,285,475,615,779,1025,1425,2337,3075,3895,11685,19475]⟩)
       (.leaf ⟨58575,24,[2,10,22],[1,3,5,11,15,25,33,55],[71,75,165,213,275,355,781,825,1065,1775,2343,3905,5325,11715,19525]⟩))
      (.node 59325
       (.leaf ⟨59325,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,113,175,339,525,565,791,1695,2373,2825,3955,8475,11865,19775]⟩)
       (.leaf ⟨59925,42,[2,10,14],[1,3,5,15,17,25,47,51],[75,85,141,235,255,425,705,799,1175,1275,2397,3525,3995,11985,19975]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves32Ok : leaves32.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves64 : Lookup :=
  .node 74175
   (.node 67425
    (.node 63825
     (.node 61275
      (.leaf ⟨61275,57,[2,10,14,54],[1,3,5,15,19,25,43,57,75],[95,129,215,285,475,645,817,1075,1425,2451,3225,4085,12255,20425]⟩)
      (.leaf ⟨63825,60,[2,10,14,22,50],[1,3,5,15,23,25,37,69,75],[111,115,185,345,555,575,851,925,1725,2553,2775,4255,12765,21275]⟩))
     (.node 66675
      (.leaf ⟨66675,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,127,175,381,525,635,889,1905,2667,3175,4445,9525,13335,22225]⟩)
      (.node 66975
       (.leaf ⟨66975,57,[2,10,14,54],[1,3,5,15,19,25,47,57,75],[95,141,235,285,475,705,893,1175,1425,2679,3525,4465,13395,22325]⟩)
       (.leaf ⟨67425,84,[2,10,14,22,42,82],[1,3,5,15,25,29,31,75,87,93],[145,155,435,465,725,775,899,2175,2325,2697,4495,13485,22475]⟩))))
    (.node 70725
     (.node 67575
      (.leaf ⟨67575,66,[2,10,14],[1,3,5,15,17,25,51,53,75],[85,159,255,265,425,795,901,1275,1325,2703,3975,4505,13515,22525]⟩)
      (.node 68775
       (.leaf ⟨68775,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,131,175,393,525,655,917,1965,2751,3275,4585,9825,13755,22925]⟩)
       (.leaf ⟨70725,60,[2,10,14,22,58],[1,3,5,15,23,25,41,69,75],[115,123,205,345,575,615,943,1025,1725,2829,3075,4715,14145,23575]⟩)))
     (.node 71925
      (.leaf ⟨71925,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,137,175,411,525,685,959,2055,2877,3425,4795,10275,14385,23975]⟩)
      (.node 72975
       (.leaf ⟨72975,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,139,175,417,525,695,973,2085,2919,3475,4865,10425,14595,24325]⟩)
       (.leaf ⟨74175,66,[2,10,14,22,50],[1,3,5,15,23,25,43,69,75],[115,129,215,345,575,645,989,1075,1725,2967,3225,4945,14835,24725]⟩)))))
   (.node 85575
    (.node 79275
     (.node 78225
      (.leaf ⟨78225,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,149,175,447,525,745,1043,2235,3129,3725,5215,11175,15645,26075]⟩)
      (.leaf ⟨79275,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,151,175,453,525,755,1057,2265,3171,3775,5285,11325,15855,26425]⟩))
     (.node 80475
      (.leaf ⟨80475,66,[2,10,14,22],[1,3,5,15,25,29,37,75,87,111],[145,185,435,555,725,925,1073,2175,2775,3219,5365,16095,26825]⟩)
      (.node 82425
       (.leaf ⟨82425,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,157,175,471,525,785,1099,2355,3297,3925,5495,11775,16485,27475]⟩)
       (.leaf ⟨85575,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,163,175,489,525,815,1141,2445,3423,4075,5705,12225,17115,28525]⟩))))
    (.node 89175
     (.node 86025
      (.leaf ⟨86025,30,[2,10,14,22],[1,3,5,15,25,31,37,75],[93,111,155,185,465,555,775,925,1147,2325,2775,3441,5735,17205,28675]⟩)
      (.node 87675
       (.leaf ⟨87675,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,167,175,501,525,835,1169,2505,3507,4175,5845,12525,17535,29225]⟩)
       (.leaf ⟨89175,99,[2,10,14,22],[1,3,5,15,25,29,41,75,87,123],[145,205,435,615,725,1025,1189,2175,3075,3567,5945,17835,29725]⟩)))
     (.node 90825
      (.leaf ⟨90825,24,[2,14],[1,3,5,7,15,21,25,35,75],[105,173,175,519,525,865,1211,2595,3633,4325,6055,12975,18165,30275]⟩)
      (.node 95325
       (.leaf ⟨95325,69,[2,10,14,22,38,58],[1,3,5,15,25,31,41,75,93],[123,155,205,465,615,775,1025,1271,2325,3075,3813,6355,19065,31775]⟩)
       (.leaf ⟨113775,111,[2,10,14,22,54,110],[1,3,5,15,25,37,41,75,111,123],[185,205,555,615,925,1025,1517,2775,3075,4551,7585,22755,37925]⟩)))))
set_option maxHeartbeats 30000000 in
private theorem leaves64Ok : leaves64.ok = true := by decide +kernel

private def table : Lookup :=
  .node 37275
   (leaves0)
   (.node 59925
    (leaves32)
    (leaves64))
private theorem tableOk : table.ok = true := by
  simp only [table,Lookup.ok,leaves0Ok,leaves32Ok,leaves64Ok,Bool.and_true]

private def terminal (gaps : List ℕ) (n s : ℕ) : Bool :=
  decide (120 < s%(2*n-s)) || decide (2*n ≤ s) || gaps.all fun z => decide (¬ (2*n-s) ∣ s-z)

/-- Accumulate n*p^a and s*geom p a while p can still precede the largest prime. -/
private def pairPowers (gaps : List ℕ) (s p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, _ => decide (10^21 ≤ x*p)
  | e+1, x, y => decide (10^21 ≤ x*p) || (terminal gaps x y && pairPowers gaps s p e (x*p) (y*p+s))

private def interval (test : ℕ → Bool) (b : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (b < a) || test a
  | i+1, a => decide (b < a) || (interval test b i a && interval test b i (a+2^i))

private def pairs (gaps : List ℕ) (l n s : ℕ) : Bool :=
  let a := max l (s/(2*n-s)+1) / 2
  let b := 4*n/(2*n-s)/2
  let test := fun i => let p := 2*i+1;
    (decide (97 < p) && decide (¬ p.Coprime (Nat.factorial 97))) ||
      pairPowers gaps s p 24 (n*p) (s*(p+1))
  decide (10^21 ≤ n*(2*a+1)^2) || (decide (b < a + 2^19) && interval test b 19 a)

/- The last prime is odd and occurs once. Thus 2s divides S. Each
remaining prime avoids every smaller factor in the chosen wheel. -/
private def wheel (l : ℕ) := if 23 < l then 223092870 else 30
private theorem Tail.residual {N S k l n s : ℕ} (T : Tail N S k l n s)
    (lo : 7 ≤ l) : 2*s ∣ S ∧ ∃ t, N = n*t ∧ t.Coprime (wheel l) := by
  suffices ∀ w : ℕ, (∀ p, Nat.Prime p → l ≤ p → Nat.Coprime p w) →
      2*s ∣ S ∧ ∃ t, N = n*t ∧ t.Coprime w by
    apply this
    intro p pp hp
    apply pp.coprime_iff_not_dvd.mpr
    intro d
    unfold wheel at d
    split at d
    · have := pp.dvd_factorial.mp (dvd_trans d (by decide +kernel : 223092870 ∣ Nat.factorial 23)); omega
    · have := pp.dvd_factorial.mp (dvd_trans d (by decide : 30 ∣ Nat.factorial 5)); omega
  intro w hw
  induction T with
  | @last l n s q h pp de en es bar =>
    have od := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    refine ⟨?_,q,en,hw _ pp h⟩
    rw [es,mul_comm 2]
    exact mul_dvd_mul_left s (by omega)
  | @cons k l n s p e h pp rest ih =>
    obtain ⟨div,t,eq,c⟩ := ih (by omega) (fun q pr ql => hw _ pr (by omega))
    rw [← mul_assoc] at div
    exact ⟨(dvd_mul_right ..).trans div,_,eq.trans (mul_assoc ..),((hw _ pp h).pow_left _).mul_left c⟩

private def prune (gaps : List ℕ) (l n s : ℕ) : Bool := gaps.all fun z =>
  rule (2*n) (2*s) z fun B w g => decide (B ≤ 6) &&
    (List.range' 1 B).all fun i => decide (¬((i*(2*s)-w)/g).Coprime (wheel l))
private def sieve (gaps : List ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, n, s => terminal gaps n s
  | 2, ps, n, s => branch 2 ps n s || prune gaps (first ps) n s || pairs gaps (first ps) n s
  | k+3, ps, n, s => prune gaps (first ps) n s || walk (k+3) (fun _ => sieve gaps (k+2)) n s ps
private theorem Tail.excess {gaps : List ℕ} {N S k l n s z : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z)
    (_np : 0 < N) (mem : z ∈ gaps) (_zsm : z < 120) (lo : 7 ≤ l) (ok : prune gaps l n s = true) : False := by
  unfold prune at ok
  have de := T.deficient
  obtain ⟨d,t,nt,cp⟩ := T.residual lo
  have sp : 0 < s := Nat.pos_of_dvd_of_pos T.divides.2 (by omega)
  obtain ⟨y,sy⟩ := d
  have tp : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,mul_zero] at nt
    omega
  rw [sy,nt,← mul_assoc] at eq
  obtain ⟨B,w,g,h,hpos,hle,et,tab⟩ := rule_sound (List.all_eq_true.mp ok z mem) (sp.trans de) (by omega) tp
    (by rw [mul_assoc,← nt]; omega) eq
  rw [Bool.and_eq_true] at tab
  have hf := List.all_eq_true.mp tab.2 h (List.mem_range'.mpr ⟨h-1,by omega,by omega⟩)
  rw [et] at hf
  exact of_decide_eq_true hf cp

private theorem Tail.final {gaps : List ℕ} {N S l n s z : ℕ} (T : Tail N S 1 l n s)
    (eq : S = 2*N+z) (mem : z ∈ gaps) (zsm : z < 120) (ok : terminal gaps n s = true) : False := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at ok
  have ok := ok.resolve_left (fun bad => by
    rcases bad with large | bad
    · have small : z ≤ 120 := zsm.le
      cases T with
      | @last _ _ _ q lo pr de en es bar =>
        rw [es,en,mul_add,mul_one,← mul_assoc] at eq
        have less := Nat.mul_le_mul_right q de.le
        have u : s = z + (2*n-s)*q := by rw [Nat.sub_mul]; omega
        have v : s%(2*n-s) = z%(2*n-s) := by
          conv_lhs => lhs; rw [u]
          rw [Nat.add_mul_mod_self_left]
        exact not_le.mpr large (v.le.trans ((Nat.mod_le _ _).trans small))
      | cons e lo pr rest => exact rest.ne rfl
    · exact not_le.mpr T.deficient bad)
  cases T with
  | @last _ _ _ q lo pr de en es bar =>
    have diff : s-z = (2*n-s)*q := by
      rw [es,en,mul_add,mul_one,← mul_assoc] at eq
      rw [Nat.sub_mul]
      omega
    exact of_decide_eq_true (List.all_eq_true.mp ok z mem) ⟨q,by rw [diff,mul_comm]⟩
  | cons e lo pr rest => exact rest.ne rfl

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
    (lim : n*p^(a+1)*p < 10^21) (lo : i ≤ a)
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
    · exact T.final eq mem zsm here
    apply ih gt
    have geom_succ (j : ℕ) : geom p (j+1) = geom p j * p + 1 := by
      induction j with
      | zero => simp [geom,add_comm]
      | succ j ih =>
        rw [geom,pow_succ p (j+1)]
        conv_rhs => rw [geom,add_mul]
        omega
    rw [geom_succ (i+1),mul_add,mul_one,pow_succ p (i+1),← mul_assoc,← mul_assoc]
    exact next

private theorem pair_bounds {N S n s p a : ℕ}
    (pr : p.Prime) (de : s < 2*n) (ab : 2*N < S)
    (T : Tail N S 1 (p+1) (n*p^(a+1)) (s*geom p (a+1))) :
    s/(2*n-s) < p ∧ p ≤ 4*n/(2*n-s) := by
  have dp : 0 < 2*n-s := by omega
  constructor
  · exact next_lower de T
  · cases T with
    | cons e lo pr rest => exact (rest.ne rfl).elim
    | @last _ _ _ q lo qr defic en es bar =>
      have h := join_le (join_le (show n*s ≤ s*n from (mul_comm n s).le)
        (crude (ratio_one (le_refl p) (a+1)))) (crude (ratio_one (by omega : p ≤ q) 1))
      rw [show geom q 1 = q+1 by simp [geom,add_comm],pow_one,← en,← es] at h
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
    have lim : n*p^(e+1)*p < 10^21 := by
      have h := rest.weight.trans_lt sz
      rw [pow_one] at h
      exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans_lt h
    unfold pairs at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with bad | ⟨count,test⟩
    · apply not_le.mpr lim
      apply bad.trans
      rw [pow_two,← mul_assoc]
      have lt : 2*(max l (s/(2*n-s)+1)/2)+1 ≤ p := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (lt.trans (Nat.le_self_pow (Nat.succ_ne_zero e) p))) lt
    · have h := interval_sound (t := p/2) test (by omega) (by omega) (by omega)
      rw [pe,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
      have h := h.resolve_left (fun ⟨lt,bad⟩ => bad (pr.coprime_iff_not_dvd.mpr
        (fun d => not_le.mpr lt (pr.dvd_factorial.mp d))))
      exact pairPowers_sound pr lim (Nat.zero_le e) rest eq mem zsm (by simpa only [zero_add,pow_one,geom,add_comm 1 p] using h)

private theorem Tail.sieve_sound {gaps : List ℕ} {N S k n s z : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (eq : S = 2*N+z) (np : 0 < N)
    (mem : z ∈ gaps) (zsm : z < 120) (ok : sieve gaps k ps n s = true) : False := by
  induction k generalizing n s ps with
  | zero => exact T.ne rfl
  | succ k ih =>
    cases k with
    | zero => exact T.final eq mem zsm ok
    | succ k =>
      cases k with
      | zero =>
        rw [sieve,Bool.or_eq_true,Bool.or_eq_true] at ok
        rcases ok with ((b | b) | b)
        · exact T.finish o sz ab b
        · exact T.excess sz ab eq np mem zsm (ordered_next o).1 b
        · exact T.pair sz ab eq mem zsm (ordered_next o).1 b
      | succ k =>
        rw [sieve,Bool.or_eq_true] at ok
        rcases ok with bad | ok
        · exact T.excess sz ab eq np mem zsm (ordered_next o).1 bad
        apply walk_sound T o sz ab ok
        intro p e qs _ _ oq _ rest go
        exact ih rest oq go

private def verify (k d u : ℕ) (ps : List ℕ) (n s : ℕ) :=
  let x := table.find d
  branch k ps n s || (decide (x.d = d ∧ u < d/(5*x.c/3)) &&
    guardSteps x.c k ps n s && sieve x.gaps k ps n s)

private def allRuns (k : ℕ) := walk (k+5) (fun p ps a b =>
  walk (k+4) (fun r qs => verify (k+3) (75*p*r) (max p r) qs) a b ps) 75 124 deck


private theorem Tail.verified {N S n s k d u : ℕ} {ps : List ℕ}
    (T : Tail N S k (first ps) n s) (o : ordered ps = true)
    (sz : N < 10^21) (ab : 2*N < S) (np : 0 < N) (mod : (S-2*N)%4 = 2)
    (dv : 75 ∣ d) (ok : verify k d u ps n s = true)
    (lift : ∀ {c M}, Active c M d (S-2*N) → u < d/(5*c/3) → Active c M n (S-2*N)) : False := by
  simp only [verify,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with bad | ⟨⟨⟨eq,cap⟩,guardOk⟩,sieveOk⟩
  · exact T.finish o sz ab bad
  generalize he : table.find d = x at eq cap guardOk sieveOk
  have valid : x.ok := by rw [←he]; exact Lookup.valid tableOk _
  obtain ⟨lo,lc,hc,dc,hn,m,exc,cert⟩ := valid
  rw [eq] at lo hn cert
  by_cases h : holes x.c x.M (S-2*N)
  · have mem : S-2*N ∈ x.gaps := by
      exact exc _ (List.mem_range.mpr h.1) mod h
    exact T.sieve_sound o sz ab (by omega : S = 2*N+(S-2*N)) np mem (h.1.trans_le (hc.trans (by decide))) sieveOk
  have g := good_of_cert (L:=x.L) (R:=x.R) (by omega : 0 < x.c) (by omega : 0 < d) (M:=x.M) cert
  exact T.guard o sz ab (lift ⟨g,dv,lo,lc,hc,dc,hn,m,h⟩ cap) guardOk

private theorem Active.addPower {c M n d u z p : ℕ} (h : Active c M n z) (le : d ≤ n)
    (pp : p.Prime) (cap : u < d/(5*c/3)) (pu : p ≤ u) (e : ℕ) : Active c M (n*p^e) z :=
  h.mul pp ((pu.trans_lt cap).trans_le (Nat.div_le_div_right le)) e



private theorem starts {N S k : ℕ}
    (T : Tail N S (k+5) 7 75 124)
    (sz : N < 10^21) (ab : 2*N < S) (np : 0 < N) (odd : Odd N)
    (od : ordered deck = true) (accepted : ∀ k < 18, allRuns k = true) : False := by
  have lim : k < 18 := by
    by_contra! h
    have impossible := (Nat.mul_le_mul_left 75 (Nat.pow_le_pow_right
      (by decide : 0 < 7) (show 23 ≤ k+5 by omega))).trans T.weight
    exact not_le.mpr sz ((by decide : 10^21 ≤ 75*7^23).trans impossible)
  have mod : (S-2*N)%4 = 2 := by
    have := (show 4 ∣ 124 by decide).trans T.divides.2
    obtain ⟨v,hv⟩ := odd
    omega
  have run := accepted k lim
  unfold allRuns at run
  apply walk_sound T od sz ab run
  intro p e ps pp pl ord _ rest test
  apply walk_sound rest ord sz ab test
  intro r f qs rp rl orq _ endT check
  apply endT.verified orq sz ab np mod (dvd_mul_of_dvd_left (dvd_mul_right ..) _) check
  intro c M h cap
  have v := h.addPower le_rfl pp cap (le_max_left ..) e
  have w := v.addPower (Nat.le_mul_of_pos_right _ (pow_pos pp.pos e)) rp cap (le_max_right ..) f
  rw [show 75*p^(e+1)*r^(f+1) = 75*p*r*p^e*r^f by rw [pow_succ,pow_succ r]; ring]
  exact w

private def total (n : ℕ) := ∑ x ∈ n.divisors, x

private theorem of_prefix {b q : ℕ} (pr : q.Prime)
    (de : total b < 2*b) (cp : b.Coprime q)
    (bar : ¬Blocked b (total (b*q)-2*(b*q)))
    {L : List ℕ} {l n s : ℕ} (Q : l ≤ q) (sorted : L.Pairwise (· < ·))
    (ps : ∀ p ∈ L, Nat.Prime p ∧ l ≤ p ∧ p < q ∧ 0 < b.factorization p)
    (nc : ∀ p, Nat.Prime p → l ≤ p → n.Coprime p)
    (en : b = n*(L.map fun p => p ^ b.factorization p).prod)
    (es : total n = s) :
    Tail (b*q) (total (b*q)) (L.length+1) l n s := by
  induction L generalizing l n s with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one] at en
    subst n s
    refine Tail.last Q pr de rfl ?_ bar
    unfold total
    rw [cp.sum_divisors_mul,← pow_one q,geom_eq pr,geom,geom,zero_add,pow_one,add_comm 1 q]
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



private theorem build {b q : ℕ} (pr : q.Prime) (ql : 7 ≤ q)
    (de : total b < 2*b) (cp : b.Coprime q)
    (bar : ¬Blocked b (total (b*q)-2*(b*q))) (bp : 0 < b) (three : 3 ∣ b)
    (five : 5 ∣ b) (ht : b.factorization 3 ≤ 1)
    (lower : ∀ p ∈ b.primeFactors, p ≠ 3 → p ≠ 5 → 7 ≤ p)
    (upper : ∀ p ∈ b.primeFactors, p < q) (ef : b.factorization 5 = 2)
    (many : 7 ≤ (b*q).primeFactors.card) :
    ∃ k, Tail (b*q) (total (b*q)) (k+5) 7 75 124 := by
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
  have card : (b*q).primeFactors.card ≤ b.primeFactors.card + 1 := by
    apply le_trans _ (Finset.card_insert_le q b.primeFactors)
    apply Finset.card_le_card
    intro p m
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp m
    rw [Finset.mem_insert]
    rcases pp.dvd_mul.mp d with h | h
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨pp,h,bp.ne'⟩)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pp pr).mp h)
  have len : 4 ≤ L.length := by
    rw [show L.length = F.card by simp [L]]
    unfold F
    rw [Finset.card_erase_of_mem m5,Finset.card_erase_of_mem m3]
    omega
  have T := of_prefix pr de cp bar ql sorted ps nc en rfl
  rw [ef] at T
  have sum : total (3*5^2) = 124 := by unfold total; decide +kernel
  rw [sum] at T
  refine ⟨L.length-4,?_⟩
  rw [show L.length-4+5 = L.length+1 by omega]
  exact T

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


private theorem gap17 {b c M : ℕ} (hb : 22000 ≤ b) (g : Good c M b)
    (m : landmarks c M) (hc : c ≤ 111)
    (cov : ∀ t : ℤ, c ≤ t → t ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - c → Witness b t) :
    ∀ j : ℤ, 0 ≤ j → j < (∑ d ∈ b.properDivisors, (d : ℤ)) →
      ∃ i : ℤ, Witness b i ∧ j-17 < i ∧ i ≤ j := by
  unfold landmarks marks at m
  have wit : ∀ y ∈ ([0,16,31,46,62,78,94,111] : List ℕ), Witness b y := by
    intro y mem
    have small : y ≤ 111 := by simp at mem; omega
    obtain ⟨V,hV,v⟩ := g y (by omega) (m _ mem)
    refine ⟨V,?_,by rw [← Nat.cast_sum,v]⟩
    intro x h
    have a : x ≤ ∑ i ∈ V, i := single_le_sum (fun i _ => Nat.zero_le i) h
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hV h)).1,by omega⟩
  let P := ∑ d ∈ b.properDivisors, (d : ℤ)
  intro j hj lt
  change j < P at lt
  by_cases left : j < c
  · by_cases h0 : j < 16
    · exact ⟨_,wit 0 (by decide),by omega,by omega⟩
    by_cases h1 : j < 31
    · exact ⟨_,wit 16 (by decide),by omega,by omega⟩
    by_cases h2 : j < 46
    · exact ⟨_,wit 31 (by decide),by omega,by omega⟩
    by_cases h3 : j < 62
    · exact ⟨_,wit 46 (by decide),by omega,by omega⟩
    by_cases h4 : j < 78
    · exact ⟨_,wit 62 (by decide),by omega,by omega⟩
    by_cases h5 : j < 94
    · exact ⟨_,wit 78 (by decide),by omega,by omega⟩
    by_cases h6 : j < 111
    · exact ⟨_,wit 94 (by decide),by omega,by omega⟩
    omega
  by_cases mid : j ≤ P-c
  · exact ⟨j,cov _ (by omega) mid,by omega,le_rfl⟩
  have lift : ∀ y, Witness b y → P-j ≤ y → y < P-j+17 →
      ∃ i : ℤ, Witness b i ∧ j-17 < i ∧ i ≤ j := by
    intro y w h1 h2
    exact ⟨P-y,symm_sum _ _ w,by omega,by omega⟩
  by_cases h0 : P-j ≤ 16
  · exact lift _ (wit 16 (by decide)) h0 (by omega)
  by_cases h1 : P-j ≤ 31
  · exact lift _ (wit 31 (by decide)) h1 (by omega)
  by_cases h2 : P-j ≤ 46
  · exact lift _ (wit 46 (by decide)) h2 (by omega)
  by_cases h3 : P-j ≤ 62
  · exact lift _ (wit 62 (by decide)) h3 (by omega)
  by_cases h4 : P-j ≤ 78
  · exact lift _ (wit 78 (by decide)) h4 (by omega)
  by_cases h5 : P-j ≤ 94
  · exact lift _ (wit 94 (by decide)) h5 (by omega)
  exact lift _ (wit 111 (by decide)) (by omega) (by omega)



private theorem twice_gap {b : ℕ} (bp : 0 < b) (three : 3 ∣ b)
    (ht : b.factorization 3 ≤ 1) (de : total b < 2*b) :
    2 ≤ (b:ℤ)-(∑ d ∈ b.properDivisors, (d : ℤ)) := by
  have d : 4 ∣ total b := by
    obtain ⟨t,rfl⟩ := three
    have pos : 0 < t := by omega
    have h3 : Nat.Prime 3 := by decide
    have cp : Nat.Coprime 3 t := by
      apply h3.coprime_iff_not_dvd.mpr
      intro m
      have hp := h3.factorization_pos_of_dvd pos.ne' m
      rw [Nat.factorization_mul (by decide) pos.ne',Finsupp.add_apply] at ht
      have := h3.factorization_pos_of_dvd (by decide : 3 ≠ 0) dvd_rfl
      omega
    unfold total
    rw [cp.sum_divisors_mul,show ∑ i ∈ (3:ℕ).divisors, i = 4 by decide +kernel]
    exact dvd_mul_right ..
  rw [total,Nat.sum_divisors_eq_sum_properDivisors_add_self] at d de
  rw [← Nat.cast_sum]
  omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
private theorem orderedDeck : ordered deck = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run0 : allRuns 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run1 : allRuns 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run2 : allRuns 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run3 : allRuns 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run4 : allRuns 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run5 : allRuns 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run6 : allRuns 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run7 : allRuns 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run8 : allRuns 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run9 : allRuns 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run10 : allRuns 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run11 : allRuns 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run12 : allRuns 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run13 : allRuns 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run14 : allRuns 14 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run15 : allRuns 15 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run16 : allRuns 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
private theorem run17 : allRuns 17 = true := by decide +kernel

private theorem accepted : ∀ i < 18, allRuns i = true := by
  intro i hi
  interval_cases i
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

end OMA.Linear75

open OMA.Linear75 Finset ArithmeticFunction

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro b q ht hf ef many hb pr q3 cp top n sz odd ab hd th _ E P R G noSum _ pos cert
  have bp : 0 < b := by omega
  have q5 := top 5 (Nat.mem_primeFactors.mpr ⟨by decide,hf,bp.ne'⟩)
  have ql : 7 ≤ q := by
    by_contra! sm
    interval_cases q
    exact absurd pr (by decide)
  have three : 3 ∣ b := by
    have h3 : Nat.Prime 3 := by decide
    rcases h3.dvd_mul.mp th with d | d
    · exact d
    · exact absurd ((Nat.prime_dvd_prime_iff_eq h3 pr).mp d) (by omega)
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
  have de : total b < 2*b := by
    have defb := hd b (Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,by have := Nat.mul_le_mul_left b pr.two_le; unfold n; omega⟩)
    change ∑ i ∈ b.properDivisors, i < b at defb
    rw [total,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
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
  have gap : 2 ≤ (b:ℤ)-P := twice_gap bp three ht de
  exfalso
  have bar : ¬ Blocked b z := by
    rintro ⟨size,c,M,g,div,_,lo,hi,_,_,marks,ok⟩
    have lowP : 3*(b:ℤ) ≤ 5*P := lowerP bp ((show 15 ∣ 75 by decide).trans div)
    have cov := g.all bp (show P < b by omega)
    have bound := (cert c 17 (by omega) (by decide) (by omega) gap cov (gap17 size g marks hi cov)).1
    obtain ⟨V,hV,ev⟩ := g z (by omega) ok
    exact noSum ⟨V,hV,by rw [← Nat.cast_sum,ev,ee]⟩
  have more : 7 ≤ n.primeFactors.card := by rcases many with h | h; exact le_trans (by decide) h; exact le_of_eq h.1.symm
  obtain ⟨k,T⟩ := build pr ql de cp bar bp three hf ht low top ef more
  exact starts T sz abundant (Nat.mul_pos bp pr.pos) odd orderedDeck accepted
