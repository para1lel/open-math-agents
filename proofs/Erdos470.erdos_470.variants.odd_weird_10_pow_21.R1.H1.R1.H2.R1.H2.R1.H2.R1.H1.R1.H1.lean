import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/- After the primes 3 and 5, process the sorted prime powers of b. For
three more primes, verify an interval of subset sums and small attainable
sums with gaps at most 21. The given gap bound reduces the excess to
a short list of small integers congruent to 6 modulo 12. The residual
product must satisfy a linear congruence modulo the prefix divisor sum.
Bound the remaining primes by abundance and by the product limit, and
force the repeated largest prime from the deficiency.

For the sparse initial block 3·5·7·11 followed by large primes, instead
expand the excess in mixed radix, allowing one divisor involving the
largest prime. Each digit is checked against the exact 1155 mask. -/
namespace OMA.RepeatedFifteen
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
  (mask L &&& M = M) ∧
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

private theorem Good.wide {c M a p : ℕ} (h : Good c M a) (pp : p.Prime)
    (cp : a.Coprime p) (da : 15 ∣ a) (hc : c = 15 ∨ c = 30) (large : 50+10*p ≤ a) : Good c M (a*p) := by
  have pos := pp.pos
  have cu : c ≤ 30 := by omega
  intro z hi nz
  by_cases small : 5*z ≤ 3*a
  · obtain ⟨U,hU,e⟩ := h _ small nz
    exact ⟨U,fun x hx => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hx)).1 p,
      (Nat.mul_pos (by omega) pos).ne'⟩,e⟩
  let t := (z-c)/p
  let y := if c ≤ t then t else if t < 4 then 0 else if t < 9 then 4 else if t < 15 then 9 else if t < 20 then 15 else if t < 24 then 20 else if t < 30 then 24 else t
  have ends : y ≤ t ∧ t < y+6 := by have ht := Nat.zero_le t; unfold y; split_ifs <;> omega
  have low : y*p ≤ z-c := (Nat.le_div_iff_mul_le pos).mp ends.1
  have up : z-c < (y+6)*p := (Nat.div_lt_iff_lt_mul pos).mp ends.2
  rw [add_mul] at up
  have rz : Reach a y := by
    by_cases big : c ≤ y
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

private def landmarks (c M : ℕ) := ∀ y ∈ ([0,15,24,37,57,76,97,110] : List ℕ), ¬ holes c M y
private instance (c M : ℕ) : Decidable (landmarks c M) := by unfold landmarks; infer_instance
private def Active (c M n z : ℕ) := Good c M n ∧ 15 ∣ n ∧ 36000 ≤ n ∧
    (c = 3 ∨ c = 15 ∨ c = 30 ∨ c = 111) ∧ (∃ d, 100 ≤ d ∧ d ≤ 600 ∧ d ∣ n) ∧ landmarks c M ∧ ¬ holes c M z
private def Blocked (n q z : ℕ) := (Reach n z ∨ (∃ d, d ∣ n ∧ d*q ≤ z ∧ Reach n (z-d*q))) ∨ ∃ c M, Active c M n z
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
      (bar : ¬ Blocked n q (S-2*N)) : Tail N S 1 l n s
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
private def bound (c n : ℕ) := if c = 15 ∨ c = 30 then (n-50)/10+1 else n/(5*c/3)
private def safe (k w n s : ℕ) := decide (10^21 ≤ n*w^(k+1)) || decide (s*w^k ≤ 2*n*(w-1)^k)
private def ready (c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | 1, _, _ => true
  | k+2, n, l => decide (10^21 ≤ n*(n/(5*c/3))^(k+3)) && ready c (k+1) (n*l) l

/- Check each growth bound before the final prime. When the product
limit alone suffices for all later steps, ready finishes the check. -/
private def guardSteps (c : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, _, _ => true
  | k+2, ps, n, s =>
    let lo := max (first ps) (s/(2*n-s)+1)
    branch (k+2) ps n s || (safe (k+2) (bound c n) n s &&
      (ready c (k+1) (n*lo) lo || walk (k+2) (fun _ => guardSteps c (k+1)) n s ps))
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
  ⟨g,dvd_mul_of_dvd_left h.2.1 _,h.2.2.1.trans (Nat.le_mul_of_pos_right _ (pow_pos pp.pos e)),h.2.2.2.1,
    by obtain ⟨d,lo,hi,dv⟩ := h.2.2.2.2.1; exact ⟨d,lo,hi,dvd_mul_of_dvd_left dv _⟩,h.2.2.2.2.2⟩

private theorem Active.mul {c M n z p : ℕ} (h : Active c M n z)
    (pp : p.Prime) (hp : p < n/(5*c/3)) (e : ℕ) : Active c M (n*p^e) z := by
  refine h.extend pp (h.1.mul_power pp.pos ?_ ?_ e)
  · rcases h.2.2.2.1 with rfl | rfl | rfl | rfl <;> decide
  · rcases h.2.2.2.1 with rfl | rfl | rfl | rfl <;> omega

private theorem Active.next {c M n z p : ℕ} (h : Active c M n z)
    (pp : p.Prime) (hp : p < bound c n) (e : ℕ) : Active c M (n*p^(e+1)) z := by
  by_cases easy : p < n/(5*c/3)
  · exact h.mul pp easy _
  unfold bound at hp
  split at hp
  · rename_i a
    have size := h.2.2.1
    have cp : n.Coprime p := by
      obtain ⟨d,ld,hd,t,et⟩ := h.2.2.2.2.1
      rw [et]
      exact (small_coprime pp (by rcases a with rfl | rfl <;> omega : d < p) (by omega)).mul_left
        (small_coprime pp (by
          have plus := Nat.mul_le_mul_right t (show 51 ≤ d by omega)
          rcases a with rfl | rfl <;> omega) (by by_contra! b; rw [show t = 0 by omega,mul_zero] at et; omega))
    have g := h.1.wide pp cp h.2.1 a (by omega)
    apply h.extend pp
    rw [pow_succ',← mul_assoc]
    have v := Nat.mul_le_mul_right p size
    rcases a with rfl|rfl <;> exact g.mul_power pp.pos (by decide) (by omega) e
  exact (easy hp).elim

private theorem Active.safe {c M n z : ℕ} (h : Active c M n z) : 1 < bound c n := by
  have := h.2.2.1
  rcases h.2.2.2.1 with rfl | rfl | rfl | rfl <;> unfold bound <;> split <;> omega

private theorem Tail.readyFalse {N S k n s l c M a b : ℕ} (T : Tail N S k l n s)
    (sz : N < 10^21) (h : Active c M n (S-2*N)) (an : a ≤ n) (bl : b ≤ l)
    (ok : ready c k a b = true) : False := by
  induction k generalizing n s l a with
  | zero => exact T.ne rfl
  | succ k ih =>
    cases T with
    | last e lo pr odd de v en es bar => exact bar (Or.inr ⟨c,M,h⟩)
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
      | last e lo pr odd de v en es bar => exact bar (Or.inr ⟨c,M,h⟩)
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

/- A large third prime leaves gaps around 1155 in the initial divisor sums.
Use mixed-radix expansion with one optional divisor from the final prime. -/
private def baseDigits : List ℕ := [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1155]
private def digit (z : ℕ) := (mask baseDigits).testBit z
private theorem digit_ok {z : ℕ} (h : digit z = true) : Reach 1155 z := by
  obtain ⟨V,hv,e⟩ := witness (L := baseDigits) (by decide +kernel) h
  have all : ∀ x ∈ baseDigits.toFinset, x ∣ 1155 := by decide +kernel
  exact ⟨V,fun x m => Nat.mem_divisors.mpr ⟨all x (hv m),by decide⟩,e⟩

private theorem lift_digit {z b p : ℕ} (bp : 0 < b) (d : 1155 ∣ b) (pr : p.Prime) (lo : 1151 ≤ p)
    (h : digit (z%p) = true) (rest : Reach b (z/p)) : Reach (b*p) z := by
  have nd : ¬ p ∣ 1155 := by
    intro h
    have bad : ∀ x ∈ List.range' 1151 5, Nat.Prime x → ¬ x ∣ 1155 := by decide +kernel
    have := Nat.le_of_dvd (by decide : 0 < 1155) h
    exact bad p (List.mem_range'.mpr ⟨p-1151,by omega,by omega⟩) pr h
  obtain ⟨U,u,e⟩ := digit_ok h
  have left : ∀ x ∈ U, ¬ p ∣ x := fun x m h => nd (h.trans (Nat.mem_divisors.mp (u m)).1)
  have a := reach_union bp pr.pos d ⟨U,u,left,e⟩ rest
  rwa [mul_comm (z/p) p,Nat.mod_add_div] at a

private def digits (t u v z : ℕ) := digit (z%t) && digit (z/t%u) && digit (z/t/u%v) && digit (z/t/u/v)
private theorem digits_ok {t u v z : ℕ} (tp : t.Prime) (up : u.Prime) (vp : v.Prime)
    (lo : 1151 ≤ t) (lu : 1151 ≤ u) (lv : 1151 ≤ v) (ok : digits t u v z = true) :
    Reach (1155*t*u*v) z := by
  simp only [digits,Bool.and_eq_true] at ok
  rw [show 1155*t*u*v = 1155*v*u*t by ring]
  exact lift_digit (by positivity) (dvd_mul_of_dvd_left (dvd_mul_right ..) _) tp lo ok.1.1.1
    (lift_digit (by positivity) (dvd_mul_right ..) up lu ok.1.1.2
      (lift_digit (by decide) dvd_rfl vp lv ok.1.2 (digit_ok ok.2)))

private def shiftOK (t u v q z : ℕ) := digits t u v z ||
  [1,t,u,u*v,3*u*v,5*u*v,1155*u,385*u].any (fun d =>
    decide (d ∣ 1155*t*u*v ∧ d*q ≤ z) && digits t u v (z-d*q))
private def largeEnd (t u v l n s : ℕ) : Bool :=
  let q := 2*n/(2*n-s)
  decide (q < l) || decide (10^21 ≤ n*q^2) ||
    (decide (23 < l) && decide (¬q.Coprime (Nat.factorial 23))) ||
    (decide (n = 1155*t*u*v ∧ 10^21 ≤ n*q^3 ∧ 1151 ≤ u ∧ 1151 ≤ v) &&
     shiftOK t u v q (s*geom q 2 - 2*(n*q^2)))

private def big (t : ℕ) (ps : List ℕ) (n s : ℕ) : Bool :=
  walk 3 (fun u us a b => walk 2 (fun v vs => largeEnd t u v (first vs)) a b us) n s ps
private theorem Tail.high {t u v N S n s l : ℕ} (T : Tail N S 1 l n s)
    (sz : N < 10^21) (tp : t.Prime) (up : u.Prime) (vp : v.Prime) (lo : 1151 ≤ t)
    (ok : largeEnd t u v l n s = true) : False := by
  cases T with
  | cons _ _ _ h => exact h.ne rfl
  | @last _ _ _ q e ge pr _ _ val en es bar =>
    unfold largeEnd at ok
    rw [← val] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with (((bad|bad)|⟨h,bad⟩)|⟨⟨eq,lim,lu,lv⟩,yes⟩)
    · omega
    · rw [en] at sz
      exact not_le.mpr sz (bad.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pr.pos (by omega))))
    · exact bad (pr.coprime_iff_not_dvd.mpr (fun d => by have := pr.dvd_factorial.mp d; omega))
    cases e with
    | succ e =>
      rw [en] at sz
      exact not_le.mpr sz (lim.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pr.pos (by omega))))
    | zero =>
      apply bar
      left
      rw [en,es]
      simp only [shiftOK,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
      rcases yes with y | ⟨d,_,⟨dv,le⟩,y⟩
      · have h := digits_ok tp up vp lo lu lv y
        rw [←eq] at h
        exact Or.inl h
      · have h := digits_ok tp up vp lo lu lv y
        rw [←eq] at h dv
        exact Or.inr ⟨d,dv,le,h⟩

private structure Entry where
  d : ℕ
  c : ℕ
  M : ℕ
  gaps : List ℕ
  L : List ℕ
  R : List ℕ

private def Entry.ok (x : Entry) : Prop :=
  36000 ≤ x.d ∧ (x.c = 3 ∨ x.c = 15 ∨ x.c = 30 ∨ x.c = 111) ∧
    landmarks x.c x.M ∧ (∀ v ∈ List.range x.c, v%12 = 6 → holes x.c x.M v → v ∈ x.gaps) ∧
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
  .node 85215
   (.node 66495
    (.node 57855
     (.node 49335
      (.node 36465
       (.leaf ⟨36465,15,65,[],[1,3,5,11,13,15],[17,33,39,51,55,65,85,143,165,187,195,221,255,429,561,663,715,935,1105,2145,2431,2805,3315,7293]⟩)
       (.node 40755
        (.leaf ⟨40755,15,65,[],[1,3,5,11,13,15,19],[33,39,55,57,65,95,143,165,195,209,247,285,429,627,715,741,1045,1235,2145,2717,3135,3705,8151]⟩)
        (.leaf ⟨49335,15,65,[],[1,3,5,11,13,15,23],[33,39,55,65,69,115,143,165,195,253,299,345,429,715,759,897,1265,1495,2145,3289,3795,4485,9867]⟩)))
      (.node 53295
       (.leaf ⟨53295,15,65,[],[1,3,5,11,15,17],[19,33,51,55,57,85,95,165,187,209,255,285,323,561,627,935,969,1045,1615,2805,3135,3553,4845,10659]⟩)
       (.node 55335
        (.leaf ⟨55335,15,65,[],[1,3,5,7,15,17,21],[31,35,51,85,93,105,119,155,217,255,357,465,527,595,651,1085,1581,1785,2635,3255,3689,7905,11067]⟩)
        (.leaf ⟨57855,30,17072193,[],[1,3,5,7,15,19,21,29],[35,57,87,95,105,133,145,203,285,399,435,551,609,665,1015,1653,1995,2755,3045,3857,8265,11571]⟩))))
     (.node 62985
      (.node 61845
       (.leaf ⟨61845,30,17072193,[],[1,3,5,7,15,19,21,31],[35,57,93,95,105,133,155,217,285,399,465,589,651,665,1085,1767,1995,2945,3255,4123,8835,12369]⟩)
       (.node 62205
        (.leaf ⟨62205,15,65,[],[1,3,5,11,13,15,29],[33,39,55,65,87,143,145,165,195,319,377,429,435,715,957,1131,1595,1885,2145,4147,4785,5655,12441]⟩)
        (.leaf ⟨62985,15,65,[],[1,3,5,13,15,17,19],[39,51,57,65,85,95,195,221,247,255,285,323,663,741,969,1105,1235,1615,3315,3705,4199,4845,12597,20995]⟩)))
      (.node 64515
       (.leaf ⟨64515,15,65,[],[1,3,5,11,15,17,23],[33,51,55,69,85,115,165,187,253,255,345,391,561,759,935,1173,1265,1955,2805,3795,4301,5865,12903,21505]⟩)
       (.node 66045
        (.leaf ⟨66045,15,65,[],[1,3,5,7,15,17,21],[35,37,51,85,105,111,119,185,255,259,357,555,595,629,777,1295,1785,1887,3145,3885,4403,9435,13209]⟩)
        (.leaf ⟨66495,15,65,[],[1,3,5,11,13,15,31,33],[39,55,65,93,143,155,165,195,341,403,429,465,715,1023,1209,1705,2015,2145,4433,5115,6045,13299]⟩)))))
    (.node 76245
     (.node 73185
      (.node 70035
       (.leaf ⟨70035,30,17072193,[],[1,3,5,7,15,21,23,29],[35,69,87,105,115,145,161,203,345,435,483,609,667,805,1015,2001,2415,3045,3335,4669,10005,14007]⟩)
       (.node 72105
        (.leaf ⟨72105,15,65,[],[1,3,5,11,15,19],[23,33,55,57,69,95,115,165,209,253,285,345,437,627,759,1045,1265,1311,2185,3135,3795,4807,6555,14421,24035]⟩)
        (.leaf ⟨73185,15,65,[],[1,3,5,7,15,17,21],[35,41,51,85,105,119,123,205,255,287,357,595,615,697,861,1435,1785,2091,3485,4305,4879,10455,14637]⟩)))
      (.node 73815
       (.leaf ⟨73815,30,17072193,[],[1,3,5,7,15,19,21,35],[37,57,95,105,111,133,185,259,285,399,555,665,703,777,1295,1995,2109,3515,3885,4921,10545,14763]⟩)
       (.node 74865
        (.leaf ⟨74865,30,17072193,[],[1,3,5,7,15,21,23,31],[35,69,93,105,115,155,161,217,345,465,483,651,713,805,1085,2139,2415,3255,3565,4991,10695,14973]⟩)
        (.leaf ⟨76245,15,65,[],[1,3,5,13,15,17,23],[39,51,65,69,85,115,195,221,255,299,345,391,663,897,1105,1173,1495,1955,3315,4485,5083,5865,15249,25415]⟩))))
     (.node 81345
      (.node 76755
       (.leaf ⟨76755,15,65,[],[1,3,5,7,15,17,21],[35,43,51,85,105,119,129,215,255,301,357,595,645,731,903,1505,1785,2193,3655,4515,5117,10965,15351]⟩)
       (.node 79365
        (.leaf ⟨79365,15,65,[],[1,3,5,11,13,15,33],[37,39,55,65,111,143,165,185,195,407,429,481,555,715,1221,1443,2035,2145,2405,5291,6105,7215,15873,26455]⟩)
        (.leaf ⟨81345,15,65,[],[1,3,5,11,15,17,29,33],[51,55,85,87,145,165,187,255,319,435,493,561,935,957,1479,1595,2465,2805,4785,5423,7395,16269,27115]⟩)))
      (.node 81795
       (.leaf ⟨81795,30,17072193,[],[1,3,5,7,15,19,21,35],[41,57,95,105,123,133,205,285,287,399,615,665,779,861,1435,1995,2337,3895,4305,5453,11685,16359]⟩)
       (.node 83895
        (.leaf ⟨83895,15,65,[],[1,3,5,7,15,17,21],[35,47,51,85,105,119,141,235,255,329,357,595,705,799,987,1645,1785,2397,3995,4935,5593,11985,16779]⟩)
        (.leaf ⟨85215,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,19,23,39,57,65,69,95],[115,195,247,285,299,345,437,741,897,1235,1311,1495,2185,3705,4485,5681,6555,17043,28405]⟩))))))
   (.node 96915
    (.node 91455
     (.node 87945
      (.node 85785
       (.leaf ⟨85785,30,17072193,[],[1,3,5,7,15,19,21,35],[43,57,95,105,129,133,215,285,301,399,645,665,817,903,1505,1995,2451,4085,4515,5719,12255,17157]⟩)
       (.node 86955
        (.leaf ⟨86955,15,65,[],[1,3,5,11,15,17,31],[33,51,55,85,93,155,165,187,255,341,465,527,561,935,1023,1581,1705,2635,2805,5115,5797,7905,17391,28985]⟩)
        (.leaf ⟨87945,15,65,[],[1,3,5,11,13,15,33],[39,41,55,65,123,143,165,195,205,429,451,533,615,715,1353,1599,2145,2255,2665,5863,6765,7995,17589,29315]⟩)))
      (.node 89355
       (.leaf ⟨89355,30,17072193,[],[1,3,5,7,15,21,23,35],[37,69,105,111,115,161,185,259,345,483,555,777,805,851,1295,2415,2553,3885,4255,5957,12765,17871]⟩)
       (.node 90915
        (.leaf ⟨90915,15,65,[],[1,3,5,11,15,19,29],[33,55,57,87,95,145,165,209,285,319,435,551,627,957,1045,1595,1653,2755,3135,4785,6061,8265,18183,30305]⟩)
        (.leaf ⟨91455,3,1,[],[1,3,5,7,13],[15,21,35,39,65,67,91,105,195,201,273,335,455,469,871,1005,1365,1407,2345,2613,4355,6097,7035,13065,18291]⟩))))
     (.node 94395
      (.node 92235
       (.leaf ⟨92235,15,65,[],[1,3,5,11,13,15,33],[39,43,55,65,129,143,165,195,215,429,473,559,645,715,1419,1677,2145,2365,2795,6149,7095,8385,18447,30745]⟩)
       (.node 93765
        (.leaf ⟨93765,30,17072193,[],[1,3,5,7,15,19,21,35,47],[57,95,105,133,141,235,285,329,399,665,705,893,987,1645,1995,2679,4465,4935,6251,13395,18753]⟩)
        (.leaf ⟨94395,30,17072193,[],[1,3,5,7,15,21,29,31],[35,87,93,105,145,155,203,217,435,465,609,651,899,1015,1085,2697,3045,3255,4495,6293,13485,18879]⟩)))
      (.node 94605
       (.leaf ⟨94605,15,65,[],[1,3,5,7,15,17,21],[35,51,53,85,105,119,159,255,265,357,371,595,795,901,1113,1785,1855,2703,4505,5565,6307,13515,18921]⟩)
       (.node 96135
        (.leaf ⟨96135,30,17072193,[],[1,3,5,13,15,17,29,39],[51,65,85,87,145,195,221,255,377,435,493,663,1105,1131,1479,1885,2465,3315,5655,6409,7395,19227,32045]⟩)
        (.leaf ⟨96915,3,1,[],[1,3,5,7,13],[15,21,35,39,65,71,91,105,195,213,273,355,455,497,923,1065,1365,1491,2485,2769,4615,6461,7455,13845,19383]⟩)))))
    (.node 103785
     (.node 99645
      (.node 97185
       (.leaf ⟨97185,15,65,[],[1,3,5,11,15,19,31,33],[55,57,93,95,155,165,209,285,341,465,589,627,1023,1045,1705,1767,2945,3135,5115,6479,8835,19437,32395]⟩)
       (.node 99015
        (.leaf ⟨99015,30,17072193,[],[1,3,5,7,15,21,23,35],[41,69,105,115,123,161,205,287,345,483,615,805,861,943,1435,2415,2829,4305,4715,6601,14145,19803]⟩)
        (.leaf ⟨99645,3,1,[],[1,3,5,7,13],[15,21,35,39,65,73,91,105,195,219,273,365,455,511,949,1095,1365,1533,2555,2847,4745,6643,7665,14235,19929]⟩)))
      (.node 100815
       (.leaf ⟨100815,15,65,[],[1,3,5,11,13,15,33],[39,47,55,65,141,143,165,195,235,429,517,611,705,715,1551,1833,2145,2585,3055,6721,7755,9165,20163,33605]⟩)
       (.node 102765
        (.leaf ⟨102765,30,17072193,[],[1,3,5,13,15,17,31,39],[51,65,85,93,155,195,221,255,403,465,527,663,1105,1209,1581,2015,2635,3315,6045,6851,7905,20553,34255]⟩)
        (.leaf ⟨103785,15,65,[],[1,3,5,11,15,17,33],[37,51,55,85,111,165,185,187,255,407,555,561,629,935,1221,1887,2035,2805,3145,6105,6919,9435,20757,34595]⟩))))
     (.node 105735
      (.node 103845
       (.leaf ⟨103845,30,17072193,[],[1,3,5,7,15,21,23,35],[43,69,105,115,129,161,215,301,345,483,645,805,903,989,1505,2415,2967,4515,4945,6923,14835,20769]⟩)
       (.node 105315
        (.leaf ⟨105315,15,65,[],[1,3,5,7,15,17,21],[35,51,59,85,105,119,177,255,295,357,413,595,885,1003,1239,1785,2065,3009,5015,6195,7021,15045,21063]⟩)
        (.leaf ⟨105735,30,17072193,[],[1,3,5,7,15,19,21,35,53],[57,95,105,133,159,265,285,371,399,665,795,1007,1113,1855,1995,3021,5035,5565,7049,15105,21147]⟩)))
      (.node 107445
       (.leaf ⟨107445,30,17072193,[],[1,3,5,13,15,19,29,39],[57,65,87,95,145,195,247,285,377,435,551,741,1131,1235,1653,1885,2755,3705,5655,7163,8265,21489,35815]⟩)
       (.node 107835
        (.leaf ⟨107835,3,1,[],[1,3,5,7,13],[15,21,35,39,65,79,91,105,195,237,273,395,455,553,1027,1185,1365,1659,2765,3081,5135,7189,8295,15405,21567]⟩)
        (.leaf ⟨108885,15,65,[],[1,3,5,7,15,17,21],[35,51,61,85,105,119,183,255,305,357,427,595,915,1037,1281,1785,2135,3111,5185,6405,7259,15555,21777]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves0Ok : leaves0.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves48 : Lookup :=
  .node 130305
   (.node 119595
    (.node 113685
     (.node 112665
      (.node 110055
       (.leaf ⟨110055,30,17072193,[],[1,3,5,11,15,23,29,33],[55,69,87,115,145,165,253,319,345,435,667,759,957,1265,1595,2001,3335,3795,4785,7337,10005,22011,36685]⟩)
       (.node 111435
        (.leaf ⟨111435,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,19,23,51,57,69,85],[95,115,255,285,323,345,391,437,969,1173,1311,1615,1955,2185,4845,5865,6555,7429,22287,37145]⟩)
        (.leaf ⟨112665,30,17072193,[],[1,3,5,7,15,21,29,35],[37,87,105,111,145,185,203,259,435,555,609,777,1015,1073,1295,3045,3219,3885,5365,7511,16095,22533]⟩)))
      (.node 113295
       (.leaf ⟨113295,3,1,[],[1,3,5,7,13],[15,21,35,39,65,83,91,105,195,249,273,415,455,581,1079,1245,1365,1743,2905,3237,5395,7553,8715,16185,22659]⟩)
       (.node 113505
        (.leaf ⟨113505,30,17072193,[],[1,3,5,7,15,21,23,35],[47,69,105,115,141,161,235,329,345,483,705,805,987,1081,1645,2415,3243,4935,5405,7567,16215,22701]⟩)
        (.leaf ⟨113685,15,65,[],[1,3,5,11,13,15,33],[39,53,55,65,143,159,165,195,265,429,583,689,715,795,1749,2067,2145,2915,3445,7579,8745,10335,22737,37895]⟩))))
     (.node 115995
      (.node 114855
       (.leaf ⟨114855,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,19,31,39,57,65,93],[95,155,195,247,285,403,465,589,741,1209,1235,1767,2015,2945,3705,6045,7657,8835,22971,38285]⟩)
       (.node 115005
        (.leaf ⟨115005,15,65,[],[1,3,5,11,15,17,33],[41,51,55,85,123,165,187,205,255,451,561,615,697,935,1353,2091,2255,2805,3485,6765,7667,10455,23001,38335]⟩)
        (.leaf ⟨115995,15,65,[],[1,3,5,11,15,19,33],[37,55,57,95,111,165,185,209,285,407,555,627,703,1045,1221,2035,2109,3135,3515,6105,7733,10545,23199,38665]⟩)))
      (.node 117645
       (.leaf ⟨117645,30,17072193,[],[1,3,5,11,15,23,31,33],[55,69,93,115,155,165,253,341,345,465,713,759,1023,1265,1705,2139,3565,3795,5115,7843,10695,23529,39215]⟩)
       (.node 117705
        (.leaf ⟨117705,30,17072193,[],[1,3,5,7,15,19,21,35,57],[59,95,105,133,177,285,295,399,413,665,885,1121,1239,1995,2065,3363,5605,6195,7847,16815,23541]⟩)
        (.leaf ⟨119595,15,65,[],[1,3,5,7,15,17,21],[35,51,67,85,105,119,201,255,335,357,469,595,1005,1139,1407,1785,2345,3417,5695,7035,7973,17085,23919]⟩)))))
    (.node 124845
     (.node 121485
      (.node 120435
       (.leaf ⟨120435,30,17072193,[],[1,3,5,7,15,21,31,35],[37,93,105,111,155,185,217,259,465,555,651,777,1085,1147,1295,3255,3441,3885,5735,8029,17205,24087]⟩)
       (.node 120615
        (.leaf ⟨120615,15,65,[],[1,3,5,11,15,17,33],[43,51,55,85,129,165,187,215,255,473,561,645,731,935,1419,2193,2365,2805,3655,7095,8041,10965,24123,40205]⟩)
        (.leaf ⟨121485,3,1,[],[1,3,5,7,13],[15,21,35,39,65,89,91,105,195,267,273,445,455,623,1157,1335,1365,1869,3115,3471,5785,8099,9345,17355,24297]⟩)))
      (.node 121695
       (.leaf ⟨121695,30,17072193,[],[1,3,5,7,15,19,21,35,57],[61,95,105,133,183,285,305,399,427,665,915,1159,1281,1995,2135,3477,5795,6405,8113,17385,24339]⟩)
       (.node 122655
        (.leaf ⟨122655,30,17072193,[],[1,3,5,13,15,17,37,39],[51,65,85,111,185,195,221,255,481,555,629,663,1105,1443,1887,2405,3145,3315,7215,8177,9435,24531,40885]⟩)
        (.leaf ⟨124845,30,17072193,[],[1,3,5,7,15,21,29,35],[41,87,105,123,145,203,205,287,435,609,615,861,1015,1189,1435,3045,3567,4305,5945,8323,17835,24969]⟩))))
     (.node 127995
      (.node 126555
       (.leaf ⟨126555,15,65,[],[1,3,5,11,13,15,33],[39,55,59,65,143,165,177,195,295,429,649,715,767,885,1947,2145,2301,3245,3835,8437,9735,11505,25311,42185]⟩)
       (.node 126735
        (.leaf ⟨126735,15,65,[],[1,3,5,7,15,17,21],[35,51,71,85,105,119,213,255,355,357,497,595,1065,1207,1491,1785,2485,3621,6035,7455,8449,18105,25347]⟩)
        (.leaf ⟨127995,30,17072193,[],[1,3,5,7,15,21,23,35,53],[69,105,115,159,161,265,345,371,483,795,805,1113,1219,1855,2415,3657,5565,6095,8533,18285,25599]⟩)))
      (.node 128535
       (.leaf ⟨128535,15,65,[],[1,3,5,11,15,19,33],[41,55,57,95,123,165,205,209,285,451,615,627,779,1045,1353,2255,2337,3135,3895,6765,8569,11685,25707,42845]⟩)
       (.node 130065
        (.leaf ⟨130065,111,1303304511677550906534062499070017,[],[1,3,5,13,15,23,29,39,65,69,87],[115,145,195,299,345,377,435,667,897,1131,1495,1885,2001,3335,4485,5655,8671,10005,26013,43355]⟩)
        (.leaf ⟨130305,15,65,[],[1,3,5,7,15,17,21],[35,51,73,85,105,119,219,255,357,365,511,595,1095,1241,1533,1785,2555,3723,6205,7665,8687,18615,26061]⟩))))))
   (.node 139965
    (.node 133665
     (.node 131835
      (.node 130845
       (.leaf ⟨130845,15,65,[],[1,3,5,11,13,15,33],[39,55,61,65,143,165,183,195,305,429,671,715,793,915,2013,2145,2379,3355,3965,8723,10065,11895,26169,43615]⟩)
       (.node 130935
        (.leaf ⟨130935,30,17072193,[],[1,3,5,7,15,21,29,35],[43,87,105,129,145,203,215,301,435,609,645,903,1015,1247,1505,3045,3741,4515,6235,8729,18705,26187]⟩)
        (.leaf ⟨131835,15,65,[],[1,3,5,11,15,17,33],[47,51,55,85,141,165,187,235,255,517,561,705,799,935,1551,2397,2585,2805,3995,7755,8789,11985,26367,43945]⟩)))
      (.node 132405
       (.leaf ⟨132405,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,97,105,195,273,291,455,485,679,1261,1365,1455,2037,3395,3783,6305,8827,10185,18915,26481]⟩)
       (.node 133455
        (.leaf ⟨133455,30,17072193,[],[1,3,5,7,15,21,31,35],[41,93,105,123,155,205,217,287,465,615,651,861,1085,1271,1435,3255,3813,4305,6355,8897,19065,26691]⟩)
        (.leaf ⟨133665,30,17072193,[],[1,3,5,7,15,19,21,35,57],[67,95,105,133,201,285,335,399,469,665,1005,1273,1407,1995,2345,3819,6365,7035,8911,19095,26733]⟩))))
     (.node 137085
      (.node 134805
       (.leaf ⟨134805,15,65,[],[1,3,5,11,15,19,33],[43,55,57,95,129,165,209,215,285,473,627,645,817,1045,1419,2365,2451,3135,4085,7095,8987,12255,26961,44935]⟩)
       (.node 135915
        (.leaf ⟨135915,30,17072193,[],[1,3,5,13,15,17,39,41],[51,65,85,123,195,205,221,255,533,615,663,697,1105,1599,2091,2665,3315,3485,7995,9061,10455,27183,45305]⟩)
        (.leaf ⟨137085,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,19,37,39,57,65,95],[111,185,195,247,285,481,555,703,741,1235,1443,2109,2405,3515,3705,7215,9139,10545,27417,45695]⟩)))
      (.node 137865
       (.leaf ⟨137865,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,101,105,195,273,303,455,505,707,1313,1365,1515,2121,3535,3939,6565,9191,10605,19695,27573]⟩)
       (.node 139035
        (.leaf ⟨139035,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,23,31,39,65,69,93],[115,155,195,299,345,403,465,713,897,1209,1495,2015,2139,3565,4485,6045,9269,10695,27807,46345]⟩)
        (.leaf ⟨139965,30,17072193,[],[1,3,5,7,15,21,31,35],[43,93,105,129,155,215,217,301,465,645,651,903,1085,1333,1505,3255,3999,4515,6665,9331,19995,27993,46655]⟩)))))
    (.node 142485
     (.node 140595
      (.node 140415
       (.leaf ⟨140415,30,17072193,[],[1,3,5,11,15,23,33,37],[55,69,111,115,165,185,253,345,407,555,759,851,1221,1265,2035,2553,3795,4255,6105,9361,12765,28083,46805]⟩)
       (.node 140505
        (.leaf ⟨140505,111,1303304511677550906534062499070017,[],[1,3,5,15,17,19,29,51,57,85,87],[95,145,255,285,323,435,493,551,969,1479,1615,1653,2465,2755,4845,7395,8265,9367,28101,46835]⟩)
        (.leaf ⟨140595,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,103,105,195,273,309,455,515,721,1339,1365,1545,2163,3605,4017,6695,9373,10815,20085,28119]⟩)))
      (.node 141015
       (.leaf ⟨141015,15,65,[],[1,3,5,7,15,17,21],[35,51,79,85,105,119,237,255,357,395,553,595,1185,1343,1659,1785,2765,4029,6715,8295,9401,20145,28203]⟩)
       (.node 141645
        (.leaf ⟨141645,30,17072193,[],[1,3,5,7,15,19,21,35,57],[71,95,105,133,213,285,355,399,497,665,1065,1349,1491,1995,2485,4047,6745,7455,9443,20235,28329]⟩)
        (.leaf ⟨142485,30,17072193,[],[1,3,5,7,15,21,23,35,59],[69,105,115,161,177,295,345,413,483,805,885,1239,1357,2065,2415,4071,6195,6785,9499,20355,28497]⟩))))
     (.node 143715
      (.node 142545
       (.leaf ⟨142545,30,17072193,[],[1,3,5,13,15,17,39,43],[51,65,85,129,195,215,221,255,559,645,663,731,1105,1677,2193,2795,3315,3655,8385,9503,10965,28509,47515]⟩)
       (.node 143115
        (.leaf ⟨143115,30,17072193,[],[1,3,5,7,15,21,29,35],[47,87,105,141,145,203,235,329,435,609,705,987,1015,1363,1645,3045,4089,4935,6815,9541,20445,28623,47705]⟩)
        (.leaf ⟨143715,15,65,[],[1,3,5,11,13,15,33],[39,55,65,67,143,165,195,201,335,429,715,737,871,1005,2145,2211,2613,3685,4355,9581,11055,13065,28743,47905]⟩)))
      (.node 145635
       (.leaf ⟨145635,30,17072193,[],[1,3,5,7,15,19,21,35,57],[73,95,105,133,219,285,365,399,511,665,1095,1387,1533,1995,2555,4161,6935,7665,9709,20805,29127]⟩)
       (.node 146055
        (.leaf ⟨146055,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,107,195,273,321,455,535,749,1365,1391,1605,2247,3745,4173,6955,9737,11235,20865,29211]⟩)
        (.leaf ⟨147315,30,17072193,[],[1,3,5,7,15,21,23,35,61],[69,105,115,161,183,305,345,427,483,805,915,1281,1403,2135,2415,4209,6405,7015,9821,21045,29463]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves48Ok : leaves48.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves96 : Lookup :=
  .node 166155
   (.node 155805
    (.node 150195
     (.node 148335
      (.node 147345
       (.leaf ⟨147345,15,65,[],[1,3,5,11,15,19,33],[47,55,57,95,141,165,209,235,285,517,627,705,893,1045,1551,2585,2679,3135,4465,7755,9823,13395,29469,49115]⟩)
       (.node 148155
        (.leaf ⟨148155,15,65,[],[1,3,5,7,15,17,21],[35,51,83,85,105,119,249,255,357,415,581,595,1245,1411,1743,1785,2905,4233,7055,8715,9877,21165,29631]⟩)
        (.leaf ⟨148335,30,17072193,[],[1,3,5,11,15,29,31],[33,55,87,93,145,155,165,319,341,435,465,899,957,1023,1595,1705,2697,4495,4785,5115,9889,13485,29667,49445]⟩)))
      (.node 148665
       (.leaf ⟨148665,15,65,[],[1,3,5,11,15,17,33],[51,53,55,85,159,165,187,255,265,561,583,795,901,935,1749,2703,2805,2915,4505,8745,9911,13515,29733,49555]⟩)
       (.node 148785
        (.leaf ⟨148785,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,109,195,273,327,455,545,763,1365,1417,1635,2289,3815,4251,7085,9919,11445,21255,29757]⟩)
        (.leaf ⟨150195,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,19,31,51,57,85,93],[95,155,255,285,323,465,527,589,969,1581,1615,1767,2635,2945,4845,7905,8835,10013,30039,50065]⟩))))
     (.node 152985
      (.node 151905
       (.leaf ⟨151905,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,19,39,41,57,65,95],[123,195,205,247,285,533,615,741,779,1235,1599,2337,2665,3705,3895,7995,10127,11685,30381,50635]⟩)
       (.node 152295
        (.leaf ⟨152295,15,65,[],[1,3,5,11,13,15,33],[39,55,65,71,143,165,195,213,355,429,715,781,923,1065,2145,2343,2769,3905,4615,10153,11715,13845,30459,50765]⟩)
        (.leaf ⟨152985,30,17072193,[],[1,3,5,7,15,21,31,35],[47,93,105,141,155,217,235,329,465,651,705,987,1085,1457,1645,3255,4371,4935,7285,10199,21855,30597,50995]⟩)))
      (.node 154245
       (.leaf ⟨154245,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,113,195,273,339,455,565,791,1365,1469,1695,2373,3955,4407,7345,10283,11865,22035,30849]⟩)
       (.node 155595
        (.leaf ⟨155595,30,17072193,[],[1,3,5,11,15,23,33,41,55],[69,115,123,165,205,253,345,451,615,759,943,1265,1353,2255,2829,3795,4715,6765,10373,14145,31119,51865]⟩)
        (.leaf ⟨155805,30,17072193,[],[1,3,5,13,15,17,39,47],[51,65,85,141,195,221,235,255,611,663,705,799,1105,1833,2397,3055,3315,3995,9165,10387,11985,31161,51935]⟩)))))
    (.node 161385
     (.node 158865
      (.node 156585
       (.leaf ⟨156585,15,65,[],[1,3,5,11,13,15,33],[39,55,65,73,143,165,195,219,365,429,715,803,949,1095,2145,2409,2847,4015,4745,10439,12045,14235,31317,52195]⟩)
       (.node 157605
        (.leaf ⟨157605,30,17072193,[],[1,3,5,7,15,19,21,35,57],[79,95,105,133,237,285,395,399,553,665,1185,1501,1659,1995,2765,4503,7505,8295,10507,22515,31521]⟩)
        (.leaf ⟨158865,15,65,[],[1,3,5,7,15,17,21],[35,51,85,89,105,119,255,267,357,445,595,623,1335,1513,1785,1869,3115,4539,7565,9345,10591,22695,31773]⟩)))
      (.node 159285
       (.leaf ⟨159285,30,17072193,[],[1,3,5,7,15,21,35,37],[41,105,111,123,185,205,259,287,555,615,777,861,1295,1435,1517,3885,4305,4551,7585,10619,22755,31857,53095]⟩)
       (.node 159315
        (.leaf ⟨159315,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,19,39,43,57,65,95],[129,195,215,247,285,559,645,741,817,1235,1677,2451,2795,3705,4085,8385,10621,12255,31863,53105]⟩)
        (.leaf ⟨161385,30,17072193,[],[1,3,5,7,15,21,29,35],[53,87,105,145,159,203,265,371,435,609,795,1015,1113,1537,1855,3045,4611,5565,7685,10759,23055,32277,53795]⟩))))
     (.node 165495
      (.node 161805
       (.leaf ⟨161805,30,17072193,[],[1,3,5,7,15,21,23,35,67],[69,105,115,161,201,335,345,469,483,805,1005,1407,1541,2345,2415,4623,7035,7705,10787,23115,32361]⟩)
       (.node 163185
        (.leaf ⟨163185,30,17072193,[],[1,3,5,11,15,23,33,43],[55,69,115,129,165,215,253,345,473,645,759,989,1265,1419,2365,2967,3795,4945,7095,10879,14835,32637,54395]⟩)
        (.leaf ⟨165495,15,65,[],[1,3,5,11,15,17,33],[51,55,59,85,165,177,187,255,295,561,649,885,935,1003,1947,2805,3009,3245,5015,9735,11033,15045,33099,55165]⟩)))
      (.node 165585
       (.leaf ⟨165585,30,17072193,[],[1,3,5,7,15,19,21,35,57],[83,95,105,133,249,285,399,415,581,665,1245,1577,1743,1995,2905,4731,7885,8715,11039,23655,33117]⟩)
       (.node 165945
        (.leaf ⟨165945,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,23,37,39,65,69,111],[115,185,195,299,345,481,555,851,897,1443,1495,2405,2553,4255,4485,7215,11063,12765,33189,55315]⟩)
        (.leaf ⟨166155,15,65,[],[1,3,5,11,15,19,33],[53,55,57,95,159,165,209,265,285,583,627,795,1007,1045,1749,2915,3021,3135,5035,8745,11077,15105,33231,55385]⟩))))))
   (.node 176295
    (.node 172515
     (.node 170085
      (.node 167055
       (.leaf ⟨167055,30,17072193,[],[1,3,5,7,15,21,35,37],[43,105,111,129,185,215,259,301,555,645,777,903,1295,1505,1591,3885,4515,4773,7955,11137,23865,33411,55685]⟩)
       (.node 169455
        (.leaf ⟨169455,15,65,[],[1,3,5,11,13,15,33],[39,55,65,79,143,165,195,237,395,429,715,869,1027,1185,2145,2607,3081,4345,5135,11297,13035,15405,33891,56485]⟩)
        (.leaf ⟨170085,15,65,[],[1,3,5,15,17,23,29],[51,69,85,87,115,145,255,345,391,435,493,667,1173,1479,1955,2001,2465,3335,5865,7395,10005,11339,34017,56695]⟩)))
      (.node 171105
       (.leaf ⟨171105,15,65,[],[1,3,5,11,15,17,33],[51,55,61,85,165,183,187,255,305,561,671,915,935,1037,2013,2805,3111,3355,5185,10065,11407,15555,34221,57035]⟩)
       (.node 171465
        (.leaf ⟨171465,30,17072193,[],[1,3,5,7,15,21,23,35,69],[71,105,115,161,213,345,355,483,497,805,1065,1491,1633,2415,2485,4899,7455,8165,11431,24495,34293]⟩)
        (.leaf ⟨172515,30,17072193,[],[1,3,5,7,15,21,31,35],[53,93,105,155,159,217,265,371,465,651,795,1085,1113,1643,1855,3255,4929,5565,8215,11501,24645,34503,57505]⟩))))
     (.node 174135
      (.node 173145
       (.leaf ⟨173145,15,65,[],[1,3,5,7,15,17,21],[35,51,85,97,105,119,255,291,357,485,595,679,1455,1649,1785,2037,3395,4947,8245,10185,11543,24735,34629]⟩)
       (.node 173355
        (.leaf ⟨173355,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,127,195,273,381,455,635,889,1365,1651,1905,2667,4445,4953,8255,11557,13335,24765,34671]⟩)
        (.leaf ⟨174135,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,19,39,47,57,65,95,141],[195,235,247,285,611,705,741,893,1235,1833,2679,3055,3705,4465,9165,11609,13395,34827,58045]⟩)))
      (.node 175305
       (.leaf ⟨175305,111,1303304511677550906534062499070017,[],[1,3,5,13,15,29,31,39,65,87,93],[145,155,195,377,403,435,465,899,1131,1209,1885,2015,2697,4495,5655,6045,11687,13485,35061,58435]⟩)
       (.node 175695
        (.leaf ⟨175695,30,17072193,[],[1,3,5,13,15,17,39,51],[53,65,85,159,195,221,255,265,663,689,795,901,1105,2067,2703,3315,3445,4505,10335,11713,13515,35139,58565]⟩)
        (.leaf ⟨176295,30,17072193,[],[1,3,5,7,15,21,23,35,69],[73,105,115,161,219,345,365,483,511,805,1095,1533,1679,2415,2555,5037,7665,8395,11753,25185,35259]⟩)))))
    (.node 179265
     (.node 178035
      (.node 177045
       (.leaf ⟨177045,30,17072193,[],[1,3,5,11,15,29,33],[37,55,87,111,145,165,185,319,407,435,555,957,1073,1221,1595,2035,3219,4785,5365,6105,11803,16095,35409,59015]⟩)
       (.node 177555
        (.leaf ⟨177555,30,17072193,[],[1,3,5,7,15,19,21,35,57],[89,95,105,133,267,285,399,445,623,665,1335,1691,1869,1995,3115,5073,8455,9345,11837,25365,35511]⟩)
        (.leaf ⟨178035,15,65,[],[1,3,5,11,13,15,33],[39,55,65,83,143,165,195,249,415,429,715,913,1079,1245,2145,2739,3237,4565,5395,11869,13695,16185,35607,59345]⟩)))
      (.node 178365
       (.leaf ⟨178365,30,17072193,[],[1,3,5,11,15,23,33,47,55],[69,115,141,165,235,253,345,517,705,759,1081,1265,1551,2585,3243,3795,5405,7755,11891,16215,35673,59455]⟩)
       (.node 178815
        (.leaf ⟨178815,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,131,195,273,393,455,655,917,1365,1703,1965,2751,4585,5109,8515,11921,13755,25545,35763]⟩)
        (.leaf ⟨179265,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,19,37,51,57,85,95],[111,185,255,285,323,555,629,703,969,1615,1887,2109,3145,3515,4845,9435,10545,11951,35853,59755]⟩))))
     (.node 181815
      (.node 179655
       (.leaf ⟨179655,30,17072193,[],[1,3,5,7,15,21,29,35,59],[87,105,145,177,203,295,413,435,609,885,1015,1239,1711,2065,3045,5133,6195,8555,11977,25665,35931,59885]⟩)
       (.node 180285
        (.leaf ⟨180285,15,65,[],[1,3,5,7,15,17,21],[35,51,85,101,105,119,255,303,357,505,595,707,1515,1717,1785,2121,3535,5151,8585,10605,12019,25755,36057]⟩)
        (.leaf ⟨181815,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,23,31,51,69,85,93],[115,155,255,345,391,465,527,713,1173,1581,1955,2139,2635,3565,5865,7905,10695,12121,36363,60605]⟩)))
      (.node 182595
       (.leaf ⟨182595,30,17072193,[],[1,3,5,7,15,21,35,37],[47,105,111,141,185,235,259,329,555,705,777,987,1295,1645,1739,3885,4935,5217,8695,12173,26085,36519,60865]⟩)
       (.node 183855
        (.leaf ⟨183855,15,65,[],[1,3,5,7,15,17,21],[35,51,85,103,105,119,255,309,357,515,595,721,1545,1751,1785,2163,3605,5253,8755,10815,12257,26265,36771]⟩)
        (.leaf ⟨183885,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,23,39,41,65,69,115],[123,195,205,299,345,533,615,897,943,1495,1599,2665,2829,4485,4715,7995,12259,14145,36777,61295]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves96Ok : leaves96.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves144 : Lookup :=
  .node 201135
   (.node 191235
    (.node 189255
     (.node 185745
      (.node 184965
       (.leaf ⟨184965,15,65,[],[1,3,5,11,15,19,33],[55,57,59,95,165,177,209,285,295,627,649,885,1045,1121,1947,3135,3245,3363,5605,9735,12331,16815,36993,61655]⟩)
       (.node 185115
        (.leaf ⟨185115,30,17072193,[],[1,3,5,7,15,21,35,41],[43,105,123,129,205,215,287,301,615,645,861,903,1435,1505,1763,4305,4515,5289,8815,12341,26445,37023,61705]⟩)
        (.leaf ⟨185745,30,17072193,[],[1,3,5,7,15,21,29,35,61],[87,105,145,183,203,305,427,435,609,915,1015,1281,1769,2135,3045,5307,6405,8845,12383,26535,37149,61915]⟩)))
      (.node 187005
       (.leaf ⟨187005,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,137,195,273,411,455,685,959,1365,1781,2055,2877,4795,5343,8905,12467,14385,26715,37401]⟩)
       (.node 187935
        (.leaf ⟨187935,15,65,[],[1,3,5,11,15,17,33],[51,55,67,85,165,187,201,255,335,561,737,935,1005,1139,2211,2805,3417,3685,5695,11055,12529,17085,37587,62645]⟩)
        (.leaf ⟨189255,30,17072193,[],[1,3,5,11,15,31,33],[37,55,93,111,155,165,185,341,407,465,555,1023,1147,1221,1705,2035,3441,5115,5735,6105,12617,17205,37851,63085]⟩))))
     (.node 190785
      (.node 189735
       (.leaf ⟨189735,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,139,195,273,417,455,695,973,1365,1807,2085,2919,4865,5421,9035,12649,14595,27105,37947]⟩)
       (.node 190095
        (.leaf ⟨190095,111,1303304511677550906534062499070017,[],[1,3,5,15,19,23,29,57,69,87,95],[115,145,285,345,435,437,551,667,1311,1653,2001,2185,2755,3335,6555,8265,10005,12673,38019,63365]⟩)
        (.leaf ⟨190785,30,17072193,[],[1,3,5,7,15,21,23,35,69],[79,105,115,161,237,345,395,483,553,805,1185,1659,1817,2415,2765,5451,8295,9085,12719,27255,38157,63595]⟩)))
      (.node 190905
       (.leaf ⟨190905,15,65,[],[1,3,5,11,13,15,33],[39,55,65,89,143,165,195,267,429,445,715,979,1157,1335,2145,2937,3471,4895,5785,12727,14685,17355,38181,63635]⟩)
       (.node 190995
        (.leaf ⟨190995,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,107,119,255,321,357,535,595,749,1605,1785,1819,2247,3745,5457,9095,11235,12733,27285,38199]⟩)
        (.leaf ⟨191235,15,65,[],[1,3,5,11,15,19,33],[55,57,61,95,165,183,209,285,305,627,671,915,1045,1159,2013,3135,3355,3477,5795,10065,12749,17385,38247,63745]⟩)))))
    (.node 196185
     (.node 193515
      (.node 192045
       (.leaf ⟨192045,30,17072193,[],[1,3,5,7,15,21,31,35,59],[93,105,155,177,217,295,413,465,651,885,1085,1239,1829,2065,3255,5487,6195,9145,12803,27435,38409,64015]⟩)
       (.node 192855
        (.leaf ⟨192855,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,23,39,43,65,69,115],[129,195,215,299,345,559,645,897,989,1495,1677,2795,2967,4485,4945,8385,12857,14835,38571,64285]⟩)
        (.leaf ⟨193515,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,97,105,133,285,291,399,485,665,679,1455,1843,1995,2037,3395,5529,9215,10185,12901,27645,38703]⟩)))
      (.node 194565
       (.leaf ⟨194565,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,109,119,255,327,357,545,595,763,1635,1785,1853,2289,3815,5559,9265,11445,12971,27795,38913]⟩)
       (.node 195585
        (.leaf ⟨195585,30,17072193,[],[1,3,5,13,15,17,39,51],[59,65,85,177,195,221,255,295,663,767,885,1003,1105,2301,3009,3315,3835,5015,11505,13039,15045,39117,65195]⟩)
        (.leaf ⟨196185,30,17072193,[],[1,3,5,11,15,29,33,41,55],[87,123,145,165,205,319,435,451,615,957,1189,1353,1595,2255,3567,4785,5945,6765,13079,17835,39237,65395]⟩))))
     (.node 198645
      (.node 196365
       (.leaf ⟨196365,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,19,39,53,57,65,95,159],[195,247,265,285,689,741,795,1007,1235,2067,3021,3445,3705,5035,10335,13091,15105,39273,65455]⟩)
       (.node 198555
        (.leaf ⟨198555,30,17072193,[],[1,3,5,7,15,21,31,35,61],[93,105,155,183,217,305,427,465,651,915,1085,1281,1891,2135,3255,5673,6405,9455,13237,28365,39711,66185]⟩)
        (.leaf ⟨198645,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,19,41,51,57,85,95],[123,205,255,285,323,615,697,779,969,1615,2091,2337,3485,3895,4845,10455,11685,13243,39729,66215]⟩)))
      (.node 199155
       (.leaf ⟨199155,15,65,[],[1,3,5,11,15,17,33],[51,55,71,85,165,187,213,255,355,561,781,935,1065,1207,2343,2805,3621,3905,6035,11715,13277,18105,39831,66385]⟩)
       (.node 200445
        (.leaf ⟨200445,30,17072193,[],[1,3,5,7,15,21,23,35,69],[83,105,115,161,249,345,415,483,581,805,1245,1743,1909,2415,2905,5727,8715,9545,13363,28635,40089,66815]⟩)
        (.leaf ⟨201135,30,17072193,[],[1,3,5,11,15,23,33,53,55],[69,115,159,165,253,265,345,583,759,795,1219,1265,1749,2915,3657,3795,6095,8745,13409,18285,40227,67045]⟩))))))
   (.node 206115
    (.node 203385
     (.node 202215
      (.node 201495
       (.leaf ⟨201495,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,101,105,133,285,303,399,505,665,707,1515,1919,1995,2121,3535,5757,9595,10605,13433,28785,40299]⟩)
       (.node 201705
        (.leaf ⟨201705,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,113,119,255,339,357,565,595,791,1695,1785,1921,2373,3955,5763,9605,11865,13447,28815,40341]⟩)
        (.leaf ⟨202215,30,17072193,[],[1,3,5,13,15,17,39,51],[61,65,85,183,195,221,255,305,663,793,915,1037,1105,2379,3111,3315,3965,5185,11895,13481,15555,40443,67405]⟩)))
      (.node 202335
       (.leaf ⟨202335,30,17072193,[],[1,3,5,7,15,21,35,41],[47,105,123,141,205,235,287,329,615,705,861,987,1435,1645,1927,4305,4935,5781,9635,13489,28905,40467,67445]⟩)
       (.node 203205
        (.leaf ⟨203205,111,1303304511677550906534061425328193,[30],[1,3,5,15,19,23,31,57,69,93,95],[115,155,285,345,437,465,589,713,1311,1767,2139,2185,2945,3565,6555,8835,10695,13547,40641,67735]⟩)
        (.leaf ⟨203385,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,149,195,273,447,455,745,1043,1365,1937,2235,3129,5215,5811,9685,13559,15645,29055,40677]⟩))))
     (.node 205485
      (.node 204015
       (.leaf ⟨204015,30,17072193,[],[1,3,5,7,15,21,29,35,67],[87,105,145,201,203,335,435,469,609,1005,1015,1407,1943,2345,3045,5829,7035,9715,13601,29145,40803,68005]⟩)
       (.node 204765
        (.leaf ⟨204765,15,65,[],[1,3,5,11,15,17,33],[51,55,73,85,165,187,219,255,365,561,803,935,1095,1241,2409,2805,3723,4015,6205,12045,13651,18615,40953,68255]⟩)
        (.leaf ⟨205485,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,103,105,133,285,309,399,515,665,721,1545,1957,1995,2163,3605,5871,9785,10815,13699,29355,41097]⟩)))
      (.node 205755
       (.leaf ⟨205755,30,17072193,[],[1,3,5,11,15,29,33,43],[55,87,129,145,165,215,319,435,473,645,957,1247,1419,1595,2365,3741,4785,6235,7095,13717,18705,41151,68585]⟩)
       (.node 205905
        (.leaf ⟨205905,30,17072193,[],[1,3,5,7,15,21,35,37],[53,105,111,159,185,259,265,371,555,777,795,1113,1295,1855,1961,3885,5565,5883,9805,13727,29415,41181,68635]⟩)
        (.leaf ⟨206115,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,151,195,273,453,455,755,1057,1365,1963,2265,3171,5285,5889,9815,13741,15855,29445,41223]⟩)))))
    (.node 210795
     (.node 209235
      (.node 208065
       (.leaf ⟨208065,15,65,[],[1,3,5,11,13,15,33],[39,55,65,97,143,165,195,291,429,485,715,1067,1261,1455,2145,3201,3783,5335,6305,13871,16005,18915,41613,69355]⟩)
       (.node 208335
        (.leaf ⟨208335,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,19,43,51,57,85,95],[129,215,255,285,323,645,731,817,969,1615,2193,2451,3655,4085,4845,10965,12255,13889,41667,69445]⟩)
        (.leaf ⟨209235,111,1303304511677550906534062499070017,[],[1,3,5,13,15,29,37,39,65,87,111],[145,185,195,377,435,481,555,1073,1131,1443,1885,2405,3219,5365,5655,7215,13949,16095,41847,69745]⟩)))
      (.node 209715
       (.leaf ⟨209715,30,17072193,[],[1,3,5,11,15,31,33,41],[55,93,123,155,165,205,341,451,465,615,1023,1271,1353,1705,2255,3813,5115,6355,6765,13981,19065,41943,69905]⟩)
       (.node 210045
        (.leaf ⟨210045,15,65,[],[1,3,5,11,15,19,33],[55,57,67,95,165,201,209,285,335,627,737,1005,1045,1273,2211,3135,3685,3819,6365,11055,14003,19095,42009,70015]⟩)
        (.leaf ⟨210795,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,23,39,47,65,69,115],[141,195,235,299,345,611,705,897,1081,1495,1833,3055,3243,4485,5405,9165,14053,16215,42159,70265]⟩))))
     (.node 214305
      (.node 212205
       (.leaf ⟨212205,30,17072193,[],[1,3,5,7,15,21,35,43],[47,105,129,141,215,235,301,329,645,705,903,987,1505,1645,2021,4515,4935,6063,10105,14147,30315,42441,70735]⟩)
       (.node 213465
        (.leaf ⟨213465,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,107,133,285,321,399,535,665,749,1605,1995,2033,2247,3745,6099,10165,11235,14231,30495,42693]⟩)
        (.leaf ⟨214305,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,157,195,273,455,471,785,1099,1365,2041,2355,3297,5495,6123,10205,14287,16485,30615,42861]⟩)))
      (.node 214935
       (.leaf ⟨214935,30,17072193,[],[1,3,5,7,15,21,23,35,69],[89,105,115,161,267,345,445,483,623,805,1335,1869,2047,2415,3115,6141,9345,10235,14329,30705,42987,71645]⟩)
       (.node 216195
        (.leaf ⟨216195,30,17072193,[],[1,3,5,7,15,21,29,35,71],[87,105,145,203,213,355,435,497,609,1015,1065,1491,2059,2485,3045,6177,7455,10295,14413,30885,43239,72065]⟩)
        (.leaf ⟨216645,15,65,[],[1,3,5,11,13,15,33],[39,55,65,101,143,165,195,303,429,505,715,1111,1313,1515,2145,3333,3939,5555,6565,14443,16665,19695,43329,72215]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves144Ok : leaves144.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves192 : Lookup :=
  .node 229515
   (.node 223665
    (.node 220935
     (.node 218085
      (.node 217005
       (.leaf ⟨217005,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,23,37,51,69,85,111],[115,185,255,345,391,555,629,851,1173,1887,1955,2553,3145,4255,5865,9435,12765,14467,43401,72335]⟩)
       (.node 217455
        (.leaf ⟨217455,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,109,133,285,327,399,545,665,763,1635,1995,2071,2289,3815,6213,10355,11445,14497,31065,43491]⟩)
        (.leaf ⟨218085,30,17072193,[],[1,3,5,7,15,21,31,35,67],[93,105,155,201,217,335,465,469,651,1005,1085,1407,2077,2345,3255,6231,7035,10385,14539,31155,43617,72695]⟩)))
      (.node 218595
       (.leaf ⟨218595,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,19,39,57,59,65,95,177],[195,247,285,295,741,767,885,1121,1235,2301,3363,3705,3835,5605,11505,14573,16815,43719,72865]⟩)
       (.node 219945
        (.leaf ⟨219945,30,17072193,[],[1,3,5,11,15,31,33,43,55],[93,129,155,165,215,341,465,473,645,1023,1333,1419,1705,2365,3999,5115,6665,7095,14663,19995,43989,73315]⟩)
        (.leaf ⟨220935,15,65,[],[1,3,5,11,13,15,33],[39,55,65,103,143,165,195,309,429,515,715,1133,1339,1545,2145,3399,4017,5665,6695,14729,16995,20085,44187,73645]⟩))))
     (.node 222285
      (.node 221595
       (.leaf ⟨221595,15,65,[],[1,3,5,11,15,17,33],[51,55,79,85,165,187,237,255,395,561,869,935,1185,1343,2607,2805,4029,4345,6715,13035,14773,20145,44319,73865]⟩)
       (.node 222105
        (.leaf ⟨222105,30,17072193,[],[1,3,5,13,15,17,39,51],[65,67,85,195,201,221,255,335,663,871,1005,1105,1139,2613,3315,3417,4355,5695,13065,14807,17085,44421,74035]⟩)
        (.leaf ⟨222285,30,17072193,[],[1,3,5,7,15,21,29,35,73],[87,105,145,203,219,365,435,511,609,1015,1095,1533,2117,2555,3045,6351,7665,10585,14819,31755,44457,74095]⟩)))
      (.node 222495
       (.leaf ⟨222495,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,163,195,273,455,489,815,1141,1365,2119,2445,3423,5705,6357,10595,14833,17115,31785,44499]⟩)
       (.node 222585
        (.leaf ⟨222585,15,65,[],[1,3,5,11,15,19,33],[55,57,71,95,165,209,213,285,355,627,781,1045,1065,1349,2343,3135,3905,4047,6745,11715,14839,20235,44517,74195]⟩)
        (.leaf ⟨223665,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,31,37,39,65,93,111],[155,185,195,403,465,481,555,1147,1209,1443,2015,2405,3441,5735,6045,7215,14911,17205,44733,74555]⟩)))))
    (.node 227715
     (.node 225435
      (.node 223905
       (.leaf ⟨223905,30,17072193,[],[1,3,5,11,15,23,33,55],[59,69,115,165,177,253,295,345,649,759,885,1265,1357,1947,3245,3795,4071,6785,9735,14927,20355,44781,74635]⟩)
       (.node 224895
        (.leaf ⟨224895,30,17072193,[],[1,3,5,11,15,29,33,47,55],[87,141,145,165,235,319,435,517,705,957,1363,1551,1595,2585,4089,4785,6815,7755,14993,20445,44979,74965]⟩)
        (.leaf ⟨225435,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,113,133,285,339,399,565,665,791,1695,1995,2147,2373,3955,6441,10735,11865,15029,32205,45087]⟩)))
      (.node 226005
       (.leaf ⟨226005,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,19,39,57,61,65,95,183],[195,247,285,305,741,793,915,1159,1235,2379,3477,3705,3965,5795,11895,15067,17385,45201,75335]⟩)
       (.node 226695
        (.leaf ⟨226695,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,127,255,357,381,595,635,889,1785,1905,2159,2667,4445,6477,10795,13335,15113,32385,45339]⟩)
        (.leaf ⟨227715,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,19,47,51,57,85,95],[141,235,255,285,323,705,799,893,969,1615,2397,2679,3995,4465,4845,11985,13395,15181,45543,75905]⟩))))
     (.node 228855
      (.node 227955
       (.leaf ⟨227955,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,167,195,273,455,501,835,1169,1365,2171,2505,3507,5845,6513,10855,15197,17535,32565,45591]⟩)
       (.node 228165
        (.leaf ⟨228165,30,17072193,[],[1,3,5,7,15,21,35,41],[53,105,123,159,205,265,287,371,615,795,861,1113,1435,1855,2173,4305,5565,6519,10865,15211,32595,45633,76055]⟩)
        (.leaf ⟨228855,15,65,[],[1,3,5,11,15,19,33],[55,57,73,95,165,209,219,285,365,627,803,1045,1095,1387,2409,3135,4015,4161,6935,12045,15257,20805,45771,76285]⟩)))
      (.node 229215
       (.leaf ⟨229215,30,17072193,[],[1,3,5,7,15,21,35,37],[59,105,111,177,185,259,295,413,555,777,885,1239,1295,2065,2183,3885,6195,6549,10915,15281,32745,45843,76405]⟩)
       (.node 229245
        (.leaf ⟨229245,111,1303304511677550906529664452558913,[42],[1,3,5,15,17,29,31,51,85,87],[93,145,155,255,435,465,493,527,899,1479,1581,2465,2635,2697,4495,7395,7905,13485,15283,45849,76415]⟩)
        (.leaf ⟨229515,15,65,[],[1,3,5,11,13,15,33],[39,55,65,107,143,165,195,321,429,535,715,1177,1391,1605,2145,3531,4173,5885,6955,15301,17655,20865,45903,76505]⟩))))))
   (.node 240405
    (.node 234255
     (.node 231855
      (.node 231105
       (.leaf ⟨231105,30,17072193,[],[1,3,5,7,15,21,31,35,71],[93,105,155,213,217,355,465,497,651,1065,1085,1491,2201,2485,3255,6603,7455,11005,15407,33015,46221,77035]⟩)
       (.node 231495
        (.leaf ⟨231495,30,17072193,[],[1,3,5,11,15,23,33,55],[61,69,115,165,183,253,305,345,671,759,915,1265,1403,2013,3355,3795,4209,7015,10065,15433,21045,46299,77165]⟩)
        (.leaf ⟨231855,30,17072193,[],[1,3,5,13,15,29,39,41],[65,87,123,145,195,205,377,435,533,615,1131,1189,1599,1885,2665,3567,5655,5945,7995,15457,17835,46371,77285]⟩)))
      (.node 232815
       (.leaf ⟨232815,15,65,[],[1,3,5,11,15,17,33],[51,55,83,85,165,187,249,255,415,561,913,935,1245,1411,2739,2805,4233,4565,7055,13695,15521,21165,46563,77605]⟩)
       (.node 233835
        (.leaf ⟨233835,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,131,255,357,393,595,655,917,1785,1965,2227,2751,4585,6681,11135,13755,15589,33405,46767]⟩)
        (.leaf ⟨234255,30,17072193,[],[1,3,5,7,15,21,23,35,69],[97,105,115,161,291,345,483,485,679,805,1455,2037,2231,2415,3395,6693,10185,11155,15617,33465,46851,78085]⟩))))
     (.node 237615
      (.node 236145
       (.leaf ⟨236145,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,173,195,273,455,519,865,1211,1365,2249,2595,3633,6055,6747,11245,15743,18165,33735,47229]⟩)
       (.node 236985
        (.leaf ⟨236985,30,17072193,[],[1,3,5,7,15,21,35,37],[61,105,111,183,185,259,305,427,555,777,915,1281,1295,2135,2257,3885,6405,6771,11285,15799,33855,47397,78995]⟩)
        (.leaf ⟨237615,30,17072193,[],[1,3,5,7,15,21,31,35,73],[93,105,155,217,219,365,465,511,651,1085,1095,1533,2263,2555,3255,6789,7665,11315,15841,33945,47523,79205]⟩)))
      (.node 237705
       (.leaf ⟨237705,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,23,39,53,65,69,115],[159,195,265,299,345,689,795,897,1219,1495,2067,3445,3657,4485,6095,10335,15847,18285,47541,79235]⟩)
       (.node 239295
        (.leaf ⟨239295,30,17072193,[],[1,3,5,7,15,21,35,43],[53,105,129,159,215,265,301,371,645,795,903,1113,1505,1855,2279,4515,5565,6837,11395,15953,34185,47859,79765]⟩)
        (.leaf ⟨240405,30,17072193,[],[1,3,5,11,15,31,33,47],[55,93,141,155,165,235,341,465,517,705,1023,1457,1551,1705,2585,4371,5115,7285,7755,16027,21855,48081,80135]⟩)))))
    (.node 244335
     (.node 242535
      (.node 240465
       (.leaf ⟨240465,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,23,41,51,69,85,115],[123,205,255,345,391,615,697,943,1173,1955,2091,2829,3485,4715,5865,10455,14145,16031,48093,80155]⟩)
       (.node 240555
        (.leaf ⟨240555,30,17072193,[],[1,3,5,7,15,21,29,35,79],[87,105,145,203,237,395,435,553,609,1015,1185,1659,2291,2765,3045,6873,8295,11455,16037,34365,48111,80185]⟩)
        (.leaf ⟨242535,111,1303304511677550888519662915846209,[30,54],[1,3,5,15,19,23,37,57,69,95,111],[115,185,285,345,437,555,703,851,1311,2109,2185,2553,3515,4255,6555,10545,12765,16169,48507,80845]⟩)))
      (.node 243165
       (.leaf ⟨243165,111,1303304511677550906534062499070017,[],[1,3,5,13,15,29,39,43,65,87,129],[145,195,215,377,435,559,645,1131,1247,1677,1885,2795,3741,5655,6235,8385,16211,18705,48633,81055]⟩)
       (.node 243915
        (.leaf ⟨243915,30,17072193,[],[1,3,5,7,15,21,23,35,69],[101,105,115,161,303,345,483,505,707,805,1515,2121,2323,2415,3535,6969,10605,11615,16261,34845,48783,81305]⟩)
        (.leaf ⟨244335,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,179,195,273,455,537,895,1253,1365,2327,2685,3759,6265,6981,11635,16289,18795,34905,48867]⟩))))
     (.node 247845
      (.node 244545
       (.leaf ⟨244545,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,137,255,357,411,595,685,959,1785,2055,2329,2877,4795,6987,11645,14385,16303,34935,48909]⟩)
       (.node 247065
        (.leaf ⟨247065,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,181,195,273,455,543,905,1267,1365,2353,2715,3801,6335,7059,11765,16471,19005,35295,49413]⟩)
        (.leaf ⟨247845,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,31,39,41,65,93,123],[155,195,205,403,465,533,615,1209,1271,1599,2015,2665,3813,6045,6355,7995,16523,19065,49569,82615]⟩)))
      (.node 248115
       (.leaf ⟨248115,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,139,255,357,417,595,695,973,1785,2085,2363,2919,4865,7089,11815,14595,16541,35445,49623]⟩)
       (.node 248235
        (.leaf ⟨248235,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,19,39,57,65,67,95,195],[201,247,285,335,741,871,1005,1235,1273,2613,3705,3819,4355,6365,13065,16549,19095,49647,82745]⟩)
        (.leaf ⟨248745,30,17072193,[],[1,3,5,7,15,21,23,35,69],[103,105,115,161,309,345,483,515,721,805,1545,2163,2369,2415,3605,7107,10815,11845,16583,35535,49749,82915]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves192Ok : leaves192.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves240 : Lookup :=
  .node 266385
   (.node 259935
    (.node 253995
     (.node 252735
      (.node 250305
       (.leaf ⟨250305,30,17072193,[],[1,3,5,11,15,33,37],[41,55,111,123,165,185,205,407,451,555,615,1221,1353,1517,2035,2255,4551,6105,6765,7585,16687,22755,50061,83435]⟩)
       (.node 252195
        (.leaf ⟨252195,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,23,43,51,69,85,115],[129,215,255,345,391,645,731,989,1173,1955,2193,2967,3655,4945,5865,10965,14835,16813,50439,84065]⟩)
        (.leaf ⟨252735,30,17072193,[],[1,3,5,7,15,21,29,35,83],[87,105,145,203,249,415,435,581,609,1015,1245,1743,2407,2905,3045,7221,8715,12035,16849,36105,50547,84245]⟩)))
      (.node 253365
       (.leaf ⟨253365,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,127,133,285,381,399,635,665,889,1905,1995,2413,2667,4445,7239,12065,13335,16891,36195,50673]⟩)
       (.node 253605
        (.leaf ⟨253605,30,17072193,[],[1,3,5,11,15,29,33,53,55],[87,145,159,165,265,319,435,583,795,957,1537,1595,1749,2915,4611,4785,7685,8745,16907,23055,50721,84535]⟩)
        (.leaf ⟨253995,30,17072193,[],[1,3,5,7,15,21,35,41],[59,105,123,177,205,287,295,413,615,861,885,1239,1435,2065,2419,4305,6195,7257,12095,16933,36285,50799,84665]⟩))))
     (.node 256785
      (.node 254265
       (.leaf ⟨254265,30,17072193,[],[1,3,5,11,15,23,33,55],[67,69,115,165,201,253,335,345,737,759,1005,1265,1541,2211,3685,3795,4623,7705,11055,16951,23115,50853,84755]⟩)
       (.node 256215
        (.leaf ⟨256215,111,1303304511677550906534062499070017,[],[1,3,5,15,19,29,31,57,87,93],[95,145,155,285,435,465,551,589,899,1653,1767,2697,2755,2945,4495,8265,8835,13485,17081,51243,85405]⟩)
        (.leaf ⟨256785,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,19,51,53,57,85,95],[159,255,265,285,323,795,901,969,1007,1615,2703,3021,4505,4845,5035,13515,15105,17119,51357,85595]⟩)))
      (.node 257145
       (.leaf ⟨257145,30,17072193,[],[1,3,5,7,15,21,31,35,79],[93,105,155,217,237,395,465,553,651,1085,1185,1659,2449,2765,3255,7347,8295,12245,17143,36735,51429,85715]⟩)
       (.node 258405
        (.leaf ⟨258405,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,107,115,161,321,345,483,535,749,805,1605,2247,2415,2461,3745,7383,11235,12305,17227,36915,51681,86135]⟩)
        (.leaf ⟨259935,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,31,39,43,65,93,129],[155,195,215,403,465,559,645,1209,1333,1677,2015,2795,3999,6045,6665,8385,17329,19995,51987,86645]⟩)))))
    (.node 262605
     (.node 261345
      (.node 260295
       (.leaf ⟨260295,30,17072193,[],[1,3,5,7,15,21,35,37,67],[105,111,185,201,259,335,469,555,777,1005,1295,1407,2345,2479,3885,7035,7437,12395,17353,37185,52059,86765]⟩)
       (.node 260715
        (.leaf ⟨260715,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,191,195,273,455,573,955,1337,1365,2483,2865,4011,6685,7449,12415,17381,20055,37245,52143]⟩)
        (.leaf ⟨261345,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,131,133,285,393,399,655,665,917,1965,1995,2489,2751,4585,7467,12445,13755,17423,37335,52269]⟩)))
      (.node 261555
       (.leaf ⟨261555,30,17072193,[],[1,3,5,7,15,21,35,47],[53,105,141,159,235,265,329,371,705,795,987,1113,1645,1855,2491,4935,5565,7473,12455,17437,37365,52311,87185]⟩)
       (.node 262515
        (.leaf ⟨262515,30,17072193,[],[1,3,5,11,15,33,37],[43,55,111,129,165,185,215,407,473,555,645,1221,1419,1591,2035,2365,4773,6105,7095,7955,17501,23865,52503,87505]⟩)
        (.leaf ⟨262605,30,17072193,[],[1,3,5,7,15,21,35,41],[61,105,123,183,205,287,305,427,615,861,915,1281,1435,2135,2501,4305,6405,7503,12505,17507,37515,52521,87535]⟩))))
     (.node 264615
      (.node 263235
       (.leaf ⟨263235,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,109,115,161,327,345,483,545,763,805,1635,2289,2415,2507,3815,7521,11445,12535,17549,37605,52647,87745]⟩)
       (.node 263445
        (.leaf ⟨263445,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,193,195,273,455,579,965,1351,1365,2509,2895,4053,6755,7527,12545,17563,20265,37635,52689]⟩)
        (.leaf ⟨264615,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,23,39,59,65,69,115],[177,195,295,299,345,767,885,897,1357,1495,2301,3835,4071,4485,6785,11505,17641,20355,52923,88205]⟩)))
      (.node 265785
       (.leaf ⟨265785,111,1303304511677550906534062499070017,[],[1,3,5,13,15,29,39,47,65,87,141],[145,195,235,377,435,611,705,1131,1363,1833,1885,3055,4089,5655,6815,9165,17719,20445,53157,88595]⟩)
       (.node 265965
        (.leaf ⟨265965,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,149,255,357,447,595,745,1043,1785,2235,2533,3129,5215,7599,12665,15645,17731,37995,53193]⟩)
        (.leaf ⟨266385,30,17072193,[],[1,3,5,7,15,21,35,43],[59,105,129,177,215,295,301,413,645,885,903,1239,1505,2065,2537,4515,6195,7611,12685,17759,38055,53277,88795]⟩))))))
   (.node 275655
    (.node 271095
     (.node 269535
      (.node 268755
       (.leaf ⟨268755,111,1303304511677550888519662915846209,[30,54],[1,3,5,15,19,23,41,57,69,95,115],[123,205,285,345,437,615,779,943,1311,2185,2337,2829,3895,4715,6555,11685,14145,17917,53751,89585]⟩)
       (.node 268905
        (.leaf ⟨268905,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,197,273,455,591,985,1365,1379,2561,2955,4137,6895,7683,12805,17927,20685,38415,53781]⟩)
        (.leaf ⟨269535,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,151,255,357,453,595,755,1057,1785,2265,2567,3171,5285,7701,12835,15855,17969,38505,53907]⟩)))
      (.node 270165
       (.leaf ⟨270165,30,17072193,[],[1,3,5,7,15,21,31,35,83],[93,105,155,217,249,415,465,581,651,1085,1245,1743,2573,2905,3255,7719,8715,12865,18011,38595,54033,90055]⟩)
       (.node 271005
        (.leaf ⟨271005,30,17072193,[],[1,3,5,7,15,21,29,35,87],[89,105,145,203,267,435,445,609,623,1015,1335,1869,2581,3045,3115,7743,9345,12905,18067,38715,54201,90335]⟩)
        (.leaf ⟨271095,30,17072193,[],[1,3,5,11,15,31,33,53],[55,93,155,159,165,265,341,465,583,795,1023,1643,1705,1749,2915,4929,5115,8215,8745,18073,24645,54219,90365]⟩))))
     (.node 273315
      (.node 271635
       (.leaf ⟨271635,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,199,273,455,597,995,1365,1393,2587,2985,4179,6965,7761,12935,18109,20895,38805,54327]⟩)
       (.node 272895
        (.leaf ⟨272895,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,113,115,161,339,345,483,565,791,805,1695,2373,2415,2599,3955,7797,11865,12995,18193,38985,54579,90965]⟩)
        (.leaf ⟨273315,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,137,285,399,411,665,685,959,1995,2055,2603,2877,4795,7809,13015,14385,18221,39045,54663]⟩)))
      (.node 273615
       (.leaf ⟨273615,111,1303304511677550906534062499070017,[],[1,3,5,15,17,29,37,51,85,87,111],[145,185,255,435,493,555,629,1073,1479,1887,2465,3145,3219,5365,7395,9435,16095,18241,54723,91205]⟩)
       (.node 275415
        (.leaf ⟨275415,30,17072193,[],[1,3,5,7,15,21,35,43],[61,105,129,183,215,301,305,427,645,903,915,1281,1505,2135,2623,4515,6405,7869,13115,18361,39345,55083,91805]⟩)
        (.leaf ⟨275655,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,23,47,51,69,85,115],[141,235,255,345,391,705,799,1081,1173,1955,2397,3243,3995,5405,5865,11985,16215,18377,55131,91885]⟩)))))
    (.node 283605
     (.node 280245
      (.node 275835
       (.leaf ⟨275835,30,17072193,[],[1,3,5,7,15,21,35,37,71],[105,111,185,213,259,355,497,555,777,1065,1295,1491,2485,2627,3885,7455,7881,13135,18389,39405,55167,91945]⟩)
       (.node 277305
        (.leaf ⟨277305,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,139,285,399,417,665,695,973,1995,2085,2641,2919,4865,7923,13205,14595,18487,39615,55461]⟩)
        (.leaf ⟨280245,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,157,255,357,471,595,785,1099,1785,2355,2669,3297,5495,8007,13345,16485,18683,40035,56049]⟩)))
      (.node 281865
       (.leaf ⟨281865,111,1303304511677550888519662915846209,[30,54],[1,3,5,15,19,23,43,57,69,95,115],[129,215,285,345,437,645,817,989,1311,2185,2451,2967,4085,4945,6555,12255,14835,18791,56373,93955]⟩)
       (.node 282315
        (.leaf ⟨282315,30,17072193,[],[1,3,5,11,15,29,33,55],[59,87,145,165,177,295,319,435,649,885,957,1595,1711,1947,3245,4785,5133,8555,9735,18821,25665,56463,94105]⟩)
        (.leaf ⟨283605,30,17072193,[],[1,3,5,7,15,21,35,37,73],[105,111,185,219,259,365,511,555,777,1095,1295,1533,2555,2701,3885,7665,8103,13505,18907,40515,56721,94535]⟩))))
     (.node 288015
      (.node 284115
       (.leaf ⟨284115,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,31,39,47,65,93,141],[155,195,235,403,465,611,705,1209,1457,1833,2015,3055,4371,6045,7285,9165,18941,21855,56823,94705]⟩)
       (.node 286935
        (.leaf ⟨286935,30,17072193,[],[1,3,5,11,15,33,37,47],[55,111,141,165,185,235,407,517,555,705,1221,1551,1739,2035,2585,5217,6105,7755,8695,19129,26085,57387,95645]⟩)
        (.leaf ⟨288015,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,211,273,455,633,1055,1365,1477,2743,3165,4431,7385,8229,13715,19201,22155,41145,57603]⟩)))
      (.node 288435
       (.leaf ⟨288435,30,17072193,[],[1,3,5,7,15,21,35,41],[67,105,123,201,205,287,335,469,615,861,1005,1407,1435,2345,2747,4305,7035,8241,13735,19229,41205,57687,96145]⟩)
       (.node 289695
        (.leaf ⟨289695,30,17072193,[],[1,3,5,7,15,21,31,35,89],[93,105,155,217,267,445,465,623,651,1085,1335,1869,2759,3115,3255,8277,9345,13795,19313,41385,57939,96565]⟩)
        (.leaf ⟨290895,111,1303304511677550906534062499070017,[],[1,3,5,11,15,33,41,43,55,123,129],[165,205,215,451,473,615,645,1353,1419,1763,2255,2365,5289,6765,7095,8815,19393,26445,58179,96965]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves240Ok : leaves240.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves288 : Lookup :=
  .node 310155
   (.node 301785
    (.node 295815
     (.node 291885
      (.node 290955
       (.leaf ⟨290955,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,163,255,357,489,595,815,1141,1785,2445,2771,3423,5705,8313,13855,17115,19397,41565,58191]⟩)
       (.node 291165
        (.leaf ⟨291165,30,17072193,[],[1,3,5,7,15,21,35,47],[59,105,141,177,235,295,329,413,705,885,987,1239,1645,2065,2773,4935,6195,8319,13865,19411,41595,58233,97055]⟩)
        (.leaf ⟨291885,30,17072193,[],[1,3,5,11,15,29,33,55],[61,87,145,165,183,305,319,435,671,915,957,1595,1769,2013,3355,4785,5307,8845,10065,19459,26535,58377,97295]⟩)))
      (.node 292485
       (.leaf ⟨292485,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,31,37,51,85,93],[111,155,185,255,465,527,555,629,1147,1581,1887,2635,3145,3441,5735,7905,9435,17205,19499,58497,97495]⟩)
       (.node 295365
        (.leaf ⟨295365,30,17072193,[],[1,3,5,7,15,21,29,35,87],[97,105,145,203,291,435,485,609,679,1015,1455,2037,2813,3045,3395,8439,10185,14065,19691,42195,59073,98455]⟩)
        (.leaf ⟨295815,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,37,39,41,65,111,123],[185,195,205,481,533,555,615,1443,1517,1599,2405,2665,4551,7215,7585,7995,19721,22755,59163,98605]⟩))))
     (.node 299715
      (.node 297255
       (.leaf ⟨297255,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,149,285,399,447,665,745,1043,1995,2235,2831,3129,5215,8493,14155,15645,19817,42465,59451]⟩)
       (.node 298095
        (.leaf ⟨298095,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,167,255,357,501,595,835,1169,1785,2505,2839,3507,5845,8517,14195,17535,19873,42585,59619]⟩)
        (.leaf ⟨299715,111,1303304511677550906534062499070017,[],[1,3,5,13,15,29,39,53,65,87,145],[159,195,265,377,435,689,795,1131,1537,1885,2067,3445,4611,5655,7685,10335,19981,23055,59943,99905]⟩)))
      (.node 301035
       (.leaf ⟨301035,30,17072193,[],[1,3,5,7,15,21,35,47],[61,105,141,183,235,305,329,427,705,915,987,1281,1645,2135,2867,4935,6405,8601,14335,20069,43005,60207,100345]⟩)
       (.node 301245
        (.leaf ⟨301245,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,151,285,399,453,665,755,1057,1995,2265,2869,3171,5285,8607,14345,15855,20083,43035,60249]⟩)
        (.leaf ⟨301785,30,17072193,[],[1,3,5,11,15,31,33,55,59],[93,155,165,177,295,341,465,649,885,1023,1705,1829,1947,3245,5115,5487,9145,9735,20119,27435,60357,100595]⟩)))))
    (.node 306705
     (.node 304395
      (.node 302505
       (.leaf ⟨302505,30,17072193,[],[1,3,5,7,15,21,35,43],[67,105,129,201,215,301,335,469,645,903,1005,1407,1505,2345,2881,4515,7035,8643,14405,20167,43215,60501,100835]⟩)
       (.node 303195
        (.leaf ⟨303195,111,1303304511677550906534062499070017,[],[1,3,5,15,17,29,41,51,85,87,123],[145,205,255,435,493,615,697,1189,1479,2091,2465,3485,3567,5945,7395,10455,17835,20213,60639,101065]⟩)
        (.leaf ⟨304395,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,223,273,455,669,1115,1365,1561,2899,3345,4683,7805,8697,14495,20293,23415,43485,60879]⟩)))
      (.node 305655
       (.leaf ⟨305655,30,17072193,[],[1,3,5,7,15,21,35,41,71],[105,123,205,213,287,355,497,615,861,1065,1435,1491,2485,2911,4305,7455,8733,14555,20377,43665,61131,101885]⟩)
       (.node 305805
        (.leaf ⟨305805,111,1303304511677550906534062499070017,[],[1,3,5,15,19,29,37,57,87,95],[111,145,185,285,435,551,555,703,1073,1653,2109,2755,3219,3515,5365,8265,10545,16095,20387,61161,101935]⟩)
        (.leaf ⟨306705,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,127,161,345,381,483,635,805,889,1905,2415,2667,2921,4445,8763,13335,14605,20447,43815,61341,102235]⟩))))
     (.node 308085
      (.node 306915
       (.leaf ⟨306915,30,17072193,[],[1,3,5,7,15,21,35,37,79],[105,111,185,237,259,395,553,555,777,1185,1295,1659,2765,2923,3885,8295,8769,14615,20461,43845,61383,102305]⟩)
       (.node 307545
        (.leaf ⟨307545,30,17072193,[],[1,3,5,7,15,21,29,35,87],[101,105,145,203,303,435,505,609,707,1015,1515,2121,2929,3045,3535,8787,10605,14645,20503,43935,61509,102515]⟩)
        (.leaf ⟨308085,111,1303304511677550888519662915846209,[30,54],[1,3,5,15,19,23,47,57,69,95,115],[141,235,285,345,437,705,893,1081,1311,2185,2679,3243,4465,5405,6555,13395,16215,20539,61617,102695]⟩)))
      (.node 308805
       (.leaf ⟨308805,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,173,255,357,519,595,865,1211,1785,2595,2941,3633,6055,8823,14705,18165,20587,44115,61761]⟩)
       (.node 309855
        (.leaf ⟨309855,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,227,273,455,681,1135,1365,1589,2951,3405,4767,7945,8853,14755,20657,23835,44265,61971]⟩)
        (.leaf ⟨310155,111,1303304511677550906534062499070017,[],[1,3,5,15,23,29,31,69,87,93],[115,145,155,345,435,465,667,713,899,2001,2139,2697,3335,3565,4495,10005,10695,13485,20677,62031,103385]⟩))))))
   (.node 319515
    (.node 314265
     (.node 312585
      (.node 310245
       (.leaf ⟨310245,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,37,39,43,65,111,129],[185,195,215,481,555,559,645,1443,1591,1677,2405,2795,4773,7215,7955,8385,20683,23865,62049,103415]⟩)
       (.node 312015
        (.leaf ⟨312015,30,17072193,[],[1,3,5,11,15,31,33,55,61],[93,155,165,183,305,341,465,671,915,1023,1705,1891,2013,3355,5115,5673,9455,10065,20801,28365,62403,104005]⟩)
        (.leaf ⟨312585,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,229,273,455,687,1145,1365,1603,2977,3435,4809,8015,8931,14885,20839,24045,44655,62517]⟩)))
      (.node 313215
       (.leaf ⟨313215,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,157,285,399,471,665,785,1099,1995,2355,2983,3297,5495,8949,14915,16485,20881,44745,62643]⟩)
       (.node 313635
        (.leaf ⟨313635,30,17072193,[],[1,3,5,7,15,21,29,35,87],[103,105,145,203,309,435,515,609,721,1015,1545,2163,2987,3045,3605,8961,10815,14935,20909,44805,62727,104545]⟩)
        (.leaf ⟨314265,30,17072193,[],[1,3,5,7,15,21,35,41,73],[105,123,205,219,287,365,511,615,861,1095,1435,1533,2555,2993,4305,7665,8979,14965,20951,44895,62853,104755]⟩))))
     (.node 317955
      (.node 315735
       (.leaf ⟨315735,30,17072193,[],[1,3,5,7,15,21,31,35,93],[97,105,155,217,291,465,485,651,679,1085,1455,2037,3007,3255,3395,9021,10185,15035,21049,45105,63147,105245]⟩)
       (.node 316365
        (.leaf ⟨316365,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,131,161,345,393,483,655,805,917,1965,2415,2751,3013,4585,9039,13755,15065,21091,45195,63273,105455]⟩)
        (.leaf ⟨317955,111,1303304511677550906534062499070017,[],[1,3,5,11,15,33,41,47,55,123,141],[165,205,235,451,517,615,705,1353,1551,1927,2255,2585,5781,6765,7755,9635,21197,28905,63591,105985]⟩)))
      (.node 317985
       (.leaf ⟨317985,111,1303304511677550906529664452558913,[42],[1,3,5,15,17,29,43,51,85,87,129],[145,215,255,435,493,645,731,1247,1479,2193,2465,3655,3741,6235,7395,10965,18705,21199,63597,105995]⟩)
       (.node 318045
        (.leaf ⟨318045,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,233,273,455,699,1165,1365,1631,3029,3495,4893,8155,9087,15145,21203,24465,45435,63609]⟩)
        (.leaf ⟨319515,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,179,255,357,537,595,895,1253,1785,2685,3043,3759,6265,9129,15215,18795,21301,45645,63903]⟩)))))
    (.node 324105
     (.node 322455
      (.node 320385
       (.leaf ⟨320385,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,31,39,53,65,93,155],[159,195,265,403,465,689,795,1209,1643,2015,2067,3445,4929,6045,8215,10335,21359,24645,64077,106795]⟩)
       (.node 320565
        (.leaf ⟨320565,30,17072193,[],[1,3,5,7,15,21,35,43,71],[105,129,213,215,301,355,497,645,903,1065,1491,1505,2485,3053,4515,7455,9159,15265,21371,45795,64113,106855]⟩)
        (.leaf ⟨322455,30,17072193,[],[1,3,5,7,15,21,35,37,83],[105,111,185,249,259,415,555,581,777,1245,1295,1743,2905,3071,3885,8715,9213,15355,21497,46065,64491,107485]⟩)))
      (.node 323085
       (.leaf ⟨323085,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,181,255,357,543,595,905,1267,1785,2715,3077,3801,6335,9231,15385,19005,21539,46155,64617]⟩)
       (.node 323565
        (.leaf ⟨323565,30,17072193,[],[1,3,5,11,15,33,37,53],[55,111,159,165,185,265,407,555,583,795,1221,1749,1961,2035,2915,5883,6105,8745,9805,21571,29415,64713,107855]⟩)
        (.leaf ⟨324105,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,31,41,51,85,93,123],[155,205,255,465,527,615,697,1271,1581,2091,2635,3485,3813,6355,7905,10455,19065,21607,64821,108035]⟩))))
     (.node 326235
      (.node 325185
       (.leaf ⟨325185,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,163,285,399,489,665,815,1141,1995,2445,3097,3423,5705,9291,15485,17115,21679,46455,65037]⟩)
       (.node 325815
        (.leaf ⟨325815,30,17072193,[],[1,3,5,7,15,21,29,35,87],[105,107,145,203,321,435,535,609,749,1015,1605,2247,3045,3103,3745,9309,11235,15515,21721,46545,65163,108605]⟩)
        (.leaf ⟨326235,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,239,273,455,717,1195,1365,1673,3107,3585,5019,8365,9321,15535,21749,25095,46605,65247]⟩)))
      (.node 326895
       (.leaf ⟨326895,111,1303304511677550906534061425328193,[30],[1,3,5,15,19,31,37,57,93,95],[111,155,185,285,465,555,589,703,1147,1767,2109,2945,3441,3515,5735,8835,10545,17205,21793,65379,108965]⟩)
       (.node 328335
        (.leaf ⟨328335,30,17072193,[],[1,3,5,7,15,21,35,53,59],[105,159,177,265,295,371,413,795,885,1113,1239,1855,2065,3127,5565,6195,9381,15635,21889,46905,65667,109445]⟩)
        (.leaf ⟨328755,30,17072193,[],[1,3,5,7,15,21,31,35,93],[101,105,155,217,303,465,505,651,707,1085,1515,2121,3131,3255,3535,9393,10605,15655,21917,46965,65751,109585]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves288Ok : leaves288.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves336 : Lookup :=
  .node 350805
   (.node 339465
    (.node 333165
     (.node 330645
      (.node 328965
       (.leaf ⟨328965,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,241,273,455,723,1205,1365,1687,3133,3615,5061,8435,9399,15665,21931,25305,46995,65793]⟩)
       (.node 329595
        (.leaf ⟨329595,30,17072193,[],[1,3,5,7,15,21,35,43,73],[105,129,215,219,301,365,511,645,903,1095,1505,1533,2555,3139,4515,7665,9417,15695,21973,47085,65919,109865]⟩)
        (.leaf ⟨330645,30,17072193,[],[1,3,5,7,15,21,35,47],[67,105,141,201,235,329,335,469,705,987,1005,1407,1645,2345,3149,4935,7035,9447,15745,22043,47235,66129,110215]⟩)))
      (.node 330855
       (.leaf ⟨330855,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,137,161,345,411,483,685,805,959,2055,2415,2877,3151,4795,9453,14385,15755,22057,47265,66171,110285]⟩)
       (.node 331905
        (.leaf ⟨331905,30,17072193,[],[1,3,5,7,15,21,29,35,87],[105,109,145,203,327,435,545,609,763,1015,1635,2289,3045,3161,3815,9483,11445,15805,22127,47415,66381,110635]⟩)
        (.leaf ⟨333165,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,167,285,399,501,665,835,1169,1995,2505,3173,3507,5845,9519,15865,17535,22211,47595,66633]⟩))))
     (.node 335685
      (.node 333465
       (.leaf ⟨333465,111,1303304511677550906534062499070017,[],[1,3,5,11,15,33,43,47,55,129,141],[165,215,235,473,517,645,705,1419,1551,2021,2365,2585,6063,7095,7755,10105,22231,30315,66693,111155]⟩)
       (.node 335265
        (.leaf ⟨335265,30,17072193,[],[1,3,5,7,15,21,31,35,93],[103,105,155,217,309,465,515,651,721,1085,1545,2163,3193,3255,3605,9579,10815,15965,22351,47895,67053,111755]⟩)
        (.leaf ⟨335685,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,139,161,345,417,483,695,805,973,2085,2415,2919,3197,4865,9591,14595,15985,22379,47955,67137,111895]⟩)))
      (.node 338865
       (.leaf ⟨338865,111,1303304511677550906534062499070017,[],[1,3,5,15,19,29,41,57,87,95],[123,145,205,285,435,551,615,779,1189,1653,2337,2755,3567,3895,5945,8265,11685,17835,22591,67773,112955]⟩)
       (.node 339105
        (.leaf ⟨339105,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,37,39,47,65,111,141],[185,195,235,481,555,611,705,1443,1739,1833,2405,3055,5217,7215,8695,9165,22607,26085,67821,113035]⟩)
        (.leaf ⟨339465,30,17072193,[],[1,3,5,7,15,21,35,53,61],[105,159,183,265,305,371,427,795,915,1113,1281,1855,2135,3233,5565,6405,9699,16165,22631,48495,67893,113155]⟩)))))
    (.node 344085
     (.node 340935
      (.node 339915
       (.leaf ⟨339915,111,1303304511677550906529663378817089,[30,42],[1,3,5,15,17,31,43,51,85,93,129],[155,215,255,465,527,645,731,1333,1581,2193,2635,3655,3999,6665,7905,10965,19995,22661,67983,113305]⟩)
       (.node 340095
        (.leaf ⟨340095,30,17072193,[],[1,3,5,7,15,21,35,41,79],[105,123,205,237,287,395,553,615,861,1185,1435,1659,2765,3239,4305,8295,9717,16195,22673,48585,68019,113365]⟩)
        (.leaf ⟨340935,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,191,255,357,573,595,955,1337,1785,2865,3247,4011,6685,9741,16235,20055,22729,48705,68187]⟩)))
      (.node 342615
       (.leaf ⟨342615,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,251,273,455,753,1255,1365,1757,3263,3765,5271,8785,9789,16315,22841,26355,48945,68523]⟩)
       (.node 343785
        (.leaf ⟨343785,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,39,41,43,65,123,129],[195,205,215,533,559,615,645,1599,1677,1763,2665,2795,5289,7995,8385,8815,22919,26445,68757,114595]⟩)
        (.leaf ⟨344085,30,17072193,[],[1,3,5,7,15,21,29,35,87],[105,113,145,203,339,435,565,609,791,1015,1695,2373,3045,3277,3955,9831,11865,16385,22939,49155,68817,114695]⟩))))
     (.node 345765
      (.node 344505
       (.leaf ⟨344505,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,193,255,357,579,595,965,1351,1785,2895,3281,4053,6755,9843,16405,20265,22967,49215,68901]⟩)
       (.node 345135
        (.leaf ⟨345135,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,173,285,399,519,665,865,1211,1995,2595,3287,3633,6055,9861,16435,18165,23009,49305,69027]⟩)
        (.leaf ⟨345765,30,17072193,[],[1,3,5,7,15,21,35,37,89],[105,111,185,259,267,445,555,623,777,1295,1335,1869,3115,3293,3885,9345,9879,16465,23051,49395,69153,115255]⟩)))
      (.node 348285
       (.leaf ⟨348285,30,17072193,[],[1,3,5,7,15,21,31,35,93],[105,107,155,217,321,465,535,651,749,1085,1605,2247,3255,3317,3745,9951,11235,16585,23219,49755,69657,116095]⟩)
       (.node 350385
        (.leaf ⟨350385,30,17072193,[],[1,3,5,7,15,21,35,47],[71,105,141,213,235,329,355,497,705,987,1065,1491,1645,2485,3337,4935,7455,10011,16685,23359,50055,70077,116795]⟩)
        (.leaf ⟨350805,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,257,273,455,771,1285,1365,1799,3341,3855,5397,8995,10023,16705,23387,26985,50115,70161]⟩))))))
   (.node 360255
    (.node 357105
     (.node 355215
      (.node 351645
       (.leaf ⟨351645,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,197,255,357,591,595,985,1379,1785,2955,3349,4137,6895,10047,16745,20685,23443,50235,70329]⟩)
       (.node 354795
        (.leaf ⟨354795,30,17072193,[],[1,3,5,7,15,21,31,35,93],[105,109,155,217,327,465,545,651,763,1085,1635,2289,3255,3379,3815,10137,11445,16895,23653,50685,70959,118265]⟩)
        (.leaf ⟨355215,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,199,255,357,595,597,995,1393,1785,2985,3383,4179,6965,10149,16915,20895,23681,50745,71043]⟩)))
      (.node 355395
       (.leaf ⟨355395,111,1303304511677550906534062499070017,[],[1,3,5,15,19,29,43,57,87,95],[129,145,215,285,435,551,645,817,1247,1653,2451,2755,3741,4085,6235,8265,12255,18705,23693,71079,118465]⟩)
       (.node 356685
        (.leaf ⟨356685,30,17072193,[],[1,3,5,7,15,21,35,43,79],[105,129,215,237,301,395,553,645,903,1185,1505,1659,2765,3397,4515,8295,10191,16985,23779,50955,71337,118895]⟩)
        (.leaf ⟨357105,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,179,285,399,537,665,895,1253,1995,2685,3401,3759,6265,10203,17005,18795,23807,51015,71421]⟩))))
     (.node 358995
      (.node 357315
       (.leaf ⟨357315,30,17072193,[],[1,3,5,7,15,21,35,41,83],[105,123,205,249,287,415,581,615,861,1245,1435,1743,2905,3403,4305,8715,10209,17015,23821,51045,71463,119105]⟩)
       (.node 358545
        (.leaf ⟨358545,111,1303304511677550906534062499070017,[],[1,3,5,11,15,33,41,53,55,123,159],[165,205,265,451,583,615,795,1353,1749,2173,2255,2915,6519,6765,8745,10865,23903,32595,71709,119515]⟩)
        (.leaf ⟨358995,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,263,273,455,789,1315,1365,1841,3419,3945,5523,9205,10257,17095,23933,27615,51285,71799]⟩)))
      (.node 359835
       (.leaf ⟨359835,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,149,161,345,447,483,745,805,1043,2235,2415,3129,3427,5215,10281,15645,17135,23989,51405,71967,119945]⟩)
       (.node 360195
        (.leaf ⟨360195,30,17072193,[],[1,3,5,11,15,33,37,55,59],[111,165,177,185,295,407,555,649,885,1221,1947,2035,2183,3245,6105,6549,9735,10915,24013,32745,72039,120065]⟩)
        (.leaf ⟨360255,30,17072193,[],[1,3,5,7,15,21,35,47],[73,105,141,219,235,329,365,511,705,987,1095,1533,1645,2555,3431,4935,7665,10293,17155,24017,51465,72051,120085]⟩)))))
    (.node 369915
     (.node 364665
      (.node 361095
       (.leaf ⟨361095,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,181,285,399,543,665,905,1267,1995,2715,3439,3801,6335,10317,17195,19005,24073,51585,72219]⟩)
       (.node 362235
        (.leaf ⟨362235,111,1303304511677550906534061425328193,[30],[1,3,5,15,19,31,41,57,93,95],[123,155,205,285,465,589,615,779,1271,1767,2337,2945,3813,3895,6355,8835,11685,19065,24149,72447,120745]⟩)
        (.leaf ⟨364665,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,151,161,345,453,483,755,805,1057,2265,2415,3171,3473,5285,10419,15855,17365,24311,52095,72933,121555]⟩)))
      (.node 367185
       (.leaf ⟨367185,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,269,273,455,807,1345,1365,1883,3497,4035,5649,9415,10491,17485,24479,28245,52455,73437]⟩)
       (.node 367815
        (.leaf ⟨367815,30,17072193,[],[1,3,5,7,15,21,31,35,93],[105,113,155,217,339,465,565,651,791,1085,1695,2373,3255,3503,3955,10509,11865,17515,24521,52545,73563,122605]⟩)
        (.leaf ⟨369915,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,271,273,455,813,1355,1365,1897,3523,4065,5691,9485,10569,17615,24661,28455,52845,73983]⟩))))
     (.node 374745
      (.node 370185
       (.leaf ⟨370185,111,1303304511677550888519663989588033,[54],[1,3,5,15,23,29,37,69,87,111,115],[145,185,345,435,555,667,851,1073,2001,2553,3219,3335,4255,5365,10005,12765,16095,24679,74037,123395]⟩)
       (.node 372855
        (.leaf ⟨372855,30,17072193,[],[1,3,5,7,15,21,35,53,67],[105,159,201,265,335,371,469,795,1005,1113,1407,1855,2345,3551,5565,7035,10653,17755,24857,53265,74571,124285]⟩)
        (.leaf ⟨374745,30,17072193,[],[1,3,5,7,15,21,35,43,83],[105,129,215,249,301,415,581,645,903,1245,1505,1743,2905,3569,4515,8715,10707,17845,24983,53535,74949,124915]⟩)))
      (.node 375765
       (.leaf ⟨375765,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,39,41,47,65,123,141],[195,205,235,533,611,615,705,1599,1833,1927,2665,3055,5781,7995,9165,9635,25051,28905,75153,125255]⟩)
       (.node 376035
        (.leaf ⟨376035,111,1303304511677550906534062499070017,[],[1,3,5,11,15,33,43,53,55,129,159],[165,215,265,473,583,645,795,1419,1749,2279,2365,2915,6837,7095,8745,11395,25069,34185,75207,125345]⟩)
        (.leaf ⟨376635,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,211,255,357,595,633,1055,1477,1785,3165,3587,4431,7385,10761,17935,22155,25109,53805,75327]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves336Ok : leaves336.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves384 : Lookup :=
  .node 399945
   (.node 386835
    (.node 381045
     (.node 378105
      (.node 376845
       (.leaf ⟨376845,30,17072193,[],[1,3,5,7,15,21,35,37,97],[105,111,185,259,291,485,555,679,777,1295,1455,2037,3395,3589,3885,10185,10767,17945,25123,53835,75369,125615]⟩)
       (.node 377895
        (.leaf ⟨377895,30,17072193,[],[1,3,5,7,15,21,35,59,61],[105,177,183,295,305,413,427,885,915,1239,1281,2065,2135,3599,6195,6405,10797,17995,25193,53985,75579,125965]⟩)
        (.leaf ⟨378105,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,277,455,831,1365,1385,1939,3601,4155,5817,9695,10803,18005,25207,29085,54015,75621]⟩)))
      (.node 379155
       (.leaf ⟨379155,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,157,161,345,471,483,785,805,1099,2355,2415,3297,3611,5495,10833,16485,18055,25277,54165,75831,126385]⟩)
       (.node 379905
        (.leaf ⟨379905,111,1303304511677550906534061425328193,[30],[1,3,5,15,19,31,43,57,93,95],[129,155,215,285,465,589,645,817,1333,1767,2451,2945,3999,4085,6665,8835,12255,19995,25327,75981,126635]⟩)
        (.leaf ⟨381045,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,191,285,399,573,665,955,1337,1995,2865,3629,4011,6685,10887,18145,20055,25403,54435,76209]⟩))))
     (.node 385035
      (.node 383145
       (.leaf ⟨383145,30,17072193,[],[1,3,5,7,15,21,35,41,89],[105,123,205,267,287,445,615,623,861,1335,1435,1869,3115,3649,4305,9345,10947,18245,25543,54735,76629,127715]⟩)
       (.node 383565
        (.leaf ⟨383565,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,281,455,843,1365,1405,1967,3653,4215,5901,9835,10959,18265,25571,29505,54795,76713]⟩)
        (.leaf ⟨385035,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,193,285,399,579,665,965,1351,1995,2895,3667,4053,6755,11001,18335,20265,25669,55005,77007]⟩)))
      (.node 386295
       (.leaf ⟨386295,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,283,455,849,1365,1415,1981,3679,4245,5943,9905,11037,18395,25753,29715,55185,77259]⟩)
       (.node 386715
        (.leaf ⟨386715,30,17072193,[],[1,3,5,7,15,21,29,35,87],[105,127,145,203,381,435,609,635,889,1015,1905,2667,3045,3683,4445,11049,13335,18415,25781,55245,77343,128905]⟩)
        (.leaf ⟨386835,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,37,41,51,85,111],[123,185,205,255,555,615,629,697,1517,1887,2091,3145,3485,4551,7585,9435,10455,22755,25789,77367,128945]⟩)))))
    (.node 395115
     (.node 393015
      (.node 389865
       (.leaf ⟨389865,30,17072193,[],[1,3,5,7,15,21,35,47,79],[105,141,235,237,329,395,553,705,987,1185,1645,1659,2765,3713,4935,8295,11139,18565,25991,55695,77973,129955]⟩)
       (.node 392385
        (.leaf ⟨392385,30,17072193,[],[1,3,5,7,15,21,35,37,101],[105,111,185,259,303,505,555,707,777,1295,1515,2121,3535,3737,3885,10605,11211,18685,26159,56055,78477,130795]⟩)
        (.leaf ⟨393015,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,197,285,399,591,665,985,1379,1995,2955,3743,4137,6895,11229,18715,20685,26201,56145,78603]⟩)))
      (.node 393645
       (.leaf ⟨393645,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,161,163,345,483,489,805,815,1141,2415,2445,3423,3749,5705,11247,17115,18745,26243,56235,78729,131215]⟩)
       (.node 394095
        (.leaf ⟨394095,111,1303304511677550906534061425328193,[30],[1,3,5,13,15,39,43,47,65,129,141],[195,215,235,559,611,645,705,1677,1833,2021,2795,3055,6063,8385,9165,10105,26273,30315,78819,131365]⟩)
        (.leaf ⟨395115,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,53,71,105,159],[213,265,355,371,497,795,1065,1113,1491,1855,2485,3763,5565,7455,11289,18815,26341,56445,79023,131705]⟩))))
     (.node 398055
      (.node 395715
       (.leaf ⟨395715,111,1303304511677550906534061425328193,[30],[1,3,5,15,23,31,37,69,93,111],[115,155,185,345,465,555,713,851,1147,2139,2553,3441,3565,4255,5735,10695,12765,17205,26381,79143,131905]⟩)
       (.node 397005
        (.leaf ⟨397005,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,199,285,399,597,665,995,1393,1995,2985,3781,4179,6965,11343,18905,20895,26467,56715,79401]⟩)
        (.leaf ⟨398055,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,223,255,357,595,669,1115,1561,1785,3345,3791,4683,7805,11373,18955,23415,26537,56865,79611]⟩)))
      (.node 398895
       (.leaf ⟨398895,30,17072193,[],[1,3,5,7,15,21,29,35,87],[105,131,145,203,393,435,609,655,917,1015,1965,2751,3045,3799,4585,11397,13755,18995,26593,56985,79779,132965]⟩)
       (.node 399135
        (.leaf ⟨399135,111,1303304511677550906534062499070017,[],[1,3,5,11,15,33,41,55,59,123,165],[177,205,295,451,615,649,885,1353,1947,2255,2419,3245,6765,7257,9735,12095,26609,36285,79827,133045]⟩)
        (.leaf ⟨399945,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,293,455,879,1365,1465,2051,3809,4395,6153,10255,11427,19045,26663,30765,57135,79989]⟩))))))
   (.node 415065
    (.node 406245
     (.node 403305
      (.node 400155
       (.leaf ⟨400155,30,17072193,[],[1,3,5,7,15,21,35,37,103],[105,111,185,259,309,515,555,721,777,1295,1545,2163,3605,3811,3885,10815,11433,19055,26677,57165,80031,133385]⟩)
       (.node 401835
        (.leaf ⟨401835,30,17072193,[],[1,3,5,7,15,21,35,43,89],[105,129,215,267,301,445,623,645,903,1335,1505,1869,3115,3827,4515,9345,11481,19135,26789,57405,80367,133945]⟩)
        (.leaf ⟨403305,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,161,167,345,483,501,805,835,1169,2415,2505,3507,3841,5845,11523,17535,19205,26887,57615,80661,134435]⟩)))
      (.node 405195
       (.leaf ⟨405195,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,227,255,357,595,681,1135,1589,1785,3405,3859,4767,7945,11577,19295,23835,27013,57885,81039]⟩)
       (.node 405705
        (.leaf ⟨405705,111,1303304511677550906534061425328193,[30],[1,3,5,15,17,37,43,51,85,111],[129,185,215,255,555,629,645,731,1591,1887,2193,3145,3655,4773,7955,9435,10965,23865,27047,81141,135235]⟩)
        (.leaf ⟨406245,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,53,73,105,159],[219,265,365,371,511,795,1095,1113,1533,1855,2555,3869,5565,7665,11607,19345,27083,58035,81249,135415]⟩))))
     (.node 410205
      (.node 408765
       (.leaf ⟨408765,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,229,255,357,595,687,1145,1603,1785,3435,3893,4809,8015,11679,19465,24045,27251,58395,81753]⟩)
       (.node 409605
        (.leaf ⟨409605,30,17072193,[],[1,3,5,7,15,21,35,47,83],[105,141,235,249,329,415,581,705,987,1245,1645,1743,2905,3901,4935,8715,11703,19505,27307,58515,81921,136535]⟩)
        (.leaf ⟨410205,111,1303304511677477101543369151381569,[54,66],[1,3,5,15,23,29,41,69,87,115],[123,145,205,345,435,615,667,943,1189,2001,2829,3335,3567,4715,5945,10005,14145,17835,27347,82041,136735]⟩)))
      (.node 411015
       (.leaf ⟨411015,111,1303304511677550906534062499070017,[],[1,3,5,11,15,33,47,53,55,141,159],[165,235,265,517,583,705,795,1551,1749,2491,2585,2915,7473,7755,8745,12455,27401,37365,82203,137005]⟩)
       (.node 413385
        (.leaf ⟨413385,30,17072193,[],[1,3,5,7,15,21,31,35,93],[105,127,155,217,381,465,635,651,889,1085,1905,2667,3255,3937,4445,11811,13335,19685,27559,59055,82677,137795]⟩)
        (.leaf ⟨415065,30,17072193,[],[1,3,5,7,15,21,35,59,67],[105,177,201,295,335,413,469,885,1005,1239,1407,2065,2345,3953,6195,7035,11859,19765,27671,59295,83013,138355]⟩)))))
    (.node 419055
     (.node 417165
      (.node 415695
       (.leaf ⟨415695,30,17072193,[],[1,3,5,7,15,21,35,37,105,107],[111,185,259,321,535,555,749,777,1295,1605,2247,3745,3885,3959,11235,11877,19795,27713,59385,83139,138565]⟩)
       (.node 415905
        (.leaf ⟨415905,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,233,255,357,595,699,1165,1631,1785,3495,3961,4893,8155,11883,19805,24465,27727,59415,83181]⟩)
        (.leaf ⟨417165,30,17072193,[],[1,3,5,7,15,21,29,35,87],[105,137,145,203,411,435,609,685,959,1015,2055,2877,3045,3973,4795,11919,14385,19865,27811,59595,83433,139055]⟩)))
      (.node 417585
       (.leaf ⟨417585,30,17072193,[],[1,3,5,7,15,21,35,41,97,105],[123,205,287,291,485,615,679,861,1435,1455,2037,3395,3977,4305,10185,11931,19885,27839,59655,83517,139195]⟩)
       (.node 417795
        (.leaf ⟨417795,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,161,173,345,483,519,805,865,1211,2415,2595,3633,3979,6055,11937,18165,19895,27853,59685,83559,139265]⟩)
        (.leaf ⟨419055,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,307,455,921,1365,1535,2149,3991,4605,6447,10745,11973,19955,27937,32235,59865,83811]⟩))))
     (.node 423465
      (.node 420945
       (.leaf ⟨420945,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,211,285,399,633,665,1055,1477,1995,3165,4009,4431,7385,12027,20045,22155,28063,60135,84189]⟩)
       (.node 423255
        (.leaf ⟨423255,30,17072193,[],[1,3,5,7,15,21,29,35,87],[105,139,145,203,417,435,609,695,973,1015,2085,2919,3045,4031,4865,12093,14595,20155,28217,60465,84651,141085]⟩)
        (.leaf ⟨423465,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,37,105,109],[111,185,259,327,545,555,763,777,1295,1635,2289,3815,3885,4033,11445,12099,20165,28231,60495,84693,141155]⟩)))
      (.node 424515
       (.leaf ⟨424515,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,311,455,933,1365,1555,2177,4043,4665,6531,10885,12129,20215,28301,32655,60645,84903]⟩)
       (.node 426405
        (.leaf ⟨426405,30,17072193,[],[1,3,5,7,15,21,31,35,93],[105,131,155,217,393,465,651,655,917,1085,1965,2751,3255,4061,4585,12183,13755,20305,28427,60915,85281,142135]⟩)
        (.leaf ⟨426615,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,239,255,357,595,717,1195,1673,1785,3585,4063,5019,8365,12189,20315,25095,28441,60945,85323]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves384Ok : leaves384.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves432 : Lookup :=
  .node 453705
   (.node 439215
    (.node 432705
     (.node 430185
      (.node 427245
       (.leaf ⟨427245,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,313,455,939,1365,1565,2191,4069,4695,6573,10955,12207,20345,28483,32865,61035,85449]⟩)
       (.node 429135
        (.leaf ⟨429135,30,17072193,[],[1,3,5,7,15,21,35,61],[67,105,183,201,305,335,427,469,915,1005,1281,1407,2135,2345,4087,6405,7035,12261,20435,28609,61305,85827,143045]⟩)
        (.leaf ⟨430185,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,241,255,357,595,723,1205,1687,1785,3615,4097,5061,8435,12291,20485,25305,28679,61455,86037]⟩)))
      (.node 432285
       (.leaf ⟨432285,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,161,179,345,483,537,805,895,1253,2415,2685,3759,4117,6265,12351,18795,20585,28819,61755,86457,144095]⟩)
       (.node 432345
        (.leaf ⟨432345,111,1303303273737511603139388016721985,[30,54,90],[1,3,5,15,19,37,41,57,95,111,123],[185,205,285,555,615,703,779,1517,2109,2337,3515,3895,4551,7585,10545,11685,22755,28823,86469,144115]⟩)
        (.leaf ⟨432705,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,317,455,951,1365,1585,2219,4121,4755,6657,11095,12363,20605,28847,33285,61815,86541]⟩))))
     (.node 437955
      (.node 434805
       (.leaf ⟨434805,30,17072193,[],[1,3,5,7,15,21,35,41,101],[105,123,205,287,303,505,615,707,861,1435,1515,2121,3535,4141,4305,10605,12423,20705,28987,62115,86961,144935]⟩)
       (.node 437115
        (.leaf ⟨437115,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,161,181,345,483,543,805,905,1267,2415,2715,3801,4163,6335,12489,19005,20815,29141,62445,87423,145705]⟩)
        (.leaf ⟨437955,30,17072193,[],[1,3,5,7,15,21,35,43,97],[105,129,215,291,301,485,645,679,903,1455,1505,2037,3395,4171,4515,10185,12513,20855,29197,62565,87591,145985]⟩)))
      (.node 438495
       (.leaf ⟨438495,111,1303304511677477119557766587121729,[30,66],[1,3,5,15,23,31,41,69,93,115],[123,155,205,345,465,615,713,943,1271,2139,2829,3565,3813,4715,6355,10695,14145,19065,29233,87699,146165]⟩)
       (.node 439005
        (.leaf ⟨439005,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,37,105,111],[113,185,259,339,555,565,777,791,1295,1695,2373,3885,3955,4181,11865,12543,20905,29267,62715,87801,146335]⟩)
        (.leaf ⟨439215,30,17072193,[],[1,3,5,7,15,21,35,47,89],[105,141,235,267,329,445,623,705,987,1335,1645,1869,3115,4183,4935,9345,12549,20915,29281,62745,87843,146405]⟩)))))
    (.node 448035
     (.node 443415
      (.node 439635
       (.leaf ⟨439635,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,53,79,105,159],[237,265,371,395,553,795,1113,1185,1659,1855,2765,4187,5565,8295,12561,20935,29309,62805,87927,146545]⟩)
       (.node 439845
        (.leaf ⟨439845,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,59,71,105,177],[213,295,355,413,497,885,1065,1239,1491,2065,2485,4189,6195,7455,12567,20945,29323,62835,87969,146615]⟩)
        (.leaf ⟨443415,30,17072193,[],[1,3,5,7,15,21,35,41,103],[105,123,205,287,309,515,615,721,861,1435,1545,2163,3605,4223,4305,10815,12669,21115,29561,63345,88683,147805]⟩)))
      (.node 444885
       (.leaf ⟨444885,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,223,285,399,665,669,1115,1561,1995,3345,4237,4683,7805,12711,21185,23415,29659,63555,88977]⟩)
       (.node 445935
        (.leaf ⟨445935,30,17072193,[],[1,3,5,7,15,21,31,35,93],[105,137,155,217,411,465,651,685,959,1085,2055,2877,3255,4247,4795,12741,14385,21235,29729,63705,89187,148645]⟩)
        (.leaf ⟨448035,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,251,255,357,595,753,1255,1757,1785,3765,4267,5271,8785,12801,21335,26355,29869,64005,89607]⟩))))
     (.node 452235
      (.node 449295
       (.leaf ⟨449295,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,389,1155,1167,1945,2723,4279,5835,8169,12837,13615,21395,29953,40845,64185,89859]⟩)
       (.node 451815
        (.leaf ⟨451815,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,331,455,993,1365,1655,2317,4303,4965,6951,11585,12909,21515,30121,34755,64545,90363]⟩)
        (.leaf ⟨452235,30,17072193,[],[1,3,5,7,15,21,35,59,73],[105,177,219,295,365,413,511,885,1095,1239,1533,2065,2555,4307,6195,7665,12921,21535,30149,64605,90447,150745]⟩)))
      (.node 452445
       (.leaf ⟨452445,30,17072193,[],[1,3,5,7,15,21,31,35,93],[105,139,155,217,417,465,651,695,973,1085,2085,2919,3255,4309,4865,12927,14595,21545,30163,64635,90489,150815]⟩)
       (.node 452865
        (.leaf ⟨452865,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,227,285,399,665,681,1135,1589,1995,3405,4313,4767,7945,12939,21565,23835,30191,64695,90573,150955]⟩)
        (.leaf ⟨453705,30,17072193,[],[1,3,5,7,15,21,29,35,87],[105,145,149,203,435,447,609,745,1015,1043,2235,3045,3129,4321,5215,12963,15645,21605,30247,64815,90741,151235]⟩))))))
   (.node 464835
    (.node 459795
     (.node 456855
      (.node 454755
       (.leaf ⟨454755,30,17072193,[],[1,3,5,7,15,21,35,61],[71,105,183,213,305,355,427,497,915,1065,1281,1491,2135,2485,4331,6405,7455,12993,21655,30317,64965,90951,151585]⟩)
       (.node 456015
        (.leaf ⟨456015,30,17072193,[],[1,3,5,7,15,21,35,43,101],[105,129,215,301,303,505,645,707,903,1505,1515,2121,3535,4343,4515,10605,13029,21715,30401,65145,91203,152005]⟩)
        (.leaf ⟨456855,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,229,285,399,665,687,1145,1603,1995,3435,4351,4809,8015,13053,21755,24045,30457,65265,91371,152285]⟩)))
      (.node 458535
       (.leaf ⟨458535,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,397,1155,1191,1985,2779,4367,5955,8337,13101,13895,21835,30569,41685,65505,91707]⟩)
       (.node 458745
        (.leaf ⟨458745,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,257,357,595,771,1285,1785,1799,3855,4369,5397,8995,13107,21845,26985,30583,65535,91749]⟩)
        (.leaf ⟨459795,30,17072193,[],[1,3,5,7,15,21,29,35,87],[105,145,151,203,435,453,609,755,1015,1057,2265,3045,3171,4379,5285,13137,15855,21895,30653,65685,91959,153265]⟩))))
     (.node 461265
      (.node 460005
       (.leaf ⟨460005,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,337,455,1011,1365,1685,2359,4381,5055,7077,11795,13143,21905,30667,35385,65715,92001]⟩)
       (.node 460635
        (.leaf ⟨460635,30,17072193,[],[1,3,5,7,15,21,35,41,105],[107,123,205,287,321,535,615,749,861,1435,1605,2247,3745,4305,4387,11235,13161,21935,30709,65805,92127,153545]⟩)
        (.leaf ⟨461265,30,17072193,[],[1,3,5,7,15,21,23,35,69],[105,115,161,191,345,483,573,805,955,1337,2415,2865,4011,4393,6685,13179,20055,21965,30751,65895,92253,153755]⟩)))
      (.node 461895
       (.leaf ⟨461895,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,53,83,105,159],[249,265,371,415,581,795,1113,1245,1743,1855,2905,4399,5565,8715,13197,21995,30793,65985,92379,153965]⟩)
       (.node 463155
        (.leaf ⟨463155,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,401,1155,1203,2005,2807,4411,6015,8421,13233,14035,22055,30877,42105,66165,92631]⟩)
        (.leaf ⟨464835,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,233,285,399,665,699,1165,1631,1995,3495,4427,4893,8155,13281,22135,24465,30989,66405,92967,154945]⟩)))))
    (.node 473655
     (.node 469245
      (.node 465045
       (.leaf ⟨465045,30,17072193,[],[1,3,5,7,15,21,35,43,103],[105,129,215,301,309,515,645,721,903,1505,1545,2163,3605,4429,4515,10815,13287,22145,31003,66435,93009,155015]⟩)
       (.node 467565
        (.leaf ⟨467565,30,17072193,[],[1,3,5,7,15,21,35,61],[73,105,183,219,305,365,427,511,915,1095,1281,1533,2135,2555,4453,6405,7665,13359,22265,31171,66795,93513,155855]⟩)
        (.leaf ⟨469245,30,17072193,[],[1,3,5,7,15,21,35,41,105],[109,123,205,287,327,545,615,763,861,1435,1635,2289,3815,4305,4469,11445,13407,22345,31283,67035,93849,156415]⟩)))
      (.node 469455
       (.leaf ⟨469455,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,263,357,595,789,1315,1785,1841,3945,4471,5523,9205,13413,22355,27615,31297,67065,93891]⟩)
       (.node 472395
        (.leaf ⟨472395,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,409,1155,1227,2045,2863,4499,6135,8589,13497,14315,22495,31493,42945,67485,94479]⟩)
        (.leaf ⟨473655,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,347,455,1041,1365,1735,2429,4511,5205,7287,12145,13533,22555,31577,36435,67665,94731]⟩))))
     (.node 478695
      (.node 476385
       (.leaf ⟨476385,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,349,455,1047,1365,1745,2443,4537,5235,7329,12215,13611,22685,31759,36645,68055,95277]⟩)
       (.node 476805
        (.leaf ⟨476805,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,239,285,399,665,717,1195,1673,1995,3585,4541,5019,8365,13623,22705,25095,31787,68115,95361,158935]⟩)
        (.leaf ⟨478695,30,17072193,[],[1,3,5,7,15,21,35,47,97],[105,141,235,291,329,485,679,705,987,1455,1645,2037,3395,4559,4935,10185,13677,22795,31913,68385,95739,159565]⟩)))
      (.node 480165
       (.leaf ⟨480165,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,269,357,595,807,1345,1785,1883,4035,4573,5649,9415,13719,22865,28245,32011,68595,96033]⟩)
       (.node 480795
        (.leaf ⟨480795,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,241,285,399,665,723,1205,1687,1995,3615,4579,5061,8435,13737,22895,25305,32053,68685,96159,160265]⟩)
        (.leaf ⟨481845,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,353,455,1059,1365,1765,2471,4589,5295,7413,12355,13767,22945,32123,37065,68835,96369]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves432Ok : leaves432.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves480 : Lookup :=
  .node 508305
   (.node 495285
    (.node 486465
     (.node 483945
      (.node 483105
       (.leaf ⟨483105,30,17072193,[],[1,3,5,7,15,21,35,43,105],[107,129,215,301,321,535,645,749,903,1505,1605,2247,3745,4515,4601,11235,13803,23005,32207,69015,96621,161035]⟩)
       (.node 483735
        (.leaf ⟨483735,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,271,357,595,813,1355,1785,1897,4065,4607,5691,9485,13821,23035,28455,32249,69105,96747]⟩)
        (.leaf ⟨483945,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,419,1155,1257,2095,2933,4609,6285,8799,13827,14665,23045,32263,43995,69135,96789]⟩)))
      (.node 484995
       (.leaf ⟨484995,30,17072193,[],[1,3,5,7,15,21,31,35,93],[105,149,155,217,447,465,651,745,1043,1085,2235,3129,3255,4619,5215,13857,15645,23095,32333,69285,96999,161665]⟩)
       (.node 486255
        (.leaf ⟨486255,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,421,1155,1263,2105,2947,4631,6315,8841,13893,14735,23155,32417,44205,69465,97251]⟩)
        (.leaf ⟨486465,30,17072193,[],[1,3,5,7,15,21,35,41,105],[113,123,205,287,339,565,615,791,861,1435,1695,2373,3955,4305,4633,11865,13899,23165,32431,69495,97293,162155]⟩))))
     (.node 492135
      (.node 489405
       (.leaf ⟨489405,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,59,79,105,177],[237,295,395,413,553,885,1185,1239,1659,2065,2765,4661,6195,8295,13983,23305,32627,69915,97881,163135]⟩)
       (.node 490035
        (.leaf ⟨490035,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,359,455,1077,1365,1795,2513,4667,5385,7539,12565,14001,23335,32669,37695,70005,98007]⟩)
        (.leaf ⟨492135,30,17072193,[],[1,3,5,7,15,21,35,43,105],[109,129,215,301,327,545,645,763,903,1505,1635,2289,3815,4515,4687,11445,14061,23435,32809,70305,98427,164045]⟩)))
      (.node 493395
       (.leaf ⟨493395,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,37,105,111,127],[185,259,381,555,635,777,889,1295,1905,2667,3885,4445,4699,13335,14097,23495,32893,70485,98679,164465]⟩)
       (.node 494445
        (.leaf ⟨494445,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,277,357,595,831,1385,1785,1939,4155,4709,5817,9695,14127,23545,29085,32963,70635,98889]⟩)
        (.leaf ⟨495285,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,53,89,105,159],[265,267,371,445,623,795,1113,1335,1855,1869,3115,4717,5565,9345,14151,23585,33019,70755,99057,165095]⟩)))))
    (.node 500745
     (.node 498945
      (.node 497805
       (.leaf ⟨497805,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,431,1155,1293,2155,3017,4741,6465,9051,14223,15085,23705,33187,45255,71115,99561]⟩)
       (.node 498435
        (.leaf ⟨498435,30,17072193,[],[1,3,5,7,15,21,35,47,101],[105,141,235,303,329,505,705,707,987,1515,1645,2121,3535,4747,4935,10605,14241,23735,33229,71205,99687,166145]⟩)
        (.leaf ⟨498945,111,1303304511677550906534062499070017,[],[1,3,5,15,29,31,37,87,93,111],[145,155,185,435,465,555,899,1073,1147,2697,3219,3441,4495,5365,5735,13485,16095,17205,33263,99789,166315]⟩)))
      (.node 499485
       (.leaf ⟨499485,30,17072193,[],[1,3,5,7,15,21,35,67],[71,105,201,213,335,355,469,497,1005,1065,1407,1491,2345,2485,4757,7035,7455,14271,23785,33299,71355,99897,166495]⟩)
       (.node 500115
        (.leaf ⟨500115,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,433,1155,1299,2165,3031,4763,6495,9093,14289,15155,23815,33341,45465,71445,100023]⟩)
        (.leaf ⟨500745,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,251,285,399,665,753,1255,1757,1995,3765,4769,5271,8785,14307,23845,26355,33383,71535,100149,166915]⟩))))
     (.node 505155
      (.node 500955
       (.leaf ⟨500955,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,367,455,1101,1365,1835,2569,4771,5505,7707,12845,14313,23855,33397,38535,71565,100191]⟩)
       (.node 501585
        (.leaf ⟨501585,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,281,357,595,843,1405,1785,1967,4215,4777,5901,9835,14331,23885,29505,33439,71655,100317]⟩)
        (.leaf ⟨505155,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,283,357,595,849,1415,1785,1981,4245,4811,5943,9905,14433,24055,29715,33677,72165,101031]⟩)))
      (.node 505995
       (.leaf ⟨505995,30,17072193,[],[1,3,5,7,15,21,35,61],[79,105,183,237,305,395,427,553,915,1185,1281,1659,2135,2765,4819,6405,8295,14457,24095,33733,72285,101199,168665]⟩)
       (.node 507045
        (.leaf ⟨507045,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,439,1155,1317,2195,3073,4829,6585,9219,14487,15365,24145,33803,46095,72435,101409]⟩)
        (.leaf ⟨508305,30,17072193,[],[1,3,5,7,15,21,35,47,103,105],[141,235,309,329,515,705,721,987,1545,1645,2163,3605,4841,4935,10815,14523,24205,33887,72615,101661,169435]⟩))))))
   (.node 528045
    (.node 517335
     (.node 512715
      (.node 509145
       (.leaf ⟨509145,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,373,455,1119,1365,1865,2611,4849,5595,7833,13055,14547,24245,33943,39165,72735,101829]⟩)
       (.node 511665
        (.leaf ⟨511665,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,443,1155,1329,2215,3101,4873,6645,9303,14619,15505,24365,34111,46515,73095,102333]⟩)
        (.leaf ⟨512715,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,257,285,399,665,771,1285,1799,1995,3855,4883,5397,8995,14649,24415,26985,34181,73245,102543,170905]⟩)))
      (.node 513555
       (.leaf ⟨513555,30,17072193,[],[1,3,5,7,15,21,35,67],[73,105,201,219,335,365,469,511,1005,1095,1407,1533,2345,2555,4891,7035,7665,14673,24455,34237,73365,102711,171185]⟩)
       (.node 514185
        (.leaf ⟨514185,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,59,83,105,177],[249,295,413,415,581,885,1239,1245,1743,2065,2905,4897,6195,8715,14691,24485,34279,73455,102837,171395]⟩)
        (.leaf ⟨517335,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,379,455,1137,1365,1895,2653,4927,5685,7959,13265,14781,24635,34489,39795,73905,103467]⟩))))
     (.node 523005
      (.node 518595
       (.leaf ⟨518595,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,449,1155,1347,2245,3143,4939,6735,9429,14817,15715,24695,34573,47145,74085,103719]⟩)
       (.node 522795
        (.leaf ⟨522795,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,383,455,1149,1365,1915,2681,4979,5745,8043,13405,14937,24895,34853,40215,74685,104559]⟩)
        (.leaf ⟨523005,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,293,357,595,879,1465,1785,2051,4395,4981,6153,10255,14943,24905,30765,34867,74715,104601]⟩)))
      (.node 524685
       (.leaf ⟨524685,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,263,285,399,665,789,1315,1841,1995,3945,4997,5523,9205,14991,24985,27615,34979,74955,104937,174895]⟩)
       (.node 527835
        (.leaf ⟨527835,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,457,1155,1371,2285,3199,5027,6855,9597,15081,15995,25135,35189,47985,75405,105567]⟩)
        (.leaf ⟨528045,30,17072193,[],[1,3,5,7,15,21,35,47,105],[107,141,235,321,329,535,705,749,987,1605,1645,2247,3745,4935,5029,11235,15087,25145,35203,75435,105609,176015]⟩)))))
    (.node 537915
     (.node 532455
      (.node 530985
       (.leaf ⟨530985,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,389,455,1167,1365,1945,2723,5057,5835,8169,13615,15171,25285,35399,40845,75855,106197]⟩)
       (.node 531615
        (.leaf ⟨531615,30,17072193,[],[1,3,5,7,15,21,35,61],[83,105,183,249,305,415,427,581,915,1245,1281,1743,2135,2905,5063,6405,8715,15189,25315,35441,75945,106323,177205]⟩)
        (.leaf ⟨532455,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,461,1155,1383,2305,3227,5071,6915,9681,15213,16135,25355,35497,48405,76065,106491]⟩)))
      (.node 534765
       (.leaf ⟨534765,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,463,1155,1389,2315,3241,5093,6945,9723,15279,16205,25465,35651,48615,76395,106953]⟩)
       (.node 536655
        (.leaf ⟨536655,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,269,285,399,665,807,1345,1883,1995,4035,5111,5649,9415,15333,25555,28245,35777,76665,107331,178885]⟩)
        (.leaf ⟨537915,30,17072193,[],[1,3,5,7,15,21,35,47,105],[109,141,235,327,329,545,705,763,987,1635,1645,2289,3815,4935,5123,11445,15369,25615,35861,76845,107583,179305]⟩))))
     (.node 540645
      (.node 539385
       (.leaf ⟨539385,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,467,1155,1401,2335,3269,5137,7005,9807,15411,16345,25685,35959,49035,77055,107877]⟩)
       (.node 539805
        (.leaf ⟨539805,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,53,97,105,159],[265,291,371,485,679,795,1113,1455,1855,2037,3395,5141,5565,10185,15423,25705,35987,77115,107961,179935]⟩)
        (.leaf ⟨540645,30,17072193,[],[1,3,5,7,15,19,21,35,57],[95,105,133,271,285,399,665,813,1355,1897,1995,4065,5149,5691,9485,15447,25745,28455,36043,77235,108129,180215]⟩)))
      (.node 541905
       (.leaf ⟨541905,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,397,455,1191,1365,1985,2779,5161,5955,8337,13895,15483,25805,36127,41685,77415,108381]⟩)
       (.node 544215
        (.leaf ⟨544215,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,71,73,105,213],[219,355,365,497,511,1065,1095,1491,1533,2485,2555,5183,7455,7665,15549,25915,36281,77745,108843,181405]⟩)
        (.leaf ⟨547365,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,401,455,1203,1365,2005,2807,5213,6015,8421,14035,15639,26065,36491,42105,78195,109473]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves480Ok : leaves480.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves528 : Lookup :=
  .node 599235
   (.node 570045
    (.node 558285
     (.node 553245
      (.node 547995
       (.leaf ⟨547995,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,307,357,595,921,1535,1785,2149,4605,5219,6447,10745,15657,26095,32235,36533,78285,109599]⟩)
       (.node 551355
        (.leaf ⟨551355,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,59,89,105,177],[267,295,413,445,623,885,1239,1335,1869,2065,3115,5251,6195,9345,15753,26255,36757,78765,110271,183785]⟩)
        (.leaf ⟨553245,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,479,1155,1437,2395,3353,5269,7185,10059,15807,16765,26345,36883,50295,79035,110649]⟩)))
      (.node 555135
       (.leaf ⟨555135,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,311,357,595,933,1555,1785,2177,4665,5287,6531,10885,15861,26435,32655,37009,79305,111027]⟩)
       (.node 555765
        (.leaf ⟨555765,30,17072193,[],[1,3,5,7,15,21,35,67],[79,105,201,237,335,395,469,553,1005,1185,1407,1659,2345,2765,5293,7035,8295,15879,26465,37051,79395,111153,185255]⟩)
        (.leaf ⟨558285,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,409,455,1227,1365,2045,2863,5317,6135,8589,14315,15951,26585,37219,42945,79755,111657]⟩))))
     (.node 562485
      (.node 558705
       (.leaf ⟨558705,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,313,357,595,939,1565,1785,2191,4695,5321,6573,10955,15963,26605,32865,37247,79815,111741]⟩)
       (.node 562065
        (.leaf ⟨562065,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,53,101,105,159],[265,303,371,505,707,795,1113,1515,1855,2121,3535,5353,5565,10605,16059,26765,37471,80295,112413,187355]⟩)
        (.leaf ⟨562485,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,487,1155,1461,2435,3409,5357,7305,10227,16071,17045,26785,37499,51135,80355,112497]⟩)))
      (.node 565845
       (.leaf ⟨565845,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,317,357,595,951,1585,1785,2219,4755,5389,6657,11095,16167,26945,33285,37723,80835,113169]⟩)
       (.node 567105
        (.leaf ⟨567105,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,491,1155,1473,2455,3437,5401,7365,10311,16203,17185,27005,37807,51555,81015,113421]⟩)
        (.leaf ⟨570045,30,17072193,[],[1,3,5,7,15,21,35,61,89],[105,183,267,305,427,445,623,915,1281,1335,1869,2135,3115,5429,6405,9345,16287,27145,38003,81435,114009,190015]⟩)))))
    (.node 583905
     (.node 574665
      (.node 571935
       (.leaf ⟨571935,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,419,455,1257,1365,2095,2933,5447,6285,8799,14665,16341,27235,38129,43995,81705,114387]⟩)
       (.node 573195
        (.leaf ⟨573195,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,53,103,105,159],[265,309,371,515,721,795,1113,1545,1855,2163,3605,5459,5565,10815,16377,27295,38213,81885,114639,191065]⟩)
        (.leaf ⟨574665,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,421,455,1263,1365,2105,2947,5473,6315,8841,14735,16419,27365,38311,44205,82095,114933]⟩)))
      (.node 576345
       (.leaf ⟨576345,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,499,1155,1497,2495,3493,5489,7485,10479,16467,17465,27445,38423,52395,82335,115269]⟩)
       (.node 580965
        (.leaf ⟨580965,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,503,1155,1509,2515,3521,5533,7545,10563,16599,17605,27665,38731,52815,82995,116193]⟩)
        (.leaf ⟨583905,30,17072193,[],[1,3,5,7,15,21,35,67],[83,105,201,249,335,415,469,581,1005,1245,1407,1743,2345,2905,5561,7035,8715,16683,27805,38927,83415,116781,194635]⟩))))
     (.node 588945
      (.node 587895
       (.leaf ⟨587895,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,509,1155,1527,2545,3563,5599,7635,10689,16797,17815,27995,39193,53445,83985,117579]⟩)
       (.node 588315
        (.leaf ⟨588315,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,431,455,1293,1365,2155,3017,5603,6465,9051,15085,16809,28015,39221,45255,84045,117663]⟩)
        (.leaf ⟨588945,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,71,79,105,213],[237,355,395,497,553,1065,1185,1491,1659,2485,2765,5609,7455,8295,16827,28045,39263,84135,117789,196315]⟩)))
      (.node 590835
       (.leaf ⟨590835,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,331,357,595,993,1655,1785,2317,4965,5627,6951,11585,16881,28135,34755,39389,84405,118167]⟩)
       (.node 591045
        (.leaf ⟨591045,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,433,455,1299,1365,2165,3031,5629,6495,9093,15155,16887,28145,39403,45465,84435,118209]⟩)
        (.leaf ⟨599235,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,439,455,1317,1365,2195,3073,5707,6585,9219,15365,17121,28535,39949,46095,85605,119847]⟩))))))
   (.node 623805
    (.node 605535
     (.node 601755
      (.node 600915
       (.leaf ⟨600915,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,59,97,105,177],[291,295,413,485,679,885,1239,1455,2037,2065,3395,5723,6195,10185,17169,28615,40061,85845,120183,200305]⟩)
       (.node 601545
        (.leaf ⟨601545,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,337,357,595,1011,1685,1785,2359,5055,5729,7077,11795,17187,28645,35385,40103,85935,120309]⟩)
        (.leaf ⟨601755,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,521,1155,1563,2605,3647,5731,7815,10941,17193,18235,28655,40117,54705,85965,120351]⟩)))
      (.node 604065
       (.leaf ⟨604065,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,523,1155,1569,2615,3661,5753,7845,10983,17259,18305,28765,40271,54915,86295,120813]⟩)
       (.node 604695
        (.leaf ⟨604695,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,443,455,1329,1365,2215,3101,5759,6645,9303,15505,17277,28795,40313,46515,86385,120939]⟩)
        (.leaf ⟨605535,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,73,79,105,219],[237,365,395,511,553,1095,1185,1533,1659,2555,2765,5767,7665,8295,17301,28835,40369,86505,121107,201845]⟩))))
     (.node 619395
      (.node 612885
       (.leaf ⟨612885,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,449,455,1347,1365,2245,3143,5837,6735,9429,15715,17511,29185,40859,47145,87555,122577]⟩)
       (.node 618765
        (.leaf ⟨618765,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,71,83,105,213],[249,355,415,497,581,1065,1245,1491,1743,2485,2905,5893,7455,8715,17679,29465,41251,88395,123753,206255]⟩)
        (.leaf ⟨619395,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,347,357,595,1041,1735,1785,2429,5205,5899,7287,12145,17697,29495,36435,41293,88485,123879]⟩)))
      (.node 621285
       (.leaf ⟨621285,30,17072193,[],[1,3,5,7,15,21,35,61,97],[105,183,291,305,427,485,679,915,1281,1455,2037,2135,3395,5917,6405,10185,17751,29585,41419,88755,124257,207095]⟩)
       (.node 622965
        (.leaf ⟨622965,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,349,357,595,1047,1745,1785,2443,5235,5933,7329,12215,17799,29665,36645,41531,88995,124593]⟩)
        (.leaf ⟨623805,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,455,457,1365,1371,2285,3199,5941,6855,9597,15995,17823,29705,41587,47985,89115,124761]⟩)))))
    (.node 631785
     (.node 626115
      (.node 624855
       (.leaf ⟨624855,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,541,1155,1623,2705,3787,5951,8115,11361,17853,18935,29755,41657,56805,89265,124971]⟩)
       (.node 625695
        (.leaf ⟨625695,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,59,101,105,177],[295,303,413,505,707,885,1239,1515,2065,2121,3535,5959,6195,10605,17877,29795,41713,89385,125139,208565]⟩)
        (.leaf ⟨626115,30,17072193,[],[1,3,5,7,15,21,35,67],[89,105,201,267,335,445,469,623,1005,1335,1407,1869,2345,3115,5963,7035,9345,17889,29815,41741,89445,125223,208705]⟩)))
      (.node 629265
       (.leaf ⟨629265,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,455,461,1365,1383,2305,3227,5993,6915,9681,16135,17979,29965,41951,48405,89895,125853]⟩)
       (.node 630105
        (.leaf ⟨630105,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,353,357,595,1059,1765,1785,2471,5295,6001,7413,12355,18003,30005,37065,42007,90015,126021]⟩)
        (.leaf ⟨631785,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,547,1155,1641,2735,3829,6017,8205,11487,18051,19145,30085,42119,57435,90255,126357]⟩))))
     (.node 637455
      (.node 631995
       (.leaf ⟨631995,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,455,463,1365,1389,2315,3241,6019,6945,9723,16205,18057,30095,42133,48615,90285,126399]⟩)
       (.node 636195
        (.leaf ⟨636195,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,73,83,105,219],[249,365,415,511,581,1095,1245,1533,1743,2555,2905,6059,7665,8715,18177,30295,42413,90885,127239,212065]⟩)
        (.leaf ⟨637455,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,455,467,1365,1401,2335,3269,6071,7005,9807,16345,18213,30355,42497,49035,91065,127491]⟩)))
      (.node 638085
       (.leaf ⟨638085,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,59,103,105,177],[295,309,413,515,721,885,1239,1545,2065,2163,3605,6077,6195,10815,18231,30385,42539,91155,127617,212695]⟩)
       (.node 640815
        (.leaf ⟨640815,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,359,595,1077,1785,1795,2513,5385,6103,7539,12565,18309,30515,37695,42721,91545,128163]⟩)
        (.leaf ⟨643335,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,557,1155,1671,2785,3899,6127,8355,11697,18381,19495,30635,42889,58485,91905,128667]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves528Ok : leaves528.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves576 : Lookup :=
  .node 710535
   (.node 677985
    (.node 659505
     (.node 653835
      (.node 646905
       (.leaf ⟨646905,30,17072193,[],[1,3,5,7,15,21,35,61,101],[105,183,303,305,427,505,707,915,1281,1515,2121,2135,3535,6161,6405,10605,18483,30805,43127,92415,129381,215635]⟩)
       (.node 650265
        (.leaf ⟨650265,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,563,1155,1689,2815,3941,6193,8445,11823,18579,19705,30965,43351,59115,92895,130053]⟩)
        (.leaf ⟨653835,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,455,479,1365,1437,2395,3353,6227,7185,10059,16765,18681,31135,43589,50295,93405,130767]⟩)))
      (.node 655095
       (.leaf ⟨655095,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,367,595,1101,1785,1835,2569,5505,6239,7707,12845,18717,31195,38535,43673,93585,131019]⟩)
       (.node 657195
        (.leaf ⟨657195,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,569,1155,1707,2845,3983,6259,8535,11949,18777,19915,31295,43813,59745,93885,131439]⟩)
        (.leaf ⟨659505,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,571,1155,1713,2855,3997,6281,8565,11991,18843,19985,31405,43967,59955,94215,131901]⟩))))
     (.node 665805
      (.node 663495
       (.leaf ⟨663495,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,71,89,105,213],[267,355,445,497,623,1065,1335,1491,1869,2485,3115,6319,7455,9345,18957,31595,44233,94785,132699,221165]⟩)
       (.node 664755
        (.leaf ⟨664755,3,1,[],[1,3,5,7,13],[15,21,35,39,65,91,105,195,273,455,487,1365,1461,2435,3409,6331,7305,10227,17045,18993,31655,44317,51135,94965,132951]⟩)
        (.leaf ⟨665805,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,373,595,1119,1785,1865,2611,5595,6341,7833,13055,19023,31705,39165,44387,95115,133161]⟩)))
      (.node 666435
       (.leaf ⟨666435,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,577,1155,1731,2885,4039,6347,8655,12117,19041,20195,31735,44429,60585,95205,133287]⟩)
       (.node 676515
        (.leaf ⟨676515,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,379,595,1137,1785,1895,2653,5685,6443,7959,13265,19329,32215,39795,45101,96645,135303]⟩)
        (.leaf ⟨677985,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,587,1155,1761,2935,4109,6457,8805,12327,19371,20545,32285,45199,61635,96855,135597]⟩)))))
    (.node 691845
     (.node 683655
      (.node 682185
       (.leaf ⟨682185,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,73,89,105,219],[267,365,445,511,623,1095,1335,1533,1869,2555,3115,6497,7665,9345,19491,32485,45479,97455,136437,227395]⟩)
       (.node 682395
        (.leaf ⟨682395,30,17072193,[],[1,3,5,7,15,21,35,67,97],[105,201,291,335,469,485,679,1005,1407,1455,2037,2345,3395,6499,7035,10185,19497,32495,45493,97485,136479,227465]⟩)
        (.leaf ⟨683655,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,383,595,1149,1785,1915,2681,5745,6511,8043,13405,19533,32555,40215,45577,97665,136731]⟩)))
      (.node 684915
       (.leaf ⟨684915,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,593,1155,1779,2965,4151,6523,8895,12453,19569,20755,32615,45661,62265,97845,136983]⟩)
       (.node 688485
        (.leaf ⟨688485,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,79,83,105,237],[249,395,415,553,581,1185,1245,1659,1743,2765,2905,6557,8295,8715,19671,32785,45899,98355,137697,229495]⟩)
        (.leaf ⟨691845,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,599,1155,1797,2995,4193,6589,8985,12579,19767,20965,32945,46123,62895,98835,138369]⟩))))
     (.node 701085
      (.node 694155
       (.leaf ⟨694155,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,601,1155,1803,3005,4207,6611,9015,12621,19833,21035,33055,46277,63105,99165,138831]⟩)
       (.node 694365
        (.leaf ⟨694365,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,389,595,1167,1785,1945,2723,5835,6613,8169,13615,19839,33065,40845,46291,99195,138873]⟩)
        (.leaf ⟨701085,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,607,1155,1821,3035,4249,6677,9105,12747,20031,21245,33385,46739,63735,100155,140217]⟩)))
      (.node 708015
       (.leaf ⟨708015,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,613,1155,1839,3065,4291,6743,9195,12873,20229,21455,33715,47201,64365,101145,141603]⟩)
       (.node 708645
        (.leaf ⟨708645,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,397,595,1191,1785,1985,2779,5955,6749,8337,13895,20247,33745,41685,47243,101235,141729]⟩)
        (.leaf ⟨710535,30,17072193,[],[1,3,5,7,15,21,35,67,101],[105,201,303,335,469,505,707,1005,1407,1515,2121,2345,3535,6767,7035,10605,20301,33835,47369,101505,142107,236845]⟩))))))
   (.node 747915
    (.node 730065
     (.node 715785
      (.node 712635
       (.leaf ⟨712635,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,617,1155,1851,3085,4319,6787,9255,12957,20361,21595,33935,47509,64785,101805,142527]⟩)
       (.node 714945
        (.leaf ⟨714945,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,619,1155,1857,3095,4333,6809,9285,12999,20427,21665,34045,47663,64995,102135,142989]⟩)
        (.leaf ⟨715785,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,401,595,1203,1785,2005,2807,6015,6817,8421,14035,20451,34085,42105,47719,102255,143157]⟩)))
      (.node 723135
       (.leaf ⟨723135,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,71,97,105,213],[291,355,485,497,679,1065,1455,1491,2037,2485,3395,6887,7455,10185,20661,34435,48209,103305,144627,241045]⟩)
       (.node 728805
        (.leaf ⟨728805,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,631,1155,1893,3155,4417,6941,9465,13251,20823,22085,34705,48587,66255,104115,145761]⟩)
        (.leaf ⟨730065,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,409,595,1227,1785,2045,2863,6135,6953,8589,14315,20859,34765,42945,48671,104295,146013]⟩))))
     (.node 742665
      (.node 738255
       (.leaf ⟨738255,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,79,89,105,237],[267,395,445,553,623,1185,1335,1659,1869,2765,3115,7031,8295,9345,21093,35155,49217,105465,147651,246085]⟩)
       (.node 740355
        (.leaf ⟨740355,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,641,1155,1923,3205,4487,7051,9615,13461,21153,22435,35255,49357,67305,105765,148071]⟩)
        (.leaf ⟨742665,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,643,1155,1929,3215,4501,7073,9645,13503,21219,22505,35365,49511,67515,106095,148533]⟩)))
      (.node 743505
       (.leaf ⟨743505,111,1303303273737511621153787599945793,[90],[1,3,5,7,15,21,35,73,97,105,219],[291,365,485,511,679,1095,1455,1533,2037,2555,3395,7081,7665,10185,21243,35405,49567,106215,148701,247835]⟩)
       (.node 747285
        (.leaf ⟨747285,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,647,1155,1941,3235,4529,7117,9705,13587,21351,22645,35585,49819,67935,106755,149457]⟩)
        (.leaf ⟨747915,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,419,595,1257,1785,2095,2933,6285,7123,8799,14665,21369,35615,43995,49861,106845,149583]⟩)))))
    (.node 772905
     (.node 761145
      (.node 751485
       (.leaf ⟨751485,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,421,595,1263,1785,2105,2947,6315,7157,8841,14735,21471,35785,44205,50099,107355,150297]⟩)
       (.node 754215
        (.leaf ⟨754215,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,653,1155,1959,3265,4571,7183,9795,13713,21549,22855,35915,50281,68565,107745,150843]⟩)
        (.leaf ⟨761145,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,659,1155,1977,3295,4613,7249,9885,13839,21747,23065,36245,50743,69195,108735,152229]⟩)))
      (.node 763455
       (.leaf ⟨763455,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,661,1155,1983,3305,4627,7271,9915,13881,21813,23135,36355,50897,69405,109065,152691]⟩)
       (.node 769335
        (.leaf ⟨769335,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,431,595,1293,1785,2155,3017,6465,7327,9051,15085,21981,36635,45255,51289,109905,153867]⟩)
        (.leaf ⟨772905,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,433,595,1299,1785,2165,3031,6495,7361,9093,15155,22083,36805,45465,51527,110415,154581]⟩))))
     (.node 781935
      (.node 775635
       (.leaf ⟨775635,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,83,89,105,249],[267,415,445,581,623,1245,1335,1743,1869,2905,3115,7387,8715,9345,22161,36935,51709,110805,155127,258545]⟩)
       (.node 777315
        (.leaf ⟨777315,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,673,1155,2019,3365,4711,7403,10095,14133,22209,23555,37015,51821,70665,111045,155463]⟩)
        (.leaf ⟨781935,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,677,1155,2031,3385,4739,7447,10155,14217,22341,23695,37235,52129,71085,111705,156387]⟩)))
      (.node 783615
       (.leaf ⟨783615,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,439,595,1317,1785,2195,3073,6585,7463,9219,15365,22389,37315,46095,52241,111945,156723]⟩)
       (.node 788865
        (.leaf ⟨788865,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,683,1155,2049,3415,4781,7513,10245,14343,22539,23905,37565,52591,71715,112695,157773]⟩)
        (.leaf ⟨790755,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,443,595,1329,1785,2215,3101,6645,7531,9303,15505,22593,37655,46515,52717,112965,158151]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves576Ok : leaves576.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves624 : Lookup :=
  .node 955185
   (.node 858165
    (.node 818895
     (.node 804615
      (.node 798105
       (.leaf ⟨798105,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,691,1155,2073,3455,4837,7601,10365,14511,22803,24185,38005,53207,72555,114015,159621]⟩)
       (.node 801465
        (.leaf ⟨801465,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,449,595,1347,1785,2245,3143,6735,7633,9429,15715,22899,38165,47145,53431,114495,160293]⟩)
        (.leaf ⟨804615,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,79,97,105,237],[291,395,485,553,679,1185,1455,1659,2037,2765,3395,7663,8295,10185,22989,38315,53641,114945,160923,268205]⟩)))
      (.node 809655
       (.leaf ⟨809655,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,701,1155,2103,3505,4907,7711,10515,14721,23133,24535,38555,53977,73605,115665,161931]⟩)
       (.node 815745
        (.leaf ⟨815745,15,65,[],[1,3,5,7,15,17,21],[35,51,85,105,119,255,357,457,595,1371,1785,2285,3199,6855,7769,9597,15995,23307,38845,47985,54383,116535,163149]⟩)
        (.leaf ⟨818895,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,709,1155,2127,3545,4963,7799,10635,14889,23397,24815,38995,54593,74445,116985,163779]⟩))))
     (.node 845355
      (.node 830445
       (.leaf ⟨830445,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,719,1155,2157,3595,5033,7909,10785,15099,23727,25165,39545,55363,75495,118635,166089]⟩)
       (.node 839685
        (.leaf ⟨839685,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,727,1155,2181,3635,5089,7997,10905,15267,23991,25445,39985,55979,76335,119955,167937]⟩)
        (.leaf ⟨845355,111,1303304511677550906534062499070017,[],[1,3,5,7,15,21,35,83,97,105,249],[291,415,485,581,679,1245,1455,1743,2037,2905,3395,8051,8715,10185,24153,40255,56357,120765,169071,281785]⟩)))
      (.node 846615
       (.leaf ⟨846615,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,733,1155,2199,3665,5131,8063,10995,15393,24189,25655,40315,56441,76965,120945,169323]⟩)
       (.node 853545
        (.leaf ⟨853545,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,739,1155,2217,3695,5173,8129,11085,15519,24387,25865,40645,56903,77595,121935,170709]⟩)
        (.leaf ⟨858165,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,743,1155,2229,3715,5201,8173,11145,15603,24519,26005,40865,57211,78015,122595,171633]⟩)))))
    (.node 908985
     (.node 878955
      (.node 867405
       (.leaf ⟨867405,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,751,1155,2253,3755,5257,8261,11265,15771,24783,26285,41305,57827,78855,123915,173481]⟩)
       (.node 874335
        (.leaf ⟨874335,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,757,1155,2271,3785,5299,8327,11355,15897,24981,26495,41635,58289,79485,124905,174867]⟩)
        (.leaf ⟨878955,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,761,1155,2283,3805,5327,8371,11415,15981,25113,26635,41855,58597,79905,125565,175791]⟩)))
      (.node 888195
       (.leaf ⟨888195,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,769,1155,2307,3845,5383,8459,11535,16149,25377,26915,42295,59213,80745,126885,177639]⟩)
       (.node 892815
        (.leaf ⟨892815,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,773,1155,2319,3865,5411,8503,11595,16233,25509,27055,42515,59521,81165,127545,178563]⟩)
        (.leaf ⟨908985,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,787,1155,2361,3935,5509,8657,11805,16527,25971,27545,43285,60599,82635,129855,181797]⟩))))
     (.node 936705
      (.node 920535
       (.leaf ⟨920535,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,797,1155,2391,3985,5579,8767,11955,16737,26301,27895,43835,61369,83685,131505,184107]⟩)
       (.node 934395
        (.leaf ⟨934395,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,809,1155,2427,4045,5663,8899,12135,16989,26697,28315,44495,62293,84945,133485,186879]⟩)
        (.leaf ⟨936705,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,811,1155,2433,4055,5677,8921,12165,17031,26763,28385,44605,62447,85155,133815,187341]⟩)))
      (.node 948255
       (.leaf ⟨948255,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,821,1155,2463,4105,5747,9031,12315,17241,27093,28735,45155,63217,86205,135465,189651]⟩)
       (.node 950565
        (.leaf ⟨950565,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,823,1155,2469,4115,5761,9053,12345,17283,27159,28805,45265,63371,86415,135795,190113]⟩)
        (.leaf ⟨955185,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,827,1155,2481,4135,5789,9097,12405,17367,27291,28945,45485,63679,86835,136455,191037]⟩))))))
   (.node 1052205
    (.node 996765
     (.node 985215
      (.node 957495
       (.leaf ⟨957495,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,829,1155,2487,4145,5803,9119,12435,17409,27357,29015,45595,63833,87045,136785,191499]⟩)
       (.node 969045
        (.leaf ⟨969045,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,839,1155,2517,4195,5873,9229,12585,17619,27687,29365,46145,64603,88095,138435,193809]⟩)
        (.leaf ⟨985215,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,853,1155,2559,4265,5971,9383,12795,17913,28149,29855,46915,65681,89565,140745,197043]⟩)))
      (.node 989835
       (.leaf ⟨989835,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,857,1155,2571,4285,5999,9427,12855,17997,28281,29995,47135,65989,89985,141405,197967]⟩)
       (.node 992145
        (.leaf ⟨992145,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,859,1155,2577,4295,6013,9449,12885,18039,28347,30065,47245,66143,90195,141735,198429]⟩)
        (.leaf ⟨996765,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,863,1155,2589,4315,6041,9493,12945,18123,28479,30205,47465,66451,90615,142395,199353]⟩))))
     (.node 1019865
      (.node 1012935
       (.leaf ⟨1012935,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,877,1155,2631,4385,6139,9647,13155,18417,28941,30695,48235,67529,92085,144705,202587]⟩)
       (.node 1017555
        (.leaf ⟨1017555,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,881,1155,2643,4405,6167,9691,13215,18501,29073,30835,48455,67837,92505,145365,203511]⟩)
        (.leaf ⟨1019865,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,883,1155,2649,4415,6181,9713,13245,18543,29139,30905,48565,67991,92715,145695,203973]⟩)))
      (.node 1024485
       (.leaf ⟨1024485,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,887,1155,2661,4435,6209,9757,13305,18627,29271,31045,48785,68299,93135,146355,204897]⟩)
       (.node 1047585
        (.leaf ⟨1047585,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,907,1155,2721,4535,6349,9977,13605,19047,29931,31745,49885,69839,95235,149655,209517]⟩)
        (.leaf ⟨1052205,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,911,1155,2733,4555,6377,10021,13665,19131,30063,31885,50105,70147,95655,150315,210441]⟩)))))
    (.node 1100715
     (.node 1082235
      (.node 1061445
       (.leaf ⟨1061445,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,919,1155,2757,4595,6433,10109,13785,19299,30327,32165,50545,70763,96495,151635,212289]⟩)
       (.node 1072995
        (.leaf ⟨1072995,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,929,1155,2787,4645,6503,10219,13935,19509,30657,32515,51095,71533,97545,153285,214599]⟩)
        (.leaf ⟨1082235,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,937,1155,2811,4685,6559,10307,14055,19677,30921,32795,51535,72149,98385,154605,216447]⟩)))
      (.node 1086855
       (.leaf ⟨1086855,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,941,1155,2823,4705,6587,10351,14115,19761,31053,32935,51755,72457,98805,155265,217371]⟩)
       (.node 1093785
        (.leaf ⟨1093785,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,947,1155,2841,4735,6629,10417,14205,19887,31251,33145,52085,72919,99435,156255,218757]⟩)
        (.leaf ⟨1100715,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,953,1155,2859,4765,6671,10483,14295,20013,31449,33355,52415,73381,100065,157245,220143]⟩))))
     (.node 1128435
      (.node 1116885
       (.leaf ⟨1116885,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,967,1155,2901,4835,6769,10637,14505,20307,31911,33845,53185,74459,101535,159555,223377]⟩)
       (.node 1121505
        (.leaf ⟨1121505,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,971,1155,2913,4855,6797,10681,14565,20391,32043,33985,53405,74767,101955,160215,224301]⟩)
        (.leaf ⟨1128435,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,977,1155,2931,4885,6839,10747,14655,20517,32241,34195,53735,75229,102585,161205,225687]⟩)))
      (.node 1135365
       (.leaf ⟨1135365,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,983,1155,2949,4915,6881,10813,14745,20643,32439,34405,54065,75691,103215,162195,227073]⟩)
       (.node 1144605
        (.leaf ⟨1144605,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,991,1155,2973,4955,6937,10901,14865,20811,32703,34685,54505,76307,104055,163515,228921]⟩)
        (.leaf ⟨1151535,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,997,1155,2991,4985,6979,10967,14955,20937,32901,34895,54835,76769,104685,164505,230307]⟩))))))
set_option maxHeartbeats 20000000 in
private theorem leaves624Ok : leaves624.ok = true := by decide +kernel

set_option maxHeartbeats 16000000 in
private def leaves672 : Lookup :=
  .node 1225455
   (.node 1190805
    (.node 1170015
     (.node 1165395
      (.leaf ⟨1165395,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1009,1155,3027,5045,7063,11099,15135,21189,33297,35315,55495,77693,105945,166485,233079]⟩)
      (.leaf ⟨1170015,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1013,1155,3039,5065,7091,11143,15195,21273,33429,35455,55715,78001,106365,167145,234003]⟩))
     (.node 1176945
      (.leaf ⟨1176945,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1019,1155,3057,5095,7133,11209,15285,21399,33627,35665,56045,78463,106995,168135,235389]⟩)
      (.node 1179255
       (.leaf ⟨1179255,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1021,1155,3063,5105,7147,11231,15315,21441,33693,35735,56155,78617,107205,168465,235851]⟩)
       (.leaf ⟨1190805,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1031,1155,3093,5155,7217,11341,15465,21651,34023,36085,56705,79387,108255,170115,238161]⟩))))
    (.node 1200045
     (.node 1193115
      (.leaf ⟨1193115,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1033,1155,3099,5165,7231,11363,15495,21693,34089,36155,56815,79541,108465,170445,238623]⟩)
      (.leaf ⟨1200045,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1039,1155,3117,5195,7273,11429,15585,21819,34287,36365,57145,80003,109095,171435,240009]⟩))
     (.node 1211595
      (.leaf ⟨1211595,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1049,1155,3147,5245,7343,11539,15735,22029,34617,36715,57695,80773,110145,173085,242319]⟩)
      (.node 1213905
       (.leaf ⟨1213905,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1051,1155,3153,5255,7357,11561,15765,22071,34683,36785,57805,80927,110355,173415,242781]⟩)
       (.leaf ⟨1225455,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1061,1155,3183,5305,7427,11671,15915,22281,35013,37135,58355,81697,111405,175065,245091]⟩)))))
   (.node 1262415
    (.node 1234695
     (.node 1227765
      (.leaf ⟨1227765,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1063,1155,3189,5315,7441,11693,15945,22323,35079,37205,58465,81851,111615,175395,245553]⟩)
      (.leaf ⟨1234695,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1069,1155,3207,5345,7483,11759,16035,22449,35277,37415,58795,82313,112245,176385,246939]⟩))
     (.node 1255485
      (.leaf ⟨1255485,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1087,1155,3261,5435,7609,11957,16305,22827,35871,38045,59785,83699,114135,179355,251097]⟩)
      (.node 1260105
       (.leaf ⟨1260105,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1091,1155,3273,5455,7637,12001,16365,22911,36003,38185,60005,84007,114555,180015,252021]⟩)
       (.leaf ⟨1262415,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1093,1155,3279,5465,7651,12023,16395,22953,36069,38255,60115,84161,114765,180345,252483]⟩))))
    (.node 1280895
     (.node 1267035
      (.leaf ⟨1267035,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1097,1155,3291,5485,7679,12067,16455,23037,36201,38395,60335,84469,115185,181005,253407]⟩)
      (.node 1273965
       (.leaf ⟨1273965,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1103,1155,3309,5515,7721,12133,16545,23163,36399,38605,60665,84931,115815,181995,254793]⟩)
       (.leaf ⟨1280895,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1109,1155,3327,5545,7763,12199,16635,23289,36597,38815,60995,85393,116445,182985,256179]⟩)))
     (.node 1290135
      (.leaf ⟨1290135,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1117,1155,3351,5585,7819,12287,16755,23457,36861,39095,61435,86009,117285,184305,258027]⟩)
      (.node 1297065
       (.leaf ⟨1297065,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1123,1155,3369,5615,7861,12353,16845,23583,37059,39305,61765,86471,117915,185295,259413]⟩)
       (.leaf ⟨1303995,3,1,[],[1,3,5,7,11],[15,21,33,35,55,77,105,165,231,385,1129,1155,3387,5645,7903,12419,16935,23709,37257,39515,62095,86933,118545,186285,260799]⟩)))))
set_option maxHeartbeats 20000000 in
private theorem leaves672Ok : leaves672.ok = true := by decide +kernel

private def table : Lookup :=
  .node 328755
   (.node 183885
    (.node 108885
     (leaves0)
     (.node 147315
      (leaves48)
      (leaves96)))
    (.node 248745
     (.node 216645
      (leaves144)
      (leaves192))
     (.node 290895
      (leaves240)
      (leaves288))))
   (.node 547365
    (.node 426615
     (.node 376635
      (leaves336)
      (leaves384))
     (.node 481845
      (leaves432)
      (leaves480)))
    (.node 790755
     (.node 643335
      (leaves528)
      (leaves576))
     (.node 1151535
      (leaves624)
      (leaves672))))
private theorem tableOk : table.ok = true := by
  simp only [table,Lookup.ok,leaves0Ok,leaves48Ok,leaves96Ok,leaves144Ok,leaves192Ok,leaves240Ok,leaves288Ok,leaves336Ok,leaves384Ok,leaves432Ok,leaves480Ok,leaves528Ok,leaves576Ok,leaves624Ok,leaves672Ok,Bool.and_true]


private def third (k p r t : ℕ) (ps : List ℕ) (n s : ℕ) :=
  let d := 15*p*r*t
  let x := table.find d
  branch (k+1) ps n s ||
    (decide (k = 2 ∧ 1151 ≤ t) && big t ps n s) ||
    (decide (x.d = d ∧ p ≤ 40) && guardSteps x.c (k+1) ps n s && sieve x.gaps (k+1) ps n s)

private def allRuns (k : ℕ) : Bool :=
  walk (k+4) (fun p ps a b => walk (k+3) (fun r rs x y =>
    walk (k+2) (third k p r) x y rs) a b ps) 15 24 deck

private theorem active_seed {p r t c M z : ℕ} (pl : 7 ≤ p) (rl : 7 ≤ r) (tl : 7 ≤ t)
    (pp : p.Prime) (rp : r.Prime) (tp : t.Prime) (e f g : ℕ) (hole : ¬ holes c M z)
    (h : Good c M (15*p*r*t)) (lo : 36000 ≤ 15*p*r*t) (hc : c = 3 ∨ c = 15 ∨ c = 30 ∨ c = 111)
    (ph : p ≤ 40) (marks : landmarks c M) :
    Active c M (15*p^(e+1)*r^(f+1)*t^(g+1)) z := by
  have ent : Active c M (15*p*r*t) z :=
    ⟨h,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _,lo,hc,
      ⟨15*p,by omega,by omega,dvd_mul_of_dvd_left (dvd_mul_right ..) _⟩,marks,hole⟩
  have rp' := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 15 pl)
  have v := ent.mul pp (by rcases hc with rfl | rfl | rfl | rfl <;> omega) e
  have h1 := Nat.le_mul_of_pos_right (15*p*r*t) (pow_pos pp.pos e)
  have rt := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 15 (Nat.mul_le_mul pl rl))
  have rr := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 15 (Nat.mul_le_mul pl tl))
  rw [←mul_assoc,←mul_assoc] at rt rr
  rw [mul_right_comm (15*p) t r] at rr
  have v := v.mul rp (by rcases hc with rfl | rfl | rfl | rfl <;> omega) f
  have h2 := Nat.le_mul_of_pos_right (15*p*r*t*p^e) (pow_pos rp.pos f)
  have v := v.mul tp (by rcases hc with rfl | rfl | rfl | rfl <;> omega) g
  rw [show 15*p^(e+1)*r^(f+1)*t^(g+1) = 15*p*r*t*p^e*r^f*t^g by
    rw [pow_succ,pow_succ r,pow_succ t];ring]
  exact v

set_option maxHeartbeats 1800000 in
private theorem Tail.start_sound {N S k : ℕ} (T : Tail N S (k+4) 7 15 24)
    (sz : N < 10^21) (ab : 2*N < S) (np : 0 < N) (mod : (S-2*N)%12 = 6)
    (od : ordered deck = true) (ok : allRuns k = true) : False := by
  unfold allRuns at ok
  change Tail N S (k+4) (first deck) 15 24 at T
  apply walk_sound T od sz ab ok
  intro p e ps pp pl ord _ rest test
  change 7 ≤ p at pl
  apply walk_sound rest ord sz ab test
  intro r f qs rp rl orq _ nextT go
  have rl' := (ordered_next ord).1.trans rl
  apply walk_sound nextT orq sz ab go
  intro t g ts tp tl ort _ endT test
  have tl' := (ordered_next orq).1.trans tl
  unfold third at test
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases test with ((bad | ⟨⟨rfl,hi⟩,large⟩) | ⟨⟨⟨eq,ph⟩,guardOk⟩,sieveOk⟩)
  · exact endT.finish ort sz ab bad
  · unfold big at large
    apply walk_sound endT ort sz ab large
    intro u i us up _ ou _ nextT go
    apply walk_sound nextT ou sz ab go
    intro v j vs vp _ _ _ lastT accept
    exact lastT.high sz tp up vp hi accept
  · generalize he : table.find (15*p*r*t) = x at eq guardOk sieveOk
    have valid : x.ok := by rw [←he]; exact Lookup.valid tableOk _
    rcases x with ⟨d,c,M,gaps,L,R⟩
    change d = 15*p*r*t at eq
    subst d
    obtain ⟨lo,hc,marks,exc,cert⟩ := valid
    change 36000 ≤ 15*p*r*t at lo
    change c = 3 ∨ c = 15 ∨ c = 30 ∨ c = 111 at hc
    by_cases h : holes c M (S-2*N)
    · have m := exc _ (List.mem_range.mpr h.1) mod h
      exact endT.sieve_sound ort sz ab (by omega : S = 2*N+(S-2*N)) np m
        (h.1.trans_le (by omega)) sieveOk
    have base := good_of_cert (L:=L) (R:=R) (by omega : 0 < c) (by omega : 0 < 15*p*r*t) (M:=M) cert
    exact endT.guard ort sz ab (active_seed pl rl' tl' pp rp tp e f g h base lo hc ph marks) guardOk

private def total (n : ℕ) := ∑ x ∈ n.divisors, x

private theorem of_prefix {b q j : ℕ} (pr : q.Prime) (oq : q % 2 = 1)
    (de : total b < 2*b) (val : q = 2*b/(2*b-total b)) (cp : b.Coprime q)
    (bar : ¬Blocked b q (total (b*q^(j+2))-2*(b*q^(j+2))))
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
    (bar : ¬Blocked b q (total (b*q^(j+2))-2*(b*q^(j+2)))) (bp : 0 < b) (three : 3 ∣ b)
    (five : 5 ∣ b) (ht : b.factorization 3 ≤ 1)
    (lower : ∀ p ∈ b.primeFactors, p ≠ 3 → p ≠ 5 → 7 ≤ p)
    (e5 : b.factorization 5 = 1) (upper : ∀ p ∈ b.primeFactors, p < q)
    (many : 5 < (b*q^(j+2)).primeFactors.card) :
    ∃ k, Tail (b*q^(j+2)) (total (b*q^(j+2))) (k+4) 7 15 24 := by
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
  have v15 : total 15 = 24 := by unfold total; decide +kernel
  change Tail _ _ _ _ 15 (total 15) at T
  rw [v15] at T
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
    (T : Tail N S (k+4) 7 15 24) (sz : N < 10^21) (ab : 2*N < S)
    (np : 0 < N) (odd : Odd N) (accepted : ∀ i ∈ List.range 19, allRuns i = true) : False := by
  have bound : k < 19 := by
    by_contra! h
    have impossible := (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_right
      (by decide : 0 < 7) (by omega : 24 ≤ k+4+1))).trans T.weight
    exact not_le.mpr sz ((by decide : 10^21 ≤ 15*7^24).trans impossible)
  have mod : (S-2*N)%12 = 6 := by
    obtain ⟨x,hx⟩ := T.divides.2
    obtain ⟨t,ht⟩ := odd
    obtain ⟨a,ha⟩ := T.divides.1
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


private theorem gap21 {b c M : ℕ} (hb : 36000 ≤ b) (g : Good c M b)
    (m : landmarks c M) (hc : c ≤ 111)
    (cov : ∀ t : ℤ, c ≤ t → t ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - c → Witness b t) :
    ∀ j : ℤ, 0 ≤ j → j < (∑ d ∈ b.properDivisors, (d : ℤ)) →
      ∃ i : ℤ, Witness b i ∧ j-21 < i ∧ i ≤ j := by
  have wit : ∀ y ∈ ([0,15,24,37,57,76,97,110] : List ℕ), Witness b y := by
    intro y mem
    have small : y ≤ 110 := by simp at mem; omega
    obtain ⟨V,hV,v⟩ := g y (by omega) (m _ mem)
    refine ⟨V,?_,by rw [← Nat.cast_sum,v]⟩
    intro x h
    have a : x ≤ ∑ i ∈ V, i := single_le_sum (fun i _ => Nat.zero_le i) h
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hV h)).1,by omega⟩
  let P := ∑ d ∈ b.properDivisors, (d : ℤ)
  intro j hj lt
  change j < P at lt
  by_cases left : j < c
  · by_cases h0 : j < 15
    · exact ⟨_,wit 0 (by decide),by omega,by omega⟩
    by_cases h1 : j < 24
    · exact ⟨_,wit 15 (by decide),by omega,by omega⟩
    by_cases h2 : j < 37
    · exact ⟨_,wit 24 (by decide),by omega,by omega⟩
    by_cases h3 : j < 57
    · exact ⟨_,wit 37 (by decide),by omega,by omega⟩
    by_cases h4 : j < 76
    · exact ⟨_,wit 57 (by decide),by omega,by omega⟩
    by_cases h5 : j < 97
    · exact ⟨_,wit 76 (by decide),by omega,by omega⟩
    by_cases h6 : j < 110
    · exact ⟨_,wit 97 (by decide),by omega,by omega⟩
    exact ⟨_,wit 110 (by decide),by omega,by omega⟩
  by_cases mid : j ≤ P-c
  · exact ⟨j,cov _ (by omega) mid,by omega,le_rfl⟩
  have lift : ∀ y, Witness b y → P-j ≤ y → y < P-j+21 →
      ∃ i : ℤ, Witness b i ∧ j-21 < i ∧ i ≤ j := by
    intro y w h1 h2
    exact ⟨P-y,symm_sum _ _ w,by omega,by omega⟩
  by_cases h0 : P-j ≤ 15
  · exact lift _ (wit 15 (by decide)) h0 (by omega)
  by_cases h1 : P-j ≤ 24
  · exact lift _ (wit 24 (by decide)) h1 (by omega)
  by_cases h2 : P-j ≤ 37
  · exact lift _ (wit 37 (by decide)) h2 (by omega)
  by_cases h3 : P-j ≤ 57
  · exact lift _ (wit 57 (by decide)) h3 (by omega)
  by_cases h4 : P-j ≤ 76
  · exact lift _ (wit 76 (by decide)) h4 (by omega)
  by_cases h5 : P-j ≤ 97
  · exact lift _ (wit 97 (by decide)) h5 (by omega)
  exact lift _ (wit 110 (by decide)) (by omega) (by omega)

private theorem shifted {b q j d z : ℕ} (bp : 0 < b) (pr : q.Prime) (cp : b.Coprime q)
    (div : d ∣ b) (le : d*q ≤ z) (a : Reach b (z-d*q)) :
    ∃ s ⊆ (b*q^(j+2)).properDivisors.filter (fun i : ℕ => (i : ℤ) ≤ z), (∑ i ∈ s, (i : ℤ)) = z := by
  obtain ⟨V,hV,v⟩ := a
  have no : d*q ∉ V := by
    intro m
    exact pr.coprime_iff_not_dvd.mp cp.symm ((dvd_mul_left q d).trans (Nat.mem_divisors.mp (hV m)).1)
  have eq : ∑ i ∈ insert (d*q) V, i = z := by rw [Finset.sum_insert no,v];omega
  have lt : b*q < b*q^(j+2) := Nat.mul_lt_mul_of_pos_left
    (by simpa using (Nat.pow_lt_pow_right pr.one_lt (show 1 < j+2 by omega))) bp
  refine ⟨insert (d*q) V,?_,by rw [← Nat.cast_sum,eq]⟩
  intro i m
  have l : i ≤ ∑ x ∈ insert (d*q) V, x := single_le_sum (fun x _ => Nat.zero_le x) m
  refine Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ?_,by omega⟩
  rcases Finset.mem_insert.mp m with rfl | h
  · exact ⟨Nat.mul_dvd_mul div (dvd_pow_self _ (by omega)),(Nat.mul_le_mul_right _ (Nat.le_of_dvd bp div)).trans_lt lt⟩
  · have dv := (Nat.mem_divisors.mp (hV h)).1
    exact ⟨dvd_mul_of_dvd_left dv _, ((Nat.le_of_dvd bp dv).trans (Nat.le_mul_of_pos_right _ pr.pos)).trans_lt lt⟩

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

end OMA.RepeatedFifteen

set_option maxHeartbeats 1400000 in
open OMA.RepeatedFifteen ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have e5 : b.factorization 5 = 1 := by
    have le := (by decide : Nat.Prime 5).factorization_pos_of_dvd bp.ne' hf
    omega
  by_contra no
  have bar : ¬ Blocked b q z := by
    rintro ((⟨V,hV,ev⟩ | ⟨d,dv,le,sub⟩) | ⟨c,M,g,div,size,hc,_,marks,ok⟩)
    · exact noSum ⟨V,hV,by rw [← Nat.cast_sum,ev,ee]⟩
    · exact no (ee ▸ shifted (j:=j) bp pr cp dv le sub)
    have lowP : 3*(b:ℤ) ≤ 5*P := lowerP bp div
    have ceil : c ≤ 111 := by omega
    have cov := g.all bp (show P < b by omega)
    have bound := (cert c 21 (by omega) (by decide) (by omega) cov (gap21 size g marks ceil cov)).1
    obtain ⟨V,hV,ev⟩ := g z (by omega) ok
    exact noSum ⟨V,hV,by rw [← Nat.cast_sum,ev,ee]⟩
  obtain ⟨k,T⟩ := build (j := j) pr (by omega) defb v cp bar bp three hf ht low e5 top many
  exact starts T sz abundant (Nat.mul_pos bp (pow_pos pr.pos _)) odd accepted
