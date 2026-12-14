import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- For the six remaining primes after 3,5,13,19 in Fang's search
(arXiv:2207.12906), two branches remain after applying the supplied cases.
First consider initial 29.
Now 30 = 1+29. Extend the interval 31..215 of the ten smallest divisor
weights by the other proper divisors of B=3·5·13·19·29, then their
multiples by x*y. Correct small residues by at most three shifts. -/
namespace OMA.SixTail
open Finset

/-- All sums in the interval from 31 to `n - 31` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 31 ≤ z → z + 31 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 61 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 31 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 62 ≤ m) (hp : 0 < p) (hw : 31 * p + 62 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-31) * p) := by
  intro z lo hi
  by_cases hz : z + 31 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-31)/p) (m-31)
  have yl : 31 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 31 := min_le_right _ _
  have ylo : y * p ≤ z - 31 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 31 ≤ n := by
    unfold y
    rcases le_total ((z-31)/p) (m-31) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-31) hp
      omega
    · rw [min_eq_right h]
      omega
  obtain ⟨T, ht, et⟩ := ha (z - y*p) (by omega) yhi
  obtain ⟨U, hu, eu⟩ := hb y yl (by omega)
  refine ⟨T ∪ U.image (· * p), union_subset_union ht (image_mono _ hu), ?_⟩
  rw [sum_union (dis.mono ht (image_mono _ hu)), sum_image, et]
  · rw [← sum_mul, eu]
    omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp e

private def possible : List ℕ → ℕ → Bool
  | [], z => z == 0
  | d :: L, z => possible L z || (decide (d ≤ z) && possible L (z-d))

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, beq_iff_eq] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 61 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) :
    Covers (A ∪ L.toFinset) (n + L.sum) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step := base.adjoin (dis d (by simp)) ok.1
    have hdis : ∀ a ∈ L, a ∉ insert d A := by
      intro a ha ha'
      rcases mem_insert.mp ha' with rfl | h
      · exact hd ha
      · exact dis a (List.mem_cons_of_mem _ ha) h
    simpa [add_assoc] using ih step hn hdis ok.2

/-- Bounded merge for the closed kernel calculation. Only the resulting
    divisor certificate matters, so no sorting theorem is needed. -/
private def mergeDivs : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeDivs n xs (y :: ys)
      else y :: mergeDivs n (x :: xs) ys

private def withPrime (ds : List ℕ) (p : ℕ) : List ℕ :=
  mergeDivs (2 * ds.length) ds (ds.map (· * p))

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_scaled {A : Finset ℕ} {a p M : ℕ} (ha : ∀ x ∈ A, x ∣ a) (hm : M ∣ a) :
    ∀ x ∈ A ∪ M.properDivisors.image (· * p), x ∣ a*p := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (ha x h).trans (dvd_mul_right _ _)
  obtain ⟨d, hd, rfl⟩ := mem_image.mp h
  exact mul_dvd_mul_right (((Nat.mem_properDivisors.mp hd).1).trans hm) _

-- Stop extending as soon as the next coin might be divisible by k.
private def wide (width : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + width ≤ n) && wide width (n+d) L

private theorem stop_before {width : ℕ} (hwid : 61 ≤ width) {A : Finset ℕ} {L : List ℕ} {k n : ℕ}
    (h : Covers A n) (low : ∀ d ∈ A, d < k) (hl : L.Nodup)
    (hd : ∀ d ∈ L, d ∉ A) (hw : wide width n L) (hk : k + width ≤ n + L.sum) :
    ∃ F ⊆ A ∪ L.toFinset, (∀ d ∈ F, d < k) ∧ Covers F (k+width) := by
  induction L generalizing A n with
  | nil => exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (hi.trans (by simpa using hk))⟩
  | cons d L ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hl
    simp only [wide, Bool.and_eq_true, decide_eq_true_eq] at hw
    by_cases he : d < k
    · have step := h.adjoin (hd d (by simp)) (by omega)
      have nd : ∀ x ∈ insert d A, x < k := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact he
        · exact low x hx
      have ds : ∀ x ∈ L, x ∉ insert d A := by
        intro x hx hm
        rcases mem_insert.mp hm with rfl|h
        · exact h1 hx
        · exact hd x (List.mem_cons_of_mem _ hx) h
      simpa [add_assoc] using ih step nd h2 ds hw.2 (by simpa [add_assoc] using hk)
    exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (by omega)⟩

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- A geometric sum is at most h/(h-1) times its largest term for p ≥ h.
private theorem geometric {p h : ℕ} (lo : 1 ≤ h) (hp : h ≤ p) (e : ℕ) :
    (h-1) * geom p e ≤ h * p^e := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom, mul_add]
    have t : h * p^e ≤ p^(e+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hp
    have eq : h * p^(e+1) = p^(e+1) + (h-1)*p^(e+1) := by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ lo)]
    rw [eq]; exact Nat.add_le_add_right (ih.trans t) _

private theorem ratio {a b m n c d u v : ℕ} (h : a*m ≤ b*n) (k : c*u ≤ d*v) :
    (a*c)*(m*u) ≤ (b*d)*(n*v) := by
  rw [mul_mul_mul_comm a c m u, mul_mul_mul_comm b d n v]
  exact Nat.mul_le_mul h k

private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

namespace Prime29

private def seed : List ℕ := [1, 3, 5, 13, 15, 19, 29, 39, 57, 65]

private theorem seed_cover : Covers seed.toFinset 246 := by
  have cert : (List.range 185).all (fun i => possible seed (i+31)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-31) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

/-- Start with 1 and merge each successive prime multiple into the list.
    Omit the eight seed divisors and the product itself. The certificate
    below checks membership and the interval bounds directly. -/
private def extra (P : List ℕ) : List ℕ := ((P.foldl withPrime [1]).filter (fun d => decide (83 < d))).dropLast

private theorem cover_checked {P : List ℕ} {M n : ℕ}
    (chain : (seed ++ extra P).IsChain (· < ·))
    (divs : (seed ++ extra P).all (fun d => decide (d ∣ M ∧ d < M)) = true)
    (grow : growth 246 (extra P) = true) (hs : n ≤ 246 + (extra P).sum) :
    Covers M.properDivisors n := by
  have hn : (seed ++ extra P).Nodup := (List.isChain_iff_pairwise.mp chain).imp LT.lt.ne
  obtain ⟨_, hne, dis⟩ := List.nodup_append.mp hn
  have hdis : ∀ d ∈ extra P, d ∉ seed.toFinset := fun d hd h =>
    dis d (List.mem_toFinset.mp h) d hd rfl
  have h := extend_list seed_cover hne hdis grow
  intro z hz hz'
  refine (h.mono ?_) z hz (hz'.trans hs)
  intro d hd
  rw [← List.toFinset_append] at hd
  exact Nat.mem_properDivisors.mpr (of_decide_eq_true (List.all_eq_true.mp divs d (List.mem_toFinset.mp hd)))


private abbrev B : ℕ := 107445
private def base (x y r : ℕ) := B * x * y * r
private def scaleBound (x y : ℕ) := 90000 * x * y
private def Pair (x y : ℕ) :=
  x.Prime ∧ y.Prime ∧ 31 ≤ x ∧ x < 94 ∧ x < y ∧ 37 ≤ y ∧ y < 190

private def Path (x y r : ℕ) := Pair x y ∧ 41 ≤ r ∧ r < 21001 ∧ y < r ∧ r.Prime

private theorem pair_data {x y : ℕ} (h : Pair x y) :
    31 ≤ x ∧ x < y ∧ 0 < B*x*y ∧ 103000000 ≤ scaleBound x y := by
  obtain ⟨_,_,xl,_,xy,yl,_⟩ := h
  exact ⟨xl,xy,by unfold B; have := yl; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega),
    (by decide : 103000000 ≤ 90000*31*37).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ xl) yl)⟩

private theorem path_data {x y r : ℕ} (h : Path x y r) :
    Pair x y ∧ 41 ≤ r ∧ r ≤ 21000 ∧ y < r ∧ 5050000000 ≤ base x y r ∧
    4200000000 ≤ scaleBound x y * r ∧ 9*base x y r ≤ 13*(scaleBound x y*r-31) := by
  obtain ⟨pair,rl,ru,lt,_⟩ := h
  have xl := pair.2.2.1
  have yl := pair.2.2.2.2.2.1
  have low := Nat.mul_le_mul (Nat.mul_le_mul xl yl) rl
  refine ⟨pair,rl,by omega,lt,?_⟩
  unfold base B scaleBound
  rw [mul_assoc 107445, mul_assoc 107445, mul_assoc 90000, mul_assoc 90000]
  omega

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 31 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*29 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {x y r p : ℕ} (h : Path x y r)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base x y r).Coprime p := by
  obtain ⟨pair, _, _, ylt, _⟩ := path_data h
  obtain ⟨xl,xlt,_⟩ := pair_data pair
  have small : ∀ t : ℕ, 0 < t → t < p → Nat.Coprime t p := fun t pos lt =>
    (hp.coprime_iff_not_dvd.mpr (fun d => (not_le_of_gt lt) (Nat.le_of_dvd pos d))).symm
  exact (((coprime_B hp (by omega)).mul_left (small x (by omega) (by omega))).mul_left
    (small y (by omega) (by omega))).mul_left (small r (by omega) (by omega))

private theorem multiply_cover {a n p : ℕ} (h : Covers a.properDivisors (n+31))
    (hp : p.Prime) (hc : a.Coprime p) (hn : 31*p+31 ≤ n) :
    Covers (a*p).properDivisors (n*p+31) := by
  have hd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := h.scale h (by omega) hp.pos (by omega) (scaled_disjoint hd hp hc)
  rw [Nat.add_sub_cancel] at cov
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro d h'
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) d h', ?_⟩
  rcases mem_union.mp h' with h' | h'
  · exact (Nat.mem_properDivisors.mp h').2.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h'
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hb).2 hp.pos

private theorem first_cover {x y : ℕ} (h : Pair x y) :
    Covers (B*x*y).properDivisors (scaleBound x y + 31) := by
  obtain ⟨px,py,xl,xu,xy,yl,yu⟩ := h
  have start : Covers B.properDivisors (90000+31) := by
    apply cover_checked (P := [3,5,13,19,29])
    all_goals decide +kernel
  have first := multiply_cover start px (coprime_B px xl) (by omega)
  exact multiply_cover first py ((coprime_B py (by omega)).mul_left
    ((Nat.coprime_primes px py).mpr xy.ne)) (by omega)

private theorem prefix_cover {x y r : ℕ} (hr : r.Prime) (h : Path x y r) :
    Covers (base x y r).properDivisors (scaleBound x y*r) := by
  obtain ⟨pair,rl,ru,ylt,_⟩ := path_data h
  obtain ⟨xl,xlt,_,sl⟩ := pair_data pair
  have hc : (B*x*y).Coprime r := ((coprime_B hr (by omega)).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < x) d; omega)).symm).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < y) d; omega)).symm
  have hd : ∀ d ∈ (B*x*y).properDivisors, d ∣ B*x*y := fun _ h => (Nat.mem_properDivisors.mp h).1
  have init := first_cover pair
  have cov := init.scale init (by omega) hr.pos (by omega) (scaled_disjoint hd hr hc)
  rw [Nat.add_sub_cancel] at cov
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos
private theorem blocks {x y r p q : ℕ} (hr : r.Prime) (path : Path x y r)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (pu : p ≤ 450000) (hu : q ≤ 4650000000) :
    Covers (base x y r*p*q).properDivisors (2*base x y r*p + 31) := by
  let M := base x y r
  obtain ⟨_, _, _, _, ml, sl, bd⟩ := path_data path
  have mp : 0 < M := by unfold M; omega
  have hcov := prefix_cover hr path
  have cp := coprime_base path hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base path hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 9*(M*p) ≤ 13*((scaleBound x y*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p bd
  have bound' := Nat.mul_le_mul_left (scaleBound x y*r-31) hlt.le
  have ph := hp.pos
  have mp' := Nat.mul_pos mp ph
  have mass := Nat.mul_le_mul (show 4199999969 ≤ scaleBound x y*r-31 by omega) (by omega : 43 ≤ p)
  have h1 := hcov.scale hcov (by omega) hp.pos (by omega) (scaled_disjoint base_dvd hp cp)
  have left := extend_scaled (p := p) base_dvd (dvd_refl M)
  have h2 := h1.scale hcov (by omega) hq.pos (by omega) (scaled_disjoint left hq cq)
  have hltp : M < M*p := lt_mul_of_one_lt_right mp hp.one_lt
  have hltq : M*p < M*p*q := lt_mul_of_one_lt_right (Nat.mul_pos mp hp.pos) hq.one_lt
  have small : ∀ d ∈ M.properDivisors ∪ M.properDivisors.image (· * p), d < M*p := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact (Nat.mem_properDivisors.mp h).2.trans hltp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp ha).2 hp.pos
  have h3 := h2.adjoin (d := M*p) (by
    intro hm
    rcases mem_union.mp hm with h | h
    · exact (lt_irrefl _ (small _ h))
    obtain ⟨d, _, e⟩ := mem_image.mp h
    exact hq.coprime_iff_not_dvd.mp cq.symm ⟨d, by rw [mul_comm q d, e]⟩)
    (by omega)
  intro z lo hi
  change z + 31 ≤ 2*M*p + 31 at hi
  rw [mul_assoc 2 M p] at hi
  refine (h3.mono ?_) z lo (by omega)
  intro d h
  rcases mem_insert.mp h with rfl | h
  · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, hltq⟩
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled (M := M) left (dvd_mul_right _ _) d h, ?_⟩
  rcases mem_union.mp h with h | h
  · exact (small _ h).trans hltq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right ((Nat.mem_properDivisors.mp ha).2.trans hltp) hq.pos

private def coins : List ℕ := seed ++ extra [3,5,13,19,29]

private def steps : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d::L => decide (d ≤ n) && steps (n+d) L

private theorem wide_scaled {L : List ℕ} {n start f : ℕ}
    (hw : steps n L = true) (lo : n*f + 62 ≤ start) :
    wide 62 start (L.map (· * f)) = true := by
  induction L generalizing n start with
  | nil => rfl
  | cons a L ih =>
    simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [List.map_cons, wide, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by have := Nat.mul_le_mul_right f hw.1; omega, ih hw.2 (by rw [add_mul]; omega)⟩

private theorem wide_append {A C : List ℕ} {n : ℕ} (ha : wide 62 n A = true)
    (hc : wide 62 (n + A.sum) C = true) : wide 62 n (A ++ C) = true := by
  induction A generalizing n with
  | nil => simpa using hc
  | cons a A ih =>
    simp only [wide, Bool.and_eq_true] at ha
    simp only [List.cons_append, wide, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [add_assoc] using hc)⟩

private theorem large_residue {x y k z : ℕ} (pair : Pair x y) (ku : k ≤ 107500000)
    (kl : 65 < k) (zl : 31 ≤ z) (zu : z < 31 + k) :
    ∃ T ⊆ (B*x*y).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ w ∈ T, w = z := by
  let A := seed.toFinset
  let L := extra [3,5,13,19,29]
  let S := coins.map (· * (x*y))
  have xylo := Nat.mul_le_mul pair.2.2.1 pair.2.2.2.2.2.1
  have xyhi := Nat.mul_le_mul pair.2.2.2.1.le pair.2.2.2.2.2.2.le
  have pos : 0 < x*y := by omega
  have pB : 0 < B*x*y := (pair_data pair).2.2.1
  have base : ∀ d ∈ coins, d ∣ B ∧ 0 < d := by decide +kernel
  have sub : ∀ d ∈ S, x ∣ d ∧ d ∣ B*x*y ∧ 0 < d := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hd
    exact ⟨dvd_mul_of_dvd_right (dvd_mul_right ..) _, by rw [mul_assoc B]; exact mul_dvd_mul_right (base m hm).1 _,
      Nat.mul_pos (base m hm).2 pos⟩
  have dis : List.Disjoint coins S := by
    intro d hd he
    exact pair.1.coprime_iff_not_dvd.mp (coprime_B pair.1 pair.2.2.1).symm
      ((sub d he).1.trans (base d hd).1)
  have nd : (seed ++ (L ++ S)).Nodup := by
    rw [← List.append_assoc]
    apply List.nodup_append.mpr
    have hc : coins.Nodup := by decide +kernel
    exact ⟨hc, hc.map (fun _ _ h => Nat.eq_of_mul_eq_mul_right pos h), fun _ ha _ hb h => dis ha (h.symm ▸ hb)⟩
  obtain ⟨_,nl,ds⟩ := List.nodup_append.mp nd
  have top : L.sum = 93909 := by decide +kernel
  have mass : S.sum = 94155*(x*y) := by
    unfold S
    rw [List.sum_map_mul_right, show (coins.map (fun i => i)).sum = 94155 from by decide +kernel]
  have wideS : wide 62 (246+L.sum) S = true :=
    wide_scaled (n := 4) (by decide +kernel) (by omega)
  have wideL := wide_append (by decide +kernel : wide 62 246 L = true) wideS
  have small : ∀ d ∈ A, d < k := fun d h => ((by decide : ∀ w ∈ A, w ≤ 65) d h).trans_lt kl
  obtain ⟨F,hF,km,cov⟩ := stop_before (by decide : 61 ≤ 62) seed_cover small nl
    (fun d h hd => ds d (List.mem_toFinset.mp hd) d h rfl) wideL
    (by rw [List.sum_append]; omega : k+62 ≤ 246+(L++S).sum)
  obtain ⟨T,ht,e⟩ := cov z zl (by omega)
  have dvd : ∀ d ∈ T, d ∣ B*x*y ∧ 0 < d := by
    intro d hd
    have h := hF (ht hd)
    rw [← List.toFinset_append, ← List.append_assoc, List.mem_toFinset, List.mem_append] at h
    rcases h with h | h
    · exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (base d h).1 _) _, (base d h).2⟩
    exact (sub d h).2
  exact ⟨T, fun d h => Nat.mem_divisors.mpr ⟨(dvd d h).1,pB.ne'⟩,
    fun d h hk => (not_le_of_gt (km d (ht h))) (Nat.le_of_dvd (dvd d h).2 hk), e⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem short_residues : ∀ k ∈ Ico 1 66, ∀ z ∈ range k, ∃ m ∈ range 4,
    possible (seed.filter (fun d => decide (¬k ∣ d))) (z + m*k) = true := by
  decide +kernel

private theorem shift {k z x y : ℕ} (pair : Pair x y) (kp : 0 < k)
    (ku : k ≤ 107500000) (hz : 4199999969 < z) :
    ∃ j, 31 ≤ j ∧ j*k ≤ z ∧ ∃ T ⊆ (B*x*y).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧
      ∑ w ∈ T, w = z - j*k := by
  by_cases big : 65 < k
  · let j := (z-31)/k
    have hj := Nat.div_mul_le_self (z-31) k
    have rlo : 31 ≤ z - j*k := by unfold j; omega
    have rhi : z - j*k < 31+k := by have := Nat.lt_div_mul_add (a := z-31) kp; unfold j; omega
    exact ⟨j,(Nat.le_div_iff_mul_le kp).mpr (by omega), hj.trans (Nat.sub_le ..),
      large_residue pair ku big rlo rhi⟩
  obtain ⟨m,hm,w⟩ := short_residues k (mem_Ico.mpr ⟨kp,by omega⟩) (z%k)
    (mem_range.mpr (Nat.mod_lt z kp))
  have ml := mem_range.mp hm
  have hl : 34 ≤ z/k := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have d := Nat.mod_add_div z k
  rw [mul_comm k] at d
  have mlt : m ≤ z/k := by omega
  have tm : (z/k-m)*k = z/k*k-m*k := Nat.sub_mul ..
  have lt := Nat.mul_le_mul_right k mlt
  obtain ⟨T,ht,et⟩ := possible_sound (List.Nodup.filter _ (by decide : seed.Nodup)) w
  refine ⟨z/k-m,by omega,by omega,T,?_,?_,by omega⟩
  · intro d hd
    have div := (by decide : ∀ a ∈ seed, a ∣ B) d (List.mem_filter.mp (List.mem_toFinset.mp (ht hd))).1
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div _) _, (pair_data pair).2.2.1.ne'⟩
  · intro d hd
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (ht hd))).2

private theorem lift_blocks {k x y r p q : ℕ} (hr : r.Prime) (path : Path x y r) (kp : 0 < k)
    (ku : k ≤ 107500000) (pu : p ≤ 450000) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 4650000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*base x y r*p*k) :
    ∃ T ⊆ (base x y r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  obtain ⟨pair, rl, _, _, lowM, lowS, _⟩ := path_data path
  have posB := (pair_data pair).2.2.1
  have block := blocks hr path hp hq hp₀ hlt pu hu
  have hm : B*x*y ∣ base x y r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_right ..) _) _) _
  have mlt : B*x*y < base x y r*p*q*k := by
    have h : B*x*y < base x y r := lt_mul_of_one_lt_right posB hr.one_lt
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))
  have sub : (B*x*y).divisors ⊆ (base x y r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd posB hd').trans_lt mlt⟩
  by_cases hsmall : z + 31 ≤ 4200000000
  · have sub' : (base x y r).properDivisors ⊆ (base x y r*p*q*k).properDivisors := by
      have pos : 0 < base x y r := by omega
      have dt : base x y r ∣ base x y r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hr path).mono sub') z lo (by omega)
  obtain ⟨j,yli,jz,T,ht,hnd,et⟩ := shift pair kp ku (by omega : 4199999969 < z)
  have yhi : j ≤ 2*(base x y r)*p := Nat.le_of_mul_le_mul_right (jz.trans hi) kp
  obtain ⟨U, hu, eu⟩ := block j yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (ht.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]
    exact Nat.sub_add_cancel jz
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private def factor (u v r d e g a b c : ℕ) := 13^d * 19^e * 29^g * u^a * v^b * r^c
private def core (u v r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*29^(f+1)*u^(a+1)*v^(b+1)*r^(c+1)

private theorem core_pos {u v r : ℕ} (hu : u.Prime) (hv : v.Prime) (hr : r.Prime)
    (d e f a b c : ℕ) : 0 < core u v r d e f a b c := by
  have up := hu.pos
  have vp := hv.pos
  have := hr.pos
  unfold core; positivity

private theorem core_split (u v r d e f a b c : ℕ) : core u v r d e f a b c = base u v r * factor u v r d e f a b c := by
  unfold core base B factor; ring

private theorem core_sum {u v r : ℕ} (hu : u.Prime) (hv : v.Prime) (hr : r.Prime)
    (ul : 31 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core u v r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 29 (f+1) * geom u (a+1) * geom v (b+1) * geom r (c+1) := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*29^(f+1)*u^(a+1)*v^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*29^(f+1)*u^(a+1)) (v^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hv.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*29^(f+1)) (u^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hu.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)) (29^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)) (19^(e+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5) (13^(d+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime 3 5)]
  rw [geom_eq (by decide : Nat.Prime 13), geom_eq (by decide : Nat.Prime 19),
    geom_eq (by decide : Nat.Prime 29), geom_eq hu,
    geom_eq hv, geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem core_coprime {u v r p : ℕ} (ul : 31 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r)
    (hp : p.Prime) (hl : r+2 ≤ p) (d e f a b c : ℕ) : (core u v r d e f a b c).Coprime p := by
  unfold core
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by omega) d; omega)).symm

private theorem cutoff {u v r d e f a b c p q i j z : ℕ} (hu : u.Prime) (hv : v.Prime) (hr : r.Prime)
    (ul : 31 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q)
    (nk : base u v r*p*q < 10^21)
    (he : ∑ x ∈ (core u v r d e f a b c * p^(i+1) * q^(j+1)).divisors, x =
      2*(core u v r d e f a b c * p^(i+1) * q^(j+1)) + (z+1)) : Path u v r := by
  have cp := (core_coprime ul uv vr hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime ul uv vr hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
    core_sum hu hv hr ul uv vr] at he
  have h₀ : 15*24 ≤ 24*(3*5) := by decide
  have h₁ := ratio h₀ (geometric (by decide : 1 ≤ 13) le_rfl (d+1))
  have h₂ := ratio h₁ (geometric (by decide : 1 ≤ 19) le_rfl (e+1))
  have h₃ := ratio h₂ (geometric (by decide : 1 ≤ 29) le_rfl (f+1))
  have vl : 37 ≤ v := by
    by_contra! h
    exact (show ∀ x ∈ range 37, 33 ≤ x → ¬ Nat.Prime x by decide +kernel)
      v (mem_range.mpr h) (by omega) hv
  have rl : 41 ≤ r := by
    by_contra! h
    exact (show ∀ x ∈ range 41, 39 ≤ x → ¬ Nat.Prime x by decide +kernel)
      r (mem_range.mpr h) (by omega) hr
  have ru : r < 21001 := by
    by_contra! h
    have low := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B ul) vl) h)
      (by omega : 21001 ≤ p)) (by omega : 21001 ≤ q)
    exact absurd (low.trans_lt nk) (by decide)
  have uu : u < 94 := by
    by_contra! h
    have h₄ := ratio h₃ (geometric (by decide : 1 ≤ 94) (by omega : 94 ≤ u) (a+1))
    have h₅ := ratio h₄ (geometric (by decide : 1 ≤ 94) (by omega : 94 ≤ v) (b+1))
    have h₆ := ratio h₅ (geometric (by decide : 1 ≤ 94) (by omega : 94 ≤ r) (c+1))
    have h₇ := ratio h₆ (geometric (by decide : 1 ≤ 94) (by omega : 94 ≤ p) (i+1))
    have h₈ := ratio h₇ (geometric (by decide : 1 ≤ 94) (by omega : 94 ≤ q) (j+1))
    rw [he] at h₈
    unfold core at h₈
    omega
  have vu : v < 190 := by
    by_contra! h
    have h₄ := ratio h₃ (geometric (by decide : 1 ≤ 31) (by omega : 31 ≤ u) (a+1))
    have h₅ := ratio h₄ (geometric (by decide : 1 ≤ 190) (by omega : 190 ≤ v) (b+1))
    have h₆ := ratio h₅ (geometric (by decide : 1 ≤ 190) (by omega : 190 ≤ r) (c+1))
    have h₇ := ratio h₆ (geometric (by decide : 1 ≤ 190) (by omega : 190 ≤ p) (i+1))
    have h₈ := ratio h₇ (geometric (by decide : 1 ≤ 190) (by omega : 190 ≤ q) (j+1))
    rw [he] at h₈
    unfold core at h₈
    omega
  exact ⟨⟨hu,hv,ul,uu,by omega,vl,vu⟩,rl,ru,by omega,hr⟩

private theorem bounds {u v r p q k : ℕ} (hp : 43 ≤ p) (hq : p ≤ q) (path : Path u v r) (hk : 0 < k)
    (hs : base u v r*p*q*k < 10^21) : k ≤ 107500000 ∧ p ≤ 450000 ∧ q ≤ 4650000000 := by
  have low := (path_data path).2.2.2.2.1
  have bp := Nat.mul_le_mul low hp
  have nlow := Nat.mul_le_mul_right k (Nat.mul_le_mul bp (hp.trans hq))
  have n0 := (Nat.le_mul_of_pos_right _ hk).trans_lt hs
  have lowq := Nat.mul_le_mul_right q bp
  refine ⟨by omega,?_,by omega⟩
  by_contra! h
  have hsq := Nat.mul_le_mul (Nat.mul_le_mul low h.le) (h.le.trans hq)
  omega

private theorem not_weird {u v r d e f a b c p q i j : ℕ} (hu : u.Prime) (hv : v.Prime) (hr : r.Prime)
    (ul : 31 ≤ u) (uv : u+2 ≤ v) (vr : v+2 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core u v r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core u v r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ w ∈ (core u v r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, w.Deficient) : False := by
  let k := factor u v r d e f a b c * p^i * q^j
  let n := core u v r d e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base u v r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have up := hu.pos
    have vp := hv.pos
    have : 0 < r := hr.pos
    unfold k factor
    positivity
  have cp := (core_coprime ul uv vr hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime ul uv vr hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have nsmall : base u v r*p*q < 10^21 := (Nat.le_mul_of_pos_right _ kp).trans_lt (nk ▸ (show n < 10^21 from hs))
  have path := cutoff hu hv hr ul uv vr hp hq hp₀ hlt (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) (z:=z) nsmall excess
  have pl : 43 ≤ p := le_trans (Nat.add_le_add_right (path_data path).2.1 2) hp₀
  obtain ⟨ku, pu, qu⟩ := bounds pl hlt.le path kp (nk ▸ (show n < 10^21 from hs))
  have hi : z+1 ≤ 2*base u v r*p*k := by
    have maxex := upper (Nat.mul_pos (core_pos hu hv hr ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at maxex
    unfold k
    convert maxex using 1
    ring
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have so := hv.odd_of_ne_two (by omega)
    have to₁ := hu.odd_of_ne_two (by omega)
    have ko : Odd k := by
      unfold k factor
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have mo : Odd (base u v r) := Odd.mul (Odd.mul (Odd.mul (by decide : Odd B) to₁) so) rOdd
    exact (((mo.mul hpOdd).mul hqOdd).mul ko)
  have three : 3 ∣ n := by
    rw [nk]
    have dv : B ∣ base u v r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
    exact dvd_trans (by decide : 3 ∣ B) dv
  have four : 24 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hu hv hr ul uv vr]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 24 ∣ 24) _
  obtain ⟨T, hT, he⟩ : ∃ T ⊆ (base u v r*p*q*k).properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases hh : 31 ≤ z+1
    · exact lift_blocks hr path kp ku pu hp hq hp₀ hlt qu (z+1) hh hi
    have sm : z+1 = 6 ∨ z+1 = 18 ∨ z+1 = 30 := by obtain ⟨u, hu⟩ := odd; omega
    have sb : B.properDivisors ⊆ (base u v r*p*q*k).properDivisors := by
      have dv : B ∣ base u v r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
      have pos : 0 < base u v r*p*q*k := nk ▸ hw.pos
      intro x hx
      have h := Nat.mem_properDivisors.mp hx
      exact Nat.mem_properDivisors.mpr ⟨h.1.trans dv,h.2.trans_le (Nat.le_of_dvd pos dv)⟩
    have sub : ({1,3,5,15,29} : Finset ℕ) ⊆ B.properDivisors := by
      intro x hx
      exact Nat.mem_properDivisors.mpr ((show ∀ x ∈ ({1,3,5,15,29} : Finset ℕ), x ∣ B ∧ x < B by decide) x hx)
    rcases sm with h|h|h
    · exact ⟨{1,5}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
    · exact ⟨{3,15}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
    · exact ⟨{1,29}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
  rw [← nk] at hT
  apply hw.2
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos hu hv hr ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
    n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

end Prime29

/- After the 43,47,61 prefix in Fang's search (arXiv:2207.12906),
the Euler upper bound on sigma/n forces the next prime below 110.
Use @para1lel's divisor intervals starting with the nine-divisor seed
through 47. At excess 30 a Euclidean sieve leaves 10 prefixes and
103 tail product/sigma pairs. -/
namespace Prime61

private def seed : List ℕ := [1, 3, 5, 13, 15, 19, 39, 43, 47]

private theorem seed_cover : Covers seed.toFinset 185 := by
  have cert : (List.range 124).all (fun i => possible seed (i+31)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-31) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

/-- Bounded merge for the closed kernel calculation. Only the resulting
    divisor certificate matters, so no sorting theorem is needed. -/
private def mergeDivs : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x :: xs, y :: ys =>
      if x ≤ y then x :: mergeDivs n xs (y :: ys)
      else y :: mergeDivs n (x :: xs) ys

private def withPrime (ds : List ℕ) (p : ℕ) : List ℕ :=
  mergeDivs (2 * ds.length) ds (ds.map (· * p))

/-- Start with 1 and merge each successive prime multiple into the list.
    Omit the nine seed divisors and the product itself. The certificate
    below checks membership and the interval bounds directly. -/
private def extra (P : List ℕ) : List ℕ := ((P.foldl withPrime [1]).drop 9).dropLast

private theorem cover_checked {P : List ℕ} {M n : ℕ}
    (chain : (seed ++ extra P).IsChain (· < ·))
    (divs : (seed ++ extra P).all (fun d => decide (d ∣ M ∧ d < M)) = true)
    (grow : growth 185 (extra P) = true) (hs : n ≤ 185 + (extra P).sum) :
    Covers M.properDivisors n := by
  have hn : (seed ++ extra P).Nodup := (List.isChain_iff_pairwise.mp chain).imp LT.lt.ne
  obtain ⟨_, hne, dis⟩ := List.nodup_append.mp hn
  have hdis : ∀ d ∈ extra P, d ∉ seed.toFinset := fun d hd h =>
    dis d (List.mem_toFinset.mp h) d hd rfl
  have h := extend_list seed_cover hne hdis grow
  intro z hz hz'
  refine (h.mono ?_) z hz (hz'.trans hs)
  intro d hd
  rw [← List.toFinset_append] at hd
  exact Nat.mem_properDivisors.mpr (of_decide_eq_true (List.all_eq_true.mp divs d (List.mem_toFinset.mp hd)))

private abbrev B : ℕ := 7487805
private def base (r : ℕ) := B * 61 * r
private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 61 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*43*47 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {r p : ℕ} (rl : 63 ≤ r)
    (hp : p.Prime) (hl : r + 2 ≤ p) : (base r).Coprime p := by
  unfold base
  exact ((coprime_B hp (by omega)).mul_left (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 61) d; omega)).symm).mul_left
      (hp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover : Covers (B*61).properDivisors 423100000 := by
  exact cover_checked (P := [3,5,13,19,43,47,61]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prefix_cover {r : ℕ} (hr : r.Prime) (rl : 63 ≤ r) (ru : r ≤ 109) :
    Covers (base r).properDivisors (423000000*r) := by
  have hc : (B*61).Coprime r := (coprime_B hr (by omega)).mul_left
    (hr.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by decide : 0 < 61) d; omega)).symm
  have hd : ∀ x ∈ (B*61).properDivisors, x ∣ B*61 := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := first_cover.scale first_cover (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {r p q : ℕ} (hr : r.Prime) (rl : 63 ≤ r)
    (ru : r ≤ 109) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 535000000) :
    Covers (base r*p*q).properDivisors (2*base r*p + 31) := by
  let M := base r
  have mp : 0 < M := by unfold M base B; omega
  have hcov := prefix_cover hr rl ru
  have cp := coprime_base rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 9*(M*p) ≤ 13*((423000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by unfold M base B; omega)
  have bound' := Nat.mul_le_mul_left (423000000*r-31) hlt.le
  have ph := hp.pos
  have mp' := Nat.mul_pos mp ph
  have h1 := hcov.scale hcov (by omega) hp.pos (by omega) (scaled_disjoint base_dvd hp cp)
  have left := extend_scaled (p := p) base_dvd (dvd_refl M)
  have h2 := h1.scale hcov (by omega) hq.pos (by omega) (scaled_disjoint left hq cq)
  have hltp : M < M*p := lt_mul_of_one_lt_right mp hp.one_lt
  have hltq : M*p < M*p*q := lt_mul_of_one_lt_right (Nat.mul_pos mp hp.pos) hq.one_lt
  have small : ∀ d ∈ M.properDivisors ∪ M.properDivisors.image (· * p), d < M*p := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact (Nat.mem_properDivisors.mp h).2.trans hltp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp ha).2 hp.pos
  have h3 := h2.adjoin (d := M*p) (by
    intro hm
    rcases mem_union.mp hm with h | h
    · exact (lt_irrefl _ (small _ h))
    obtain ⟨d, _, e⟩ := mem_image.mp h
    exact hq.coprime_iff_not_dvd.mp cq.symm ⟨d, by rw [mul_comm q d, e]⟩)
    (by omega)
  intro z lo hi
  change z + 31 ≤ 2*M*p + 31 at hi
  rw [mul_assoc 2 M p] at hi
  refine (h3.mono ?_) z lo (by omega)
  intro d h
  rcases mem_insert.mp h with rfl | h
  · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, hltq⟩
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled (M := M) left (dvd_mul_right _ _) d h, ?_⟩
  rcases mem_union.mp h with h | h
  · exact (small _ h).trans hltq
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right ((Nat.mem_properDivisors.mp ha).2.trans hltp) hq.pos

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 8300000)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ (B*61).divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hgt : 47 < k
  · let A := seed.toFinset
    let L : List ℕ := [57, 61, 65, 95, 129, 141, 183, 195, 215, 235, 247, 285, 305, 559, 611, 645, 705, 741, 793, 817, 893, 915, 1159, 1235, 1677, 1833, 2021, 2379, 2451, 2623, 2679, 2795, 2867, 3055, 3477, 3705, 3965, 4085, 4465, 5795, 6063, 7869, 8385, 8601, 9165, 10105, 10621, 11609, 11895, 12255, 13115, 13395, 14335, 15067, 17385, 26273, 30315, 31863, 34099, 34827, 37271, 38399, 39345, 43005, 45201, 49837, 53105, 54473, 58045, 75335, 78819, 102297, 111813, 115197, 123281, 131365, 149511, 159315, 163419, 170495, 174135, 186355, 191995, 226005, 249185, 272365, 369843, 394095, 499187, 511485, 559065, 575985, 616405, 647881, 708149]
    have init : Covers A 185 := seed_cover
    have small : ∀ d ∈ A, d < k := fun d h =>
      ((by decide +kernel : ∀ v ∈ A, v ≤ 47) d h).trans_lt hgt
    have sup : k + 101 ≤ 185 + L.sum := le_trans (by omega : k + 101 ≤ 8300101) (by decide)
    obtain ⟨F,hF,km,cov⟩ := stop_before (by decide : 61 ≤ 101) init small (by decide) (by decide) (by decide) sup
    have d : ∀ x ∈ A ∪ L.toFinset, x ∣ B*61 ∧ 0 < x := by decide +kernel
    obtain ⟨T,ht,e⟩ := cov z (by omega) (by omega)
    refine ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (hF (ht h))).1, by decide⟩, ?_, e⟩
    exact fun x h hd => (not_le_of_gt (km _ (ht h))) (Nat.le_of_dvd (d x (hF (ht h))).2 hd)
  by_cases hd : k ∣ B*61
  · have tab : ∀ i ∈ range 48, i.Coprime 15 → i ∣ B*61 → i ≠ 1 →
        i = 13 ∨ i = 19 ∨ i = 43 ∨ i = 47 := by decide +kernel
    rcases tab k (mem_range.mpr (by omega)) hk hd hne with rfl|rfl|rfl|rfl
    · let L : List ℕ := [1, 3, 5, 15, 19, 43, 47, 57]
      have cert : (List.range 13).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B*61 ∧ ¬13 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 39, 43, 47]
      have cert : (List.range 19).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B*61 ∧ ¬19 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 39, 47, 57]
      have cert : (List.range 43).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B*61 ∧ ¬43 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 39, 43, 57]
      have cert : (List.range 47).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B*61 ∧ ¬47 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
  have small_cover := first_cover
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k r p q : ℕ} (hr : r.Prime) (rl : 63 ≤ r) (ru : r ≤ 109) (kp : 0 < k)
    (ku : k ≤ 8300000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 535000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*base r*p*k) :
    ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hr rl ru hp hq hp₀ hlt hu
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have hm : B*61 ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_right ..) _) _) _
  have mlt : B*61 < base r*p*q*k := by
    have h : B*61 < base r := by unfold base B; omega
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))
  have sub : (B*61).divisors ⊆ (base r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide) hd').trans_lt mlt⟩
  by_cases hsmall : z + 31 ≤ 19500000000
  · have sub' : (base r).properDivisors ⊆ (base r*p*q*k).properDivisors := by
      have pos : 0 < base r := by unfold base B; omega
      have dt : base r ∣ base r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hr rl ru).mono sub') z lo (by omega)
  let y := (z-70)/k
  have yli : 31 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*(base r)*p := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self (z-70) k).trans (by omega)) kp
  have rlo : 70 ≤ z - y*k := by have := Nat.div_mul_le_self (z-70) k; unfold y; omega
  have rhi : z - y*k < 70+k := by have := Nat.lt_div_mul_add (a := z-70) kp; unfold y; omega
  obtain ⟨T, ht, hnd, et⟩ := residue ck hone ku rlo rhi
  obtain ⟨U, hu, eu⟩ := block y yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (ht.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]; omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private def factor (r d e f a b c : ℕ) := 13^d * 19^e * 43^f * 47^a * 61^b * r^c
private def six (r d e f a b c : ℕ) := 4 * geom 13 (d+1) * geom 19 (e+1) * geom 43 (f+1) * geom 47 (a+1) * geom 61 (b+1) * geom r (c+1)
private def coeff (d r : ℕ) := 4 * geom 13 (d+1) * 4 * 44 * 48 * 62 * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (r : ℕ) := 499187 * 61 * r
private def mBase (d r : ℕ) := base r * 13^d
private def mNum (d r : ℕ) := num r * 13^d

private theorem reduce5 {s m y : ℕ} (he : s*y = 5*m) : ∃ z, m = reduced s * z := by
  unfold reduced
  split
  · rename_i h
    exact ⟨y, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by rw [← he, ← mul_assoc, Nat.mul_div_cancel' h])⟩
  · rename_i h
    exact (((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left
      (show s ∣ 5*m by rw [← he]; exact dvd_mul_right _ _))

/-- When a prefix exponent grows, either a common divisor excludes 30
    or a least residue for the tail product exceeds the size cap. -/
private def rulesOut (s n r : ℕ) : Prop :=
  Nat.gcd s n ≠ 1 ∨
    (r < s ∧ s ∣ n*r+1 ∧ 10^21 ≤ 15*n*r)

private instance (s n r : ℕ) : Decidable (rulesOut s n r) := by
  unfold rulesOut; infer_instance

private theorem ruled {s n r t y : ℕ} (h : rulesOut s n r) (he : n*t+1 = s*y)
    (hl : 15*n*t < 10^21) : False := by
  have g1 : Nat.gcd s n = 1 := by
    have hdiv : Nat.gcd s n ∣ n*t + 1 := by rw [he]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _)).mpr hdiv)
  rcases h with h | ⟨rs, hd, hs⟩
  · exact h g1
  have lt : t < r := lt_of_not_ge (fun h => (not_le_of_gt hl) (hs.trans (Nat.mul_le_mul_left _ h)))
  have hmod : n*t+1 ≡ n*r+1 [MOD s] := by
    rw [he]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
  exact lt.ne ((Nat.ModEq.cancel_left_of_coprime g1
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)).eq_of_lt_of_lt (lt.trans rs) rs)

-- For coprime x,y try to solve x*t+1=y*u via Euclidean division.
-- This is a generator only. `rulesOut` checks the result directly.
private def trial : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, y => if x = 0 then 0 else ((x - trial n (y%x) x)*y - 1)/x

-- At each exponent stop if the partial cofactor already exceeds the bound.
private def survives (d r : ℕ) : Prop :=
  ((d = 0 ∧ r = 67) ∨ (d = 0 ∧ r = 71) ∨ (d = 0 ∧ r = 73) ∨ (d = 0 ∧ r = 79) ∨ (d = 0 ∧ r = 83) ∨ (d = 0 ∧ r = 89) ∨ (d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 0 ∧ r = 107) ∨ (d = 0 ∧ r = 109))

private instance (d r : ℕ) : Decidable (survives d r) := by
  unfold survives; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem larger {r d e f a b c t y : ℕ} (hr : (r = 67 ∨ r = 71 ∨ r = 73 ∨ r = 79 ∨ r = 83 ∨ r = 89 ∨ r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109))
    (hm : factor r d e f a b c ≤ 8300000)
    (he : num r * factor r d e f a b c * t + 1 = reduced (six r d e f a b c) * y)
    (hl : base r * factor r d e f a b c * t < 10^21) :
    (((d = 0 ∧ r = 67) ∨ (d = 0 ∧ r = 71) ∨ (d = 0 ∧ r = 73) ∨ (d = 0 ∧ r = 79) ∨ (d = 0 ∧ r = 83) ∨ (d = 0 ∧ r = 89) ∨ (d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 0 ∧ r = 107) ∨ (d = 0 ∧ r = 109))) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have pos : 0 < r := by omega
  have fp : 0 < factor r d e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor r d e f a b c → n ≤ 8300000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have hd' : d < 7 := by
    by_contra! h
    have hh := low (13^7) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (pow_dvd_pow 13 h) _)) _)) _)) _)) _)
    exact absurd hh (by decide)
  have he' : e < 6 := by
    by_contra! h
    have hh := low (19^6) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 19 h) _) _)) _)) _)) _)
    exact absurd hh (by decide)
  have hf' : f < 5 := by
    by_contra! h
    have hh := low (43^5) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 43 h) _) _)) _)) _)
    exact absurd hh (by decide)
  have ha' : a < 5 := by
    by_contra! h
    have hh := low (47^5) (dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 47 h) _) _)) _)
    exact absurd hh (by decide)
  have hb' : b < 5 := by
    by_contra! h
    have hh := low (61^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 61 h) _) _)
    exact absurd hh (by decide)
  have hc' : c < 4 := by
    by_contra! h
    have hh := low (r^4) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 63 ≤ r) 4
    omega
  have tab : ∀ d ∈ range 7, ∀ e ∈ range 6, 13^d * 19^e ≤ 8300000 →
      ∀ f ∈ range 5, 13^d * 19^e * 43^f ≤ 8300000 →
      ∀ a ∈ range 5, 13^d * 19^e * 43^f * 47^a ≤ 8300000 →
      ∀ b ∈ range 5, 13^d * 19^e * 43^f * 47^a * 61^b ≤ 8300000 →
      ∀ c ∈ range 4, factor r d e f a b c ≤ 8300000 →
      ((survives d r) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six r d e f a b c)) (num r * factor r d e f a b c) (trial 128 (num r * factor r d e f a b c) (reduced (six r d e f a b c))) := by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  refine (tab d (mem_range.mpr hd') e (mem_range.mpr he') (low _ ?_)
    f (mem_range.mpr hf') (low _ ?_) a (mem_range.mpr ha') (low _ ?_)
    b (mem_range.mpr hb') (low _ ?_) c (mem_range.mpr hc') hm).resolve_right ?_
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  · exact dvd_mul_right ..
  intro bad
  have hbase : 15*num r = base r := by unfold num base B; ring
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

-- For the surviving prefixes, solve for the product and divisor sum of
-- the last two prime powers. Congruences modulo 2 through 9 suffice.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, 67, 0, 0 => [3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5]
  | 0, 67, 1, 0 => [9, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3]
  | 0, 67, 1, 1 => [2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2]
  | 0, 67, 2, 0 => [7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 9, 2, 4, 2, 3]
  | 0, 67, 2, 1 => [3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5]
  | 0, 67, 3, 0 => [7, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5]
  | 0, 71, 0, 0 => [2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2]
  | 0, 71, 1, 0 => [2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2]
  | 0, 71, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 0, 71, 2, 0 => [2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2]
  | 0, 71, 2, 1 => [2, 23, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2]
  | 0, 71, 3, 0 => [2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2]
  | 0, 73, 0, 0 => [2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9]
  | 0, 73, 1, 0 => [2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3]
  | 0, 73, 1, 1 => [3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2]
  | 0, 73, 2, 0 => [2, 3, 2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3]
  | 0, 73, 2, 1 => [2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 7]
  | 0, 73, 3, 0 => [2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4]
  | 0, 79, 0, 0 => [2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2]
  | 0, 79, 1, 0 => [2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2]
  | 0, 79, 1, 1 => [3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4]
  | 0, 79, 2, 0 => [2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2]
  | 0, 79, 2, 1 => [2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2]
  | 0, 79, 3, 0 => [2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2]
  | 0, 83, 0, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 5, 2]
  | 0, 83, 1, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 7, 2]
  | 0, 83, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 0, 83, 2, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 7, 2]
  | 0, 83, 2, 1 => [3, 2, 4, 2, 3, 2, 3, 2, 5, 2]
  | 0, 83, 3, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 5, 2]
  | 0, 89, 0, 0 => [4, 2, 3, 2, 3, 2, 7, 2, 3]
  | 0, 89, 1, 0 => [7, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 89, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 0, 89, 2, 0 => [4, 2, 3, 2, 3, 2, 8, 2, 3]
  | 0, 89, 2, 1 => [4, 2, 3, 2, 3, 2, 17, 2, 3]
  | 0, 89, 3, 0 => [5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 0, 97, 0, 0 => [2, 4, 2, 3, 2, 4, 2, 7]
  | 0, 97, 1, 0 => [2, 3, 2, 4, 2, 7, 2, 3]
  | 0, 97, 1, 1 => [3, 2, 11, 2, 7, 2, 3, 2]
  | 0, 97, 2, 0 => [2, 3, 2, 5, 2, 4, 2, 3]
  | 0, 97, 2, 1 => [2, 4, 2, 3, 2, 4, 2, 5]
  | 0, 97, 3, 0 => [2, 11, 2, 4, 2, 3, 2, 4]
  | 0, 101, 0, 0 => [2, 7, 2, 3, 2, 3, 2]
  | 0, 101, 1, 0 => [2, 4, 2, 3, 2, 3, 2]
  | 0, 101, 1, 1 => [3, 2, 3, 2, 3, 2, 3]
  | 0, 101, 2, 0 => [2, 11, 2, 3, 2, 3, 2]
  | 0, 101, 2, 1 => [2, 8, 2, 3, 2, 3, 2]
  | 0, 101, 3, 0 => [2, 4, 2, 3, 2, 3, 2]
  | 0, 107, 0, 0 => [4, 2, 3, 2, 3, 2]
  | 0, 107, 1, 0 => [4, 2, 3, 2, 3, 2]
  | 0, 107, 1, 1 => [2, 3, 2, 3, 2, 3]
  | 0, 107, 2, 0 => [4, 2, 3, 2, 3, 2]
  | 0, 107, 2, 1 => [4, 2, 3, 2, 3, 2]
  | 0, 107, 3, 0 => [4, 2, 3, 2, 3, 2]
  | 0, 109, 0, 0 => [9, 2, 3, 2, 5, 2]
  | 0, 109, 1, 0 => [3, 2, 9, 2, 4, 2]
  | 0, 109, 1, 1 => [2, 5, 2, 5, 2, 3]
  | 0, 109, 2, 0 => [3, 2, 4, 2, 5, 2]
  | 0, 109, 2, 1 => [7, 2, 3, 2, 5, 2]
  | 0, 109, 3, 0 => [4, 2, 5, 2, 3, 2]
  | _, _, _, _ => []

private def t₀ : ℕ → ℕ → ℕ
  | 0, 67 => 36200995
  | 0, 71 => 70515983
  | 0, 73 => 1482119137
  | 0, 79 => 2062369543
  | 0, 83 => 2307887891
  | 0, 89 => 2061339473
  | 0, 97 => 2258428873
  | 0, 101 => 2640612725
  | 0, 107 => 2691556283
  | 0, 109 => 1806896173
  | _, _ => 0

private def y₀ : ℕ → ℕ → ℕ
  | 0, 67 => 37029332
  | 0, 71 => 72189311
  | 0, 73 => 1517867057
  | 0, 79 => 2114282771
  | 0, 83 => 2367407368
  | 0, 89 => 2116198962
  | 0, 97 => 2320660211
  | 0, 101 => 2714472173
  | 0, 107 => 2768362566
  | 0, 109 => 1858773580
  | _, _ => 0

private def count : ℕ → ℕ → ℕ
  | 0, 67 => 17
  | 0, 71 => 15
  | 0, 73 => 14
  | 0, 79 => 11
  | 0, 83 => 10
  | 0, 89 => 9
  | 0, 97 => 8
  | 0, 101 => 7
  | 0, 107 => 6
  | 0, 109 => 6
  | _, _ => 0

private def tailProduct (d r j : ℕ) := t₀ d r + coeff d r * j
private def tailSum (d r j : ℕ) := y₀ d r + mNum d r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {d r : ℕ} (hr : ((d = 0 ∧ r = 67) ∨ (d = 0 ∧ r = 71) ∨ (d = 0 ∧ r = 73) ∨ (d = 0 ∧ r = 79) ∨ (d = 0 ∧ r = 83) ∨ (d = 0 ∧ r = 89) ∨ (d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 0 ∧ r = 107) ∨ (d = 0 ∧ r = 109))) :
    ∀ w ∈ range (count d r), ∀ i ∈ range 4, ∀ j ∈ range 2, j ≤ i → i+j ≤ 3 →
      let m := (moduli d r i j).getD w 0
      0 < m ∧ impossible m (tailProduct d r w) (tailSum d r w) i j = true := by
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {d r w i j : ℕ} (hr : ((d = 0 ∧ r = 67) ∨ (d = 0 ∧ r = 71) ∨ (d = 0 ∧ r = 73) ∨ (d = 0 ∧ r = 79) ∨ (d = 0 ∧ r = 83) ∨ (d = 0 ∧ r = 89) ∨ (d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 0 ∧ r = 107) ∨ (d = 0 ∧ r = 109))) (hw : w < count d r) (p q : ℕ)
    (hij : i+j ≤ 3) (hji : j ≤ i)
    (ht : tailProduct d r w = p^(i+1)*q^(j+1))
    (hy : tailSum d r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := (moduli d r i j).getD w 0
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {d r t y : ℕ} (hr : ((d = 0 ∧ r = 67) ∨ (d = 0 ∧ r = 71) ∨ (d = 0 ∧ r = 73) ∨ (d = 0 ∧ r = 79) ∨ (d = 0 ∧ r = 83) ∨ (d = 0 ∧ r = 89) ∨ (d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 0 ∧ r = 107) ∨ (d = 0 ∧ r = 109)))
    (hs : mBase d r * t < 10^21) (he : mNum d r * t + 1 = coeff d r * y) :
    ∃ j < count d r, tailProduct d r j = t ∧ tailSum d r j = y := by
  have data : t₀ d r < coeff d r ∧ Nat.gcd (coeff d r) (mNum d r) = 1 ∧
      mNum d r * t₀ d r + 1 = coeff d r * y₀ d r ∧ 10^21 ≤ mBase d r * tailProduct d r (count d r) := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : mNum d r * t + 1 ≡ mNum d r * t₀ d r + 1 [MOD coeff d r] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff d r
  have tr : tailProduct d r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct d r (count d r) ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {d r p q i j : ℕ} (hr : ((d = 0 ∧ r = 67) ∨ (d = 0 ∧ r = 71) ∨ (d = 0 ∧ r = 73) ∨ (d = 0 ∧ r = 79) ∨ (d = 0 ∧ r = 83) ∨ (d = 0 ∧ r = 89) ∨ (d = 0 ∧ r = 97) ∨ (d = 0 ∧ r = 101) ∨ (d = 0 ∧ r = 107) ∨ (d = 0 ∧ r = 109)))
    (hp : 65 ≤ p) (hcp : p ≤ q)
    (hs : mBase d r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : mNum d r * (p^(i+1)*q^(j+1)) + 1 = coeff d r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 3 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 6 ≤ i+1+(j+1))).trans low
    have lowM : 28770000000 ≤ mBase d r := by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 6).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private theorem lower {r d e f a b c p q i j : ℕ}
    (hsml : (r = 67 ∨ r = 71 ∨ r = 73 ∨ r = 79 ∨ r = 83 ∨ r = 89 ∨ r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109))
    (hp : 65 ≤ p) (hcp : p ≤ q) (hfac : factor r d e f a b c ≤ 8300000)
    (hs : base r * factor r d e f a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (he : 6 * six r d e f a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base r * factor r d e f a b c * (p^(i+1)*q^(j+1))) + 30) : False := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base r = 30*num r := by unfold base B num; ring
  have he' : 6 * (six r d e f a b c * y) = 30 * (num r * factor r d e f a b c * t) + 30 := by
    simpa only [← mul_assoc, t, y, hbase] using he
  have claim : six r d e f a b c * y = 5*(num r * factor r d e f a b c * t + 1) := by omega
  obtain ⟨w, hw⟩ := reduce5 claim
  obtain ⟨h6, rfl, rfl, rfl, rfl, rfl⟩ := larger hsml hfac hw hs
  rw [show factor r d 0 0 0 0 0 = 13^d by simp [factor]] at hs claim
  have key : six r d 0 0 0 0 0 = 5 * coeff d r := by
    rcases h6 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private def core (r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*43^(f+1)*47^(a+1)*61^(b+1)*r^(c+1)

private theorem core_pos {r : ℕ} (rl : 63 ≤ r) (d e f a b c : ℕ) : 0 < core r d e f a b c := by
  have : 0 < r := by omega
  unfold core; positivity

private theorem core0 (r : ℕ) : core r 0 0 0 0 0 0 = base r := by
  unfold core base B; ring

private theorem core_split (r d e f a b c : ℕ) : core r d e f a b c = base r * factor r d e f a b c := by
  unfold core base B factor; ring

private theorem core_dvd {r d e f a b c d' e' f' a' b' c' : ℕ}
    (hd : d ≤ d') (he : e ≤ e') (hf : f ≤ f') (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    core r d e f a b c ∣ core r d' e' f' a' b' c' := by
  unfold core
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (dvd_refl _) (pow_dvd_pow _ (Nat.succ_le_succ hd))) (pow_dvd_pow _ (Nat.succ_le_succ he)))
    (pow_dvd_pow _ (Nat.succ_le_succ hf))) (pow_dvd_pow _ (Nat.succ_le_succ ha)))
    (pow_dvd_pow _ (Nat.succ_le_succ hb))) (pow_dvd_pow _ (Nat.succ_le_succ hc))

private theorem core_sum {r : ℕ} (hr : r.Prime) (rl : 63 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 43 (f+1) * geom 47 (a+1) * geom 61 (b+1) * geom r (c+1) := by
  have sp : Nat.Prime 61 := by decide
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*43^(f+1)*47^(a+1)*61^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*43^(f+1)*47^(a+1)) (61^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*43^(f+1)) (47^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)) (43^(f+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)) (19^(e+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5) (13^(d+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime 3 5)]
  rw [geom_eq (by decide : Nat.Prime 13), geom_eq (by decide : Nat.Prime 19),
    geom_eq (by decide : Nat.Prime 43), geom_eq (by decide : Nat.Prime 47),
    geom_eq sp, geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {r : ℕ} (hr : r.Prime) (rl : 63 ≤ r) (d e f a b c : ℕ) :
    ∑ x ∈ (core r d e f a b c).divisors, x = 6 * six r d e f a b c := by
  rw [core_sum hr rl]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {r p : ℕ} (rl : 63 ≤ r) (hp : p.Prime) (hl : r+2 ≤ p)
    (d e f a b c : ℕ) : (core r d e f a b c).Coprime p := by
  have hh := coprime_base rl hp hl
  rw [← core0] at hh
  unfold core at hh ⊢
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem cutoff {r d e f a b c p q i j z : ℕ} (hr : r.Prime) (rl : 63 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q)
    (he : ∑ x ∈ (core r d e f a b c * p^(i+1) * q^(j+1)).divisors, x =
      2*(core r d e f a b c * p^(i+1) * q^(j+1)) + (z+1)) : r ≤ 109 := by
  by_contra! hh
  have cp := (core_coprime rl hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime rl hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
    core_sum hr rl] at he
  have h₀ : 15*24 ≤ 24*(3*5) := by decide
  have h₁ := ratio h₀ (geometric (by decide : 1 ≤ 13) le_rfl (d+1))
  have h₂ := ratio h₁ (geometric (by decide : 1 ≤ 19) le_rfl (e+1))
  have h₃ := ratio h₂ (geometric (by decide : 1 ≤ 43) le_rfl (f+1))
  have h₄ := ratio h₃ (geometric (by decide : 1 ≤ 47) le_rfl (a+1))
  have h₅ := ratio h₄ (geometric (by decide : 1 ≤ 61) le_rfl (b+1))
  have h₆ := ratio h₅ (geometric (by decide : 1 ≤ 110) (by omega : 110 ≤ r) (c+1))
  have h₇ := ratio h₆ (geometric (by decide : 1 ≤ 110) (by omega : 110 ≤ p) (i+1))
  have h₈ := ratio h₇ (geometric (by decide : 1 ≤ 110) (by omega : 110 ≤ q) (j+1))
  rw [he] at h₈
  unfold core at h₈
  omega

private theorem bounds {r p q k : ℕ} (hp : 65 ≤ p) (hq : 65 ≤ q) (rl : 63 ≤ r) (hk : 0 < k)
    (hs : base r*p*q*k < 10^21) : k ≤ 8300000 ∧ q ≤ 535000000 := by
  have high := (Nat.le_mul_of_pos_right (base r*p*q) hk).trans_lt hs
  have bp : 1870000000000 ≤ base r * p :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*61) rl) hp)
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul bp hq)
  have ql := Nat.mul_le_mul_right q bp
  constructor
  · have ht := low.trans_lt hs; omega
  have ht := ql.trans_lt high
  omega

private theorem not_weird {r d e f a b c p q i j : ℕ} (hr : r.Prime)
    (rl : 63 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ v ∈ (core r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, v.Deficient) : False := by
  let k := factor r d e f a b c * p^i * q^j
  let n := core r d e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    unfold k factor
    positivity
  have pl : 65 ≤ p := by omega
  obtain ⟨ku, qu⟩ := bounds pl (pl.trans hlt.le) rl kp (nk ▸ (show n < 10^21 from hs))
  have hfac : factor r d e f a b c ≤ 8300000 := by
    have dv : factor r d e f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp dv).trans ku
  have cp := (core_coprime rl hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime rl hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have ru := cutoff hr rl hp hq hp₀ hlt (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) (z:=z) excess
  have tab : ∀ r ∈ range 110, r.Prime → 63 ≤ r → (r = 67 ∨ r = 71 ∨ r = 73 ∨ r = 79 ∨ r = 83 ∨ r = 89 ∨ r = 97 ∨ r = 101 ∨ r = 103 ∨ r = 107 ∨ r = 109) := by decide +kernel
  have path := tab r (mem_range.mpr (by omega)) hr rl
  have hi : z+1 ≤ 2*base r*p*k := by
    have u := upper (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have not30 : z+1 ≠ 30 := by
    intro h
    unfold n at excess
    rw [h,(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
      mul_assoc (∑ x ∈ (core r d e f a b c).divisors, x), mul_assoc (core r d e f a b c)] at excess
    rw [mul_assoc (core r d e f a b c), core_split] at hs
    rw [calc_sum hr rl, core_split] at excess
    exact lower path pl hlt.le hfac hs excess
  have ck : k.Coprime 15 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cr : Nat.Coprime 15 r := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cs : Nat.Coprime 15 61 := by decide
    apply Nat.Coprime.symm
    unfold k factor
    exact ((((((((show Nat.Coprime 15 13 by decide).pow_right d).mul_right
      ((show Nat.Coprime 15 19 by decide).pow_right e)).mul_right
        ((show Nat.Coprime 15 43 by decide).pow_right f)).mul_right
        ((show Nat.Coprime 15 47 by decide).pow_right a)).mul_right
        (cs.pow_right b)).mul_right (cr.pow_right c)).mul_right (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have so : Odd 61 := by decide
    have ko : Odd k := by
      unfold k factor
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have mo : Odd (base r) := Odd.mul (Odd.mul (by decide : Odd B) so) rOdd
    exact (((mo.mul hpOdd).mul hqOdd).mul ko)
  have three : 3 ∣ n := by
    rw [nk]
    have dv : B ∣ base r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
    exact dvd_trans (by decide : 3 ∣ B) dv
  have four : 24 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hr rl]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 24 ∣ 24) _
  obtain ⟨T, hT, he⟩ : ∃ T ⊆ (base r*p*q*k).properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases hh : 31 ≤ z+1
    · exact lift_blocks hr rl ru kp ku ck hp hq hp₀ hlt qu (z+1) hh hi
    have sm : z+1 = 6 ∨ z+1 = 18 := by obtain ⟨u, hu⟩ := odd; omega
    have sb : B.properDivisors ⊆ (base r*p*q*k).properDivisors := by
      have dv : B ∣ base r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
      have pos : 0 < base r*p*q*k := nk ▸ hw.pos
      intro x hx
      have h := Nat.mem_properDivisors.mp hx
      exact Nat.mem_properDivisors.mpr ⟨h.1.trans dv,h.2.trans_le (Nat.le_of_dvd pos dv)⟩
    have sub : ({1,3,5,15} : Finset ℕ) ⊆ B.properDivisors := by
      intro x hx
      exact Nat.mem_properDivisors.mpr ((show ∀ x ∈ ({1,3,5,15} : Finset ℕ), x ∣ B ∧ x < B by decide) x hx)
    rcases sm with h|h
    · exact ⟨{1,5}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
    · exact ⟨{3,15}, subset_trans (by decide) (sub.trans sb), by rw [h]; decide⟩
  rw [← nk] at hT
  apply hw.2
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos rl ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
    n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

end Prime61

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,true) :: L) xs) :
    ∃ ys, xs = (p,1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show 1 = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,1,false) :: L) xs) :
    ∃ e ys, xs = (p,e+1) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : 1 ≤ i := hf.2.2.1
  exact ⟨i-1, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

end OMA.SixTail

open OMA.SixTail

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  change (closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(31,1,false)] 33 5 ∧
    closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(37,1,false)] 39 5 ∧
    closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(41,1,false)] 43 5 ∧
    closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false)] 45 6 ∧
    closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(43,1,false)] 49 5 ∧
    closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(43,1,false),(47,1,false),(53,1,false)] 55 3 ∧
    closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(43,1,false),(47,1,false),(59,1,false)] 61 3 ∧
    closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(43,1,false),(47,1,false)] 63 4) →
    closes [(3,1,true),(5,1,true),(13,1,false),(19,1,false)] 25 6
  rintro ⟨b31,b37,b41,b45,b49,b53,b59,b63⟩ xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨s,g⟩,ys₀,rfl,len₀⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨u,m⟩,ys₁,rfl,len₁⟩ := List.length_eq_succ_iff.mp len₀
  obtain ⟨⟨v,n⟩,ys₂,rfl,len₂⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨r,h⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₂
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp len₃
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨sl, _, hs, _, hg, ul, _, hu, _, hm, vl, _, hv, _, hn, rl, _, hr, _, hh,
    hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨d, _, rfl, hx₃⟩ := free_slot hx₂
  obtain ⟨e, _, rfl, hx₄⟩ := free_slot hx₃
  obtain rfl := List.forall₂_nil_left_iff.mp hx₄
  obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hx : List.Forall₂ Fits [(3,1,true),(5,1,true),(13,1,false),(19,1,false)]
      [(3,1),(5,1),(13,d+1),(19,e+1)] := by
    repeat' apply List.Forall₂.cons
    all_goals first | exact List.Forall₂.nil | simp [Fits] <;> decide
  have tail : after [(r,h),(p,i),(q,j)] (v+2) :=
    ⟨rl,by omega,hr,hr.odd_of_ne_two (by omega),hh,hp₀,by omega,hp,
      hp.odd_of_ne_two (by omega),hi,hlt,by omega,hq,hq.odd_of_ne_two (by omega),hj,trivial⟩
  have tv : after [(v,b+1),(r,h),(p,i),(q,j)] (u+2) :=
    ⟨vl,by omega,hv,hv.odd_of_ne_two (by omega),by omega,tail⟩
  have tu : after [(u,a+1),(v,b+1),(r,h),(p,i),(q,j)] (s+2) :=
    ⟨ul,by omega,hu,hu.odd_of_ne_two (by omega),by omega,tv⟩
  by_cases high : 45 ≤ s
  · exact b45 [(3,1),(5,1),(13,d+1),(19,e+1)] [(s,f+1),(u,a+1),(v,b+1),(r,h),(p,i),(q,j)]
      ⟨hx,⟨high,by omega,hs,hs.odd_of_ne_two (by omega),by omega,tu⟩,rfl⟩
  have choice : s = 29 ∨ s = 31 ∨ s = 37 ∨ s = 41 ∨ s = 43 :=
    (show ∀ t ∈ Finset.range 45, 25 ≤ t → t.Prime →
      t = 29 ∨ t = 31 ∨ t = 37 ∨ t = 41 ∨ t = 43 by decide +kernel)
      s (Finset.mem_range.mpr (by omega)) sl hs
  rcases choice with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    unfold excludes
    intro _
    dsimp only
    intro hsize hw hd
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, pow_one, mul_one, ← mul_assoc] at hsize hw hd
    exact Prime29.not_weird hu hv hr ul vl rl hp hq hp₀ (by omega)
      (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) hsize hw hd
  · apply b31 [(3,1),(5,1),(13,d+1),(19,e+1),(31,f+1)] [(u,a+1),(v,b+1),(r,h),(p,i),(q,j)]
    refine ⟨?_,tu,rfl⟩
    repeat' apply List.Forall₂.cons
    all_goals first | exact List.Forall₂.nil | simp [Fits] <;> decide
  · apply b37 [(3,1),(5,1),(13,d+1),(19,e+1),(37,f+1)] [(u,a+1),(v,b+1),(r,h),(p,i),(q,j)]
    refine ⟨?_,tu,rfl⟩
    repeat' apply List.Forall₂.cons
    all_goals first | exact List.Forall₂.nil | simp [Fits] <;> decide
  · apply b41 [(3,1),(5,1),(13,d+1),(19,e+1),(41,f+1)] [(u,a+1),(v,b+1),(r,h),(p,i),(q,j)]
    refine ⟨?_,tu,rfl⟩
    repeat' apply List.Forall₂.cons
    all_goals first | exact List.Forall₂.nil | simp [Fits] <;> decide
  by_cases highU : 49 ≤ u
  · apply b49 [(3,1),(5,1),(13,d+1),(19,e+1),(43,f+1)] [(u,a+1),(v,b+1),(r,h),(p,i),(q,j)]
    refine ⟨?_,⟨highU,by omega,hu,hu.odd_of_ne_two (by omega),by omega,tv⟩,rfl⟩
    repeat' apply List.Forall₂.cons
    all_goals first | exact List.Forall₂.nil | simp [Fits] <;> decide
  have eqU : u = 47 :=
    (show ∀ t ∈ Finset.range 49, 45 ≤ t → t.Prime → t = 47 by decide +kernel)
      u (Finset.mem_range.mpr (by omega)) ul hu
  subst u
  by_cases highV : 63 ≤ v
  · apply b63 [(3,1),(5,1),(13,d+1),(19,e+1),(43,f+1),(47,a+1)] [(v,b+1),(r,h),(p,i),(q,j)]
    refine ⟨?_,⟨highV,by omega,hv,hv.odd_of_ne_two (by omega),by omega,tail⟩,rfl⟩
    repeat' apply List.Forall₂.cons
    all_goals first | exact List.Forall₂.nil | simp [Fits] <;> decide
  have choiceV : v = 53 ∨ v = 59 ∨ v = 61 :=
    (show ∀ t ∈ Finset.range 63, 49 ≤ t → t.Prime → t = 53 ∨ t = 59 ∨ t = 61 by decide +kernel)
      v (Finset.mem_range.mpr (by omega)) vl hv
  rcases choiceV with rfl|rfl|rfl
  · apply b53 [(3,1),(5,1),(13,d+1),(19,e+1),(43,f+1),(47,a+1),(53,b+1)] [(r,h),(p,i),(q,j)]
    refine ⟨?_,tail,rfl⟩
    repeat' apply List.Forall₂.cons
    all_goals first | exact List.Forall₂.nil | simp [Fits] <;> decide
  · apply b59 [(3,1),(5,1),(13,d+1),(19,e+1),(43,f+1),(47,a+1),(59,b+1)] [(r,h),(p,i),(q,j)]
    refine ⟨?_,tail,rfl⟩
    repeat' apply List.Forall₂.cons
    all_goals first | exact List.Forall₂.nil | simp [Fits] <;> decide
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    unfold excludes
    intro _
    dsimp only
    intro hsize hw hd
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, pow_one, mul_one, ← mul_assoc] at hsize hw hd
    exact Prime61.not_weird hr rl hp hq hp₀ (by omega)
      (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) hsize hw hd
