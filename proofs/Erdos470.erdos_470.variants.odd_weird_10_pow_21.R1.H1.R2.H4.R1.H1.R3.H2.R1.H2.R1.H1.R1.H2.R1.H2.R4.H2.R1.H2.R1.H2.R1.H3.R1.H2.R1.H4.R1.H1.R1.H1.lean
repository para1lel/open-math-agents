import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Tactic

/-! # Branches at 61 after the prefix 3, 5, 13, 19, 23, 31

We extend @para1lel's 47 and 79 branch arguments, based on the search of
Fang, arXiv:2207.12906. A single divisor interval works even when 13 has
higher exponent. For 61 a factor of 13 or 31 excludes excess 30 except at
the fourth power, where a residue table suffices. For 71 and 97 we compute
two-prime obstructions. Deficiency forces the remaining 67 cases into the
supplied branches. -/
namespace OMA.Bridge61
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

private def seed : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31]

private theorem seed_cover : Covers seed.toFinset 110 := by
  have cert : (List.range 49).all (fun i => possible seed (i+31)) = true := by decide +kernel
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
    Omit the eight seed divisors and the product itself. The certificate
    below checks membership and the interval bounds directly. -/
private def extra (P : List ℕ) : List ℕ := ((P.foldl withPrime [1]).drop 8).dropLast

private theorem cover_checked {P : List ℕ} {M n : ℕ}
    (chain : (seed ++ extra P).IsChain (· < ·))
    (divs : (seed ++ extra P).all (fun d => decide (d ∣ M ∧ d < M)) = true)
    (grow : growth 110 (extra P) = true) (hs : n ≤ 110 + (extra P).sum) :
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

private abbrev B : ℕ := 2641665
private def base (s r : ℕ) := B * s * r

private abbrev Start (s : ℕ) := s = 61 ∨ s = 67 ∨ s = 71 ∨ s = 97

private theorem start_bounds {s : ℕ} (hs : Start s) : 61 ≤ s ∧ s ≤ 97 ∧ s.Prime := by
  rcases hs with rfl|rfl|rfl|rfl <;> decide +kernel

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

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 47 ≤ p) : B.Coprime p := by
  rw [show B = 3*5*13*19*23*31 from by decide]
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem coprime_base {s r p : ℕ} (hs : Start s) (rl : 101 ≤ r)
    (hp : p.Prime) (hl : r+2 ≤ p) : (base s r).Coprime p := by
  obtain ⟨_, su, sp⟩ := start_bounds hs
  exact ((coprime_B hp (by omega)).mul_left ((Nat.coprime_primes sp hp).mpr (by omega))).mul_left
    (hp.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega : 0 < r) d; omega)).symm

set_option maxRecDepth 4096 in
private theorem first_cover {s : ℕ} (hs : Start s) : Covers (B*s).properDivisors 151000000 := by
  apply cover_checked (P := [3,5,13,19,23,31,s])
  all_goals rcases hs with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem prefix_cover {s r : ℕ} (hs : Start s) (hr : r.Prime) (rl : 101 ≤ r) (ru : r ≤ 19000) :
    Covers (base s r).properDivisors (150000000*r) := by
  obtain ⟨_, su, sp⟩ := start_bounds hs
  have hc : (B*s).Coprime r := (coprime_B hr (by omega)).mul_left ((Nat.coprime_primes sp hr).mpr (by omega))
  have hd : ∀ x ∈ (B*s).properDivisors, x ∣ B*s := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := (first_cover hs).scale (first_cover hs) (by decide) hr.pos (by omega) (scaled_disjoint hd hr hc)
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro x hx
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) x hx, ?_⟩
  rcases mem_union.mp hx with h | h
  · exact (Nat.mem_properDivisors.mp h).2.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hr.pos

private theorem blocks {s r p q : ℕ} (hs : Start s) (hr : r.Prime) (rl : 101 ≤ r)
    (ru : r ≤ 19000) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000) :
    Covers (base s r*p*q).properDivisors (2*base s r*p + 31) := by
  let M := base s r
  have mp : 0 < M := by rcases hs with rfl|rfl|rfl|rfl <;> unfold M base B <;> omega
  have hcov := prefix_cover hs hr rl ru
  have cp := coprime_base hs rl hp hp₀
  have cq := Nat.coprime_mul_iff_left.mpr
    ⟨coprime_base hs rl hq (hp₀.trans hlt.le), (Nat.coprime_primes hp hq).mpr hlt.ne⟩
  have base_dvd : ∀ d ∈ M.properDivisors, d ∣ M := fun _ h => (Nat.mem_properDivisors.mp h).1
  have bound : 5*(M*p) ≤ 9*((150000000*r-31)*p) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right p (by rcases hs with rfl|rfl|rfl|rfl <;> unfold M base B <;> omega)
  have bound' := Nat.mul_le_mul_left (150000000*r-31) hlt.le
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

-- Stop extending as soon as the next coin might be divisible by k.
private def wide : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 101 ≤ n) && wide (n+d) L

private theorem stop_before {A : Finset ℕ} {L : List ℕ} {k n : ℕ}
    (h : Covers A n) (low : ∀ d ∈ A, d < k) (hl : L.Nodup)
    (hd : ∀ d ∈ L, d ∉ A) (hw : wide n L) (hk : k + 101 ≤ n + L.sum) :
    ∃ F ⊆ A ∪ L.toFinset, (∀ d ∈ F, d < k) ∧ Covers F (k+101) := by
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

private theorem residue {k z : ℕ} (hk : k.Coprime 15) (hne : k ≠ 1) (hu : k ≤ 2400000)
    (zl : 70 ≤ z) (zu : z < 70 + k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ x ∈ T, x = z := by
  by_cases hgt : 57 < k
  · let A := seed.toFinset ∪ ([39,57] : List ℕ).toFinset
    let L : List ℕ := [65, 69, 93, 95, 115, 155, 195, 247, 285, 299, 345, 403, 437, 465, 589, 713, 741, 897, 1209, 1235, 1311, 1495, 1767, 2015, 2139, 2185, 2945, 3565, 3705, 4485, 5681, 6045, 6555, 7657, 8835, 9269, 10695, 13547, 17043, 22971, 27807, 28405, 38285, 40641, 46345, 67735, 85215, 114855, 139035, 176111, 203205, 528333, 880555]
    have init : Covers A 206 := extend_list (L := [39,57]) seed_cover (by decide) (by decide) (by decide)
    have small : ∀ d ∈ A, d < k := fun d h =>
      ((by decide +kernel : ∀ v ∈ A, v ≤ 57) d h).trans_lt hgt
    have sup : k + 101 ≤ 206 + L.sum := le_trans (by omega : k + 101 ≤ 2400101) (by decide)
    obtain ⟨F,hF,km,cov⟩ := stop_before init small (by decide) (by decide) (by decide) sup
    have d : ∀ x ∈ A ∪ L.toFinset, x ∣ B ∧ 0 < x := by decide +kernel
    obtain ⟨T,ht,e⟩ := cov z (by omega) (by omega)
    refine ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (hF (ht h))).1, by decide⟩, ?_, e⟩
    exact fun x h hd => (not_le_of_gt (km _ (ht h))) (Nat.le_of_dvd (d x (hF (ht h))).2 hd)
  by_cases hd : k ∣ B
  · have tab : ∀ i ∈ range 58, i.Coprime 15 → i ∣ B → i ≠ 1 →
        i = 13 ∨ i = 19 ∨ i = 23 ∨ i = 31 := by decide +kernel
    rcases tab k (mem_range.mpr (by omega)) hk hd hne with rfl|rfl|rfl|rfl
    · let L : List ℕ := [1, 3, 5, 15, 19, 23, 31, 57]
      have cert : (List.range 13).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬13 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 23, 31, 39]
      have cert : (List.range 19).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬19 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 31, 39, 57]
      have cert : (List.range 23).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬23 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
    · let L : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 57]
      have cert : (List.range 31).all (fun i => possible L (i+70)) = true := by decide +kernel
      have h := List.all_eq_true.mp cert (z-70) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel zl] at h
      obtain ⟨T, ht, e⟩ := possible_sound (by decide : L.Nodup) h
      have d : ∀ x ∈ L.toFinset, x ∣ B ∧ ¬31 ∣ x := by decide +kernel
      exact ⟨T, fun x h => Nat.mem_divisors.mpr ⟨(d x (ht h)).1, by decide⟩,
        fun x h => (d x (ht h)).2, e⟩
  have small_cover : Covers B.properDivisors 2400000 := cover_checked (P := [3,5,13,19,23,31])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨T, ht, e⟩ := small_cover z (by omega) (by omega)
  exact ⟨T, ht.trans Nat.properDivisors_subset_divisors,
    fun x h d => hd (d.trans (Nat.mem_properDivisors.mp (ht h)).1), e⟩

private theorem lift_blocks {k s r p q : ℕ} (hs : Start s) (hr : r.Prime) (rl : 101 ≤ r) (ru : r ≤ 19000) (kp : 0 < k)
    (ku : k ≤ 2400000) (ck : k.Coprime 15) (hp : p.Prime) (hq : q.Prime)
    (hp₀ : r+2 ≤ p) (hlt : p < q) (hu : q ≤ 400000000)
    (z : ℕ) (lo : 31 ≤ z) (hi : z ≤ 2*base s r*p*k) :
    ∃ T ⊆ (base s r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have block := blocks hs hr rl ru hp hq hp₀ hlt hu
  by_cases hone : k = 1
  · subst k
    rw [mul_one] at hi ⊢
    exact block z lo (by omega)
  have hm : B ∣ base s r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _) _
  have mlt : B < base s r*p*q*k := by
    have h : B < base s r := by rcases hs with rfl|rfl|rfl|rfl <;> unfold base B <;> omega
    exact h.trans_le ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))
  have sub : B.divisors ⊆ (base s r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide) hd').trans_lt mlt⟩
  by_cases hsmall : z + 31 ≤ 15000000000
  · have sub' : (base s r).properDivisors ⊆ (base s r*p*q*k).properDivisors := by
      have pos : 0 < base s r := by rcases hs with rfl|rfl|rfl|rfl <;> unfold base B <;> omega
      have dt : base s r ∣ base s r*p*q*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
      have hn := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos hp.pos) hq.pos) kp
      intro d hd
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨dvd.trans dt, lt.trans_le (Nat.le_of_dvd hn dt)⟩
    exact ((prefix_cover hs hr rl ru).mono sub') z lo (by omega)
  let y := (z-70)/k
  have yli : 31 ≤ y := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have yhi : y ≤ 2*(base s r)*p := Nat.le_of_mul_le_mul_right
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

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private def factor (s r e f a b c : ℕ) := 19^e * 23^f * 31^a * s^b * r^c
private def six (s r e f a b c : ℕ) := 56 * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom s (b+1) * geom r (c+1)
private def coeff (s r : ℕ) := 224 * 24 * 32 * (1+s) * (1+r)
private def reduced (n : ℕ) := if 5 ∣ n then n/5 else n
private def num (s r : ℕ) := 176111 * s * r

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

private def residue71_107 : ℕ → ℕ
  | 19 => 34587588727
  | 23 => 17361673715
  | 31 => 26656260235
  | 71 => 47362297859
  | 361 => 144903723661
  | 437 => 1493816821409
  | 529 => 525635796613
  | 589 => 1838271329449
  | 713 => 832509979565
  | 1349 => 2688651095633
  | 1633 => 1353009510133
  | 2201 => 1994640250781
  | 5041 => 3143496412261
  | 6859 => 13282270367455
  | 8303 => 7556115422459
  | 10051 => 9989003217415
  | 11191 => 13692198805459
  | 11449 => 10181706739453
  | 12167 => 11451269372867
  | 13547 => 35572239726143
  | 16399 => 19002504961243
  | 25631 => 24846914956427
  | 29791 => 29179094140747
  | 31027 => 46440982967767
  | 37559 => 40180845141203
  | 41819 => 264598573223567
  | 50623 => 60747655489771
  | 95779 => 189463259439271
  | 115943 => 107588973570275
  | 130321 => 108747781752709
  | 156271 => 35939890852603
  | 157757 => 947671239777401
  | 190969 => 26532684534973
  | 212629 => 955301205920065
  | 217531 => 278134601897647
  | 231173 => 308073074060177
  | 257393 => 246418023819173
  | 263327 => 264576024691211
  | 311581 => 6095079250201
  | 354919 => 81838455979363
  | 357911 => 314330838159347
  | 377177 => 48566725119965
  | 486989 => 3066194402541737
  | 566029 => 677311523789545
  | 589513 => 274384253979565
  | 685193 => 140896089861869
  | 713621 => 149449753970753
  | 794561 => 159884502507029
  | 812879 => 1072296688524443
  | 863857 => 120679665128101
  | 961837 => 2690655841624297
  | 1164329 => 597507112834253
  | 1225043 => 425953914062903
  | 1819801 => 623836245292957
  | 2115161 => 2519815233962717
  | 2202917 => 10859905652125169
  | _ => 0

private def residue71_109 : ℕ → ℕ
  | 19 => 10140568721
  | 23 => 14597563957
  | 31 => 20151352541
  | 71 => 28062021541
  | 109 => 12345298415
  | 361 => 112380083531
  | 437 => 584533686679
  | 529 => 249065115539
  | 589 => 279662718287
  | 713 => 76550993707
  | 1349 => 1415641657447
  | 1633 => 1470613555107
  | 2071 => 6582615658037
  | 2201 => 249720194491
  | 2507 => 637952987113
  | 3379 => 2490723377201
  | 5041 => 4732481014451
  | 6859 => 1590617321
  | 7739 => 8546124529945
  | 8303 => 8431666125037
  | 10051 => 13309646316161
  | 11191 => 5409186032981
  | 12167 => 2899327352293
  | 13547 => 3870059933065
  | 16399 => 18922959417869
  | 25631 => 10573547356381
  | 29791 => 16084616589341
  | 31027 => 2799638072369
  | 37559 => 18751686887509
  | 39349 => 40049309553047
  | 41819 => 14116796038969
  | 47633 => 233556730394515
  | 50623 => 49431756391037
  | 57661 => 22000973402111
  | 64201 => 215111584051499
  | 77717 => 79394571284215
  | 95779 => 83715834830561
  | 115943 => 52649386438597
  | 130321 => 144887901453971
  | 147041 => 210146356055971
  | 156271 => 48330530353901
  | 157757 => 177137973838591
  | 177997 => 41471565412943
  | 190969 => 205739312934299
  | 212629 => 197789231078903
  | 231173 => 30354481957159
  | 239909 => 195783107009479
  | 257393 => 263309140039027
  | 311581 => 381878645719391
  | 357911 => 10626067309621
  | 377177 => 138288549664123
  | 486989 => 506150940453199
  | 549469 => 516516481729439
  | 566029 => 348680620054799
  | 589513 => 68226750909227
  | 685193 => 757991592345067
  | 713621 => 102873500619511
  | 747631 => 3226579342131437
  | 794561 => 117246273063811
  | 863857 => 1098232932295283
  | 905027 => 1087867865311873
  | 961837 => 276961505577215
  | 1095559 => 1173431870039525
  | 1164329 => 530005311081739
  | 1219819 => 1353782362242953
  | 1326203 => 72390770997337
  | 1476623 => 1300894100034061
  | 1787491 => 310978499253281
  | 1819801 => 1215948579998651
  | 2115161 => 2030292699317371
  | 2202917 => 339343742319559
  | _ => 0

private def residue97_101 : ℕ → ℕ
  | 19 => 81942238703
  | 23 => 12239517259
  | 31 => 11099303843
  | 97 => 158329908701
  | 101 => 161818779001
  | 361 => 141249750581
  | 437 => 1550119237609
  | 529 => 183211886573
  | 589 => 4853747344433
  | 713 => 791540400853
  | 1843 => 5897583069263
  | 1919 => 726170711491
  | 2231 => 1294615531051
  | 2323 => 3582353975535
  | 3007 => 3493567320707
  | 3131 => 5248954096999
  | 6859 => 20823148099991
  | 8303 => 5626745606035
  | 9409 => 3550998761213
  | 9797 => 10709871498265
  | 10051 => 11313461827583
  | 10201 => 11248348984709
  | 11191 => 5122666274603
  | 12167 => 8447158834843
  | 13547 => 21720690286327
  | 16399 => 4862448629363
  | 29791 => 42034862240867
  | 35017 => 37412893083221
  | 36461 => 51960710162833
  | 42389 => 312381210440329
  | 44137 => 236905304600885
  | 51313 => 2308684669709
  | 53429 => 41907241303273
  | 57133 => 418882747990097
  | 59489 => 84816008401885
  | 69161 => 13487498299381
  | 72013 => 66755162648561
  | 130321 => 111710211873005
  | 157757 => 207890349216385
  | 178771 => 109200694523567
  | 186143 => 912937212567715
  | 190969 => 223201293401573
  | 193819 => 546292937086727
  | 212629 => 1448433984728201
  | 216407 => 240593880343051
  | 225331 => 303929821380431
  | 231173 => 561188363881561
  | 234623 => 392202663206083
  | 257393 => 219745475526925
  | 291679 => 61546420784483
  | 303707 => 227234607683527
  | 311581 => 218250852118049
  | 316231 => 529856710534619
  | 377177 => 358978609259653
  | 566029 => 613288784974961
  | 665323 => 1176186317827319
  | 685193 => 839634362316949
  | 692759 => 1847537347370059
  | 805391 => 161243112674419
  | 838603 => 1191839519478935
  | 950309 => 391272840416953
  | 974947 => 1545765357081695
  | 989497 => 1574513067693989
  | 1015151 => 1630470998845075
  | 1085527 => 1797855537510155
  | 1130291 => 346878347507791
  | 1180199 => 1931160172785787
  | 1228867 => 646615083897599
  | 1314059 => 6178136005396183
  | 1368247 => 513376052035307
  | 1590703 => 2237648062477139
  | 1656299 => 2382961792241143
  | _ => 0

private def residue97_103 : ℕ → ℕ
  | 103 => 176625812257
  | 1957 => 1577768066683
  | 2369 => 1473188092295
  | 3193 => 1885190440639
  | 9991 => 17510480632513
  | 37183 => 14636559140089
  | 45011 => 124761254983997
  | 54487 => 14729936199697
  | 60667 => 145966668291877
  | 73439 => 119383073037593
  | 189829 => 1004701907856475
  | 229793 => 339091880636135
  | 309721 => 300032534940703
  | 706477 => 3085987983384643
  | 855209 => 796229934042479
  | 969127 => 1623364561835617
  | 1035253 => 1210932185729995
  | 1092727 => 233345230560433
  | 1152673 => 1748504989798375
  | 1253201 => 32643752471063
  | 1395341 => 12019668454298627
  | 1689097 => 426409783394767
  | _ => 0

private def residue97_107 : ℕ → ℕ
  | 19 => 149924981921
  | 23 => 9636289669
  | 31 => 41015770541
  | 97 => 16104177875
  | 361 => 288699219707
  | 437 => 936190884871
  | 529 => 263126822339
  | 589 => 412536492863
  | 713 => 632919046363
  | 1843 => 1871782917185
  | 2231 => 1807367896741
  | 3007 => 4646622450893
  | 6859 => 42381091648121
  | 8303 => 12486966248125
  | 9409 => 12283412716979
  | 10051 => 6278840365457
  | 11191 => 15624988890533
  | 11449 => 14830319059979
  | 12167 => 13182391074613
  | 13547 => 32220675955033
  | 16399 => 26730313014749
  | 29791 => 41510306745581
  | 35017 => 35846162459867
  | 42389 => 292650434926951
  | 51313 => 48355584077987
  | 57133 => 435783705113759
  | 69161 => 19813209516091
  | 130321 => 144980188236995
  | 157757 => 227696031175663
  | 178771 => 156968076140513
  | 190969 => 119451649025099
  | 212629 => 1255228254833255
  | 216407 => 352548895855813
  | 217531 => 383067166268201
  | 231173 => 1977550475818135
  | 257393 => 65745082948003
  | 263327 => 87133813424173
  | 291679 => 423036621078509
  | 311581 => 167211371898959
  | 354919 => 367651321167509
  | 377177 => 55981025787691
  | 566029 => 612197413529855
  | 665323 => 4708894975248665
  | 685193 => 995230939576987
  | 805391 => 933232686182365
  | 974947 => 754433266908977
  | 1085527 => 1945323124341701
  | 1110553 => 1542868167216107
  | 1180199 => 417597912272725
  | 1225043 => 1130765712454369
  | 1314059 => 6443801355038041
  | 1590703 => 1667216169639677
  | _ => 0

private def residue97_109 : ℕ → ℕ
  | 19 => 27134387095
  | 23 => 5389529491
  | 31 => 24472393003
  | 97 => 53680456789
  | 109 => 10269697513
  | 361 => 294264219373
  | 437 => 120604835969
  | 529 => 648830639077
  | 589 => 488171064457
  | 713 => 516907422221
  | 1843 => 3200889460471
  | 2071 => 1710902741395
  | 2231 => 3596215111283
  | 2507 => 1851729449471
  | 3007 => 3844318631179
  | 3379 => 5646691088119
  | 6859 => 3379876805887
  | 8303 => 4163612946331
  | 9409 => 571587205237
  | 10051 => 12007272227623
  | 10573 => 19216228651657
  | 11191 => 312674043763
  | 12167 => 609698121059
  | 13547 => 19557683504831
  | 16399 => 12650837887867
  | 29791 => 53848441053163
  | 35017 => 39338244235789
  | 39349 => 54318904127617
  | 42389 => 38980853918753
  | 47633 => 101410154404325
  | 51313 => 92224833460741
  | 57133 => 93124989872041
  | 57661 => 34611056889433
  | 64201 => 365134016467981
  | 69161 => 118688378176493
  | 77717 => 69000824577953
  | 130321 => 17687465247973
  | 157757 => 58793960147801
  | 178771 => 243699639379543
  | 190969 => 154709943696157
  | 200887 => 532066883305075
  | 212629 => 7116771149857
  | 216407 => 139631985006419
  | 231173 => 48041141048177
  | 243179 => 245835615684191
  | 257393 => 353104860738821
  | 291679 => 532341000840427
  | 311581 => 472054941355513
  | 327763 => 169174937139799
  | 377177 => 40560948500669
  | 566029 => 855260442228937
  | 665323 => 200252411275615
  | 685193 => 1188896231096781
  | 747631 => 4106736074397595
  | 805391 => 1438256399663483
  | 905027 => 564610420411175
  | 974947 => 1493821486526599
  | 1025581 => 1523610721501993
  | 1085527 => 1989185696270419
  | 1095559 => 937919109430627
  | 1180199 => 1596639181020227
  | 1219819 => 2232671024185183
  | 1314059 => 940203325741103
  | 1326203 => 1471535549414159
  | 1476623 => 3750397105689947
  | 1590703 => 1782715919090011
  | 1787491 => 336048514958983
  | _ => 0

private def residue97_113 : ℕ → ℕ
  | 1442897 => 126945203451601
  | _ => 0

private def residue97_127 : ℕ → ℕ
  | 23 => 28233173225
  | 31 => 58729060657
  | 97 => 120352608079
  | 127 => 156587785105
  | 361 => 376059279511
  | 529 => 562498952959
  | 713 => 180154906103
  | 2231 => 732251682185
  | 2921 => 2343927241367
  | 3007 => 3334621219537
  | 3937 => 44284297807
  | 6859 => 20020619714029
  | 8303 => 5484644883329
  | 9409 => 17948961533359
  | 11191 => 7998801827977
  | 12167 => 14446424047961
  | 12319 => 11934890584369
  | 16129 => 1261753138159
  | 16399 => 30249577989409
  | 29791 => 61006634217841
  | 35017 => 70964246920183
  | 45847 => 2475495963625
  | 51313 => 76532663098207
  | 67183 => 100023060160897
  | 69161 => 111240079553879
  | 90551 => 39876878410121
  | 157757 => 524664422887579
  | 190969 => 323852809431079
  | 212629 => 2086617675804787
  | 216407 => 280105017779753
  | 257393 => 263750647296095
  | 283337 => 384606512803319
  | 291679 => 79491828555889
  | 370967 => 533147658727913
  | 377177 => 576434368130951
  | 381889 => 121721635314607
  | 499999 => 96078628538929
  | 665323 => 6422653683611917
  | 685193 => 229527264102327
  | 805391 => 966297159315233
  | 871093 => 6560242987522963
  | 1054481 => 1420234924274687
  | 1085527 => 566153737627945
  | 1180199 => 711640804082681
  | 1194943 => 2143715425745617
  | 1421257 => 2268459117593335
  | 1545209 => 1094599734172199
  | 1564513 => 2711529075875407
  | 1590703 => 999702524918977
  | 2048383 => 85039134035089
  | 2082673 => 3420687437292127
  | _ => 0

private def witness : ℕ → ℕ → ℕ → ℕ
  | 71, 107 => residue71_107
  | 71, 109 => residue71_109
  | 97, 101 => residue97_101
  | 97, 103 => residue97_103
  | 97, 107 => residue97_107
  | 97, 109 => residue97_109
  | 97, 113 => residue97_113
  | 97, 127 => residue97_127
  | _, _ => fun _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem larger {s r e f a b c t y : ℕ} (hr : (s = 71 ∧ r = 107) ∨ (s = 71 ∧ r = 109) ∨ (s = 97 ∧ r = 101) ∨ (s = 97 ∧ r = 103) ∨ (s = 97 ∧ r = 107) ∨ (s = 97 ∧ r = 109) ∨ (s = 97 ∧ r = 113) ∨ (s = 97 ∧ r = 127))
    (hm : factor s r e f a b c ≤ 2400000)
    (he : num s r * factor s r e f a b c * t + 1 = reduced (six s r e f a b c) * y)
    (hl : base s r * factor s r e f a b c * t < 10^21) :
    ((s = 71 ∧ r = 107) ∨ (s = 71 ∧ r = 109) ∨ (s = 97 ∧ r = 101) ∨ (s = 97 ∧ r = 107) ∨ (s = 97 ∧ r = 109) ∨ (s = 97 ∧ r = 127)) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have sp : 0 < s := by omega
  have pos : 0 < r := by omega
  have fp : 0 < factor s r e f a b c := by unfold factor; positivity
  have low : ∀ n : ℕ, n ∣ factor s r e f a b c → n ≤ 2400000 := fun _ h => (Nat.le_of_dvd fp h).trans hm
  have he' : e < 5 := by
    by_contra! h
    have hh := low (19^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 19 h) _) _) _) _)
    exact absurd hh (by decide)
  have hf : f < 5 := by
    by_contra! h
    have hh := low (23^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 23 h) _) _) _) _)
    exact absurd hh (by decide)
  have ha : a < 5 := by
    by_contra! h
    have hh := low (31^5) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 31 h) _) _) _)
    exact absurd hh (by decide)
  have hb : b < 4 := by
    by_contra! h
    have hh := low (s^4) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow s h) _) _)
    have := Nat.pow_le_pow_left (by omega : 71 ≤ s) 4
    omega
  have hc : c < 4 := by
    by_contra! h
    have hh := low (r^4) (dvd_mul_of_dvd_right (pow_dvd_pow r h) _)
    have := Nat.pow_le_pow_left (by omega : 101 ≤ r) 4
    omega
  have tab : ∀ e ∈ range 5, ∀ f ∈ range 5, ∀ a ∈ range 5, ∀ b ∈ range 4, ∀ c ∈ range 4,
      factor s r e f a b c ≤ 2400000 →
      (((s = 71 ∧ r = 107) ∨ (s = 71 ∧ r = 109) ∨ (s = 97 ∧ r = 101) ∨ (s = 97 ∧ r = 107) ∨ (s = 97 ∧ r = 109) ∨ (s = 97 ∧ r = 127)) ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
      rulesOut (reduced (six s r e f a b c)) (num s r * factor s r e f a b c) (witness s r (factor s r e f a b c)) := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  refine (tab e (mem_range.mpr he') f (mem_range.mpr hf) a (mem_range.mpr ha)
    b (mem_range.mpr hb) c (mem_range.mpr hc) hm).resolve_right ?_
  intro bad
  have hbase : 15*num s r = base s r := by unfold num base B; ring
  exact ruled bad he (by rw [← mul_assoc, hbase]; exact hl)

-- For the squarefree prefix, solve for the product and divisor sum of
-- the last two prime powers. At most thirty-eight pairs of values remain.
private def impossible (m t y i j : ℕ) : Bool :=
  (List.range m).all fun x => (List.range m).all fun z =>
    decide (x^(i+1)*z^(j+1) % m = t % m → geom x (i+1)*geom z (j+1) % m ≠ y % m)

private def moduli : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 71, 107, 0, 0 => [5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 11, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 9, 2]
  | 71, 107, 1, 0 => [4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 5, 2, 4, 2]
  | 71, 107, 2, 0 => [7, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 8, 2, 3, 2, 17, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 8, 2]
  | 71, 107, 1, 1 => [2, 3, 2, 8, 2, 5, 2, 3, 2, 7, 2, 8, 2, 3, 2, 5, 2, 5, 2, 3, 2, 8, 2, 7, 2, 3, 2, 5, 2, 8, 2, 3, 2, 7, 2, 5, 2, 3]
  | 71, 109, 0, 0 => [2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3]
  | 71, 109, 1, 0 => [2, 3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3]
  | 71, 109, 2, 0 => [2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 8, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3]
  | 71, 109, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 97, 101, 0, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2]
  | 97, 101, 1, 0 => [3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2]
  | 97, 101, 2, 0 => [3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2]
  | 97, 101, 1, 1 => [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3]
  | 97, 107, 0, 0 => [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 97, 107, 1, 0 => [2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3]
  | 97, 107, 2, 0 => [2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 4, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 4, 2, 3]
  | 97, 107, 1, 1 => [3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 2]
  | 97, 109, 0, 0 => [2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3]
  | 97, 109, 1, 0 => [2, 16, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 7]
  | 97, 109, 2, 0 => [2, 4, 2, 5, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4]
  | 97, 109, 1, 1 => [5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2, 5, 2, 3, 2, 5, 2]
  | 97, 127, 0, 0 => [2, 4, 2, 5, 2, 3, 2, 13, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 7, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4]
  | 97, 127, 1, 0 => [2, 4, 2, 3, 2, 4, 2, 9, 2, 3, 2, 8, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 7, 2, 3, 2, 8, 2, 4]
  | 97, 127, 2, 0 => [2, 4, 2, 3, 2, 4, 2, 19, 2, 3, 2, 5, 2, 4, 2, 3, 2, 4, 2, 8, 2, 3, 2, 9, 2, 4, 2, 3, 2, 4, 2, 5, 2, 3, 2, 5, 2, 4]
  | 97, 127, 1, 1 => [4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2, 3, 2, 4, 2, 4, 2]
  | _, _, _, _ => []

private def t₀ : ℕ → ℕ → ℕ
  | 71, 107 => 8827093
  | 71, 109 => 967978691
  | 97, 101 => 635691197
  | 97, 107 => 409079795
  | 97, 109 => 1484579893
  | 97, 127 => 1702415599
  | _, _ => 0

private def y₀ : ℕ → ℕ → ℕ
  | 71, 107 => 8828376
  | 71, 109 => 968283891
  | 97, 101 => 637808500
  | 97, 107 => 410668087
  | 97, 109 => 1490597163
  | 97, 127 => 1711521049
  | _, _ => 0

private def tailProduct (s r j : ℕ) := t₀ s r + coeff s r * j
private def tailSum (s r j : ℕ) := y₀ s r + num s r * j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem table {s r : ℕ} (hr : (s = 71 ∧ r = 107) ∨ (s = 71 ∧ r = 109) ∨ (s = 97 ∧ r = 101) ∨ (s = 97 ∧ r = 107) ∨ (s = 97 ∧ r = 109) ∨ (s = 97 ∧ r = 127)) :
    ∀ w ∈ range 38, ∀ i ∈ range 3, ∀ j ∈ range 2, j ≤ i → i+j ≤ 2 →
      let m := (moduli s r i j).getD w 0
      0 < m ∧ impossible m (tailProduct s r w) (tailSum s r w) i j = true := by
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem geom_mod {x y m : ℕ} (h : x ≡ y [MOD m]) (a : ℕ) : geom x a ≡ geom y a [MOD m] := by
  induction a with
  | zero => exact Nat.ModEq.refl _
  | succ a ih => rw [geom, geom]; exact ih.add (h.pow _)

private theorem obstruct {s r w i j : ℕ} (hr : (s = 71 ∧ r = 107) ∨ (s = 71 ∧ r = 109) ∨ (s = 97 ∧ r = 101) ∨ (s = 97 ∧ r = 107) ∨ (s = 97 ∧ r = 109) ∨ (s = 97 ∧ r = 127)) (hw : w < 38) (p q : ℕ)
    (hij : i+j ≤ 2) (hji : j ≤ i)
    (ht : tailProduct s r w = p^(i+1)*q^(j+1))
    (hy : tailSum s r w = geom p (i+1)*geom q (j+1)) : False := by
  obtain ⟨hm, h⟩ := table hr w (mem_range.mpr hw) i (mem_range.mpr (by omega))
    j (mem_range.mpr (by omega)) hji hij
  let m := (moduli s r i j).getD w 0
  have check := List.all_eq_true.mp (List.all_eq_true.mp h (p%m)
    (List.mem_range.mpr (Nat.mod_lt _ hm))) (q%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  have hp : p%m ≡ p [MOD m] := Nat.mod_mod ..
  have hq : q%m ≡ q [MOD m] := Nat.mod_mod ..
  rw [ht, hy] at check
  exact of_decide_eq_true check ((hp.pow _).mul (hq.pow _)) ((geom_mod hp _).mul (geom_mod hq _))

private theorem residueClass {s r t y : ℕ} (hr : (s = 71 ∧ r = 107) ∨ (s = 71 ∧ r = 109) ∨ (s = 97 ∧ r = 101) ∨ (s = 97 ∧ r = 107) ∨ (s = 97 ∧ r = 109) ∨ (s = 97 ∧ r = 127))
    (hs : base s r * t < 10^21) (he : num s r * t + 1 = coeff s r * y) :
    ∃ j < 38, tailProduct s r j = t ∧ tailSum s r j = y := by
  have data : t₀ s r < coeff s r ∧ Nat.gcd (coeff s r) (num s r) = 1 ∧
      num s r * t₀ s r + 1 = coeff s r * y₀ s r ∧ 10^21 ≤ base s r * tailProduct s r 38 := by
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  obtain ⟨lt, cop, base_eq, max_bound⟩ := data
  have hmod : num s r * t + 1 ≡ num s r * t₀ s r + 1 [MOD coeff s r] := by
    rw [he, base_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have rem := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod)
  let j := t / coeff s r
  have tr : tailProduct s r j = t := by
    unfold Nat.ModEq at rem
    rw [Nat.mod_eq_of_lt lt] at rem
    unfold tailProduct j
    rw [← rem, Nat.mod_add_div]
  refine ⟨j, ?_, tr, ?_⟩
  · by_contra! h
    have tl : tailProduct s r 38 ≤ t := (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans tr.le
    exact (not_le_of_gt hs) (max_bound.trans (Nat.mul_le_mul_left _ tl))
  · apply Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt lt)
    rw [← he, ← tr]
    unfold tailSum tailProduct
    rw [mul_add, ← base_eq, mul_add]
    ring

private theorem noThirty {s r p q i j : ℕ} (hr : (s = 71 ∧ r = 107) ∨ (s = 71 ∧ r = 109) ∨ (s = 97 ∧ r = 101) ∨ (s = 97 ∧ r = 107) ∨ (s = 97 ∧ r = 109) ∨ (s = 97 ∧ r = 127))
    (hp : 187 ≤ p) (hcp : p ≤ q)
    (hs : base s r * (p^(i+1)*q^(j+1)) < 10^21)
    (he : num s r * (p^(i+1)*q^(j+1)) + 1 = coeff s r * (geom p (i+1)*geom q (j+1))) : False := by
  obtain ⟨w, hw, tr, yr⟩ := residueClass hr hs he
  have sum : i+j ≤ 2 := by
    by_contra! hh
    have low := Nat.mul_le_mul (le_refl (p^(i+1))) (Nat.pow_le_pow_left hcp (j+1))
    rw [← pow_add] at low
    have high := (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 ≤ i+1+(j+1))).trans low
    have lowM : 20000000000 ≤ base s r := by rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    exact absurd ((Nat.mul_le_mul lowM ((Nat.pow_le_pow_left hp 5).trans high)).trans_lt hs) (by decide)
  rcases le_total j i with hj|hi
  · exact obstruct hr hw p q sum hj tr yr
  · exact obstruct hr hw q p (by omega) hi (by rw [tr, mul_comm]) (by rw [yr, mul_comm])

private def core (s r d e f a b c : ℕ) : ℕ :=
  3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*s^(b+1)*r^(c+1)

private theorem core_pos {s r : ℕ} (rl : s+2 ≤ r) (hss : Start s) (d e f a b c : ℕ) : 0 < core s r d e f a b c := by
  have : 0 < r := by omega
  have hs := (start_bounds hss).1
  unfold core; positivity

private theorem core0 (s r : ℕ) : core s r 0 0 0 0 0 0 = base s r := by
  unfold core base B; ring

private theorem core_split (s r d e f a b c : ℕ) : core s r d e f a b c = base s r * 13^d * factor s r e f a b c := by
  unfold core base B factor; ring

private theorem core_dvd {s r d e f a b c d' e' f' a' b' c' : ℕ}
    (hd : d ≤ d') (he : e ≤ e') (hf : f ≤ f') (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    core s r d e f a b c ∣ core s r d' e' f' a' b' c' := by
  unfold core
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (dvd_refl _) (pow_dvd_pow _ (Nat.succ_le_succ hd))) (pow_dvd_pow _ (Nat.succ_le_succ he)))
    (pow_dvd_pow _ (Nat.succ_le_succ hf))) (pow_dvd_pow _ (Nat.succ_le_succ ha)))
    (pow_dvd_pow _ (Nat.succ_le_succ hb))) (pow_dvd_pow _ (Nat.succ_le_succ hc))

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem core_sum {s r : ℕ} (hr : r.Prime) (rl : s+2 ≤ r) (hss : Start s) (d e f a b c : ℕ) :
    ∑ x ∈ (core s r d e f a b c).divisors, x =
    24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom s (b+1) * geom r (c+1) := by
  obtain ⟨sl,su,sp⟩ := start_bounds hss
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)*s^(b+1)) (r^(c+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    repeat' apply And.intro
    all_goals exact (hr.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by omega) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)*31^(a+1)) (s^(b+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    rcases hss with rfl|rfl|rfl|rfl <;> decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)*23^(f+1)) (31^(a+1)) from by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
      Nat.coprime_pow_right_iff (Nat.succ_pos _)]
    decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3*5*13^(d+1)*19^(e+1)) (23^(f+1)) from by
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
    geom_eq (by decide : Nat.Prime 23), geom_eq (by decide : Nat.Prime 31),
    geom_eq sp, geom_eq hr]
  have e3 : ∑ x ∈ Nat.divisors 3, x = 4 := by decide
  have e5 : ∑ x ∈ Nat.divisors 5, x = 6 := by decide
  rw [e3,e5]

private theorem calc_sum {s r : ℕ} (hr : r.Prime) (rl : 101 ≤ r) (hss : Start s) (e f a b c : ℕ) :
    ∑ x ∈ (core s r 0 e f a b c).divisors, x = 6 * six s r e f a b c := by
  rw [core_sum hr (by have := (start_bounds hss).2.1; omega) hss]
  unfold six
  simp only [← mul_assoc]
  rfl

private theorem core_coprime {s r p : ℕ} (rl : 101 ≤ r) (hss : Start s) (hp : p.Prime) (hl : r+2 ≤ p)
    (d e f a b c : ℕ) : (core s r d e f a b c).Coprime p := by
  have hh := coprime_base hss rl hp hl
  rw [← core0] at hh
  unfold core at hh ⊢
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)] at hh ⊢
  exact hh

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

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

private theorem lower {s r e f a b c p q i j : ℕ}
    (hsml : (s = 71 ∧ r = 107) ∨ (s = 71 ∧ r = 109) ∨ (s = 97 ∧ r = 101) ∨ (s = 97 ∧ r = 103) ∨ (s = 97 ∧ r = 107) ∨ (s = 97 ∧ r = 109) ∨ (s = 97 ∧ r = 113) ∨ (s = 97 ∧ r = 127))
    (hp : 187 ≤ p) (hcp : p ≤ q) (hfac : factor s r e f a b c ≤ 2400000)
    (hs : base s r * factor s r e f a b c * (p^(i+1)*q^(j+1)) < 10^21)
    (he : 6 * six s r e f a b c * (geom p (i+1)*geom q (j+1)) =
      2*(base s r * factor s r e f a b c * (p^(i+1)*q^(j+1))) + 30) : False := by
  let t := p^(i+1)*q^(j+1)
  let y := geom p (i+1)*geom q (j+1)
  have hbase : 2*base s r = 30*num s r := by unfold base B num; ring
  have he' : 6 * (six s r e f a b c * y) = 30 * (num s r * factor s r e f a b c * t) + 30 := by
    simpa only [← mul_assoc, t, y, hbase] using he
  have claim : six s r e f a b c * y = 5*(num s r * factor s r e f a b c * t + 1) := by omega
  obtain ⟨w, hw⟩ := reduce5 claim
  obtain ⟨h6, rfl, rfl, rfl, rfl, rfl⟩ := larger hsml hfac hw hs
  rw [show factor s r 0 0 0 0 0 = 1 by simp [factor], mul_one] at hs claim
  have key : six s r 0 0 0 0 0 = 5 * coeff s r := by
    rcases h6 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rw [key, mul_assoc] at claim
  exact noThirty h6 hp hcp hs (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) claim.symm)

private def witness4 : ℕ → ℕ
  | 139 => 98113478207491
  | 149 => 236338695886301
  | 157 => 149117567329237
  | 163 => 262303132781803
  | 167 => 231485141234807
  | 173 => 298877122713413
  | 179 => 142749586071131
  | 191 => 117501609770399
  | 193 => 278821540384993
  | 197 => 81691892149037
  | 199 => 74129254603351
  | 211 => 254416063804219
  | 223 => 242072067937663
  | 239 => 24841009057391
  | 241 => 430865218945969
  | 251 => 216418720564499
  | 257 => 204751428212897
  | 263 => 388746175925783
  | 269 => 523590387035621
  | 271 => 269253221399119
  | 277 => 604616832074077
  | 281 => 566071644071369
  | 283 => 654469452486643
  | 293 => 367985227817933
  | _ => 0

private theorem fourth {r d e f a c t y : ℕ} (hr : r.Prime) (rl : 139 ≤ r)
    (hfac : 13^d * factor 61 r e f a 3 c ≤ 2400000)
    (hl : base 61 r * 13^d * factor 61 r e f a 3 c * t < 10^21) (low : r*r ≤ t)
    (he : 24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 61 4 * geom r (c+1) * y =
      2*(base 61 r * 13^d * factor 61 r e f a 3 c * t) + 30) : False := by
  have pos : 0 < r := by omega
  let m := 13^d * 19^e * 23^f * 31^a * r^c
  have mp : 0 < m := by unfold m; positivity
  have small : m * 61^3 ≤ 2400000 := by
    convert hfac using 1
    unfold m factor
    ring
  have eq : d = 0 ∧ e = 0 ∧ f = 0 ∧ a = 0 ∧ c = 0 := by
    have all : ∀ p i : ℕ, 13 ≤ p → p^i ∣ m → i = 0 := by
      intro p i pl dv
      by_contra! h
      have lt := Nat.le_of_dvd mp ((pow_dvd_pow p (by omega : 1 ≤ i)).trans dv)
      rw [pow_one] at lt
      omega
    have dv : ∀ x : ℕ, x ∣ 13^d ∨ x ∣ 19^e ∨ x ∣ 23^f ∨ x ∣ 31^a ∨ x ∣ r^c → x ∣ m := by
      unfold m
      intro x hx
      rcases hx with h|h|h|h|h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h) _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
      · exact dvd_mul_of_dvd_right h _
    exact ⟨all 13 d le_rfl (dv _ (by simp)), all 19 e (by decide) (dv _ (by simp)),
      all 23 f (by decide) (dv _ (by simp)), all 31 a (by decide) (dv _ (by simp)), all r c (by omega) (dv _ (by simp))⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
  simp only [pow_zero, mul_one] at hl he
  have ru : r < 302 := by
    by_contra! rr
    have x := Nat.mul_le_mul (Nat.mul_le_mul_right (61^3) (Nat.mul_le_mul_left (B*61) rr))
      ((Nat.mul_le_mul rr rr).trans low)
    simp only [factor, pow_zero, mul_one, one_mul] at hl
    exact absurd (x.trans_lt hl) (by decide)
  have tab : ∀ r ∈ range 302, 139 ≤ r → r.Prime → rulesOut (reduced (six 61 r 0 0 0 3 0))
      (num 61 r * factor 61 r 0 0 0 3 0) (witness4 r) := by decide +kernel
  have hbase : 2*base 61 r = 30*num 61 r := by unfold base B num; ring
  have he' : 6 * (six 61 r 0 0 0 3 0 * y) = 30 * (num 61 r * factor 61 r 0 0 0 3 0 * t) + 30 := by
    unfold six
    simp only [← mul_assoc, hbase] at he ⊢
    exact he
  have claim : six 61 r 0 0 0 3 0 * y = 5*(num 61 r * factor 61 r 0 0 0 3 0 * t + 1) := by omega
  obtain ⟨w, hw⟩ := reduce5 claim
  refine ruled (tab r (mem_range.mpr ru) rl hr) hw ?_
  rw [← mul_assoc, show 15*num 61 r = base 61 r by unfold num base B; ring]
  exact hl

private theorem special {r d e f a b c t y : ℕ} (hr : r.Prime) (rl : 139 ≤ r)
    (hfac : 13^d * factor 61 r e f a b c ≤ 2400000)
    (hl : base 61 r * 13^d * factor 61 r e f a b c * t < 10^21) (low : r*r ≤ t)
    (he : 24 * geom 13 (d+1) * geom 19 (e+1) * geom 23 (f+1) * geom 31 (a+1) * geom 61 (b+1) * geom r (c+1) * y =
      2*(base 61 r * 13^d * factor 61 r e f a b c * t) + 30) : False := by
  have lim : b ≤ 3 := by
    by_contra! h
    have pos : 0 < r := by omega
    have dv : 61^4 ∣ 13^d * factor 61 r e f a b c := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 61 (by omega)) _) _) _
    have := Nat.le_of_dvd (by unfold factor; positivity) dv
    omega
  by_cases hb : b = 3
  · subst b
    exact fourth hr rl hfac hl low he
  have div : 13 ∣ geom 61 (b+1) ∨ 31 ∣ geom 61 (b+1) := by
    interval_cases b <;> first | contradiction | decide
  let n := base 61 r * 13^d * factor 61 r e f a b c * t
  have dv : B ∣ n := by unfold n base; simp only [mul_assoc]; exact dvd_mul_right ..
  have right : geom 61 (b+1) ∣ 2*n + 30 := by
    unfold n
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  rcases div with h|h
  · have := (show 13 ∣ B by decide).trans dv
    have := h.trans right
    omega
  · have := (show 31 ∣ B by decide).trans dv
    have := h.trans right
    omega

private theorem freeze {s r d e f a b c p q i j : ℕ} (hr : r.Prime) (rl : s+2 ≤ r) (hss : Start s) (hp : p.Prime) (hq : q.Prime)
    (hd : ∀ x ∈ (core s r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    (s = 61 → 139 ≤ r) ∧ (s = 67 → 116 ≤ r) ∧ (s = 71 → 106 ≤ r) ∧
    ((s = 97 ∧ r ≤ 127) ∨ (s = 71 ∧ r ≤ 109) → d = 0) := by
  let X := core s r d e f a b c
  have low : X < X*p^(i+1)*q^(j+1) := by
    have h₁ := one_lt_pow₀ hp.one_lt (by omega : i+1 ≠ 0)
    have h₂ := pow_pos hq.pos (j+1)
    exact (lt_mul_of_one_lt_right (core_pos rl hss ..) h₁).trans_le (Nat.le_mul_of_pos_right _ h₂)
  have sub : ∀ n : ℕ, n ∣ X → ∑ x ∈ n.divisors, x < 2*n := by
    intro n hn
    exact sigma_lt hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _)
      ((Nat.le_of_dvd (core_pos rl hss ..) hn).trans_lt low)
  have t := sub (core s r 0 0 0 0 0 0) (core_dvd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  rw [core_sum hr rl hss] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  refine ⟨fun h => by subst s; omega, fun h => by subst s; omega, fun h => by subst s; omega, ?_⟩
  intro h
  by_contra! hd'
  have t' := sub (core s r 1 0 0 0 0 0) (core_dvd (by omega) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  rw [core_sum hr rl hss] at t'
  simp only [geom, Nat.zero_add, pow_one, core] at t'
  rcases h with ⟨rfl,hu⟩|⟨rfl,hu⟩
  · omega
  · omega

private theorem prime_bound {s r e f a b c p q i j : ℕ} (hr : (s = 71 ∧ r = 107) ∨ (s = 71 ∧ r = 109) ∨ (s = 97 ∧ r = 101) ∨ (s = 97 ∧ r = 103) ∨ (s = 97 ∧ r = 107) ∨ (s = 97 ∧ r = 109) ∨ (s = 97 ∧ r = 113) ∨ (s = 97 ∧ r = 127))
    (hss : Start s) (rl : 101 ≤ r)
    (hrp : r.Prime) (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hd : ∀ x ∈ (core s r 0 e f a b c*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) :
    187 ≤ p := by
  have dv := core_dvd (s := s) (r := r) (d' := 0) (Nat.zero_le _) (Nat.zero_le e) (Nat.zero_le f)
    (Nat.zero_le a) (Nat.zero_le b) (Nat.zero_le c)
  have h := mul_dvd_mul dv (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le i)))
  have lower := Nat.le_of_dvd (Nat.mul_pos (core_pos (by have := (start_bounds hss).2.1; omega) hss ..) (pow_pos hp.pos _)) h
  have hq' := one_lt_pow₀ hq.one_lt (by omega : j+1 ≠ 0)
  have t := sigma_lt hd (dvd_mul_of_dvd_left h _) (lower.trans_lt
    (lt_mul_of_one_lt_right (Nat.mul_pos (core_pos (by have := (start_bounds hss).2.1; omega) hss ..) (pow_pos hp.pos _)) hq'))
  rw [((core_coprime rl hss hp hp₀ 0 0 0 0 0 0).pow_right 1).sum_divisors_mul, core_sum hrp (by have := (start_bounds hss).2.1; omega) hss, geom_eq hp] at t
  simp only [geom, Nat.zero_add, pow_one, core] at t
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

private theorem bounds {s r p q k : ℕ} (ss : Start s) (rp : r ≤ p) (pq : p ≤ q) (hk : 0 < k)
    (path : (s = 61 ∧ 139 ≤ r) ∨ (20000000000 ≤ base s r ∧ 187 ≤ p))
    (hs : base s r*p*q*k < 10^21) : k ≤ 2400000 ∧ q ≤ 400000000 ∧ r ≤ 19000 := by
  have high := (Nat.le_mul_of_pos_right (base s r*p*q) hk).trans_lt hs
  have bp : 3058000000000 ≤ base s r * p ∧ 139 ≤ p := by
    rcases path with ⟨rfl,hr⟩|⟨hb,hp⟩
    · have := hr.trans rp
      exact ⟨le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left (B*61) hr) this), this⟩
    · exact ⟨le_trans (by decide) (Nat.mul_le_mul hb hp), by omega⟩
  have low := Nat.mul_le_mul_right k (Nat.mul_le_mul bp.1 (bp.2.trans pq))
  have ql := Nat.mul_le_mul_right q bp.1
  constructor
  · have ht := low.trans_lt hs; omega
  refine ⟨by have ht := ql.trans_lt high; omega, ?_⟩
  by_contra! hh
  have rr : 19000 ≤ r := by omega
  have hlow := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B (start_bounds ss).1) rr)
    (rr.trans rp)) (rr.trans (rp.trans pq))
  exact absurd (hlow.trans_lt high) (by decide)

set_option maxHeartbeats 400000 in
private theorem not_weird {s r d e f a b c p q i j : ℕ} (hr : r.Prime) (hss : Start s) (rl : 101 ≤ r)
    (path : (s = 61 ∧ 139 ≤ r) ∨ (((s = 71 ∧ r = 107) ∨ (s = 71 ∧ r = 109) ∨ (s = 97 ∧ r = 101) ∨ (s = 97 ∧ r = 103) ∨ (s = 97 ∧ r = 107) ∨ (s = 97 ∧ r = 109) ∨ (s = 97 ∧ r = 113) ∨ (s = 97 ∧ r = 127)) ∧ d = 0))
    (hp : p.Prime) (hq : q.Prime) (hp₀ : r+2 ≤ p)
    (hlt : p < q) (hs : core s r d e f a b c*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core s r d e f a b c*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ v ∈ (core s r d e f a b c*p^(i+1)*q^(j+1)).properDivisors, v.Deficient) : False := by
  have su := (start_bounds hss).2.1
  have sr : s+2 ≤ r := by omega
  let k := 13^d * factor s r e f a b c * p^i * q^j
  let n := core s r d e f a b c*p^(i+1)*q^(j+1)
  have nk : n = base s r*p*q*k := by unfold n k; rw [core_split, pow_succ, pow_succ q]; ring
  have kp : 0 < k := by
    have hp' := hp.pos
    have hq' := hq.pos
    have : 0 < r := by omega
    have := (start_bounds hss).1
    unfold k factor
    positivity
  have info : (s = 61 ∧ 139 ≤ r) ∨ (20000000000 ≤ base s r ∧ 187 ≤ p) := by
    rcases path with h | ⟨pair,rfl⟩
    · exact Or.inl h
    refine Or.inr ⟨?_, prime_bound (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) pair hss rl hr hp hq hp₀ hd⟩
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  obtain ⟨ku, qu, ru⟩ := bounds hss ((Nat.le_add_right r 2).trans hp₀) hlt.le kp info (nk ▸ (show n < 10^21 from hs))
  have hfac : 13^d * factor s r e f a b c ≤ 2400000 := by
    have dv : 13^d * factor s r e f a b c ∣ k := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact (Nat.le_of_dvd kp dv).trans ku
  have cp := (core_coprime rl hss hp hp₀ d e f a b c).pow_right (i+1)
  have cq := Nat.coprime_mul_iff_left.mpr ⟨core_coprime rl hss hq (hp₀.trans hlt.le) d e f a b c,
    ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left (i+1)⟩
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n + (z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
    omega
  have hi : z+1 ≤ 2*base s r*p*k := by
    have u := upper (Nat.mul_pos (core_pos sr hss ..) (pow_pos hp.pos _)) hq cq hd excess
    rw [core_split] at u
    unfold k
    convert u using 1
    ring
  have not30 : z+1 ≠ 30 := by
    intro h
    unfold n at excess
    rw [h,(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, geom_eq hp, geom_eq hq,
      mul_assoc (∑ x ∈ (core s r d e f a b c).divisors, x), mul_assoc (core s r d e f a b c)] at excess
    rw [mul_assoc (core s r d e f a b c), core_split] at hs
    rcases path with ⟨rfl,rlo⟩ | ⟨pair,rfl⟩
    · rw [core_sum hr sr hss, core_split] at excess
      have pr : r ≤ p^(i+1) := (show r ≤ p by omega).trans (Nat.le_self_pow (by omega) _)
      have qr : r ≤ q^(j+1) := (show r ≤ q by omega).trans (Nat.le_self_pow (by omega) _)
      exact special (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (t:=p^(i+1)*q^(j+1)) hr rlo hfac hs (Nat.mul_le_mul pr qr) excess
    rw [calc_sum hr rl hss, core_split, pow_zero, mul_one] at excess
    rw [pow_zero, mul_one] at hs
    rw [pow_zero, one_mul] at hfac
    have pl : 187 ≤ p := prime_bound (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) pair hss rl hr hp hq hp₀ hd
    exact lower (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) pair pl hlt.le hfac hs excess
  have ck : k.Coprime 15 := by
    have cp' := (coprime_B hp (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cq' := (coprime_B hq (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cr : Nat.Coprime 15 r := (coprime_B hr (by omega)).coprime_dvd_left (by decide : 15 ∣ B)
    have cs : Nat.Coprime 15 s := by rcases hss with rfl|rfl|rfl|rfl <;> decide
    apply Nat.Coprime.symm
    unfold k factor
    exact ((((show Nat.Coprime 15 13 by decide).pow_right d).mul_right
      ((((((show Nat.Coprime 15 19 by decide).pow_right e).mul_right
        ((show Nat.Coprime 15 23 by decide).pow_right f)).mul_right
        ((show Nat.Coprime 15 31 by decide).pow_right a)).mul_right
        (cs.pow_right b)).mul_right (cr.pow_right c))).mul_right (cp'.pow_right i)).mul_right (cq'.pow_right j)
  have odd : Odd n := by
    rw [nk]
    have rOdd : Odd r := hr.odd_of_ne_two (by omega)
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hqOdd := hq.odd_of_ne_two (by omega)
    have so : Odd s := by rcases hss with rfl|rfl|rfl|rfl <;> decide
    have ko : Odd k := by
      unfold k factor
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have mo : Odd (base s r) := Odd.mul (Odd.mul (by decide : Odd B) so) rOdd
    exact (((mo.mul hpOdd).mul hqOdd).mul ko)
  have three : 3 ∣ n := by
    rw [nk]
    have dv : B ∣ base s r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
    exact dvd_trans (by decide : 3 ∣ B) dv
  have multiple : 24 ∣ ∑ x ∈ n.divisors, x := by
    unfold n
    rw [(cq.pow_right (j+1)).sum_divisors_mul, cp.sum_divisors_mul, core_sum hr sr hss]
    simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (by decide : 24 ∣ 24) _
  obtain ⟨T, hT, he⟩ : ∃ T ⊆ (base s r*p*q*k).properDivisors, ∑ x ∈ T, x = z+1 := by
    by_cases hh : 31 ≤ z+1
    · exact lift_blocks hss hr rl ru kp ku ck hp hq hp₀ hlt qu (z+1) hh hi
    have sm : z+1 = 6 ∨ z+1 = 18 := by obtain ⟨u, hu⟩ := odd; omega
    have sb : B.properDivisors ⊆ (base s r*p*q*k).properDivisors := by
      have dv : B ∣ base s r*p*q*k := by unfold base; simp only [mul_assoc]; exact dvd_mul_right ..
      have pos : 0 < base s r*p*q*k := nk ▸ hw.pos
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
  refine ⟨Nat.mul_pos (Nat.mul_pos (core_pos sr hss ..) (pow_pos hp.pos _)) (pow_pos hq.pos _),
    n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors, x = n + z + 1 at hz
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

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

private abbrev slots : List (ℕ × ℕ × Bool) :=
  [(3,1,true),(5,1,true),(13,1,false),(19,1,false),(23,1,false),(31,1,false)]

private abbrev more (s : ℕ) := slots ++ [(s,1,false)]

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

private theorem push {ss : List (ℕ × ℕ × Bool)} {xs ys : List (ℕ × ℕ)} {r h n : ℕ}
    (hr : r.Prime) (hh : 0 < h) (hx : List.Forall₂ Fits ss xs) (hy : after ys (r+2))
    (hl : ys.length = n) (H : closes (ss ++ [(r,1,false)]) (r+2) n) :
    excludes (xs ++ (r,h) :: ys) := by
  have hk : Fits (r,1,false) (r,h) := ⟨hr, rfl, hh, by simp⟩
  have ht : List.Forall₂ Fits [(r,1,false)] [(r,h)] := .cons hk .nil
  have hxt : List.Forall₂ Fits (ss ++ [(r,1,false)]) (xs ++ [(r,h)]) := by
    clear H
    induction hx with
    | nil => exact ht
    | cons h _ ih => exact .cons h ih
  have hd := H (xs ++ [(r,h)]) ys ⟨hxt, hy, hl⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hd

private theorem remaining (h67 : closes (more 67) 129 3)
    (h127 : closes (more 67 ++ [(127,1,false)]) 129 2)
    (h71 : closes (more 71) 111 3) (h97 : closes (more 97) 129 3)
    {s : ℕ} (hss : Start s) : closes (more s) (s+2) 3 := by
  intro xs ys ht
  obtain ⟨hx, hy, hl⟩ := ht
  obtain ⟨⟨r,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo, h₂, hr, ho, hh, hy⟩ := hy
  change after ys (r+2) at hy
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp hlen
  have hy₀ := hy
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hp₀, _, hp, _, hi, hlt, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨_, rfl, hx₂⟩ := fixed_slot hx₁
  obtain ⟨d, _, rfl, hx₃⟩ := free_slot hx₂
  obtain ⟨e, _, rfl, hx₄⟩ := free_slot hx₃
  obtain ⟨f, _, rfl, hx₅⟩ := free_slot hx₄
  obtain ⟨a, _, rfl, hx₆⟩ := free_slot hx₅
  obtain ⟨b, _, rfl, hx₇⟩ := free_slot hx₆
  obtain rfl := List.forall₂_nil_left_iff.mp hx₇
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold excludes
  intro hpw
  dsimp only
  intro hs hw hd
  have clearCase : excludes ([(3,1),(5,1),(13,d+1),(19,e+1),(23,f+1),(31,a+1),(s,b+1)] ++
      [(r,c+1),(p,i+1),(q,j+1)]) → False := fun exc => exc hpw hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, pow_one, mul_one, ← mul_assoc] at hs hw hd
  obtain ⟨s61,s67,s71,fix13⟩ := freeze hr lo hss hp hq (d:=d) (e:=e) (f:=f) (a:=a)
    (b:=b) (c:=c) (i:=i) (j:=j) hd
  have high : ∀ cut : ℕ, cut ≤ r → closes (more s) cut 3 → False := by
    intro cut hu h
    exact clearCase (h _ _ ⟨hx, ⟨hu,h₂,hr,ho,hh,hy₀⟩, hl⟩)
  have path : (s = 61 ∧ 139 ≤ r) ∨ (((s = 71 ∧ r = 107) ∨ (s = 71 ∧ r = 109) ∨ (s = 97 ∧ r = 101) ∨ (s = 97 ∧ r = 103) ∨ (s = 97 ∧ r = 107) ∨ (s = 97 ∧ r = 109) ∨ (s = 97 ∧ r = 113) ∨ (s = 97 ∧ r = 127)) ∧ d = 0) := by
    rcases hss with rfl|rfl|rfl|rfl
    · exact Or.inl ⟨rfl,s61 rfl⟩
    · by_cases hu : 129 ≤ r
      · exact (high _ hu h67).elim
      have tab : ∀ v ∈ Ico 116 129, Nat.Prime v → v = 127 := by decide +kernel
      have h := tab r (mem_Ico.mpr ⟨s67 rfl,by omega⟩) hr
      subst r
      exact (clearCase (push hr hh hx hy₀ hlen h127)).elim
    · by_cases hu : 111 ≤ r
      · exact (high _ hu h71).elim
      have tab : ∀ v ∈ Ico 106 111, Nat.Prime v → v = 107 ∨ v = 109 := by decide +kernel
      have := tab r (mem_Ico.mpr ⟨s71 rfl,by omega⟩) hr
      exact Or.inr ⟨by omega,fix13 (Or.inr ⟨rfl, by omega⟩)⟩
    · by_cases hu : 129 ≤ r
      · exact (high _ hu h97).elim
      have tab : ∀ v ∈ Ico 99 129, Nat.Prime v →
        v = 101 ∨ v = 103 ∨ v = 107 ∨ v = 109 ∨ v = 113 ∨ v = 127 := by decide +kernel
      have := tab r (mem_Ico.mpr ⟨lo,by omega⟩) hr
      exact Or.inr ⟨by omega,fix13 (Or.inl ⟨rfl, by omega⟩)⟩
  exact not_weird hr hss (by omega) path hp hq hp₀ (by omega)
    (d:=d) (e:=e) (f:=f) (a:=a) (b:=b) (c:=c) (i:=i) (j:=j) hs hw hd

end OMA.Bridge61

open OMA.Bridge61

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  change (closes (more 73) 75 3 ∧ closes (more 79) 81 3 ∧ closes (more 83) 85 3 ∧
    closes (more 89) 91 3 ∧ closes slots 99 4 ∧ closes (more 97) 129 3 ∧
    closes (more 71) 111 3 ∧ closes (more 67 ++ [(127,1,false)]) 129 2 ∧
    closes (more 67) 129 3) → closes slots 61 4
  rintro ⟨h73,h79,h83,h89,h99,h97,h71,h127,h67⟩ xs ys ⟨hx,hy,hl⟩
  obtain ⟨⟨s,h⟩,ys,rfl,hlen⟩ := List.length_eq_succ_iff.mp hl
  simp only [after, List.foldr_cons] at hy
  obtain ⟨lo,h₂,hs,ho,hh,hy⟩ := hy
  change after ys (s+2) at hy
  by_cases hu : 99 ≤ s
  · exact h99 _ _ ⟨hx, ⟨hu,h₂,hs,ho,hh,hy⟩, hl⟩
  apply push hs hh hx hy hlen
  have tab : ∀ s ∈ Finset.Ico 61 99, Nat.Prime s → s = 73 ∨ s = 79 ∨ s = 83 ∨ s = 89 ∨ Start s := by
    unfold Start
    decide +kernel
  rcases tab s (Finset.mem_Ico.mpr ⟨lo,by omega⟩) hs with rfl|rfl|rfl|rfl|h
  · exact h73
  · exact h79
  · exact h83
  · exact h89
  · exact remaining h67 h127 h71 h97 h
