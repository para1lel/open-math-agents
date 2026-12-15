import OMAReductions.R_arxiv_2405_09134_R3

/-
Parity-sensitive center bound for finite lattice sets. The choice of weights is
from @Deldor14's reduction arxiv-2405.09134.R3 (PR #279707).
-/
open OMA.S_arxiv_2405_09134
open Finset
namespace WeightedLattice
variable {n : ℕ}

private def color (x : Lattice n) : ZMod 2 := ∑ i, (x i : ZMod 2)

private theorem even_dist {x y : Lattice n} (h : color x = color y) : Even (l1Distance x y) := by
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  have aux (a : ℤ) : (a.natAbs : ZMod 2) = (a : ZMod 2) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha]
    rw [abs_of_nonpos ha, Int.cast_neg]
    exact (show ∀ z : ZMod 2, -z = z by decide) _
  rw [← sub_eq_zero] at h
  simpa only [color, l1Distance, Nat.cast_sum, aux, Int.cast_sub, sum_sub_distrib] using h

private theorem mean_le (A : Finset (Lattice n)) (w : Lattice n → ℝ)
    (hw : ∀ y ∈ A, 0 < w y) (hA : A.Nonempty) (x : Lattice n) :
    (∑ i, |(∑ y ∈ A, w y * (y i : ℝ)) / (∑ y ∈ A, w y) - (x i : ℝ)|) ≤
    (∑ y ∈ A, w y * (l1Distance y x : ℝ)) / (∑ y ∈ A, w y) := by
  have hW := sum_pos hw hA
  rw [le_div_iff₀ hW, sum_mul]
  calc
    _ ≤ ∑ i, ∑ y ∈ A, w y * |(y i : ℝ) - x i| := by
      apply sum_le_sum
      intro i _
      rw [← abs_of_pos hW, ← abs_mul, abs_of_pos hW, sub_mul, div_mul_cancel₀ _ hW.ne',
        mul_sum, ← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ A).trans
      apply sum_le_sum
      intro y hy
      rw [mul_comm _ (w y), ← mul_sub, abs_mul, abs_of_pos (hw y hy)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_sum, l1Distance, Nat.cast_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]

private theorem center {t : ℕ} {S A : Finset (Lattice n)} (hs : Small t S) (ha : A ⊆ S)
    (hne : A.Nonempty) {g : ℝ} (w : Lattice n → ℝ) (hw : ∀ y ∈ A, 0 < w y)
    (gap : ∀ x ∈ A, g * (∑ y ∈ A, w y) ≤ ∑ y ∈ A, w y * ((t : ℝ) - l1Distance y x)) :
    ∃ z : Fin n → ℝ, (∀ x ∈ S, (∑ i, |z i - (x i : ℝ)|) ≤ t) ∧
      ∀ x ∈ A, (∑ i, |z i - (x i : ℝ)|) ≤ (t : ℝ) - g := by
  have hW := sum_pos hw hne
  refine ⟨fun i => (∑ y ∈ A, w y * (y i : ℝ)) / ∑ y ∈ A, w y, ?_, ?_⟩
  · intro x hx
    apply (mean_le A w hw hne x).trans
    rw [div_le_iff₀ hW, mul_comm, sum_mul]
    exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hs y (ha hy) x hx) (hw y hy).le
  intro x hx
  apply (mean_le A w hw hne x).trans
  rw [div_le_iff₀ hW]
  have h := gap x hx
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
  linarith

private theorem uniform_gap {t k : ℕ} (hk : 0 < k) {A : Finset (Lattice n)}
    (hA : Small t A) (hcard : A.card ≤ k) (x : Lattice n) (hx : x ∈ A) :
    (t : ℝ) / k * (∑ _ ∈ A, (1 : ℝ)) ≤ ∑ y ∈ A, (1 : ℝ) * (t - (l1Distance y x : ℝ)) := by
  calc
    _ ≤ (t : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < k)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
    _ = (1 : ℝ) * (t - (l1Distance x x : ℝ)) := by simp [l1Distance]
    _ ≤ _ := single_le_sum (fun y hy => mul_nonneg zero_le_one (sub_nonneg.mpr (hA y hy x hx))) hx

private theorem balance (r a b k : ℝ) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < a+b) (hk : a+b ≤ k) :
    (r / k + 1/2) * (a*(r+b) + b*(r+a)) ≤ (r+a)*(r+b) := by
  calc
    _ ≤ (r/(a+b)+1/2) * (a*(r+b) + b*(r+a)) := by
      gcongr
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_nonneg hr.le (sq_nonneg (a-b))]

private def weight (A : Finset (Lattice n)) (r : ℝ) (x : Lattice n) : ℝ :=
  r + (A.filter fun y => color y ≠ color x).card

private theorem parity_gap {t k : ℕ} (ht : 1 < t) (ho : Odd t) {A : Finset (Lattice n)}
    (hA : Small t A) (hc : A.card ≤ k) (x : Lattice n) (hx : x ∈ A) :
    let r := (t : ℝ) - 1
    (r / k + 1/2) * (∑ y ∈ A, weight A r y) ≤
      ∑ y ∈ A, weight A r y * ((t : ℝ) - l1Distance y x) := by
  intro r
  let U := A.filter fun y => color y = color x
  let V := A.filter fun y => color y ≠ color x
  have hr : 0 < r := sub_pos.mpr (by exact_mod_cast ht)
  have hsplit : U.card + V.card = A.card := card_filter_add_card_filter_not _
  have hcard : (U.card : ℝ) + V.card = A.card := by exact_mod_cast hsplit
  have hu (y : Lattice n) (hy : y ∈ U) : weight A r y = r + V.card := by
    simp only [weight, (mem_filter.mp hy).2, V]
  have hv (y : Lattice n) (hy : y ∈ V) : weight A r y = r + U.card := by
    have flip (z : Lattice n) : color z ≠ color y ↔ color z = color x := by
      exact (show ∀ a b c : ZMod 2, b ≠ c → (a ≠ b ↔ a = c) by decide)
        _ _ _ (mem_filter.mp hy).2
    simp only [weight, flip, U]
  have sumU : ∑ y ∈ U, weight A r y = U.card * (r + V.card) := by
    rw [sum_congr rfl hu, sum_const, nsmul_eq_mul]
  have sumV : ∑ y ∈ V, weight A r y = V.card * (r + U.card) := by
    rw [sum_congr rfl hv, sum_const, nsmul_eq_mul]
  have htot : ∑ y ∈ A, weight A r y = U.card * (r + V.card) + V.card * (r + U.card) := by
    rw [← sumU, ← sumV]
    exact (sum_filter_add_sum_filter_not A (fun y => color y = color x) (weight A r)).symm
  rw [htot]
  refine (balance _ _ _ _ hr (by positivity) (by positivity) ?_ ?_).trans ?_
  · rw [hcard]; exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨_,hx⟩)
  · rw [hcard]; exact_mod_cast hc
  have hux : x ∈ U := mem_filter.mpr ⟨hx,rfl⟩
  calc
    _ = ∑ y ∈ A, ((if color y = color x then weight A r y else 0) +
        if y = x then r * weight A r x else 0) := by
      rw [sum_add_distrib, ← sum_filter, sum_ite_eq', if_pos hx, hu x hux, ← show
        U = A.filter (fun y => color y = color x) from rfl, sumU]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro y hy
      have hpos : 0 ≤ weight A r y := by unfold weight; positivity
      have hdist := hA y hy x hx
      by_cases he : y = x
      · subst y
        simp [r, l1Distance]; linarith
      rw [if_neg he, add_zero]
      split_ifs with heq
      · have hlt : l1Distance y x < t := by
          have hle : l1Distance y x ≤ t := by exact_mod_cast hdist
          exact lt_of_le_of_ne hle (fun eq => Nat.not_even_iff_odd.mpr ho (eq ▸ even_dist heq))
        have hle : (l1Distance y x : ℝ) + 1 ≤ t := by exact_mod_cast hlt
        exact le_mul_of_one_le_right hpos (by linarith)
      exact mul_nonneg hpos (sub_nonneg.mpr hdist)

end WeightedLattice

open WeightedLattice

theorem OMA.solution : OMA.R_arxiv_2405_09134_R3.H1 := by
  intro n t k _ hk S hs A ha hc
  by_cases hne : A.Nonempty
  · have hA : Small t A := fun x hx y hy => hs x (ha hx) y (ha hy)
    split_ifs with h
    · refine center hs ha hne (weight A ((t : ℝ) - 1)) ?_ (parity_gap h.2 h.1 hA hc)
      intro y _
      have hr : 0 < (t : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast h.2)
      unfold weight
      positivity
    exact center hs ha hne (fun _ => 1) (fun _ _ => zero_lt_one) (uniform_gap hk hA hc)
  rw [not_nonempty_iff_eq_empty.mp hne]
  by_cases hS : S.Nonempty
  · obtain ⟨y,hy⟩ := hS
    refine ⟨fun i => y i, ?_, by simp⟩
    intro x hx
    convert hs y hy x hx using 1
    rw [l1Distance, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
  exact ⟨0, by simp [not_nonempty_iff_eq_empty.mp hS], by simp⟩

