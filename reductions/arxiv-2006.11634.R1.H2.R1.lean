import OMAReductions.R_arxiv_2006_11634_R1

/-!
Negative orbits of the fractional Collatz map of Brier, Géraud-Stewart and
Naccache (arXiv:2006.11634). Write r for the reciprocal of the product of
the slopes used so far, starting at 1. The shift in -4x-1 is chosen so that
on *both* branches the loss in rₙ(-4xₙ-1) is exactly rₙ.

If the requested descent fails, the orbit stays below -4. All the rₙ are
then summable. A strictly positive remaining balance forces summability of
the reciprocal magnitudes too. At balance zero the orbit is reconstructed
from the slope word alone, using the normalized tails of its series.
-/

namespace OMA.R_arxiv_2006_11634_R1_H2_R1

open OMA.S_arxiv_2006_11634 Finset

/-- Exclude escape fast enough to have a finite sum of reciprocal heights. -/
def H1 : Prop := ∀ x : ℝ, x < -5 →
  ¬ Summable (fun n : ℕ => (1 + |step^[n] x|)⁻¹)

/-- The critical case has no free initial real parameter. A positive summable
word with successive ratios 2 or 2/3 cannot simultaneously obey the tail
bounds and select all its own digits by the half-interval rule. -/
def H2 : Prop := ∀ r : ℕ → ℝ, r 0 = 1 → (∀ n, 0 < r n) → Summable r →
  (∀ n, r (n+1) = 2 * r n ∨ r (n+1) = 2 / 3 * r n) →
  let T := fun n : ℕ => (∑' j : ℕ, r (j+n)) / r n
  19 < T 0 → (∀ n, T 0 - 4 < T n) →
  ∃ n, r (n+1) ≠ if Int.fract (-(T n + 1) / 4) < 1 / 2 then 2 * r n else 2 / 3 * r n

theorem balance (x : ℝ) (r : ℕ → ℝ) (one : r 0 = 1)
    (ratio : ∀ n, r (n+1) = if Int.fract (step^[n] x) < 1 / 2 then 2 * r n else 2 / 3 * r n)
    (n : ℕ) : (∑ i ∈ range n, r i) + r n * (-4 * step^[n] x - 1) = -4 * x - 1 := by
  induction n with
  | zero => simp [one]
  | succ n ih =>
    rw [sum_range_succ, Function.iterate_succ_apply', ratio, step]
    split <;> linarith only [ih]

theorem main : H1 → H2 → OMA.R_arxiv_2006_11634_R1.H2 := by
  intro slow critical x hx _ _
  by_contra! stay
  have below (n : ℕ) : step^[n] x < -4 ∧ step^[n] x < x + 1 := by
    induction n with
    | zero => rw [Function.iterate_zero_apply]; constructor <;> linarith
    | succ n ih =>
      have neg : step^[n+1] x < 0 := by
        rw [Function.iterate_succ_apply', step]
        split <;> linarith [ih.1]
      have h := stay (n+1)
      rw [abs_of_neg (by linarith : x < 0), abs_of_neg neg] at h
      constructor <;> linarith
  let r : ℕ → ℝ := Nat.rec 1 (fun n v =>
    if Int.fract (step^[n] x) < 1 / 2 then 2 * v else 2 / 3 * v)
  have ratio (n : ℕ) : r (n+1) =
      if Int.fract (step^[n] x) < 1 / 2 then 2 * r n else 2 / 3 * r n := rfl
  have pos (n : ℕ) : 0 < r n := by
    induction n with
    | zero => exact zero_lt_one
    | succ n ih => rw [ratio]; split <;> positivity
  have eqn := balance x r rfl ratio
  have bound (n : ℕ) : ∑ i ∈ range n, r i ≤ -4 * x - 1 := by
    rw [← eqn n]
    exact le_add_of_nonneg_right (mul_nonneg (pos n).le (by linarith [(below n).1]))
  have nonneg (n : ℕ) := (pos n).le
  have hs := summable_of_sum_range_le nonneg bound
  rcases (hs.tsum_le_of_sum_range_le bound).lt_or_eq with gap | full
  · let c := -4 * x - 1 - ∑' i, r i
    have hc : 0 < c := sub_pos.mpr gap
    apply slow x hx
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (hs.mul_left (4 / c))
    intro n
    have lower : c ≤ r n * (-4 * step^[n] x - 1) := by
      have part := hs.sum_le_tsum (range n) (fun i _ => nonneg i)
      unfold c
      linarith only [part, eqn n]
    rw [abs_of_neg (by linarith [(below n).1] : step^[n] x < 0)]
    have hd : 0 < 1 + -step^[n] x := by linarith [(below n).1]
    rw [inv_eq_one_div, div_le_iff₀ hd, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith only [lower, pos n]
  · have choices (n : ℕ) : r (n+1) = 2 * r n ∨ r (n+1) = 2 / 3 * r n := by
      rw [ratio]; split <;> simp
    have tail (n : ℕ) : (∑' j : ℕ, r (j+n)) / r n = -4 * step^[n] x - 1 := by
      apply (div_eq_iff (pos n).ne').mpr
      linarith only [hs.sum_add_tsum_nat_add n, full, eqn n]
    have mismatch := critical r rfl pos hs choices
    dsimp only at mismatch
    simp only [tail, Function.iterate_zero_apply] at mismatch
    obtain ⟨n, hn⟩ := mismatch (by linarith) (fun n => by linarith [(below n).2])
    apply hn
    rw [show -(-4 * step^[n] x - 1 + 1) / 4 = step^[n] x by ring]

end OMA.R_arxiv_2006_11634_R1_H2_R1
