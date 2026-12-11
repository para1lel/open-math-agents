import OMAStatements.S_mo_147238
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.NumberTheory.LSeries.RiemannZeta


-- Credit: @para1lel
-- The change of basis was previously identified in the LTS Wiki notes on mo-147238.

namespace OMA.R_mo_147238_R1

open MeasureTheory Real

/-- The three log-sine moments obtained from the logarithmic Fourier series. -/
def H1 : Prop :=
  let z₃ := (riemannZeta (3 : ℂ)).re / π ^ 2
  let z₅ := (riemannZeta (5 : ℂ)).re / π ^ 4
  (∫ x in (0 : ℝ)..(π / 2), x ^ 2 * log (sin x)) =
    π ^ 3 * (-log 2 / 24 + 3 / 16 * z₃) ∧
  (∫ x in (0 : ℝ)..(π / 2), x ^ 3 * log (sin x)) =
    π ^ 4 * (-log 2 / 64 + 9 / 64 * z₃ - 93 / 128 * z₅) ∧
  (∫ x in (0 : ℝ)..(π / 2), x ^ 4 * log (sin x)) =
    π ^ 5 * (-log 2 / 160 + 3 / 32 * z₃ - 45 / 64 * z₅)

/-- Integer linear independence of the three normalized constants. -/
def H2 : Prop :=
  let z₃ := (riemannZeta (3 : ℂ)).re / π ^ 2
  let z₅ := (riemannZeta (5 : ℂ)).re / π ^ 4
  ∀ u v w : ℤ, (u : ℝ) * log 2 + (v : ℝ) * z₃ + (w : ℝ) * z₅ = 0 →
    u = 0 ∧ v = 0 ∧ w = 0

private theorem weightedIntegral (a b c : ℤ) :
    (∫ x in (0 : ℝ)..(π / 2),
      ((a : ℝ) * x ^ 4 + (b : ℝ) * π * x ^ 3 + (c : ℝ) * π ^ 2 * x ^ 2) *
        log (sin x)) =
      (a : ℝ) * (∫ x in (0 : ℝ)..(π / 2), x ^ 4 * log (sin x)) +
      ((b : ℝ) * π) * (∫ x in (0 : ℝ)..(π / 2), x ^ 3 * log (sin x)) +
      ((c : ℝ) * π ^ 2) * (∫ x in (0 : ℝ)..(π / 2), x ^ 2 * log (sin x)) := by
  have hint (k : ℕ) (d : ℝ) :
      IntervalIntegrable (fun x : ℝ => d * (x ^ k * log (sin x))) volume 0 (π / 2) :=
    ((intervalIntegrable_log_sin (a := 0) (b := π / 2)).continuousOn_mul
      (continuous_id.pow k).continuousOn).const_mul d
  calc
    _ = ∫ x in (0 : ℝ)..(π / 2),
          ((a : ℝ) * (x ^ 4 * log (sin x)) +
            ((b : ℝ) * π) * (x ^ 3 * log (sin x))) +
          ((c : ℝ) * π ^ 2) * (x ^ 2 * log (sin x)) := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((hint 4 a).add (hint 3 ((b : ℝ) * π)))
        (hint 2 ((c : ℝ) * π ^ 2)), intervalIntegral.integral_add (hint 4 a)
        (hint 3 ((b : ℝ) * π))]
      simp only [intervalIntegral.integral_const_mul]

theorem main : H1 → H2 → type_of% @OMA.S_mo_147238.main := by
  intro hmoments hindependent a b c hzero
  let z₃ := (riemannZeta (3 : ℂ)).re / π ^ 2
  let z₅ := (riemannZeta (5 : ℂ)).re / π ^ 4
  change
    (∫ x in (0 : ℝ)..(π / 2), x ^ 2 * log (sin x)) =
      π ^ 3 * (-log 2 / 24 + 3 / 16 * z₃) ∧
    (∫ x in (0 : ℝ)..(π / 2), x ^ 3 * log (sin x)) =
      π ^ 4 * (-log 2 / 64 + 9 / 64 * z₃ - 93 / 128 * z₅) ∧
    (∫ x in (0 : ℝ)..(π / 2), x ^ 4 * log (sin x)) =
      π ^ 5 * (-log 2 / 160 + 3 / 32 * z₃ - 45 / 64 * z₅) at hmoments
  obtain ⟨h₂, h₃, h₄⟩ := hmoments
  rw [weightedIntegral a b c, h₂, h₃, h₄] at hzero
  have hscaled :
      π ^ 5 / 1920 * (((-12 * a - 30 * b - 80 * c : ℤ) : ℝ) * log 2 +
        ((180 * a + 270 * b + 360 * c : ℤ) : ℝ) * z₃ +
        ((-1350 * a - 1395 * b : ℤ) : ℝ) * z₅) = 0 := by
    convert hzero using 1
    push_cast
    ring
  have hfactor : π ^ 5 / 1920 ≠ 0 := by positivity
  obtain ⟨hu, hv, hw⟩ := hindependent _ _ _ ((mul_eq_zero.mp hscaled).resolve_left hfactor)
  omega

end OMA.R_mo_147238_R1
