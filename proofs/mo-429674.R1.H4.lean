import OMAReductions.R_mo_429674_R1
import Mathlib

-- Step mo-429674.R1.H4: hypothesis H4 of reduction mo-429674.R1
-- Credit: @para1lel

open MeasureTheory Set Metric

-- The radial integral and phase identity below are adapted from @pankajarm.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aa41c9f58c811ca5f1d6a516465edfe126aa52a1/proofs/mo-429674.lean#L352-L360 (via LTS Wiki)
private lemma radialMoment (m : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ m * Real.exp (-r ^ 2) = Real.Gamma ((m + 1) / 2) / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (m : ℝ)) two_pos
    (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ => x ^ (m : ℝ) * Real.exp (-x ^ (2 : ℝ)))]
  · rw [h]; ring
  · intro x hx
    simp only [Real.rpow_natCast]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aa41c9f58c811ca5f1d6a516465edfe126aa52a1/proofs/mo-429674.lean#L371-L385 (via LTS Wiki)
private lemma planarMoment (k : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2) = Real.pi * (k.factorial : ℝ) := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => r ^ (2 * k) * Real.exp (-r ^ 2))
  rw [h, Complex.finrank_real_complex]
  have hb : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [hb]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun y : ℝ => y ^ (2 * k + 1) * Real.exp (-y ^ 2)) (fun y _ => by simp; ring)]
  rw [radialMoment]
  have : ((((2 * k + 1 : ℕ) : ℝ) + 1) / 2) = (k : ℝ) + 1 := by push_cast; ring
  rw [this, Real.Gamma_nat_eq_factorial]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aa41c9f58c811ca5f1d6a516465edfe126aa52a1/proofs/mo-429674.lean#L534-L548 (via LTS Wiki)
private lemma oppositePhase (p q : ℕ) (hpq : p ≠ q) :
    Complex.exp (((Real.pi / ((p : ℝ) - q) : ℝ) : ℂ) * Complex.I) ^ p *
      star (Complex.exp (((Real.pi / ((p : ℝ) - q) : ℝ) : ℂ) * Complex.I)) ^ q = -1 := by
  have hne : ((p : ℂ) - q) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hpq
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  have : (p : ℂ) * (((Real.pi / ((p : ℝ) - q) : ℝ) : ℂ) * Complex.I) +
      (q : ℂ) * (starRingEnd ℂ) (((Real.pi / ((p : ℝ) - q) : ℝ) : ℂ) * Complex.I) =
      Real.pi * Complex.I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
    ring
  rw [this, Complex.exp_pi_mul_I]

theorem OMA.solution : OMA.R_mo_429674_R1.H4 := by
  intro a b
  by_cases h : a = b
  · subst b
    rw [if_pos rfl]
    calc
      _ = ∫ z : ℂ, ((‖z‖ ^ (2 * a) * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
        apply integral_congr_ae
        filter_upwards with z
        rw [← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          pow_mul, Complex.ofReal_mul, mul_comm]
        simp only [Complex.ofReal_pow]
      _ = _ := by rw [integral_complex_ofReal, planarMoment]; push_cast; rfl
  · rw [if_neg h]
    let u := Circle.exp (Real.pi / ((a : ℝ) - b))
    let f := fun z : ℂ => (Real.exp (-‖z‖ ^ 2) : ℂ) * (z ^ a * star z ^ b)
    have hu : (u : ℂ) ^ a * star (u : ℂ) ^ b = -1 := oppositePhase a b h
    have hrot (z : ℂ) : f (rotation u z) = -f z := by
      dsimp only [f]
      rw [(rotation u).norm_map, rotation_apply, star_mul, mul_pow, mul_pow,
        mul_comm (star z ^ b), mul_mul_mul_comm, hu, neg_one_mul, mul_neg]
    change (∫ z, f z) = 0
    apply CharZero.eq_neg_self_iff.mp
    calc
      _ = ∫ z, f (rotation u z) :=
        ((rotation u).measurePreserving.integral_comp
          (rotation u).toMeasurableEquiv.measurableEmbedding f).symm
      _ = _ := by simp only [hrot, integral_neg]

