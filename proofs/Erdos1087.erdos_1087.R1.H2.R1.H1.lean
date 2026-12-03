import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1

-- Step Erdos1087.erdos_1087.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1087.erdos_1087.R1.H2.R1
-- Credit: @para1lel
-- H1 := (∀ m : ℕ, 3 ≤ m → ∃ C N : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N ≤ n →     (f n) ^ m ≤ C * n ^ (3 * m + 1)) →   (     ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →       (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 + ε)   )

/-! Transfer the integer moment bounds to real-power growth estimates. -/

open Filter Asymptotics Erdos1087

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H1 := by
  intro hm ε hε _
  obtain ⟨m, hm'⟩ := exists_nat_gt (max 3 (1 / ε))
  have hm3 : 3 ≤ m := by exact_mod_cast (le_max_left _ _).trans hm'.le
  have hm0 : m ≠ 0 := by omega
  have he : 1 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hm'.le)
  obtain ⟨C, N, hC, hbound⟩ := hm m hm3
  refine isBigO_iff.mpr ⟨(C : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (f n : ℝ) by positivity),
    abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ (n : ℝ) by positivity) (3 + ε))]
  apply le_of_pow_le_pow_left₀ hm0 (by positivity)
  calc
    (f n : ℝ) ^ m ≤ (C : ℝ) * (n : ℝ) ^ (3 * m + 1) := by exact_mod_cast hbound n hn
    _ ≤ (C : ℝ) ^ m * ((n : ℝ) ^ (3 + ε)) ^ m := by
      apply mul_le_mul (le_self_pow₀ hC' hm0) _ (by positivity) (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast ((n : ℝ) ^ (3 + ε)),
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      apply Real.rpow_le_rpow_of_exponent_le hn'
      push_cast
      nlinarith
    _ = _ := (mul_pow _ _ _).symm

