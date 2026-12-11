import OMAStatements.S_oeis_a379153

-- Reduction oeis-a379153.R1 of the mean binary weight of the Apéry numbers.
-- Credit: @para1lel. The first input uses the central Delannoy numbers (OEIS A001850).

namespace OMA.R_oeis_a379153_R1

open Filter Topology
open OMA.S_oeis_a379153 (apery a)

/-- Logarithmic growth of the central Delannoy numbers. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => Real.log
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((n + k).choose k : ℝ)) / n)
    atTop (𝓝 (2 * Real.log (Real.sqrt 2 + 1)))

/-- The proportion of ones in the binary expansion of an individual Apéry number. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ => (a n : ℝ) / (Nat.digits 2 (apery n)).length) atTop (𝓝 (1 / 2))

theorem apery_pos (n : ℕ) : 0 < apery n := by
  have h := Finset.single_le_sum (f := fun k => (n.choose k * (n + k).choose k) ^ 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  apply Nat.succ_le_iff.mp
  simpa [apery] using h

private theorem apery_log_tendsto (h : H1) :
    Tendsto (fun n : ℕ => Real.log (apery n) / n)
      atTop (𝓝 (4 * Real.log (Real.sqrt 2 + 1))) := by
  let w (n k : ℕ) : ℝ := (n.choose k : ℝ) * ((n + k).choose k : ℝ)
  let D (n : ℕ) := ∑ k ∈ Finset.range (n + 1), w n k
  have hw (n k : ℕ) : 0 ≤ w n k := by dsimp [w]; positivity
  have hD (n : ℕ) : 0 < D n := by
    have hx := Finset.single_le_sum (fun k _ => hw n k) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    have hx' : 1 ≤ D n := by simpa [w, D] using hx
    linarith
  have hA (n : ℕ) : (apery n : ℝ) = ∑ k ∈ Finset.range (n + 1), (w n k)^2 := by
    simp [apery, w]
  have hupper (n : ℕ) : (apery n : ℝ) ≤ (D n)^2 := by
    rw [hA n]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => hw n k)
  have hlower (n : ℕ) : (D n)^2 ≤ ((n : ℝ) + 1) * apery n := by
    rw [hA n, mul_comm]
    simpa [D, Nat.cast_add] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) (w n) (fun _ => (1 : ℝ))
  have hlogs (n : ℕ) :
      2 * Real.log (D n) - Real.log ((n : ℝ) + 1) ≤ Real.log (apery n) ∧
        Real.log (apery n) ≤ 2 * Real.log (D n) := by
    have hpos : 0 < (apery n : ℝ) := by exact_mod_cast apery_pos n
    have h₁ := Real.log_le_log (sq_pos_of_pos (hD n)) (hlower n)
    have h₂ := Real.log_le_log hpos (hupper n)
    rw [Real.log_pow, Real.log_mul (by positivity) hpos.ne'] at h₁
    rw [Real.log_pow] at h₂
    push_cast at h₁ h₂
    constructor <;> linarith
  have hbase : Tendsto (fun n : ℕ => Real.log (D n) / n) atTop
      (𝓝 (2 * Real.log (Real.sqrt 2 + 1))) := h
  have htwice : Tendsto (fun n : ℕ => (2 * Real.log (D n)) / n) atTop
      (𝓝 (4 * Real.log (Real.sqrt 2 + 1))) := by
    simpa only [mul_div_assoc, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using hbase.const_mul 2
  have hvanish : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have h₀ := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (-1) 1 one_ne_zero
    have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, add_assoc] using h₀.comp hshift
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using htwice.sub hvanish) htwice ?_ ?_
  · exact Eventually.of_forall (fun n => by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (hlogs n).1 (Nat.cast_nonneg n))
  · exact Eventually.of_forall (fun n => div_le_div_of_nonneg_right (hlogs n).2 (Nat.cast_nonneg n))

private theorem digit_length_tendsto (h : H1) :
    Tendsto (fun n : ℕ => ((Nat.digits 2 (apery n)).length : ℝ) / n) atTop
      (𝓝 (4 * Real.log (Real.sqrt 2 + 1) / Real.log 2)) := by
  let L (n : ℕ) := (Nat.digits 2 (apery n)).length
  have hpair (n : ℕ) : Real.log (apery n) / Real.log 2 ≤ (L n : ℝ) ∧
      (L n : ℝ) ≤ Real.log (apery n) / Real.log 2 + 1 := by
    have hpos : 0 < (apery n : ℝ) := by exact_mod_cast apery_pos n
    have h₁ : (2 : ℝ) ^ Nat.log 2 (apery n) ≤ apery n := by
      exact_mod_cast Nat.pow_log_le_self 2 (apery_pos n).ne'
    have h₂ : (apery n : ℝ) < (2 : ℝ) ^ L n := by
      exact_mod_cast Nat.lt_base_pow_length_digits (b := 2) (m := apery n) (by decide)
    have hlo := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos h₂
    have hhi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h₁
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlo hhi
    refine ⟨hlo.le, ?_⟩
    simpa only [L, Nat.length_digits 2 (apery n) (by decide) (apery_pos n).ne', Nat.cast_add,
      Nat.cast_one, Real.logb, add_comm] using add_le_add_right hhi 1
  have hlo : Tendsto (fun n : ℕ => (Real.log (apery n) / Real.log 2) / n) atTop
      (𝓝 (4 * Real.log (Real.sqrt 2 + 1) / Real.log 2)) := by
    simpa only [div_right_comm] using (apery_log_tendsto h).div_const (Real.log 2)
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo
    (by simpa only [add_zero] using hlo.add hinv) ?_ ?_
  · exact Eventually.of_forall (fun n => div_le_div_of_nonneg_right (hpair n).1 (Nat.cast_nonneg n))
  · exact Eventually.of_forall (fun n => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (hpair n).2 (Nat.cast_nonneg n))

private theorem quadratic_sum_limit (f : ℕ → ℝ) (c : ℝ)
    (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)^2) * ∑ k ∈ Finset.Icc 1 n, f k)
      atTop (𝓝 (c / 2)) := by
  let e (i : ℕ) := f (i + 1) / ((i : ℝ) + 1) - c
  let E (n : ℕ) := (1 / (n : ℝ)^2) * ∑ i ∈ Finset.range n, (f (i + 1) - c * ((i : ℝ) + 1))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e, Function.comp_def] using (hf.comp (tendsto_add_atTop_nat 1)).sub_const c
  have hmean : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |e i|) atTop (𝓝 0) := by
    simpa using he.abs.cesaro
  have hsmall : Tendsto (fun n : ℕ => |E n|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmean
      (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show n > 0 by omega)
    have hid (i : ℕ) : f (i + 1) - c * ((i : ℝ) + 1) = ((i : ℝ) + 1) * e i := by
      dsimp [e]
      field_simp
    have hsum : |∑ i ∈ Finset.range n, (f (i + 1) - c * ((i : ℝ) + 1))| ≤
        (n : ℝ) * ∑ i ∈ Finset.range n, |e i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [hid i, abs_mul, abs_of_pos (by positivity : 0 < (i : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi : i + 1 ≤ n))
        (abs_nonneg _)
    calc
      |E n| = (1 / (n : ℝ)^2) * |∑ i ∈ Finset.range n,
          (f (i + 1) - c * ((i : ℝ) + 1))| := by dsimp [E]; rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (1 / (n : ℝ)^2) * ((n : ℝ) * ∑ i ∈ Finset.range n, |e i|) := by gcongr
      _ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |e i| := by field_simp
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [Metric.tendsto_nhds, Real.dist_eq, sub_zero, abs_abs] using hsmall
  have hlinear (n : ℕ) : (∑ i ∈ Finset.range n, ((i : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have hmodel : Tendsto (fun n : ℕ => (c / 2) * (1 + 1 / (n : ℝ))) atTop (𝓝 (c / 2)) := by
    simpa only [add_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).const_mul (c / 2)
  have h := hE.add hmodel
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs : (∑ k ∈ Finset.Icc 1 n, f k) = ∑ i ∈ Finset.range n, f (i + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [Nat.add_comm 1]
  change E n + (c / 2) * (1 + 1 / (n : ℝ)) = (1 / (n : ℝ)^2) * ∑ k ∈ Finset.Icc 1 n, f k
  dsimp only [E]
  rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, hlinear]
  field_simp
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379153.main := by
  intro hg hb
  have h := hb.mul (digit_length_tendsto hg)
  let c := Real.log (Real.sqrt 2 + 1) / Real.log 2
  have hweight : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (2 * c)) := by
    rw [show (1 / 2 : ℝ) * (4 * Real.log (Real.sqrt 2 + 1) / Real.log 2) = 2 * c by dsimp [c]; ring] at h
    apply h.congr'
    filter_upwards with n
    have hL : 0 < (Nat.digits 2 (apery n)).length := by
      rw [Nat.length_digits 2 (apery n) (by decide) (apery_pos n).ne']
      exact Nat.zero_lt_succ _
    have hL' : ((Nat.digits 2 (apery n)).length : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
    exact div_mul_div_cancel₀ hL'
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
    quadratic_sum_limit (fun n => a n) (2 * c) hweight

end OMA.R_oeis_a379153_R1
