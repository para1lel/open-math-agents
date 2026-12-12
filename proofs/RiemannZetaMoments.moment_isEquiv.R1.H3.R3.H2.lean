import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3

-- Step RiemannZetaMoments.moment_isEquiv.R1.H3.R3.H2: hypothesis H2 of reduction RiemannZetaMoments.moment_isEquiv.R1.H3.R3
-- Credit: @para1lel
-- H2 := ∀ (P : ℝ → ℝ) (d : ℕ), Monotone P → (∀ T, 0 ≤ P T) →     let Q (j : ℕ) := P j / ((j:ℝ)*log j^d)     let F (x : ℝ) := P (exp (x*log 2)) / (exp (x*log 2) * (x*log 2)^d)     (∃ c : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,       (log ((j:ℝ)+1)-log j)*(2*Q j - Q (j/2) - Q (j/3))) atTop (𝓝 c)) →     ∃ A : ℝ, Tendsto (fun t => (∫ x in t-1..t, F x) +       (∫ x in t-log 3/log 2..t, F x)) atTop (𝓝 A)

/-!
# Logarithmic interpolation

Following the moving-window approach of @zainhash in reduction R3, first telescope the
integrals of the step function on the logarithmic mesh. To remove the floors, compare
both windows at height `T = 2^t` with their integer counterparts at `⌊T⌋` and `⌊T⌋ + 4`.
The shift by four compensates for both roundings even at the left endpoint `T / 3`.
-/

open Real Filter Topology MeasureTheory Set

noncomputable section
namespace LogWindows

private def scale (t : ℝ) := exp (t * log 2)
private def grid (y : ℝ) := log y / log 2
private def stepFn (Q : ℕ → ℝ) (x : ℝ) := Q ⌊scale x⌋₊
private def window (f : ℝ → ℝ) (t a : ℝ) := ∫ x in t-a..t, f x
private def pair (f : ℝ → ℝ) (t : ℝ) := window f t 1 + window f t (grid 3)

private theorem log2pos : 0 < log 2 := log_pos (by norm_num)

private theorem scale_mono : Monotone scale := fun _ _ h =>
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right h log2pos.le)

private theorem scale_pos (x : ℝ) : 0 < scale x := exp_pos _

private theorem scale_grid {y : ℝ} (hy : 0 < y) : scale (grid y) = y := by
  unfold scale grid
  rw [div_mul_cancel₀ _ log2pos.ne', exp_log hy]

private theorem scale_add (x y : ℝ) : scale (x + y) = scale x * scale y := by
  rw [scale, add_mul, exp_add]; rfl

private theorem scale_sub (x y : ℝ) : scale (x - y) = scale x / scale y := by
  rw [scale, sub_mul, exp_sub]; rfl

private theorem step_int (Q : ℕ → ℝ) (c a b : ℝ) :
    IntervalIntegrable (fun x => stepFn Q (c + x)) volume a b := by
  let r := Finset.range (⌊scale (c + max a b)⌋₊ + 1)
  have hm : Measurable (fun x => scale (c + x)) := by unfold scale; fun_prop
  refine (intervalIntegrable_const (c := ∑ i ∈ r, ‖Q i‖)).mono_fun
    ((measurable_of_countable Q).comp hm.nat_floor).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have hx' : ⌊scale (c + x)⌋₊ ∈ r := Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (scale_mono (add_le_add_right hx.2 c))))
  exact (Finset.single_le_sum (f := fun i => ‖Q i‖) (fun i _ => norm_nonneg _) hx').trans
    (le_abs_self _)

private theorem step_integrable (Q : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (stepFn Q) volume a b := by simpa using step_int Q 0 a b

/-- On the nth logarithmic cell, translation by minus log₂ m divides the index by m. -/
private theorem cell_integral (Q : ℕ → ℝ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∫ x in grid n - grid m..grid (n+1 : ℕ) - grid m, stepFn Q x) =
      (grid (n+1 : ℕ) - grid n) * Q (n/m) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hb : grid n ≤ grid (n+1 : ℕ) :=
    div_le_div_of_nonneg_right (log_le_log hn' (by push_cast; linarith)) log2pos.le
  rw [← intervalIntegral.integral_comp_sub_right]
  suffices (∫ x in grid n..grid (n+1 : ℕ), stepFn Q (x - grid m)) =
      ∫ _x in grid n..grid (n+1 : ℕ), Q (n/m) by
    rw [this, intervalIntegral.integral_const, smul_eq_mul]
  rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  have lo := scale_mono hx.1
  rw [scale_grid hn'] at lo
  have hi : scale x < scale (grid (n+1 : ℕ)) := exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right hx.2 log2pos)
  rw [scale_grid hs, Nat.cast_add, Nat.cast_one] at hi
  have hf := (Nat.floor_eq_iff (scale_pos x).le).mpr (show (n : ℝ) ≤ scale x ∧ scale x < n + 1 from ⟨lo, hi⟩)
  change Q ⌊scale (x - grid m)⌋₊ = Q (n/m)
  rw [scale_sub, scale_grid (by exact_mod_cast hm : 0 < (m : ℝ)),
    Nat.floor_div_natCast, hf]

private theorem window_increment (Q : ℕ → ℝ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    window (stepFn Q) (grid (n+1 : ℕ)) (grid m) - window (stepFn Q) (grid n) (grid m) =
      (grid (n+1 : ℕ) - grid n) * (Q n - Q (n/m)) := by
  let a := grid n
  let b := grid (n+1 : ℕ)
  let c := grid m
  have e := intervalIntegral.integral_add_adjacent_intervals (step_integrable Q (a-c) (b-c))
    (step_integrable Q (b-c) b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (step_integrable Q (a-c) a)
    (step_integrable Q a b)] at e
  have h0 := cell_integral Q hn Nat.one_pos
  simp only [Nat.cast_one, show grid 1 = 0 by simp [grid], sub_zero, Nat.div_one] at h0
  unfold window
  rw [mul_sub, ← h0, ← cell_integral Q hn hm]
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm, add_left_comm, add_assoc] using e)

private theorem grid_two : grid 2 = 1 := div_self log2pos.ne'

private theorem discrete_limit (Q : ℕ → ℝ) (c : ℝ)
    (hc : Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
      (log ((j:ℝ)+1)-log j)*(2*Q j - Q (j/2) - Q (j/3))) atTop (𝓝 c)) :
    ∃ A : ℝ, Tendsto (fun n : ℕ => pair (stepFn Q) (grid n)) atTop (𝓝 A) := by
  let B := pair (stepFn Q) (grid (16 : ℕ))
  refine ⟨B + c / log 2, ((hc.div_const (log 2)).const_add B).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn
  induction n, hn using Nat.le_induction with
  | base => simp [B]
  | succ n hn ih =>
    have e₂ := window_increment Q (n := n) (by omega) (show 0 < 2 by decide)
    have e₃ := window_increment Q (n := n) (by omega) (show 0 < 3 by decide)
    rw [Nat.cast_ofNat, grid_two] at e₂
    rw [Nat.cast_ofNat] at e₃
    rw [Finset.sum_Ico_succ_top hn, add_div, ← add_assoc, ih]
    unfold pair
    have hgap : grid (n+1 : ℕ) - grid n = (log ((n:ℝ)+1)-log n) / log 2 := by
      unfold grid; push_cast; rw [sub_div]
    rw [hgap] at e₂ e₃
    linear_combination -e₂ - e₃

private def rate (P : ℝ → ℝ) (d : ℕ) (u : ℝ) := P u / (u * log u ^ d)
private def sampled (P : ℝ → ℝ) (d : ℕ) (j : ℕ) := rate P d j
private def actual (P : ℝ → ℝ) (d : ℕ) (x : ℝ) := rate P d (scale x)
private def factor (d : ℕ) (T : ℝ) := (1 + 4 / (T / 4)) ^ (d + 1)

variable {P : ℝ → ℝ} {d : ℕ}

/-- Over an additive displacement at most four, the normalizers differ by a
multiplicative factor tending uniformly to one, even though `P` may jump. -/
private theorem rate_le (hp : Monotone P) (hn : ∀ x, 0 ≤ P x) {T y z : ℝ}
    (hT : 24 ≤ T) (hy : T / 4 ≤ y) (hyz : y ≤ z) (hz : z ≤ y + 4) :
    rate P d y ≤ factor d T * rate P d z := by
  have ht : 0 < T / 4 := by linarith
  have y0 : 0 < y := ht.trans_le hy
  have z0 : 0 < z := y0.trans_le hyz
  have ly : 1 ≤ log y := (le_log_iff_exp_le y0).mpr (by linarith [exp_one_lt_d9])
  have ly0 : 0 < log y := by linarith
  have lz0 := ly0.trans_le (log_le_log y0 hyz)
  let r := 1 + 4 / (T / 4)
  have hr : 0 ≤ r := by unfold r; positivity
  have hz' : z / y ≤ r := calc
    z / y ≤ 1 + 4 / y := by rw [← div_self y0.ne', ← add_div]; gcongr
    _ ≤ r := add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) ht hy)
  have hl : log z ≤ r * log y := by
    have h := log_le_sub_one_of_pos (div_pos z0 y0)
    rw [log_div z0.ne' y0.ne'] at h
    have h1 : 1 ≤ r := by unfold r; exact le_add_of_nonneg_right (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ly)]
  have he : z * log z ^ d ≤ factor d T * (y * log y ^ d) := calc
    _ ≤ (r * y) * (r * log y) ^ d := by
      have := (div_le_iff₀ y0).mp hz'
      gcongr
    _ = _ := by change _ = r ^ (d+1) * _; rw [mul_pow, pow_succ]; ring
  unfold rate
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ P z * (factor d T * (y * log y ^ d)) := mul_le_mul (hp hyz) he (by positivity) (hn z)
    _ = _ := by ring

private theorem scale_window {a x : ℝ} (ha : a ≤ grid 3) (hx : x ∈ Icc (-a) 0) :
    1 / 3 ≤ scale x ∧ scale x ≤ 1 := by
  constructor
  · have := scale_mono (show 0 - grid 3 ≤ x by linarith [hx.1])
    rw [scale_sub, scale_grid (by norm_num)] at this
    simpa [scale] using this
  · simpa [scale] using scale_mono hx.2

private theorem actual_int (hp : Monotone P) (d : ℕ) {a t : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ grid 3) (ht : 24 ≤ scale t) :
    IntervalIntegrable (fun x => actual P d (t + x)) volume (-a) 0 := by
  have hnum : Monotone (fun x => P (scale (t + x))) := fun x y h =>
    hp (scale_mono (add_le_add_right h t))
  have hden : ContinuousOn (fun x => (scale (t + x) * log (scale (t + x)) ^ d)⁻¹)
      (uIcc (-a) 0) := by
    apply ContinuousOn.inv₀
    · simp only [scale, log_exp]; fun_prop
    intro x hx
    rw [uIcc_of_le (neg_nonpos.mpr ha)] at hx
    have h1 : 1 < scale (t + x) := by
      rw [scale_add]
      nlinarith [(scale_window ha' hx).1]
    have := log_pos h1
    exact (mul_pos (scale_pos _) (pow_pos this d)).ne'
  simpa only [actual, rate, div_eq_mul_inv] using hnum.intervalIntegrable.mul_continuousOn hden

private theorem window_shift (f : ℝ → ℝ) (t a : ℝ) :
    window f t a = ∫ x in -a..0, f (t + x) := by
  rw [intervalIntegral.integral_comp_add_left, add_zero, ← sub_eq_add_neg]; rfl

/-- The same two rounded endpoints work for either window length. -/
private theorem compare_window (hp : Monotone P) (hn : ∀ x, 0 ≤ P x) (d : ℕ) {a t : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ grid 3) (ht : 24 ≤ scale t) :
    let H := stepFn (sampled P d)
    let n := ⌊scale t⌋₊
    let C := factor d (scale t)
    window H (grid n) a ≤ C * window (actual P d) t a ∧
    window (actual P d) t a ≤ C * window H (grid (n+4 : ℕ)) a := by
  intro H n C
  have hfl : (n : ℝ) ≤ scale t := Nat.floor_le (scale_pos t).le
  have hfr : scale t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn' : 0 < (n : ℝ) := by linarith
  have hF := actual_int hp d ha ha' ht
  rw [window_shift, window_shift, window_shift,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on (neg_nonpos.mpr ha) (step_int _ _ _ _) (hF.const_mul C)
    intro x hx
    obtain ⟨hx1, hx2⟩ := scale_window ha' hx
    change rate P d ⌊scale (grid n + x)⌋₊ ≤ factor d (scale t) * rate P d (scale (t + x))
    rw [scale_add, scale_grid hn', scale_add]
    have hlo := Nat.floor_le (mul_pos hn' (scale_pos x)).le
    have hhi := Nat.lt_floor_add_one ((n : ℝ) * scale x)
    apply rate_le hp hn ht
    · nlinarith
    · exact hlo.trans (mul_le_mul_of_nonneg_right hfl (scale_pos x).le)
    · nlinarith
  · apply intervalIntegral.integral_mono_on (neg_nonpos.mpr ha) hF ((step_int _ _ _ _).const_mul C)
    intro x hx
    obtain ⟨hx1, hx2⟩ := scale_window ha' hx
    change rate P d (scale (t + x)) ≤ factor d (scale t) * rate P d ⌊scale (grid (n+4 : ℕ) + x)⌋₊
    rw [scale_add, scale_add, scale_grid (by positivity : 0 < ((n+4 : ℕ) : ℝ))]
    push_cast
    have hlo := Nat.floor_le (mul_pos (by linarith : (0:ℝ) < n + 4) (scale_pos x)).le
    have hhi := Nat.lt_floor_add_one (((n : ℝ)+4) * scale x)
    apply rate_le hp hn ht
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hfr.le) (scale_pos x).le]
    · nlinarith [mul_le_mul_of_nonneg_right hfl (scale_pos x).le]

private theorem interpolate (hp : Monotone P) (hn : ∀ x, 0 ≤ P x) {A : ℝ}
    (hs : Tendsto (fun n : ℕ => pair (stepFn (sampled P d)) (grid n)) atTop (𝓝 A)) :
    Tendsto (pair (actual P d)) atTop (𝓝 A) := by
  have hscl : Tendsto scale atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const log2pos)
  have hfloor : Tendsto (fun t => ⌊scale t⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hscl
  have hadd : Tendsto (fun t => ⌊scale t⌋₊ + 4) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hfloor
  have hfac : Tendsto (fun t => factor d (scale t)) atTop (𝓝 1) := by
    have h := (hscl.atTop_div_const (by norm_num : (0:ℝ) < 4)).const_div_atTop 4
    simpa only [add_zero, one_pow, factor] using (h.const_add 1).pow (d+1)
  have hlow := (hs.comp hfloor).div hfac one_ne_zero
  have hupp := hfac.mul (hs.comp hadd)
  rw [div_one] at hlow
  rw [one_mul] at hupp
  have h3 : 1 ≤ grid 3 := by
    unfold grid
    rw [le_div_iff₀ log2pos, one_mul]
    exact log_le_log (by norm_num) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [hscl.eventually (eventually_ge_atTop 24)] with t ht
    have hpos : 0 < factor d (scale t) := by have := scale_pos t; unfold factor; positivity
    apply (div_le_iff₀ hpos).mpr
    rw [mul_comm]
    unfold pair
    rw [mul_add]
    exact add_le_add (compare_window hp hn d (by norm_num) h3 ht).1
      (compare_window hp hn d (by linarith : 0 ≤ grid 3) le_rfl ht).1
  · filter_upwards [hscl.eventually (eventually_ge_atTop 24)] with t ht
    rw [Function.comp_apply]
    unfold pair
    rw [mul_add]
    exact add_le_add (compare_window hp hn d (by norm_num) h3 ht).2
      (compare_window hp hn d (by linarith : 0 ≤ grid 3) le_rfl ht).2

end LogWindows
end

open LogWindows in
theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3.H2 := by
  intro P d hp hn Q F h
  obtain ⟨c, hc⟩ := h
  obtain ⟨A, hA⟩ := discrete_limit Q c hc
  refine ⟨A, ?_⟩
  have hlim := interpolate (d := d) hp hn hA
  have he : actual P d = F := by
    funext x
    simp only [actual, rate, scale, F, log_exp]
  rw [he] at hlim
  exact hlim

