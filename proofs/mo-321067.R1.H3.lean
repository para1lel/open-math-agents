import OMAReductions.R_mo_321067_R1
import Mathlib

-- Step mo-321067.R1.H3: hypothesis H3 of reduction mo-321067.R1
-- Credit: @para1lel

open MeasureTheory OMA.S_mo_321067

-- A uniform row mass bound is stable under composition, even when the
-- original displacement majorant no longer bounds the resulting kernel.
private structure RowBound (k : ℂ → ℂ → ℂ) (A : ℝ) : Prop where
  meas : Measurable (Function.uncurry k)
  row : ∀ x, Integrable (k x)
  mass : ∀ x, (∫ y, ‖k x y‖) ≤ A

variable {k l : ℂ → ℂ → ℂ} {A B C : ℝ} {f : ℂ → ℂ}

private lemma row_of_envelope {G : ℂ → ℝ} (hG : Integrable G)
    (hk : Measurable (Function.uncurry k)) (hb : ∀ x y, ‖k x y‖ ≤ G (y-x)) :
    RowBound k (∫ z, G z) := by
  have h (x : ℂ) : Integrable (fun y => G (y-x)) := by
    simpa only [sub_eq_add_neg] using hG.comp_add_right (-x)
  have hr (x : ℂ) : Integrable (k x) :=
    (h x).mono' (hk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hb x))
  refine ⟨hk, hr, fun x => ?_⟩
  calc
    _ ≤ ∫ y, G (y-x) := integral_mono (hr x).norm (h x) (hb x)
    _ = _ := by simp_rw [sub_eq_add_neg]; exact integral_add_right_eq_self G (-x)

-- The following argument extends the integrability calculation of @evnsnclr.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0a59e6ae86ce0a33508aa3042df99402002c59a7/proofs/mo-321067.lean#L500-L515 (via LTS Wiki)
private lemma pair_integrable (hl : RowBound l B) (hf : Integrable f) :
    Integrable (fun p : ℂ × ℂ => f p.1 * l p.1 p.2) := by
  change Integrable _ ((volume : Measure ℂ).prod volume)
  have hm : AEStronglyMeasurable (fun p : ℂ × ℂ => f p.1 * l p.1 p.2)
      ((volume : Measure ℂ).prod volume) := hf.1.comp_fst.mul hl.meas.aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨Filter.Eventually.of_forall fun x =>
    (hl.row x).const_mul (f x), ?_⟩
  refine (hf.norm.mul_const B).mono' hm.norm.integral_prod_right' ?_
  filter_upwards with x
  simp_rw [norm_mul, integral_const_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (hl.mass x) (norm_nonneg _)

private lemma product_rows (hk : RowBound k A) (hl : RowBound l B) :
    RowBound (kernelProduct k l) (A * B) := by
  have hp (x : ℂ) : Integrable (fun p : ℂ × ℂ => k x p.1 * l p.1 p.2)
      ((volume : Measure ℂ).prod volume) := pair_integrable hl (hk.row x)
  refine ⟨?_, fun x => (hp x).integral_prod_right, fun x => ?_⟩
  · have hm : Measurable (fun p : (ℂ × ℂ) × ℂ => k p.1.1 p.2 * l p.2 p.1.2) :=
      (hk.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hl.meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · have hb := (integral_nonneg (fun y => norm_nonneg (l x y))).trans (hl.mass x)
    calc
      _ ≤ ∫ y, ∫ z, ‖k x z * l z y‖ := integral_mono (hp x).integral_prod_right.norm
        (hp x).norm.integral_prod_right (fun _ => norm_integral_le_integral_norm _)
      _ = ∫ z, ∫ y, ‖k x z * l z y‖ :=
        (integral_prod_symm _ (hp x).norm).symm.trans (integral_prod _ (hp x).norm)
      _ ≤ ∫ z, ‖k x z‖ * B := by
        refine integral_mono (hp x).norm.integral_prod_left ((hk.row x).norm.mul_const B) ?_
        intro z
        simp_rw [norm_mul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hl.mass z) (norm_nonneg _)
      _ ≤ A * B := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (hk.mass x) hb

private lemma weighted_pair (hk : RowBound k A) (hl : RowBound l B)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) (o : ℂ) :
    Integrable (fun p : ℂ × ℂ => k o p.1 * l p.1 p.2 * f p.2) :=
  (pair_integrable hl (hk.row o)).mul_bdd (hf.comp measurable_snd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hb p.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0a59e6ae86ce0a33508aa3042df99402002c59a7/proofs/mo-321067.lean#L517-L536 (via LTS Wiki)
private lemma apply_assoc {o : ℂ}
    (h : Integrable (fun p : ℂ × ℂ => k o p.1 * l p.1 p.2 * f p.2)) :
    Integrable (fun w => kernelProduct k l o w * f w) ∧
      applyKernel (kernelProduct k l) f o = applyKernel k (applyKernel l f) o := by
  let H (x w : ℂ) := k o x * l x w * f w
  change Integrable (Function.uncurry H) ((volume : Measure ℂ).prod volume) at h
  have h₁ (w : ℂ) : kernelProduct k l o w * f w = ∫ x, H x w :=
    (integral_mul_const _ _).symm
  have h₂ (x : ℂ) : k o x * applyKernel l f x = ∫ w, H x w := by
    simp_rw [H, mul_assoc, integral_const_mul, applyKernel]
  constructor
  · simp_rw [h₁]
    exact h.integral_prod_right
  · change (∫ w, kernelProduct k l o w * f w) = ∫ x, k o x * applyKernel l f x
    simp_rw [h₁, h₂]
    exact (integral_integral_swap h).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0a59e6ae86ce0a33508aa3042df99402002c59a7/proofs/mo-321067.lean#L571-L590 (via LTS Wiki)
theorem OMA.solution : OMA.R_mo_321067_R1.H3 := by
  intro k l m G hk hl hm hG hC hb d P
  obtain ⟨C, hC⟩ := hC
  have rk := row_of_envelope hG hk (fun x y => (hb x y).1)
  have rl := row_of_envelope hG hl (fun x y => (hb x y).2.1)
  have rm := row_of_envelope hG hm (fun x y => (hb x y).2.2)
  constructor
  · intro o w
    have lm : Measurable (fun y => l y w) := hl.comp (measurable_id.prodMk measurable_const)
    have mm : Measurable (fun y => m y w) := hm.comp (measurable_id.prodMk measurable_const)
    have lb (y : ℂ) : ‖l y w‖ ≤ C := (hb y w).2.1.trans (hC _)
    have mb (y : ℂ) : ‖m y w‖ ≤ C := (hb y w).2.2.trans (hC _)
    have hp : Integrable (P o w) := by
      simpa only [P, mul_sub, mul_assoc] using
        (weighted_pair rk rl mm mb o).sub' (weighted_pair rk rm lm lb o)
    refine ⟨hp, ?_⟩
    change _ = ∫ p, P o w p ∂((volume : Measure ℂ).prod volume)
    rw [integral_prod _ hp]
    unfold kernelProduct
    congr 1
    funext x
    have h₁ := (rl.row x).mul_bdd mm.aestronglyMeasurable (Filter.Eventually.of_forall mb)
    have h₂ := (rm.row x).mul_bdd lm.aestronglyMeasurable (Filter.Eventually.of_forall lb)
    simp only [d, kernelProduct, P, integral_const_mul, integral_sub h₁ h₂]
  · intro f hf hfB o
    obtain ⟨B, hB⟩ := hfB
    have hp : Integrable (fun p : ℂ × ℂ => k o p.1 * d p.1 p.2 * f p.2) := by
      simpa only [d, mul_sub, sub_mul] using
        (weighted_pair rk (product_rows rl rm) hf hB o).sub'
          (weighted_pair rk (product_rows rm rl) hf hB o)
    rw [(apply_assoc hp).2]
    congr 1
    funext x
    have h₁ := apply_assoc (weighted_pair rl rm hf hB x)
    have h₂ := apply_assoc (weighted_pair rm rl hf hB x)
    rw [← h₁.2, ← h₂.2]
    simp only [d, applyKernel, sub_mul, integral_sub h₁.1 h₂.1]

