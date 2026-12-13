import OMAReductions.R_mo_321067_R1
import Mathlib

-- Step mo-321067.R1.H4: hypothesis H4 of reduction mo-321067.R1
-- Credit: @para1lel

open MeasureTheory OMA.S_mo_321067
open scoped InnerProductSpace ENNReal

private noncomputable abbrev PlaneL2 := Lp ℂ 2 (volume : Measure ℂ)

-- The countability and finite-window arguments adapt the parent proof by @evnsnclr.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/proofs/mo-321067.lean#L702-L719 (via LTS Wiki)
private lemma countableBasis {ι : Type} (b : HilbertBasis ι ℂ PlaneL2) : Countable ι := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let : SecondCountableTopology PlaneL2 := Lp.SecondCountableTopology
  have h : Pairwise (fun i j => Disjoint (Metric.ball (b i) (1/2)) (Metric.ball (b j) (1/2))) := by
    intro i j hij
    refine Set.disjoint_left.mpr (fun x hi hj => ?_)
    have hdist : dist (b i) (b j) < 1 := by
      have hi' := Metric.mem_ball.mp hi
      have hj' := Metric.mem_ball.mp hj
      linarith [dist_triangle (b i) x (b j), dist_comm (b i) x]
    have hnorm : ‖b i-b j‖^2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.inner_eq_zero hij,
        b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one]
      norm_num
    rw [dist_eq_norm] at hdist
    nlinarith [norm_nonneg (b i-b j)]
  exact h.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/proofs/mo-321067.lean#L604-L611 (via LTS Wiki)
private lemma traceInner (f g : ℂ → ℂ) (hf : MemLp f 2) (hg : MemLp g 2) :
    tracePair f g = ⟪hf.toLp f, hg.toLp g⟫_ℂ := by
  unfold tracePair
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂]
  simp [RCLike.inner_apply, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/proofs/mo-321067.lean#L732-L746 (via LTS Wiki)
private lemma rowBound {G : ℂ → ℝ} (hG : MemLp G 2) {g : ℂ → ℂ} (x : ℂ)
    (hb : ∀ y, ‖g y‖ ≤ G (y-x)) : eLpNorm g 2 volume ≤ eLpNorm G 2 volume := by
  refine (eLpNorm_mono_real (g := fun y => G (y-x)) hb).trans_eq ?_
  have h := eLpNorm_comp_measurePreserving (g := G) (p := (2 : ℝ≥0∞)) hG.1
    (measurePreserving_add_right (volume : Measure ℂ) (-x))
  simpa only [Function.comp_def, sub_eq_add_neg] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/proofs/mo-321067.lean#L748-L752 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/proofs/mo-321067.lean#L754-L763 (via LTS Wiki)
private lemma windowFinite {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ PlaneL2)
    {s : Set ℂ} (hs : volume s ≠ ∞) {U : ℂ → PlaneL2} {T : ℝ} (hU : ∀ x, ‖U x‖ ≤ T)
    {a : ι → ℂ → ℂ} (ha : ∀ i, Measurable (a i))
    (h : ∀ i x, ‖a i x‖ = ‖⟪b i, U x⟫_ℂ‖) :
    (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖a i x‖ ^ 2)) ≠ ∞ := by
  rw [← lintegral_tsum (fun i => ((ha i).norm.pow_const 2).ennreal_ofReal.aemeasurable)]
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ _ in s, ENNReal.ofReal (T^2) := by
      apply lintegral_mono
      intro x
      simp_rw [h]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
        (b.orthonormal.inner_products_summable (U x))]
      apply ENNReal.ofReal_le_ofReal
      exact (b.orthonormal.tsum_inner_products_le (U x)).trans (by gcongr; exact hU x)
    _ < ∞ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.lt_top

-- Absolute summability follows directly from the two integrated square sums.
private lemma productFinite {ι : Type} {s : Set ℂ} {u v : ι → ℂ → ℂ}
    (hu : ∀ i, Measurable (u i))
    (hu₂ : (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖u i x‖ ^ 2)) ≠ ∞)
    (hv₂ : (∑' i, ∫⁻ x in s, ENNReal.ofReal (‖v i x‖ ^ 2)) ≠ ∞) :
    (∑' i, ∫⁻ x in s, ‖u i x * v i x‖ₑ) ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hu₂.lt_top, hv₂.lt_top⟩))
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← lintegral_add_left ((hu i).norm.pow_const 2).ennreal_ofReal]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ofReal_norm, norm_mul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (‖u i x‖ - ‖v i x‖), mul_nonneg (norm_nonneg (u i x)) (norm_nonneg (v i x))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/proofs/mo-321067.lean#L765-L847 (via LTS Wiki)
theorem OMA.solution : OMA.R_mo_321067_R1.H4 := by
  intro k l G hk hl hG hb ι b s _hs hfin u v
  let : Countable ι := countableBasis b
  -- Conjugating the first row gives the correct inner product without symmetry of k.
  let K (x y : ℂ) := star (k x y)
  let C (x y : ℂ) := l y x
  have hC : Measurable (Function.uncurry C) := hl.comp measurable_swap
  have hKnorm (x : ℂ) : eLpNorm (K x) 2 volume ≤ eLpNorm G 2 volume :=
    rowBound hG x (fun y => by simpa [K] using (hb x y).1)
  have hCnorm (x : ℂ) : eLpNorm (C x) 2 volume ≤ eLpNorm G 2 volume :=
    rowBound hG x (fun y => (hb x y).2)
  have hKl (x : ℂ) : MemLp (K x) 2 :=
    ⟨(continuous_star.measurable.comp (hk.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable,
     (hKnorm x).trans_lt hG.2⟩
  have hCl (x : ℂ) : MemLp (C x) 2 :=
    ⟨(hC.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, (hCnorm x).trans_lt hG.2⟩
  let L (x : ℂ) := (hKl x).toLp (K x)
  let R (x : ℂ) := (hCl x).toLp (C x)
  let T := (eLpNorm G 2 volume).toReal
  have hL (x : ℂ) : ‖L x‖ ≤ T := by
    rw [Lp.norm_toLp]; exact ENNReal.toReal_mono hG.2.ne (hKnorm x)
  have hR (x : ℂ) : ‖R x‖ ≤ T := by
    rw [Lp.norm_toLp]; exact ENNReal.toReal_mono hG.2.ne (hCnorm x)
  have hU (i : ι) (x : ℂ) : u i x = ⟪L x, b i⟫_ℂ := by
    simpa [tracePair, K, L, u, applyKernel] using traceInner (K x) (b i) (hKl x) (Lp.memLp (b i))
  have hV (i : ι) (x : ℂ) : v i x = ⟪b i, R x⟫_ℂ := by
    simpa [tracePair, R, C, v, applyKernel, mul_comm] using traceInner (b i) (C x) (Lp.memLp (b i)) (hCl x)
  have hmeas (i : ι) : Measurable (u i) ∧ Measurable (v i) := by
    have hm := (Lp.stronglyMeasurable (b i)).measurable.comp
      (measurable_snd : Measurable (Prod.snd : ℂ × ℂ → ℂ))
    exact ⟨(hk.mul hm).stronglyMeasurable.integral_prod_right'.measurable,
      (hC.mul (continuous_star.measurable.comp hm)).stronglyMeasurable.integral_prod_right'.measurable⟩
  have hu := windowFinite b hfin hL (fun i => (hmeas i).1) (fun i x => by
    rw [hU, ← inner_conj_symm (L x) (b i)]; exact RCLike.norm_conj _)
  have hv := windowFinite b hfin hR (fun i => (hmeas i).2) (fun i x => by rw [hV])
  refine ⟨hu, hv, ?_⟩
  rw [← integral_tsum (μ := volume.restrict s) (f := fun i x => u i x * v i x)
    (fun i => ((hmeas i).1.mul (hmeas i).2).aestronglyMeasurable)
    (productFinite (fun i => (hmeas i).1) hu hv)]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [hU, hV]
  rw [b.tsum_inner_mul_inner]
  simpa [L, R, tracePair, K, C, kernelProduct] using (traceInner (K x) (C x) (hKl x) (hCl x)).symm

