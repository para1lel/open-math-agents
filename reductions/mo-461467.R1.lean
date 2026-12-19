import OMAStatements.S_mo_461467
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Logic.Small.Defs
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Thickening

/-
Reduction mo-461467.R1 of MathOverflow 461467 (Convergence of diffeomorphisms)
Credit: para1lel

Unconditionally proves:
1. Smooth C^k uniform convergence calculus for bilinear products and left/right smooth compositions,
   yielding invariance of MapsConvergeSmoothly under post-composition by smooth diffeomorphisms and
   local-to-global gluing across clopen connected components.
2. General pullback of ContMDiffRiemannianMetric along smooth immersions (covering both diffeomorphism
   pullbacks and restrictions to open subsets) and conformal-group algebraic invariance.
3. Complete unconditional discharge of empty manifolds, dimension n = 0 (compact discrete finite
   pigeonhole), and dimension n = 1 (every 1D diffeomorphism is conformal, so C_i = F_i⁻¹ works).
4. Complete unconditional Universe Lowering (Type u -> Type 0 via compact chart-cover Small.{0} M)
   and Disconnected -> Connected Reduction (finite clopen connected components, pigeonhole component
   permutation stabilization, pullback metric g' = F₀^* g, Opens restriction, nested subsequences,
   clopen diffeomorphism gluing, and conjugation back by F₀).
5. Complete unconditional Conformal Gauge Normalization reducing manifolds with inessential conformal
   group to Conf(M, g₀) = Isom(M, g₀).

Splits the remaining compact connected smooth n >= 2 core into three pairwise-disjoint, strictly
implied hypotheses at Type 0:
- H1: n = 2 compact connected surfaces (Uniformization / Teichmuller / Beltrami regime).
- H2: n >= 3 compact connected manifolds with Conf(M, g) = Isom(M, g) (Ferrand non-spherical /
      Ebin-Palais regime).
- H3: n >= 3 compact connected manifolds with essential conformal group (Ferrand-Obata conformal
      sphere S^n regime).
-/

namespace OMA.R_mo_461467_R1

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold
open OMA.S_mo_461467

noncomputable section

/- ============================================================================
SECTION 1: Smooth C^k Uniform Convergence Calculus (Bilinear & Composition)
============================================================================ -/

/-- Convenience wrapper for uniform convergence of a sequence of functions in C^k on K. -/
private lemma tendstoUniformlyOn_zero_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {uSeq : ℕ → E → F} {u : E → F} {K : Set E} :
    TendstoUniformlyOn (fun m => iteratedFDeriv ℝ 0 (uSeq m)) (iteratedFDeriv ℝ 0 u) atTop K ↔
      TendstoUniformlyOn uSeq u atTop K := by
  let e := (continuousMultilinearCurryFin0 ℝ E F).symm
  have heq_m : ∀ m, iteratedFDeriv ℝ 0 (uSeq m) = e ∘ uSeq m := fun m => iteratedFDeriv_zero_eq_comp
  have heq : iteratedFDeriv ℝ 0 u = e ∘ u := iteratedFDeriv_zero_eq_comp
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with m hm x hx
    have h1 := hm x hx
    rw [heq_m m, heq, Function.comp_apply, Function.comp_apply, e.dist_map] at h1
    exact h1
  · intro h ε hε
    filter_upwards [h ε hε] with m hm x hx
    rw [heq_m m, heq, Function.comp_apply, Function.comp_apply, e.dist_map]
    exact hm x hx

private lemma tendstoUniformlyOn_succ_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {uSeq : ℕ → E → F} {u : E → F} {K : Set E} {k : ℕ} :
    TendstoUniformlyOn (fun m => iteratedFDeriv ℝ (k + 1) (uSeq m))
      (iteratedFDeriv ℝ (k + 1) u) atTop K ↔
      TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (fderiv ℝ (uSeq m)))
        (iteratedFDeriv ℝ k (fderiv ℝ u)) atTop K := by
  let e := (continuousMultilinearCurryRightEquiv' ℝ k E F).symm
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with m hm x hx
    have h1 := hm x hx
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply, e.dist_map] at h1
    exact h1
  · intro h ε hε
    filter_upwards [h ε hε] with m hm x hx
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply, e.dist_map]
    exact hm x hx

private lemma tendstoUniformlyOn_const_seq {α β : Type*} [UniformSpace β]
    (f : α → β) (s : Set α) :
    TendstoUniformlyOn (fun _ : ℕ => f) f atTop s :=
  fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu

private lemma tendstoUniformlyOn_finset_biUnion {α β ι : Type*} [UniformSpace β]
    {fSeq : ℕ → α → β} {f : α → β} (s : Finset ι) (t : ι → Set α)
    (h : ∀ i ∈ s, TendstoUniformlyOn fSeq f atTop (t i)) :
    TendstoUniformlyOn fSeq f atTop (⋃ i ∈ (s : Set ι), t i) := by
  intro u hu
  have hall : ∀ᶠ m in atTop, ∀ i ∈ s, ∀ x ∈ t i, (f x, fSeq m x) ∈ u :=
    (Finset.eventually_all s).mpr fun i hi => h i hi u hu
  filter_upwards [hall] with m hm x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  exact hm i hi x hxi

private lemma contDiffAt_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma eventually_differentiableAt_of_contDiffAt_infty {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have h1 : ContDiffAt ℝ (1 : ℕ) f x := hf.of_le (contDiffAt_le_infty 1)
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (1 : ℕ) f y := h1.eventually (by simp)
  filter_upwards [hev] with y hy
  exact hy.differentiableAt (by simp)

private lemma tendstoUniformlyOn_congr_eventually {α β : Type*} [PseudoMetricSpace β]
    {fSeq gSeq : ℕ → α → β} {f g : α → β} {s : Set α}
    (hf : ∀ᶠ m in atTop, EqOn (fSeq m) (gSeq m) s) (hg : EqOn f g s)
    (hconv : TendstoUniformlyOn fSeq f atTop s) :
    TendstoUniformlyOn gSeq g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  filter_upwards [hconv ε hε, hf] with m hm hfg x hx
  rw [← hg hx, ← hfg hx]
  exact hm x hx

private lemma tendstoUniformlyOn_bilin_zero {E F₁ F₂ G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G)
    {aSeq : ℕ → E → F₁} {a : E → F₁} {bSeq : ℕ → E → F₂} {b : E → F₂}
    {K : Set E} (hK : IsCompact K)
    (ha_cont : ContinuousOn a K) (hb_cont : ContinuousOn b K)
    (ha : TendstoUniformlyOn aSeq a atTop K)
    (hb : TendstoUniformlyOn bSeq b atTop K) :
    TendstoUniformlyOn (fun m x => B (aSeq m x) (bSeq m x)) (fun x => B (a x) (b x)) atTop K := by
  obtain ⟨Ca, hCa⟩ := hK.exists_bound_of_continuousOn ha_cont
  obtain ⟨Cb, hCb⟩ := hK.exists_bound_of_continuousOn hb_cont
  let M : ℝ := max (max Ca Cb) 0 + 1
  have hM_pos : 0 < M := by positivity
  have ha_bd : ∀ x ∈ K, ‖a x‖ ≤ M := fun x hx =>
    (hCa x hx).trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (by linarith)))
  have hb_bd : ∀ x ∈ K, ‖b x‖ ≤ M := fun x hx =>
    (hCb x hx).trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (by linarith)))
  let C : ℝ := ‖B‖ + 1
  have hC_pos : 0 < C := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at ha hb ⊢
  intro ε hε
  let δ : ℝ := min 1 (ε / (3 * C * (M + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  filter_upwards [ha δ hδ_pos, hb δ hδ_pos] with m hma hmb x hx
  have hda : ‖a x - aSeq m x‖ < δ := by simpa [dist_eq_norm] using hma x hx
  have hdb : ‖b x - bSeq m x‖ < δ := by simpa [dist_eq_norm] using hmb x hx
  have hbSeq_bd : ‖bSeq m x‖ ≤ M + 1 := by
    have h1 : ‖bSeq m x‖ ≤ ‖b x‖ + ‖bSeq m x - b x‖ := norm_le_insert' _ _
    have h2 : ‖bSeq m x - b x‖ = ‖b x - bSeq m x‖ := norm_sub_rev _ _
    have h3 : δ ≤ 1 := min_le_left _ _
    linarith [hb_bd x hx]
  have hsplit : B (a x) (b x) - B (aSeq m x) (bSeq m x) =
      B (a x - aSeq m x) (bSeq m x) + B (a x) (b x - bSeq m x) := by
    simp only [map_sub, sub_apply]
    abel
  rw [dist_eq_norm, hsplit]
  have hnorm1 : ‖B (a x - aSeq m x) (bSeq m x)‖ ≤ ‖B‖ * ‖a x - aSeq m x‖ * ‖bSeq m x‖ :=
    ContinuousLinearMap.le_opNorm₂ B _ _
  have hnorm2 : ‖B (a x) (b x - bSeq m x)‖ ≤ ‖B‖ * ‖a x‖ * ‖b x - bSeq m x‖ :=
    ContinuousLinearMap.le_opNorm₂ B _ _
  have hB_le : ‖B‖ ≤ C := by linarith
  have hδ_le : δ ≤ ε / (3 * C * (M + 1)) := min_le_right _ _
  have h1 : ‖B (a x - aSeq m x) (bSeq m x)‖ ≤ C * δ * (M + 1) := by
    calc ‖B (a x - aSeq m x) (bSeq m x)‖
        ≤ ‖B‖ * ‖a x - aSeq m x‖ * ‖bSeq m x‖ := hnorm1
      _ ≤ C * δ * (M + 1) := by gcongr
  have h2 : ‖B (a x) (b x - bSeq m x)‖ ≤ C * M * δ := by
    calc ‖B (a x) (b x - bSeq m x)‖
        ≤ ‖B‖ * ‖a x‖ * ‖b x - bSeq m x‖ := hnorm2
      _ ≤ C * M * δ := by
        gcongr
        exact ha_bd x hx
  have h3 : C * δ * (M + 1) + C * M * δ ≤ 2 * (C * (M + 1) * δ) := by
    nlinarith [hC_pos, hδ_pos]
  have h4 : C * (M + 1) * δ ≤ ε / 3 := by
    have hmul := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ C * (M + 1))
    have hsimp : C * (M + 1) * (ε / (3 * C * (M + 1))) = ε / 3 := by
      field_simp
    linarith
  have htri := norm_add_le (B (a x - aSeq m x) (bSeq m x)) (B (a x) (b x - bSeq m x))
  linarith

private lemma tendstoUniformlyOn_iteratedFDeriv_add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {aSeq bSeq : ℕ → E → F} {a b : E → F} {K : Set E} {k : ℕ}
    (ha_smooth : ∀ᶠ m in atTop, ∀ x ∈ K, ContDiffAt ℝ k (aSeq m) x)
    (hb_smooth : ∀ᶠ m in atTop, ∀ x ∈ K, ContDiffAt ℝ k (bSeq m) x)
    (ha0 : ∀ x ∈ K, ContDiffAt ℝ k a x)
    (hb0 : ∀ x ∈ K, ContDiffAt ℝ k b x)
    (ha : TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (aSeq m)) (iteratedFDeriv ℝ k a) atTop K)
    (hb : TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (bSeq m)) (iteratedFDeriv ℝ k b) atTop K) :
    TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (fun x => aSeq m x + bSeq m x))
      (iteratedFDeriv ℝ k (fun x => a x + b x)) atTop K := by
  have hsum : TendstoUniformlyOn
      (fun m x => iteratedFDeriv ℝ k (aSeq m) x + iteratedFDeriv ℝ k (bSeq m) x)
      (fun x => iteratedFDeriv ℝ k a x + iteratedFDeriv ℝ k b x) atTop K := ha.add hb
  refine tendstoUniformlyOn_congr_eventually ?_ ?_ hsum
  · filter_upwards [ha_smooth, hb_smooth] with m ham hbm x hx
    exact (iteratedFDeriv_add_apply (ham x hx) (hbm x hx)).symm
  · intro x hx
    exact (iteratedFDeriv_add_apply (ha0 x hx) (hb0 x hx)).symm

private lemma tendstoUniformlyOn_iteratedFDeriv_bilin :
    ∀ (k : ℕ) {E F₁ F₂ G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      (B : F₁ →L[ℝ] F₂ →L[ℝ] G)
      {aSeq : ℕ → E → F₁} {a : E → F₁} {bSeq : ℕ → E → F₂} {b : E → F₂}
      {K : Set E}, IsCompact K →
      (∀ᶠ m in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (aSeq m) x) →
      (∀ᶠ m in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (bSeq m) x) →
      (∀ x ∈ K, ContDiffAt ℝ ∞ a x) →
      (∀ x ∈ K, ContDiffAt ℝ ∞ b x) →
      (∀ j ≤ k, TendstoUniformlyOn (fun m => iteratedFDeriv ℝ j (aSeq m))
        (iteratedFDeriv ℝ j a) atTop K) →
      (∀ j ≤ k, TendstoUniformlyOn (fun m => iteratedFDeriv ℝ j (bSeq m))
        (iteratedFDeriv ℝ j b) atTop K) →
      TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (fun x => B (aSeq m x) (bSeq m x)))
        (iteratedFDeriv ℝ k (fun x => B (a x) (b x))) atTop K
  | 0, E, F₁, F₂, G, _, _, _, _, _, _, _, _, B, aSeq, a, bSeq, b, K, hK,
      _, _, ha0, hb0, ha, hb => by
      rw [tendstoUniformlyOn_zero_iff]
      exact tendstoUniformlyOn_bilin_zero B hK
        (fun x hx => (ha0 x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hb0 x hx).continuousAt.continuousWithinAt)
        (tendstoUniformlyOn_zero_iff.mp (ha 0 le_rfl))
        (tendstoUniformlyOn_zero_iff.mp (hb 0 le_rfl))
  | k + 1, E, F₁, F₂, G, _, _, _, _, _, _, _, _, B, aSeq, a, bSeq, b, K, hK,
      ha_sm, hb_sm, ha0, hb0, ha, hb => by
      rw [tendstoUniformlyOn_succ_iff]
      have hfa_sm : ∀ᶠ m in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ (aSeq m)) x := by
        filter_upwards [ha_sm] with m hm x hx
        exact (hm x hx).fderiv_right (m := ∞) (by simp)
      have hfb_sm : ∀ᶠ m in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ (bSeq m)) x := by
        filter_upwards [hb_sm] with m hm x hx
        exact (hm x hx).fderiv_right (m := ∞) (by simp)
      have hfa0 : ∀ x ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ a) x := fun x hx =>
        (ha0 x hx).fderiv_right (m := ∞) (by simp)
      have hfb0 : ∀ x ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ b) x := fun x hx =>
        (hb0 x hx).fderiv_right (m := ∞) (by simp)
      have hfa_conv : ∀ j ≤ k, TendstoUniformlyOn (fun m => iteratedFDeriv ℝ j (fderiv ℝ (aSeq m)))
          (iteratedFDeriv ℝ j (fderiv ℝ a)) atTop K := fun j hj =>
        tendstoUniformlyOn_succ_iff.mp (ha (j + 1) (Nat.add_le_add_right hj 1))
      have hfb_conv : ∀ j ≤ k, TendstoUniformlyOn (fun m => iteratedFDeriv ℝ j (fderiv ℝ (bSeq m)))
          (iteratedFDeriv ℝ j (fderiv ℝ b)) atTop K := fun j hj =>
        tendstoUniformlyOn_succ_iff.mp (hb (j + 1) (Nat.add_le_add_right hj 1))
      have hterm1 := tendstoUniformlyOn_iteratedFDeriv_bilin k (B.precompR E) hK
        ha_sm hfb_sm ha0 hfb0
        (fun j hj => ha j (hj.trans (Nat.le_succ k))) hfb_conv
      have hterm2 := tendstoUniformlyOn_iteratedFDeriv_bilin k (B.precompL E) hK
        hfa_sm hb_sm hfa0 hb0
        hfa_conv (fun j hj => hb j (hj.trans (Nat.le_succ k)))
      have hprod1_sm : ∀ᶠ m in atTop, ∀ x ∈ K,
          ContDiffAt ℝ k (fun y => B.precompR E (aSeq m y) (fderiv ℝ (bSeq m) y)) x := by
        filter_upwards [ha_sm, hfb_sm] with m ham hbm x hx
        exact ((B.precompR E).isBoundedBilinearMap.contDiff.contDiffAt.comp x
          ((ham x hx).prodMk (hbm x hx))).of_le (contDiffAt_le_infty k)
      have hprod2_sm : ∀ᶠ m in atTop, ∀ x ∈ K,
          ContDiffAt ℝ k (fun y => B.precompL E (fderiv ℝ (aSeq m) y) (bSeq m y)) x := by
        filter_upwards [hfa_sm, hb_sm] with m ham hbm x hx
        exact ((B.precompL E).isBoundedBilinearMap.contDiff.contDiffAt.comp x
          ((ham x hx).prodMk (hbm x hx))).of_le (contDiffAt_le_infty k)
      have hprod1_0 : ∀ x ∈ K,
          ContDiffAt ℝ k (fun y => B.precompR E (a y) (fderiv ℝ b y)) x := fun x hx =>
        ((B.precompR E).isBoundedBilinearMap.contDiff.contDiffAt.comp x
          ((ha0 x hx).prodMk (hfb0 x hx))).of_le (contDiffAt_le_infty k)
      have hprod2_0 : ∀ x ∈ K,
          ContDiffAt ℝ k (fun y => B.precompL E (fderiv ℝ a y) (b y)) x := fun x hx =>
        ((B.precompL E).isBoundedBilinearMap.contDiff.contDiffAt.comp x
          ((hfa0 x hx).prodMk (hb0 x hx))).of_le (contDiffAt_le_infty k)
      have hadd := tendstoUniformlyOn_iteratedFDeriv_add
        hprod1_sm hprod2_sm hprod1_0 hprod2_0 hterm1 hterm2
      refine tendstoUniformlyOn_congr_eventually ?_ ?_ hadd
      · filter_upwards [ha_sm, hb_sm] with m ham hbm x hx
        have hev : fderiv ℝ (fun y => B (aSeq m y) (bSeq m y)) =ᶠ[𝓝 x]
            fun y => B.precompR E (aSeq m y) (fderiv ℝ (bSeq m) y) +
              B.precompL E (fderiv ℝ (aSeq m) y) (bSeq m y) := by
          filter_upwards [eventually_differentiableAt_of_contDiffAt_infty (ham x hx),
              eventually_differentiableAt_of_contDiffAt_infty (hbm x hx)]
            with y hay hby
          exact B.fderiv_of_bilinear hay hby
        exact (hev.iteratedFDeriv ℝ k).eq_of_nhds.symm
      · intro x hx
        have hev : fderiv ℝ (fun y => B (a y) (b y)) =ᶠ[𝓝 x]
            fun y => B.precompR E (a y) (fderiv ℝ b y) +
              B.precompL E (fderiv ℝ a y) (b y) := by
          filter_upwards [eventually_differentiableAt_of_contDiffAt_infty (ha0 x hx),
              eventually_differentiableAt_of_contDiffAt_infty (hb0 x hx)]
            with y hay hby
          exact B.fderiv_of_bilinear hay hby
        exact (hev.iteratedFDeriv ℝ k).eq_of_nhds.symm

private lemma tendstoUniformlyOn_comp_left_zero {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [LocallyCompactSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : F → G} {V : Set F} (hV : IsOpen V) (hΦ : ContinuousOn Φ V)
    {uSeq : ℕ → E → F} {u : E → F} {K : Set E} (hK : IsCompact K)
    (hu_cont : ContinuousOn u K) (hu_maps : MapsTo u K V)
    (hu_conv : TendstoUniformlyOn uSeq u atTop K) :
    TendstoUniformlyOn (fun m => Φ ∘ uSeq m) (Φ ∘ u) atTop K := by
  have huK : IsCompact (u '' K) := hK.image_of_continuousOn hu_cont
  have huKV : u '' K ⊆ V := hu_maps.image_subset
  obtain ⟨δ₁, hδ₁, hL1⟩ := huK.exists_isCompact_cthickening
  obtain ⟨δ₂, hδ₂, hL2⟩ := huK.exists_cthickening_subset_open hV huKV
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
  have hL_sub1 : Metric.cthickening δ (u '' K) ⊆ Metric.cthickening δ₁ (u '' K) :=
    Metric.cthickening_mono (min_le_left _ _) _
  have hL_sub2 : Metric.cthickening δ (u '' K) ⊆ V :=
    (Metric.cthickening_mono (min_le_right _ _) _).trans hL2
  have hL_comp : IsCompact (Metric.cthickening δ (u '' K)) :=
    hL1.of_isClosed_subset Metric.isClosed_cthickening hL_sub1
  have hΦ_uc : UniformContinuousOn Φ (Metric.cthickening δ (u '' K)) :=
    hL_comp.uniformContinuousOn_of_continuous (hΦ.mono hL_sub2)
  rw [Metric.uniformContinuousOn_iff] at hΦ_uc
  rw [Metric.tendstoUniformlyOn_iff] at hu_conv ⊢
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := hΦ_uc ε hε
  let ρ : ℝ := min δ η
  have hρ_pos : 0 < ρ := lt_min hδ_pos hη_pos
  filter_upwards [hu_conv ρ hρ_pos] with m hm x hx
  have hd : dist (u x) (uSeq m x) < ρ := hm x hx
  have hux_mem : u x ∈ Metric.cthickening δ (u '' K) :=
    Metric.self_subset_cthickening (u '' K) ⟨x, hx, rfl⟩
  have hum_mem : uSeq m x ∈ Metric.cthickening δ (u '' K) :=
    Metric.thickening_subset_cthickening δ (u '' K) <|
      Metric.ball_subset_thickening (E := u '' K) (x := u x) ⟨x, hx, rfl⟩ δ <| by
        rw [Metric.mem_ball, dist_comm]
        exact lt_of_lt_of_le hd (min_le_left _ _)
  exact hη (u x) hux_mem (uSeq m x) hum_mem (lt_of_lt_of_le hd (min_le_right _ _))

private lemma tendstoUniformlyOn_iteratedFDeriv_comp_left :
    ∀ (k : ℕ) {E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [LocallyCompactSpace F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {Φ : F → G} {V : Set F}, IsOpen V → ContDiffOn ℝ ∞ Φ V →
      {uSeq : ℕ → E → F} → {u : E → F} → {K : Set E} → IsCompact K →
      (∀ᶠ m in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (uSeq m) x) →
      (∀ x ∈ K, ContDiffAt ℝ ∞ u x) →
      MapsTo u K V →
      (∀ᶠ m in atTop, MapsTo (uSeq m) K V) →
      (∀ j ≤ k, TendstoUniformlyOn (fun m => iteratedFDeriv ℝ j (uSeq m))
        (iteratedFDeriv ℝ j u) atTop K) →
      TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (Φ ∘ uSeq m))
        (iteratedFDeriv ℝ k (Φ ∘ u)) atTop K
  | 0, E, F, G, _, _, _, _, _, _, _, Φ, V, hV, hΦ, uSeq, u, K, hK,
      _, hu0, hu_maps, _, hu_conv => by
      rw [tendstoUniformlyOn_zero_iff]
      exact tendstoUniformlyOn_comp_left_zero hV hΦ.continuousOn hK
        (fun x hx => (hu0 x hx).continuousAt.continuousWithinAt) hu_maps
        (tendstoUniformlyOn_zero_iff.mp (hu_conv 0 le_rfl))
  | k + 1, E, F, G, _, _, _, _, _, _, _, Φ, V, hV, hΦ, uSeq, u, K, hK,
      hu_sm, hu0, hu_maps, hum_maps, hu_conv => by
      rw [tendstoUniformlyOn_succ_iff]
      have hDΦ : ContDiffOn ℝ ∞ (fderiv ℝ Φ) V := fun y hy =>
        ((hΦ y hy).contDiffAt (hV.mem_nhds hy)).fderiv_right (m := ∞) (by simp)
          |>.contDiffWithinAt
      have hcomp_conv : ∀ j ≤ k,
          TendstoUniformlyOn (fun m => iteratedFDeriv ℝ j ((fderiv ℝ Φ) ∘ uSeq m))
            (iteratedFDeriv ℝ j ((fderiv ℝ Φ) ∘ u)) atTop K := fun j hj =>
        tendstoUniformlyOn_iteratedFDeriv_comp_left j hV hDΦ hK hu_sm hu0 hu_maps hum_maps
          (fun l hl => hu_conv l (hl.trans (hj.trans (Nat.le_succ k))))
      have hfu_conv : ∀ j ≤ k,
          TendstoUniformlyOn (fun m => iteratedFDeriv ℝ j (fderiv ℝ (uSeq m)))
            (iteratedFDeriv ℝ j (fderiv ℝ u)) atTop K := fun j hj =>
        tendstoUniformlyOn_succ_iff.mp (hu_conv (j + 1) (Nat.add_le_add_right hj 1))
      have hcomp_sm : ∀ᶠ m in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ ((fderiv ℝ Φ) ∘ uSeq m) x := by
        filter_upwards [hu_sm, hum_maps] with m hm hmaps x hx
        exact ((hDΦ (uSeq m x) (hmaps hx)).contDiffAt (hV.mem_nhds (hmaps hx))).comp x (hm x hx)
      have hcomp0 : ∀ x ∈ K, ContDiffAt ℝ ∞ ((fderiv ℝ Φ) ∘ u) x := fun x hx =>
        ((hDΦ (u x) (hu_maps hx)).contDiffAt (hV.mem_nhds (hu_maps hx))).comp x (hu0 x hx)
      have hfu_sm : ∀ᶠ m in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ (uSeq m)) x := by
        filter_upwards [hu_sm] with m hm x hx
        exact (hm x hx).fderiv_right (m := ∞) (by simp)
      have hfu0 : ∀ x ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ u) x := fun x hx =>
        (hu0 x hx).fderiv_right (m := ∞) (by simp)
      have hbil := tendstoUniformlyOn_iteratedFDeriv_bilin k
        (ContinuousLinearMap.compL ℝ E F G) hK hcomp_sm hfu_sm hcomp0 hfu0 hcomp_conv hfu_conv
      refine tendstoUniformlyOn_congr_eventually ?_ ?_ hbil
      · filter_upwards [hu_sm, hum_maps] with m hm hmaps x hx
        have hev_V : ∀ᶠ y in 𝓝 x, uSeq m y ∈ V :=
          (hm x hx).continuousAt.eventually (hV.mem_nhds (hmaps hx))
        have hev : fderiv ℝ (Φ ∘ uSeq m) =ᶠ[𝓝 x]
            fun y => (fderiv ℝ Φ (uSeq m y)).comp (fderiv ℝ (uSeq m) y) := by
          filter_upwards [eventually_differentiableAt_of_contDiffAt_infty (hm x hx), hev_V]
            with y hy hyV
          exact fderiv_comp y
            (((hΦ (uSeq m y) hyV).contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp)) hy
        exact (hev.iteratedFDeriv ℝ k).eq_of_nhds.symm
      · intro x hx
        have hev_V : ∀ᶠ y in 𝓝 x, u y ∈ V :=
          (hu0 x hx).continuousAt.eventually (hV.mem_nhds (hu_maps hx))
        have hev : fderiv ℝ (Φ ∘ u) =ᶠ[𝓝 x]
            fun y => (fderiv ℝ Φ (u y)).comp (fderiv ℝ u y) := by
          filter_upwards [eventually_differentiableAt_of_contDiffAt_infty (hu0 x hx), hev_V]
            with y hy hyV
          exact fderiv_comp y
            (((hΦ (u y) hyV).contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp)) hy
        exact (hev.iteratedFDeriv ℝ k).eq_of_nhds.symm

private lemma tendstoUniformlyOn_iteratedFDeriv_comp_right :
    ∀ (k : ℕ) {E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {α : E → F} {K : Set E}, IsCompact K →
      (∀ x ∈ K, ContDiffAt ℝ ∞ α x) →
      {vSeq : ℕ → F → G} → {v : F → G} →
      (∀ᶠ m in atTop, ∀ y ∈ α '' K, ContDiffAt ℝ ∞ (vSeq m) y) →
      (∀ y ∈ α '' K, ContDiffAt ℝ ∞ v y) →
      (∀ j ≤ k, TendstoUniformlyOn (fun m => iteratedFDeriv ℝ j (vSeq m))
        (iteratedFDeriv ℝ j v) atTop (α '' K)) →
      TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (vSeq m ∘ α))
        (iteratedFDeriv ℝ k (v ∘ α)) atTop K
  | 0, E, F, G, _, _, _, _, _, _, α, K, _, _, vSeq, v, _, _, hv_conv => by
      rw [tendstoUniformlyOn_zero_iff]
      have h0 := tendstoUniformlyOn_zero_iff.mp (hv_conv 0 le_rfl)
      exact (h0.comp α).mono (mapsTo_image α K)
  | k + 1, E, F, G, _, _, _, _, _, _, α, K, hK, hα, vSeq, v, hv_sm, hv0, hv_conv => by
      rw [tendstoUniformlyOn_succ_iff]
      have hfv_sm : ∀ᶠ m in atTop, ∀ y ∈ α '' K, ContDiffAt ℝ ∞ (fderiv ℝ (vSeq m)) y := by
        filter_upwards [hv_sm] with m hm y hy
        exact (hm y hy).fderiv_right (m := ∞) (by simp)
      have hfv0 : ∀ y ∈ α '' K, ContDiffAt ℝ ∞ (fderiv ℝ v) y := fun y hy =>
        (hv0 y hy).fderiv_right (m := ∞) (by simp)
      have hfv_conv : ∀ j ≤ k,
          TendstoUniformlyOn (fun m => iteratedFDeriv ℝ j (fderiv ℝ (vSeq m)))
            (iteratedFDeriv ℝ j (fderiv ℝ v)) atTop (α '' K) := fun j hj =>
        tendstoUniformlyOn_succ_iff.mp (hv_conv (j + 1) (Nat.add_le_add_right hj 1))
      have hcomp_conv : ∀ j ≤ k,
          TendstoUniformlyOn (fun m => iteratedFDeriv ℝ j ((fderiv ℝ (vSeq m)) ∘ α))
            (iteratedFDeriv ℝ j ((fderiv ℝ v) ∘ α)) atTop K := fun j hj =>
        tendstoUniformlyOn_iteratedFDeriv_comp_right j hK hα hfv_sm hfv0
          (fun l hl => hfv_conv l (hl.trans hj))
      have hcomp_sm : ∀ᶠ m in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ ((fderiv ℝ (vSeq m)) ∘ α) x := by
        filter_upwards [hfv_sm] with m hm x hx
        exact (hm (α x) ⟨x, hx, rfl⟩).comp x (hα x hx)
      have hcomp0 : ∀ x ∈ K, ContDiffAt ℝ ∞ ((fderiv ℝ v) ∘ α) x := fun x hx =>
        (hfv0 (α x) ⟨x, hx, rfl⟩).comp x (hα x hx)
      have hfα0 : ∀ x ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ α) x := fun x hx =>
        (hα x hx).fderiv_right (m := ∞) (by simp)
      have hfα_sm : ∀ᶠ _ : ℕ in atTop, ∀ x ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ α) x :=
        Eventually.of_forall fun _ => hfα0
      have hfα_conv : ∀ j ≤ k,
          TendstoUniformlyOn (fun _ : ℕ => iteratedFDeriv ℝ j (fderiv ℝ α))
            (iteratedFDeriv ℝ j (fderiv ℝ α)) atTop K := fun j _ =>
        tendstoUniformlyOn_const_seq _ K
      have hbil := tendstoUniformlyOn_iteratedFDeriv_bilin k
        (ContinuousLinearMap.compL ℝ E F G) hK hcomp_sm hfα_sm hcomp0 hfα0 hcomp_conv hfα_conv
      refine tendstoUniformlyOn_congr_eventually ?_ ?_ hbil
      · filter_upwards [hv_sm] with m hm x hx
        have hev_v : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (vSeq m) (α z) :=
          (hα x hx).continuousAt.eventually
            (eventually_differentiableAt_of_contDiffAt_infty (hm (α x) ⟨x, hx, rfl⟩))
        have hev : fderiv ℝ (vSeq m ∘ α) =ᶠ[𝓝 x]
            fun z => (fderiv ℝ (vSeq m) (α z)).comp (fderiv ℝ α z) := by
          filter_upwards [hev_v, eventually_differentiableAt_of_contDiffAt_infty (hα x hx)]
            with z hzv hzα
          exact fderiv_comp z hzv hzα
        exact (hev.iteratedFDeriv ℝ k).eq_of_nhds.symm
      · intro x hx
        have hev_v : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ v (α z) :=
          (hα x hx).continuousAt.eventually
            (eventually_differentiableAt_of_contDiffAt_infty (hv0 (α x) ⟨x, hx, rfl⟩))
        have hev : fderiv ℝ (v ∘ α) =ᶠ[𝓝 x]
            fun z => (fderiv ℝ v (α z)).comp (fderiv ℝ α z) := by
          filter_upwards [hev_v, eventually_differentiableAt_of_contDiffAt_infty (hα x hx)]
            with z hzv hzα
          exact fderiv_comp z hzv hzα
        exact (hev.iteratedFDeriv ℝ k).eq_of_nhds.symm

/-- Helper: chart representation of a smooth manifold map is `ContDiffOn ℝ ∞` on the pullback
of the target chart source. -/
private lemma contDiffOn_chart_comp {n : ℕ}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (Coordinates n) N] [IsManifold (𝓡 n) ∞ N]
    {f : M → N} (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) (p : M) (q : N) :
    ContDiffOn ℝ ∞ ((chartAt (Coordinates n) q) ∘ f ∘ (chartAt (Coordinates n) p).symm)
      ((chartAt (Coordinates n) p).target ∩
        (chartAt (Coordinates n) p).symm ⁻¹' (f ⁻¹' (chartAt (Coordinates n) q).source)) := by
  intro z hz
  have hpt : ContMDiffAt (𝓡 n) (𝓡 n) ∞
      ((chartAt (Coordinates n) q) ∘ f ∘ (chartAt (Coordinates n) p).symm) z := by
    have hsymm : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (Coordinates n) p).symm z :=
      (contMDiffOn_chart_symm (I := 𝓡 n) (x := p)).contMDiffAt
        ((chartAt (Coordinates n) p).open_target.mem_nhds hz.1)
    have hfq : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (Coordinates n) q)
        (f ((chartAt (Coordinates n) p).symm z)) :=
      (contMDiffOn_chart (I := 𝓡 n) (x := q)).contMDiffAt
        ((chartAt (Coordinates n) q).open_source.mem_nhds hz.2)
    exact (hfq.comp _ (hf _)).comp z hsymm
  exact (contMDiffAt_iff_contDiffAt.mp hpt).contDiffWithinAt

/-- Helper: `MapsConvergeSmoothly` is invariant under post-composition by a smooth diffeomorphism
`F₀`, when each `hSeq m` and `h` are smooth. -/
private lemma mapsConvergeSmoothly_postcomp {n : ℕ}
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    {hSeq : ℕ → M → M} {h : M → M}
    (hhSeq : ∀ m, ContMDiff (𝓡 n) (𝓡 n) ∞ (hSeq m))
    (hh : ContMDiff (𝓡 n) (𝓡 n) ∞ h)
    (F₀ : SmoothDiffeomorphism n M)
    (hconv : MapsConvergeSmoothly (n := n) hSeq h) :
    MapsConvergeSmoothly (n := n) (fun m x => F₀ (hSeq m x)) (fun x => F₀ (h x)) := by
  dsimp only [MapsConvergeSmoothly]
  intro p q K hK hKsub hmaps
  set χ := chartAt (Coordinates n) p
  set ψ := chartAt (Coordinates n) q
  -- Cover compact K by finitely many compact balls K_z on which h(χ⁻¹(K_z)) lies in a single
  -- chart at h(χ⁻¹ z) and F₀(h(χ⁻¹(K_z))) lies in ψ.source.
  have hloc : ∀ z : Coordinates n, ∃ (r : ℝ), 0 < r ∧
      (z ∈ K →
        Metric.closedBall z r ⊆ χ.target ∧
        MapsTo (h ∘ χ.symm) (Metric.closedBall z r)
          (chartAt (Coordinates n) (h (χ.symm z))).source ∧
        MapsTo (F₀ ∘ h ∘ χ.symm) (Metric.closedBall z r) ψ.source) := by
    intro z
    by_cases hz : z ∈ K
    · set y := h (χ.symm z)
      set φ := chartAt (Coordinates n) y
      have hopen : IsOpen (χ.target ∩ χ.symm ⁻¹' (h ⁻¹' (φ.source ∩ F₀ ⁻¹' ψ.source))) := by
        have h_inner : IsOpen (φ.source ∩ F₀ ⁻¹' ψ.source) :=
          φ.open_source.inter (ψ.open_source.preimage F₀.continuous)
        have h_pre : IsOpen (h ⁻¹' (φ.source ∩ F₀ ⁻¹' ψ.source)) :=
          h_inner.preimage hh.continuous
        exact χ.isOpen_inter_preimage_symm h_pre
      have hz_in : z ∈ χ.target ∩ χ.symm ⁻¹' (h ⁻¹' (φ.source ∩ F₀ ⁻¹' ψ.source)) :=
        ⟨hKsub hz, mem_chart_source _ y, hmaps hz⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hz_in
      refine ⟨r / 2, half_pos hr, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro w hw
        exact (hball (Metric.closedBall_subset_ball (half_lt_self hr) hw)).1
      · intro w hw
        exact (hball (Metric.closedBall_subset_ball (half_lt_self hr) hw)).2.1
      · intro w hw
        exact (hball (Metric.closedBall_subset_ball (half_lt_self hr) hw)).2.2
    · exact ⟨1, one_pos, fun h' => (hz h').elim⟩
  choose r hr_pos hr_spec using hloc
  have hcover : K ⊆ ⋃ z ∈ K, Metric.ball z (r z) := fun z hz =>
    mem_biUnion hz (Metric.mem_ball_self (hr_pos z))
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun z _ => Metric.isOpen_ball) hcover
  let sf : Finset (Coordinates n) := hs_fin.toFinset
  have hsf_mem : ∀ z, z ∈ sf ↔ z ∈ s := fun z => hs_fin.mem_toFinset
  -- On each compact piece K_z := K ∩ closedBall z (r z), deduce both eventual MapsTo and C^k conv.
  have hpiece : ∀ z ∈ sf,
      let Kz := K ∩ Metric.closedBall z (r z)
      (∀ᶠ m in atTop, MapsTo ((fun x => F₀ (hSeq m x)) ∘ χ.symm) Kz ψ.source) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun m => iteratedFDeriv ℝ k (ψ ∘ (fun x => F₀ (hSeq m x)) ∘ χ.symm))
        (iteratedFDeriv ℝ k (ψ ∘ (fun x => F₀ (h x)) ∘ χ.symm)) atTop Kz := by
    intro z hz
    have hzK : z ∈ K := hsK ((hsf_mem z).mp hz)
    obtain ⟨hr_tgt, hr_φ, hr_ψ⟩ := hr_spec z hzK
    set Kz := K ∩ Metric.closedBall z (r z)
    have hKz_comp : IsCompact Kz := (isCompact_closedBall z _).inter_left hK.isClosed
    have hKz_sub : Kz ⊆ χ.target := fun w hw => hr_tgt hw.2
    set y := h (χ.symm z)
    set φ := chartAt (Coordinates n) y
    have hKz_φ : MapsTo (h ∘ χ.symm) Kz φ.source := fun w hw => hr_φ hw.2
    obtain ⟨hm_φ, hm_conv⟩ := hconv p y Kz hKz_comp hKz_sub hKz_φ
    set V : Set (Coordinates n) := φ.target ∩ φ.symm ⁻¹' (F₀ ⁻¹' ψ.source)
    have hV_open : IsOpen V := φ.isOpen_inter_preimage_symm (ψ.open_source.preimage F₀.continuous)
    have hu_maps : MapsTo (φ ∘ h ∘ χ.symm) Kz V := by
      intro w hw
      have h1 : h (χ.symm w) ∈ φ.source := hKz_φ hw
      have h2 : F₀ (h (χ.symm w)) ∈ ψ.source := hr_ψ hw.2
      refine ⟨φ.map_source h1, ?_⟩
      change F₀ (φ.symm (φ (h (χ.symm w)))) ∈ ψ.source
      rwa [φ.left_inv h1]
    have hu_cont : ContinuousOn (φ ∘ h ∘ χ.symm) Kz :=
      (contDiffOn_chart_comp hh p y).continuousOn.mono fun w hw => ⟨hKz_sub hw, hKz_φ hw⟩
    have hu0 : TendstoUniformlyOn (fun m => φ ∘ hSeq m ∘ χ.symm) (φ ∘ h ∘ χ.symm) atTop Kz :=
      tendstoUniformlyOn_zero_iff.mp (hm_conv 0)
    -- Eventual landing in V follows from uniform C^0 convergence into open V.
    have hum_V : ∀ᶠ m in atTop, MapsTo (φ ∘ hSeq m ∘ χ.symm) Kz V := by
      have huK_comp : IsCompact ((φ ∘ h ∘ χ.symm) '' Kz) :=
        hKz_comp.image_of_continuousOn hu_cont
      obtain ⟨δ, hδ, hthick⟩ := huK_comp.exists_thickening_subset_open hV_open hu_maps.image_subset
      rw [Metric.tendstoUniformlyOn_iff] at hu0
      filter_upwards [hu0 δ hδ] with m hm w hw
      exact hthick <| Metric.ball_subset_thickening (E := (φ ∘ h ∘ χ.symm) '' Kz)
          (x := (φ ∘ h ∘ χ.symm) w) ⟨w, hw, rfl⟩ δ <| by
        rw [Metric.mem_ball, dist_comm]
        exact hm w hw
    have hmaps_ev : ∀ᶠ m in atTop, MapsTo ((fun x => F₀ (hSeq m x)) ∘ χ.symm) Kz ψ.source := by
      filter_upwards [hm_φ, hum_V] with m hm1 hm2 w hw
      have h1 : hSeq m (χ.symm w) ∈ φ.source := hm1 hw
      have h2 : F₀ (φ.symm (φ (hSeq m (χ.symm w)))) ∈ ψ.source := (hm2 hw).2
      rwa [φ.left_inv h1] at h2
    refine ⟨hmaps_ev, fun k => ?_⟩
    set Φ : Coordinates n → Coordinates n := ψ ∘ F₀ ∘ φ.symm
    have hΦ_sm : ContDiffOn ℝ ∞ Φ V := contDiffOn_chart_comp F₀.contMDiff y q
    have hu_sm : ∀ᶠ m in atTop, ∀ w ∈ Kz, ContDiffAt ℝ ∞ (φ ∘ hSeq m ∘ χ.symm) w := by
      filter_upwards [hm_φ] with m hm w hw
      have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' (hSeq m ⁻¹' φ.source)) :=
        χ.isOpen_inter_preimage_symm (φ.open_source.preimage (hhSeq m).continuous)
      exact ((contDiffOn_chart_comp (hhSeq m) p y) w ⟨hKz_sub hw, hm hw⟩).contDiffAt
        (hO.mem_nhds ⟨hKz_sub hw, hm hw⟩)
    have hu_sm0 : ∀ w ∈ Kz, ContDiffAt ℝ ∞ (φ ∘ h ∘ χ.symm) w := by
      intro w hw
      have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' (h ⁻¹' φ.source)) :=
        χ.isOpen_inter_preimage_symm (φ.open_source.preimage hh.continuous)
      exact ((contDiffOn_chart_comp hh p y) w ⟨hKz_sub hw, hKz_φ hw⟩).contDiffAt
        (hO.mem_nhds ⟨hKz_sub hw, hKz_φ hw⟩)
    have hcomp := tendstoUniformlyOn_iteratedFDeriv_comp_left k hV_open hΦ_sm hKz_comp
      hu_sm hu_sm0 hu_maps hum_V (fun j _ => hm_conv j)
    refine tendstoUniformlyOn_congr_eventually ?_ ?_ hcomp
    · filter_upwards [hm_φ] with m hm w hw
      have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' (hSeq m ⁻¹' φ.source)) :=
        χ.isOpen_inter_preimage_symm (φ.open_source.preimage (hhSeq m).continuous)
      have hev : (Φ ∘ (φ ∘ hSeq m ∘ χ.symm)) =ᶠ[𝓝 w]
          (ψ ∘ (fun x => F₀ (hSeq m x)) ∘ χ.symm) := by
        filter_upwards [hO.mem_nhds ⟨hKz_sub hw, hm hw⟩] with w' hw'
        simp only [Φ, Function.comp_apply, φ.left_inv hw'.2]
      exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
    · intro w hw
      have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' (h ⁻¹' φ.source)) :=
        χ.isOpen_inter_preimage_symm (φ.open_source.preimage hh.continuous)
      have hev : (Φ ∘ (φ ∘ h ∘ χ.symm)) =ᶠ[𝓝 w]
          (ψ ∘ (fun x => F₀ (h x)) ∘ χ.symm) := by
        filter_upwards [hO.mem_nhds ⟨hKz_sub hw, hKz_φ hw⟩] with w' hw'
        simp only [Φ, Function.comp_apply, φ.left_inv hw'.2]
      exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
  constructor
  · have hall : ∀ᶠ m in atTop, ∀ z ∈ sf,
        MapsTo ((fun x => F₀ (hSeq m x)) ∘ χ.symm) (K ∩ Metric.closedBall z (r z)) ψ.source :=
      (Finset.eventually_all sf).mpr fun z hz => (hpiece z hz).1
    filter_upwards [hall] with m hm w hw
    obtain ⟨z, hzs, hball⟩ := mem_iUnion₂.mp (hs_cov hw)
    exact hm z ((hsf_mem z).mpr hzs) ⟨hw, Metric.ball_subset_closedBall hball⟩
  · intro k
    have hunion : TendstoUniformlyOn
        (fun m => iteratedFDeriv ℝ k (ψ ∘ (fun x => F₀ (hSeq m x)) ∘ χ.symm))
        (iteratedFDeriv ℝ k (ψ ∘ (fun x => F₀ (h x)) ∘ χ.symm)) atTop
        (⋃ z ∈ (sf : Set (Coordinates n)), K ∩ Metric.closedBall z (r z)) :=
      tendstoUniformlyOn_finset_biUnion sf (fun z => K ∩ Metric.closedBall z (r z))
        fun z hz => (hpiece z hz).2 k
    refine hunion.mono fun w hw => ?_
    obtain ⟨z, hzs, hball⟩ := mem_iUnion₂.mp (hs_cov hw)
    exact mem_biUnion ((hsf_mem z).mpr hzs) ⟨hw, Metric.ball_subset_closedBall hball⟩

/- ============================================================================
SECTION 2: Pullback of Smooth Riemannian Metrics & Conformal Algebra
============================================================================ -/

/-- Rank-1 basis bilinear form `(v, w) ↦ v i * w j` on `Coordinates n`. -/
private def basisBilin (n : ℕ) (i j : Fin n) :
    Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)

/-- Pull back a bilinear form `B` on `Coordinates n` by a linear map `D` via its basis expansion. -/
private def pullbackBilin {n : ℕ}
    (B : Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
    (D : Coordinates n →L[ℝ] Coordinates n) :
    Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (B (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))) • basisBilin n i j

private lemma euclideanSpace_sum_single {n : ℕ} (v : Coordinates n) :
    v = ∑ i : Fin n, (v i) • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [Pi.single_apply]

private lemma pullbackBilin_apply {n : ℕ}
    (B : Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
    (D : Coordinates n →L[ℝ] Coordinates n)
    (v w : Coordinates n) :
    pullbackBilin B D v w = B (D v) (D w) := by
  have hv := euclideanSpace_sum_single v
  have hw := euclideanSpace_sum_single w
  calc
    pullbackBilin B D v w
        = ∑ i : Fin n, ∑ j : Fin n,
            B (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1)) * (v i * w j) := by
          simp [pullbackBilin, basisBilin, smul_apply, mul_comm, mul_assoc]
    _ = ∑ j : Fin n, ∑ i : Fin n,
            w j * (v i * B (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = B (D v) (D w) := by
          conv_rhs => rw [hv, hw]
          simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma hom_trivializationAt_clmAt_apply {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    {x₀ x : M}
    (hx : x ∈ (trivializationAt (Coordinates n) (TangentSpace (𝓡 n) (M := M)) x₀).baseSet)
    (L : TangentSpace (𝓡 n) x →L[ℝ] ℝ) (w : Coordinates n) :
    ((trivializationAt (Coordinates n →L[ℝ] ℝ)
      (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) x₀).continuousLinearMapAt ℝ x L) w =
      L ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n) (M := M)) x₀).symmL ℝ x w) := by
  have hx' : x ∈ (trivializationAt (Coordinates n →L[ℝ] ℝ)
      (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hx, Set.mem_univ _⟩
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx']
  change (ContinuousLinearMap.inCoordinates (Coordinates n)
    (TangentSpace (𝓡 n) (M := M)) ℝ (fun _ => ℝ) x₀ x x₀ x L) w = _
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  have htriv : (trivializationAt ℝ (fun _ : M => ℝ) x₀).continuousLinearMapAt ℝ x =
      ContinuousLinearMap.id ℝ ℝ := by
    ext
    rw [Trivialization.continuousLinearMapAt_apply,
      Trivialization.coe_linearMapAt_of_mem _ (Set.mem_univ x)]
    rfl
  rw [htriv]
  rfl

/-- Smoothness of the quadratic-form pullback `(A, D) ↦ pullbackBilin (A x) (D x)` via finite
coordinate sums (avoiding 3-deep continuous linear map spaces). -/
private lemma contMDiffAt_pullbackBilin {n : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (Coordinates n) N] [IsManifold (𝓡 n) ∞ N]
    {x₀ : N} {A : N → Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ}
    {D : N → Coordinates n →L[ℝ] Coordinates n}
    (hA : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ) ∞ A x₀)
    (hD : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coordinates n →L[ℝ] Coordinates n) ∞ D x₀) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ) ∞
      (fun x => pullbackBilin (A x) (D x)) x₀ := by
  unfold pullbackBilin
  refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ?_
  have hDi : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun x => D x (EuclideanSpace.single i 1)) x₀ :=
    hD.clm_apply contMDiffAt_const
  have hDj : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun x => D x (EuclideanSpace.single j 1)) x₀ :=
    hD.clm_apply contMDiffAt_const
  have hADi : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coordinates n →L[ℝ] ℝ) ∞
      (fun x => A x (D x (EuclideanSpace.single i 1))) x₀ :=
    hA.clm_apply hDi
  have hc : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞
      (fun x => A x (D x (EuclideanSpace.single i 1)) (D x (EuclideanSpace.single j 1))) x₀ :=
    hADi.clm_apply hDj
  exact hc.smul contMDiffAt_const

/-- Pull back a `SmoothMetric n M` along any smooth map `f : N → M` with injective differential
(covering both diffeomorphisms and open-subset inclusions). -/
private def pullbackMetric {n : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (Coordinates n) N] [IsManifold (𝓡 n) ∞ N]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (f : N → M) (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hinj : ∀ x : N, Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x))
    (g : SmoothMetric n M) : SmoothMetric n N where
  inner x := pullbackBilin (g.inner (f x)) (mfderiv (𝓡 n) (𝓡 n) f x)
  symm x v w := by
    have h1 : pullbackBilin (g.inner (f x)) (mfderiv (𝓡 n) (𝓡 n) f x) v w =
        g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) :=
      pullbackBilin_apply (g.inner (f x)) (mfderiv (𝓡 n) (𝓡 n) f x) v w
    have h2 : pullbackBilin (g.inner (f x)) (mfderiv (𝓡 n) (𝓡 n) f x) w v =
        g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x w) (mfderiv (𝓡 n) (𝓡 n) f x v) :=
      pullbackBilin_apply (g.inner (f x)) (mfderiv (𝓡 n) (𝓡 n) f x) w v
    exact h1.trans ((g.symm (f x) _ _).trans h2.symm)
  pos x v hv := by
    have h1 : pullbackBilin (g.inner (f x)) (mfderiv (𝓡 n) (𝓡 n) f x) v v =
        g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x v) :=
      pullbackBilin_apply (g.inner (f x)) (mfderiv (𝓡 n) (𝓡 n) f x) v v
    have hDv : mfderiv (𝓡 n) (𝓡 n) f x v ≠ 0 := by
      intro h0
      exact hv (hinj x (h0.trans (map_zero _).symm))
    exact h1.symm ▸ g.pos (f x) _ hDv
  isVonNBounded x := by
    let D : Coordinates n →L[ℝ] Coordinates n := mfderiv (𝓡 n) (𝓡 n) f x
    let e : Coordinates n ≃L[ℝ] Coordinates n :=
      ContinuousLinearEquiv.ofBijective D
        (LinearMap.ker_eq_bot.mpr (hinj x))
        (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (hinj x)))
    have hbd : Bornology.IsVonNBounded ℝ
        (e.symm '' {w : Coordinates n | g.inner (f x) w w < 1}) :=
      (g.isVonNBounded (f x)).image (e.symm : Coordinates n →L[ℝ] Coordinates n)
    refine hbd.subset fun v hv => ?_
    refine ⟨D v, ?_, e.symm_apply_apply (v : Coordinates n)⟩
    have hv' : pullbackBilin (g.inner (f x)) D v v < 1 := hv
    have heq : pullbackBilin (g.inner (f x)) D v v = g.inner (f x) (D v) (D v) :=
      pullbackBilin_apply (g.inner (f x)) D v v
    change g.inner (f x) (D v) (D v) < 1
    exact heq ▸ hv'
  contMDiff := by
    intro x₀
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    let g_coord : N → Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ :=
      fun x => ContinuousLinearMap.inCoordinates
        (Coordinates n) (TangentSpace (𝓡 n) (M := M))
        (Coordinates n →L[ℝ] ℝ) (fun y => TangentSpace (𝓡 n) y →L[ℝ] ℝ)
        (f x₀) (f x) (f x₀) (f x) (g.inner (f x))
    let Df_coord : N → Coordinates n →L[ℝ] Coordinates n :=
      inTangentCoordinates (𝓡 n) (𝓡 n) id f (mfderiv (𝓡 n) (𝓡 n) f) x₀
    have hg_sm : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ) ∞ g_coord x₀ := by
      have h1 := (contMDiffAt_hom_bundle (fun y : M =>
        TotalSpace.mk' (Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ) y (g.inner y))).mp
        (g.contMDiff (f x₀))
      exact h1.2.comp x₀ (hf x₀)
    have hDf_sm : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coordinates n →L[ℝ] Coordinates n) ∞ Df_coord x₀ :=
      (hf x₀).mfderiv_const (by simp)
    have hstep2 := contMDiffAt_pullbackBilin hg_sm hDf_sm
    refine hstep2.congr_of_eventuallyEq ?_
    have hN : ∀ᶠ x in 𝓝 x₀, x ∈ (trivializationAt (Coordinates n)
        (TangentSpace (𝓡 n) (M := N)) x₀).baseSet :=
      (trivializationAt (Coordinates n) (TangentSpace (𝓡 n) (M := N)) x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x₀)
    have hM : ∀ᶠ x in 𝓝 x₀, f x ∈ (trivializationAt (Coordinates n)
        (TangentSpace (𝓡 n) (M := M)) (f x₀)).baseSet :=
      (hf x₀).continuousAt.eventually
        ((trivializationAt (Coordinates n) (TangentSpace (𝓡 n) (M := M)) (f x₀)).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt' (f x₀)))
    filter_upwards [hN, hM] with x hxN hxM
    ext v w
    let eN := trivializationAt (Coordinates n) (TangentSpace (𝓡 n) (M := N)) x₀
    let eM := trivializationAt (Coordinates n) (TangentSpace (𝓡 n) (M := M)) (f x₀)
    have hLHS :
        (ContinuousLinearMap.inCoordinates (Coordinates n) (TangentSpace (𝓡 n) (M := N))
          (Coordinates n →L[ℝ] ℝ) (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ)
          x₀ x x₀ x (pullbackBilin (g.inner (f x)) (mfderiv (𝓡 n) (𝓡 n) f x))) v w =
        g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x (eN.symmL ℝ x v))
          (mfderiv (𝓡 n) (𝓡 n) f x (eN.symmL ℝ x w)) := by
      have h1 := hom_trivializationAt_clmAt_apply hxN
        (pullbackBilin (g.inner (f x)) (mfderiv (𝓡 n) (𝓡 n) f x) (eN.symmL ℝ x v)) w
      exact h1.trans (pullbackBilin_apply (g.inner (f x)) (mfderiv (𝓡 n) (𝓡 n) f x)
        (eN.symmL ℝ x v) (eN.symmL ℝ x w))
    have hRHS :
        pullbackBilin (g_coord x) (Df_coord x) v w =
        g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x (eN.symmL ℝ x v))
          (mfderiv (𝓡 n) (𝓡 n) f x (eN.symmL ℝ x w)) := by
      rw [pullbackBilin_apply]
      have h1 := hom_trivializationAt_clmAt_apply hxM
        (g.inner (f x) (eM.symmL ℝ (f x) (Df_coord x v))) (Df_coord x w)
      refine h1.trans ?_
      have hv' : eM.symmL ℝ (f x) (Df_coord x v) =
          mfderiv (𝓡 n) (𝓡 n) f x (eN.symmL ℝ x v) :=
        eM.symmL_continuousLinearMapAt hxM _
      have hw' : eM.symmL ℝ (f x) (Df_coord x w) =
          mfderiv (𝓡 n) (𝓡 n) f x (eN.symmL ℝ x w) :=
        eM.symmL_continuousLinearMapAt hxM _
      rw [hv', hw']
    exact hLHS.trans hRHS.symm

private lemma pullbackMetric_inner {n : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (Coordinates n) N] [IsManifold (𝓡 n) ∞ N]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (f : N → M) (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hinj : ∀ x : N, Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x))
    (g : SmoothMetric n M) (x : N) (v w : TangentSpace (𝓡 n) x) :
    (pullbackMetric f hf hinj g).inner x v w =
      g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) :=
  pullbackBilin_apply (g.inner (f x)) (mfderiv (𝓡 n) (𝓡 n) f x) v w

private lemma diffeo_mfderiv_injective {n : ℕ}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (Coordinates n) N] [IsManifold (𝓡 n) ∞ N]
    (F : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (x : M) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) F x) := by
  intro v w hvw
  have hcomp : (mfderiv (𝓡 n) (𝓡 n) F.symm (F x)).comp (mfderiv (𝓡 n) (𝓡 n) F x) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x) := by
    rw [← mfderiv_comp x (F.symm.mdifferentiable (by simp) (F x)) (F.mdifferentiable (by simp) x)]
    have hid : (F.symm ∘ F) = id := by ext y; exact F.left_inv y
    rw [hid, mfderiv_id]
  have h1 := congrArg (mfderiv (𝓡 n) (𝓡 n) F.symm (F x)) hvw
  have hv := congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x => L v) hcomp
  have hw := congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x => L w) hcomp
  simpa using hv.symm.trans (h1.trans hw)

private def pullbackMetricDiffeo {n : ℕ}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (Coordinates n) N] [IsManifold (𝓡 n) ∞ N]
    (F : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (g : SmoothMetric n N) : SmoothMetric n M :=
  pullbackMetric F F.contMDiff (diffeo_mfderiv_injective F) g

private lemma isRescaledPullback_refl_one {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric n M) :
    IsRescaledPullback g g (Diffeomorph.refl (𝓡 n) M ∞) (fun _ => 1) := by
  intro x v w
  change g.inner x v w = 1 ^ 2 * g.inner x (mfderiv (𝓡 n) (𝓡 n) id x v) (mfderiv (𝓡 n) (𝓡 n) id x w)
  rw [mfderiv_id]
  simp

private lemma isConformalSelfMap_refl {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric n M) :
    IsConformalSelfMap g (Diffeomorph.refl (𝓡 n) M ∞) :=
  ⟨fun _ => 1, fun _ => one_pos, isRescaledPullback_refl_one g⟩

private lemma isRescaledPullback_trans {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    {g₁ g₂ g₃ : SmoothMetric n M} {F₁ F₂ : SmoothDiffeomorphism n M} {u₁ u₂ : M → ℝ}
    (h₁ : IsRescaledPullback g₂ g₁ F₁ u₁) (h₂ : IsRescaledPullback g₃ g₂ F₂ u₂) :
    IsRescaledPullback g₃ g₁ (F₁.trans F₂) (fun x => u₁ x * u₂ (F₁ x)) := by
  intro x v w
  have hcomp : (mfderiv (𝓡 n) (𝓡 n) (F₁.trans F₂) x : Coordinates n →L[ℝ] Coordinates n) =
      (mfderiv (𝓡 n) (𝓡 n) F₂ (F₁ x)).comp (mfderiv (𝓡 n) (𝓡 n) F₁ x) :=
    mfderiv_comp x (F₂.mdifferentiable (by simp) (F₁ x)) (F₁.mdifferentiable (by simp) x)
  have hdv : (mfderiv (𝓡 n) (𝓡 n) (F₁.trans F₂) x v : Coordinates n) =
      mfderiv (𝓡 n) (𝓡 n) F₂ (F₁ x) (mfderiv (𝓡 n) (𝓡 n) F₁ x v) :=
    congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) hcomp
  have hdw : (mfderiv (𝓡 n) (𝓡 n) (F₁.trans F₂) x w : Coordinates n) =
      mfderiv (𝓡 n) (𝓡 n) F₂ (F₁ x) (mfderiv (𝓡 n) (𝓡 n) F₁ x w) :=
    congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L w) hcomp
  have h1 : g₁.inner x v w =
      u₁ x ^ 2 * g₂.inner (F₁ x) (mfderiv (𝓡 n) (𝓡 n) F₁ x v) (mfderiv (𝓡 n) (𝓡 n) F₁ x w) :=
    h₁ x v w
  have h2 : g₂.inner (F₁ x) (mfderiv (𝓡 n) (𝓡 n) F₁ x v) (mfderiv (𝓡 n) (𝓡 n) F₁ x w) =
      u₂ (F₁ x) ^ 2 * g₃.inner (F₂ (F₁ x))
        (mfderiv (𝓡 n) (𝓡 n) F₂ (F₁ x) (mfderiv (𝓡 n) (𝓡 n) F₁ x v))
        (mfderiv (𝓡 n) (𝓡 n) F₂ (F₁ x) (mfderiv (𝓡 n) (𝓡 n) F₁ x w)) :=
    h₂ (F₁ x) (mfderiv (𝓡 n) (𝓡 n) F₁ x v) (mfderiv (𝓡 n) (𝓡 n) F₁ x w)
  have hcast : ∀ (u₁' u₂' : Coordinates n),
      u₁' = mfderiv (𝓡 n) (𝓡 n) F₂ (F₁ x) (mfderiv (𝓡 n) (𝓡 n) F₁ x v) →
      u₂' = mfderiv (𝓡 n) (𝓡 n) F₂ (F₁ x) (mfderiv (𝓡 n) (𝓡 n) F₁ x w) →
      g₃.inner ((F₁.trans F₂) x) u₁' u₂' =
        g₃.inner (F₂ (F₁ x))
          (mfderiv (𝓡 n) (𝓡 n) F₂ (F₁ x) (mfderiv (𝓡 n) (𝓡 n) F₁ x v))
          (mfderiv (𝓡 n) (𝓡 n) F₂ (F₁ x) (mfderiv (𝓡 n) (𝓡 n) F₁ x w)) := by
    rintro _ _ rfl rfl; rfl
  change g₁.inner x v w = (u₁ x * u₂ (F₁ x)) ^ 2 *
    g₃.inner ((F₁.trans F₂) x) (mfderiv (𝓡 n) (𝓡 n) (F₁.trans F₂) x v)
      (mfderiv (𝓡 n) (𝓡 n) (F₁.trans F₂) x w)
  rw [hcast _ _ hdv hdw, h1, h2]
  ring

private lemma isRescaledPullback_symm {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    {g h : SmoothMetric n M} {F : SmoothDiffeomorphism n M} {u : M → ℝ}
    (hu : ∀ x, 0 < u x) (hF : IsRescaledPullback g h F u) :
    IsRescaledPullback h g F.symm (fun y => (u (F.symm y))⁻¹) := by
  intro y v w
  have hcomp : ((mfderiv (𝓡 n) (𝓡 n) F (F.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) F.symm y) :
      Coordinates n →L[ℝ] Coordinates n) = ContinuousLinearMap.id ℝ (Coordinates n) := by
    have h0 : (mfderiv (𝓡 n) (𝓡 n) F (F.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) F.symm y) =
        mfderiv (𝓡 n) (𝓡 n) (F ∘ F.symm) y :=
      (mfderiv_comp y (F.mdifferentiable (by simp) (F.symm y)) (F.symm.mdifferentiable (by simp) y)).symm
    have hid : (F ∘ F.symm) = id := by ext z; exact F.right_inv z
    rw [hid, mfderiv_id] at h0
    exact h0
  have hv : (mfderiv (𝓡 n) (𝓡 n) F (F.symm y) (mfderiv (𝓡 n) (𝓡 n) F.symm y v) : Coordinates n) = v :=
    congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) hcomp
  have hw : (mfderiv (𝓡 n) (𝓡 n) F (F.symm y) (mfderiv (𝓡 n) (𝓡 n) F.symm y w) : Coordinates n) = w :=
    congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L w) hcomp
  have h1 : h.inner (F.symm y) (mfderiv (𝓡 n) (𝓡 n) F.symm y v) (mfderiv (𝓡 n) (𝓡 n) F.symm y w) =
      u (F.symm y) ^ 2 * g.inner (F (F.symm y))
        (mfderiv (𝓡 n) (𝓡 n) F (F.symm y) (mfderiv (𝓡 n) (𝓡 n) F.symm y v))
        (mfderiv (𝓡 n) (𝓡 n) F (F.symm y) (mfderiv (𝓡 n) (𝓡 n) F.symm y w)) :=
    hF (F.symm y) (mfderiv (𝓡 n) (𝓡 n) F.symm y v) (mfderiv (𝓡 n) (𝓡 n) F.symm y w)
  have h1' : h.inner (F.symm y) (mfderiv (𝓡 n) (𝓡 n) F.symm y v) (mfderiv (𝓡 n) (𝓡 n) F.symm y w) =
      u (F.symm y) ^ 2 * g.inner y v w := by
    have hpt : F (F.symm y) = y := F.right_inv y
    have hinner : g.inner (F (F.symm y))
        (mfderiv (𝓡 n) (𝓡 n) F (F.symm y) (mfderiv (𝓡 n) (𝓡 n) F.symm y v))
        (mfderiv (𝓡 n) (𝓡 n) F (F.symm y) (mfderiv (𝓡 n) (𝓡 n) F.symm y w)) =
        g.inner y v w := by
      have hcast : ∀ (z : M) (hz : z = y) (a b : Coordinates n),
          a = v → b = w → g.inner z a b = g.inner y v w := by
        rintro _ rfl _ _ rfl rfl; rfl
      exact hcast _ hpt _ _ hv hw
    rwa [hinner] at h1
  have hu_ne : u (F.symm y) ≠ 0 := ne_of_gt (hu (F.symm y))
  change g.inner y v w = (u (F.symm y))⁻¹ ^ 2 *
    h.inner (F.symm y) (mfderiv (𝓡 n) (𝓡 n) F.symm y v) (mfderiv (𝓡 n) (𝓡 n) F.symm y w)
  rw [h1']
  field_simp [hu_ne]

private lemma isConformalSelfMap_of_conformal_metric {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    {g g₀ : SmoothMetric n M} {w : M → ℝ} (hw : ∀ x, 0 < w x)
    (hg₀ : IsRescaledPullback g g₀ (Diffeomorph.refl (𝓡 n) M ∞) w)
    {C : SmoothDiffeomorphism n M} (hC : IsConformalSelfMap g₀ C) :
    IsConformalSelfMap g C := by
  obtain ⟨v, hv, hCv⟩ := hC
  refine ⟨fun x => (w x)⁻¹ * (v x * w (C x)), fun x => by positivity [hw x, hv x, hw (C x)], ?_⟩
  intro x a b
  have hg₀_eq : ∀ (z : M) (u₁ u₂ : TangentSpace (𝓡 n) z),
      g₀.inner z u₁ u₂ = w z ^ 2 * g.inner z u₁ u₂ := by
    intro z u₁ u₂
    have h := hg₀ z u₁ u₂
    change g₀.inner z u₁ u₂ = w z ^ 2 *
      g.inner z (mfderiv (𝓡 n) (𝓡 n) id z u₁) (mfderiv (𝓡 n) (𝓡 n) id z u₂) at h
    rw [mfderiv_id] at h
    simpa using h
  have h1 := hCv x a b
  dsimp only at h1 ⊢
  rw [hg₀_eq x a b, hg₀_eq (C x) _ _] at h1
  have hwx : w x ≠ 0 := ne_of_gt (hw x)
  have hmul : w x ^ 2 * g.inner x a b =
      w x ^ 2 * (((w x)⁻¹ * (v x * w (C x))) ^ 2 *
        g.inner (C x) (mfderiv (𝓡 n) (𝓡 n) C x a) (mfderiv (𝓡 n) (𝓡 n) C x b)) := by
    rw [h1]
    field_simp [hwx]
  exact mul_left_cancel₀ (pow_ne_zero 2 hwx) hmul

private lemma isRescaledPullback_of_conformal_metric {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    {g g₀ h : SmoothMetric n M} {F : SmoothDiffeomorphism n M} {u w : M → ℝ}
    (hw : ∀ x, 0 < w x)
    (hg₀ : IsRescaledPullback g g₀ (Diffeomorph.refl (𝓡 n) M ∞) w)
    (hF : IsRescaledPullback g h F u) :
    IsRescaledPullback g₀ h F (fun x => u x / w (F x)) := by
  intro x v w'
  have h1 := hF x v w'
  have h2 := hg₀ (F x) (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w')
  change g₀.inner (F x) (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w') =
    w (F x) ^ 2 * g.inner (F x) (mfderiv (𝓡 n) (𝓡 n) id (F x) (mfderiv (𝓡 n) (𝓡 n) F x v))
      (mfderiv (𝓡 n) (𝓡 n) id (F x) (mfderiv (𝓡 n) (𝓡 n) F x w')) at h2
  rw [mfderiv_id] at h2
  simp only [ContinuousLinearMap.id_apply] at h2
  have hw_ne : w (F x) ≠ 0 := ne_of_gt (hw (F x))
  dsimp only at h1 ⊢
  rw [h1, h2]
  field_simp [hw_ne]

/- ============================================================================
SECTION 3: Unconditional Discharge of IsEmpty, Dimension n = 0, and Dimension n = 1
============================================================================ -/

private lemma main_of_isEmpty {n : ℕ} {M : Type*} [IsEmpty M]
    [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric n M) (F : ℕ → SmoothDiffeomorphism n M) :
    ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism n M)
        (limitMap : SmoothDiffeomorphism n M),
      StrictMono subseq ∧
      (∀ i, IsConformalSelfMap g (C i)) ∧
      MapsConvergeSmoothly (n := n) (fun i x => C i (F (subseq i) x)) limitMap :=
  ⟨id, fun _ => Diffeomorph.refl (𝓡 n) M ∞, Diffeomorph.refl (𝓡 n) M ∞, strictMono_id,
    fun _ => isConformalSelfMap_refl g, fun p => IsEmpty.elim inferInstance p⟩

/-- Helper: infinite pigeonhole extracts a strictly monotone subsequence on which a map into a
finite type is constant. -/
private lemma exists_strictMono_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∀ i, f (subseq i) = f (subseq 0) := by
  obtain ⟨a, hinf⟩ := Finite.exists_infinite_fiber f
  have h_unbdd : ∀ N : ℕ, ∃ m > N, f m = a := by
    intro N
    by_contra h
    push Not at h
    have hsub : f ⁻¹' {a} ⊆ Finset.range (N + 1) := by
      intro m hm
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact h m (by omega) hm
    exact hinf.not_finite ((Finset.finite_toSet _).subset hsub)
  let next : ℕ → ℕ := fun k => Classical.choose (h_unbdd k)
  have hnext_gt : ∀ k, k < next k := fun k => (Classical.choose_spec (h_unbdd k)).1
  have hnext_eq : ∀ k, f (next k) = a := fun k => (Classical.choose_spec (h_unbdd k)).2
  let subseq : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next prev)
  have hmono : StrictMono subseq := strictMono_nat_of_lt_succ fun k => hnext_gt (subseq k)
  have hval : ∀ i, f (subseq i) = a := by
    intro i
    cases i with
    | zero => exact hnext_eq 0
    | succ k => exact hnext_eq (subseq k)
  exact ⟨subseq, hmono, fun i => (hval i).trans (hval 0).symm⟩

/-- Unconditional complete proof for dimension `n = 0`: every compact Hausdorff 0-manifold is
discrete and finite, so `F` has a constant subsequence. -/
private theorem main_dim_zero {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 0) M] [IsManifold (𝓡 0) ∞ M]
    (g : SmoothMetric 0 M) (F : ℕ → SmoothDiffeomorphism 0 M) :
    ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism 0 M)
        (limitMap : SmoothDiffeomorphism 0 M),
      StrictMono subseq ∧
      (∀ i, IsConformalSelfMap g (C i)) ∧
      MapsConvergeSmoothly (n := 0) (fun i x => C i (F (subseq i) x)) limitMap := by
  have hdisc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro p
    have hsub : (chartAt (Coordinates 0) p).source = {p} := by
      ext x
      constructor
      · intro hx
        have heq : chartAt (Coordinates 0) p x = chartAt (Coordinates 0) p p :=
          Subsingleton.elim _ _
        have h1 := (chartAt (Coordinates 0) p).left_inv hx
        have h2 := (chartAt (Coordinates 0) p).left_inv (mem_chart_source (Coordinates 0) p)
        rw [heq] at h1
        exact h1.symm.trans h2
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact mem_chart_source _ _
    rw [← hsub]
    exact (chartAt (Coordinates 0) p).open_source
  have hfin : Finite M := finite_of_compact_of_discrete
  obtain ⟨subseq, hmono, hconst⟩ := exists_strictMono_const_of_finite (fun i => (F i : M → M))
  refine ⟨subseq, fun _ => Diffeomorph.refl (𝓡 0) M ∞, F (subseq 0), hmono,
    fun _ => isConformalSelfMap_refl g, ?_⟩
  dsimp only [MapsConvergeSmoothly]
  intro p q K _ _ hmaps
  have hfun : ∀ i, (fun x => (Diffeomorph.refl (𝓡 0) M ∞) (F (subseq i) x)) = (F (subseq 0) : M → M) := by
    intro i
    ext x
    exact congrFun (hconst i) x
  refine ⟨Eventually.of_forall fun i => ?_, fun k => ?_⟩
  · simpa only [hfun i] using hmaps
  · have hfn : (fun m => iteratedFDeriv ℝ k
        (chartAt (Coordinates 0) q ∘ (fun x => (Diffeomorph.refl (𝓡 0) M ∞) (F (subseq m) x)) ∘
          (chartAt (Coordinates 0) p).symm)) =
        fun _ => iteratedFDeriv ℝ k
          (chartAt (Coordinates 0) q ∘ F (subseq 0) ∘ (chartAt (Coordinates 0) p).symm) := by
      ext m
      rw [hfun m]
    rw [hfn]
    exact tendstoUniformlyOn_const_seq _ K

/-- Unconditional complete proof for dimension `n = 1`: every diffeomorphism of a 1-manifold is
conformal, so post-composing with `C i = (F i).symm` yields the constant identity map. -/
private theorem main_dim_one {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    [IsManifold (𝓡 1) ∞ M]
    (g : SmoothMetric 1 M) (F : ℕ → SmoothDiffeomorphism 1 M) :
    ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism 1 M)
        (limitMap : SmoothDiffeomorphism 1 M),
      StrictMono subseq ∧
      (∀ i, IsConformalSelfMap g (C i)) ∧
      MapsConvergeSmoothly (n := 1) (fun i x => C i (F (subseq i) x)) limitMap := by
  have hconf : ∀ (H : SmoothDiffeomorphism 1 M), IsConformalSelfMap g H := by
    intro H
    let e : Coordinates 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have he_ne : e ≠ 0 := by
      intro h0
      have := congrFun (congrArg WithLp.ofLp h0) (0 : Fin 1)
      simp [e] at this
    have hcoord : ∀ v : Coordinates 1, v = (v (0 : Fin 1)) • e := by
      intro v
      ext j
      fin_cases j
      simp [e]
    let vfun : M → ℝ := fun x =>
      let D := mfderiv (𝓡 1) (𝓡 1) H x
      Real.sqrt (g.inner x e e / g.inner (H x) (D e) (D e))
    have hDe_ne : ∀ x : M, mfderiv (𝓡 1) (𝓡 1) H x e ≠ 0 := fun x h0 =>
      he_ne (diffeo_mfderiv_injective H x (h0.trans (map_zero _).symm))
    have hpos_num : ∀ x : M, 0 < g.inner x e e := fun x => g.pos x e he_ne
    have hpos_den : ∀ x : M, 0 < g.inner (H x) (mfderiv (𝓡 1) (𝓡 1) H x e)
        (mfderiv (𝓡 1) (𝓡 1) H x e) := fun x => g.pos (H x) _ (hDe_ne x)
    refine ⟨vfun, fun x => Real.sqrt_pos.mpr (div_pos (hpos_num x) (hpos_den x)), ?_⟩
    intro x v₁ v₂
    set D := mfderiv (𝓡 1) (𝓡 1) H x
    let v₁' : Coordinates 1 := v₁
    let v₂' : Coordinates 1 := v₂
    let eT : TangentSpace (𝓡 1) x := e
    have hv1 : v₁ = (v₁' 0) • eT := hcoord v₁'
    have hv2 : v₂ = (v₂' 0) • eT := hcoord v₂'
    have hsq : vfun x ^ 2 = g.inner x eT eT / g.inner (H x) (D eT) (D eT) :=
      Real.sq_sqrt (le_of_lt (div_pos (hpos_num x) (hpos_den x)))
    have hden_ne : g.inner (H x) (D eT) (D eT) ≠ 0 := ne_of_gt (hpos_den x)
    dsimp only
    rw [hv1, hv2, map_smul, map_smul, map_smul, map_smul,
      smul_apply, smul_apply,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsq]
    field_simp [hden_ne]
  refine ⟨id, fun i => (F i).symm, Diffeomorph.refl (𝓡 1) M ∞, strictMono_id,
    fun i => hconf (F i).symm, ?_⟩
  dsimp only [MapsConvergeSmoothly]
  intro p q K _ _ hmaps
  have hid : ∀ i, (fun x => (F i).symm (F (id i) x)) = (Diffeomorph.refl (𝓡 1) M ∞ : M → M) := by
    intro i; ext x; exact (F i).left_inv x
  refine ⟨Eventually.of_forall fun i => ?_, fun k => ?_⟩
  · simpa only [hid i] using hmaps
  · have hfn : (fun m => iteratedFDeriv ℝ k
        (chartAt (Coordinates 1) q ∘ (fun x => (F m).symm (F (id m) x)) ∘
          (chartAt (Coordinates 1) p).symm)) =
        fun _ => iteratedFDeriv ℝ k
          (chartAt (Coordinates 1) q ∘ (Diffeomorph.refl (𝓡 1) M ∞) ∘
            (chartAt (Coordinates 1) p).symm) := by
      ext m; rw [hid m]
    rw [hfn]
    exact tendstoUniformlyOn_const_seq _ K

/- ============================================================================
SECTION 4: Universe Lowering (Compact Smooth Manifolds are Small.{0})
============================================================================ -/

/-- Every compact manifold modelled on `Coordinates n` is `Small.{0}`. -/
private lemma small_of_compact_chartedSpace {n : ℕ} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (Coordinates n) M] :
    Small.{0} M := by
  have hcov : (Set.univ : Set M) ⊆ ⋃ x : M, (chartAt (Coordinates n) x).source :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (Coordinates n) x).source)
    (fun x : M => (chartAt (Coordinates n) x).open_source) hcov
  have hpick : ∀ p : M, ∃ x : s, p ∈ (chartAt (Coordinates n) x.val).source := by
    intro p
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.mp (hs (mem_univ p))
    exact ⟨⟨x, hx⟩, hp⟩
  let e_s : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let ι : M → Fin (Fintype.card s) × Coordinates n := fun p =>
    let x := Classical.choose (hpick p)
    (e_s x, chartAt (Coordinates n) x.val p)
  have hinj : Function.Injective ι := by
    intro p q hpq
    have h1 : e_s (Classical.choose (hpick p)) = e_s (Classical.choose (hpick q)) :=
      congrArg Prod.fst hpq
    have hx : Classical.choose (hpick p) = Classical.choose (hpick q) := e_s.injective h1
    have h2 : chartAt (Coordinates n) (Classical.choose (hpick p)).val p =
        chartAt (Coordinates n) (Classical.choose (hpick q)).val q := congrArg Prod.snd hpq
    have hp_src : p ∈ (chartAt (Coordinates n) (Classical.choose (hpick p)).val).source :=
      Classical.choose_spec (hpick p)
    have hq_src : q ∈ (chartAt (Coordinates n) (Classical.choose (hpick q)).val).source :=
      Classical.choose_spec (hpick q)
    rw [← hx] at h2 hq_src
    have hlp := (chartAt (Coordinates n) (Classical.choose (hpick p)).val).left_inv hp_src
    have hlq := (chartAt (Coordinates n) (Classical.choose (hpick p)).val).left_inv hq_src
    rw [h2] at hlp
    exact hlp.symm.trans hlq
  exact small_of_injective hinj

/-- Transport a `ChartedSpace` along a homeomorphism `e : M ≃ₜ M₀` with explicit `chartAt`. -/
private abbrev transportChartedSpace {H M M₀ : Type*} [TopologicalSpace H]
    [TopologicalSpace M] [TopologicalSpace M₀] [ChartedSpace H M] (e : M ≃ₜ M₀) :
    ChartedSpace H M₀ where
  atlas := (fun c : OpenPartialHomeomorph M H => e.symm.toOpenPartialHomeomorph.trans c) '' atlas H M
  chartAt y := e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y))
  mem_chart_source y := by
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_apply, mem_inter_iff, mem_univ, mem_preimage, true_and]
    exact mem_chart_source H (e.symm y)
  chart_mem_atlas y := ⟨chartAt H (e.symm y), chart_mem_atlas H (e.symm y), rfl⟩

private lemma transport_hasGroupoid {n : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [TopologicalSpace M₀] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] (e : M ≃ₜ M₀) :
    @IsManifold ℝ _ (Coordinates n) _ _ (Coordinates n) _ (𝓡 n) ∞ M₀ _
      (transportChartedSpace e) := by
  let : ChartedSpace (Coordinates n) M₀ := transportChartedSpace e
  have : HasGroupoid M₀ (contDiffGroupoid ∞ (𝓡 n)) := ⟨fun {c₁ c₂} hc₁ hc₂ => by
    rcases hc₁ with ⟨a₁, ha₁, rfl⟩
    rcases hc₂ with ⟨a₂, ha₂, rfl⟩
    have hcomp : (e.symm.toOpenPartialHomeomorph.trans a₁).symm.trans
        (e.symm.toOpenPartialHomeomorph.trans a₂) ≈ a₁.symm.trans a₂ := by
      refine ⟨?_, ?_⟩
      · ext z
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_source,
          Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_apply,
          mem_inter_iff, mem_preimage, mem_univ, true_and]
        constructor
        · rintro ⟨⟨hz1, _⟩, hz2⟩
          refine ⟨hz1, ?_⟩
          change e.symm (e (a₁.symm z)) ∈ a₂.source at hz2
          rwa [e.symm_apply_apply] at hz2
        · rintro ⟨hz1, hz2⟩
          refine ⟨⟨hz1, trivial⟩, ?_⟩
          change e.symm (e (a₁.symm z)) ∈ a₂.source
          simpa [e.symm_apply_apply] using hz2
      · intro z _
        change a₂ (e.symm (e (a₁.symm z))) = a₂ (a₁.symm z)
        rw [e.symm_apply_apply]
    exact (contDiffGroupoid ∞ (𝓡 n)).mem_of_eqOnSource
      (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 n)) ha₁ ha₂) hcomp⟩
  exact ⟨⟩

/-- Build the canonical smooth diffeomorphism `e : M ≃ₘ^∞ M₀` for `transportChartedSpace e`. -/
private def transportDiffeomorph {n : ℕ} {M M₀ : Type*}
    [TopologicalSpace M] [TopologicalSpace M₀] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] (e : M ≃ₜ M₀) :
    letI : ChartedSpace (Coordinates n) M₀ := transportChartedSpace e
    Diffeomorph (𝓡 n) (𝓡 n) M M₀ ∞ := by
  letI : ChartedSpace (Coordinates n) M₀ := transportChartedSpace e
  letI : IsManifold (𝓡 n) ∞ M₀ := transport_hasGroupoid e
  refine
    { toEquiv := e.toEquiv
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hev : (extChartAt (𝓡 n) (e x) ∘ e ∘ (extChartAt (𝓡 n) x).symm) =ᶠ[𝓝 (extChartAt (𝓡 n) x x)] id := by
      have hopen : (chartAt (Coordinates n) x).target ∈ 𝓝 (chartAt (Coordinates n) x x) :=
        (chartAt (Coordinates n) x).open_target.mem_nhds
          ((chartAt (Coordinates n) x).map_source (mem_chart_source _ x))
      filter_upwards [hopen] with z hz
      change (chartAt (Coordinates n) (e.symm (e x))) (e.symm (e ((chartAt (Coordinates n) x).symm z))) = z
      simp only [e.symm_apply_apply]
      exact (chartAt (Coordinates n) x).right_inv hz
    exact contDiffWithinAt_id.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
      (by simpa using hev.eq_of_nhds)
  · intro y
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hev : (extChartAt (𝓡 n) (e.symm y) ∘ e.symm ∘ (extChartAt (𝓡 n) y).symm) =ᶠ[𝓝 (extChartAt (𝓡 n) y y)] id := by
      have hopen : (chartAt (Coordinates n) (e.symm y)).target ∈
          𝓝 (chartAt (Coordinates n) (e.symm y) (e.symm y)) :=
        (chartAt (Coordinates n) (e.symm y)).open_target.mem_nhds
          ((chartAt (Coordinates n) (e.symm y)).map_source (mem_chart_source _ (e.symm y)))
      filter_upwards [hopen] with z hz
      change (chartAt (Coordinates n) (e.symm y))
        (e.symm (e ((chartAt (Coordinates n) (e.symm y)).symm z))) = z
      simp only [e.symm_apply_apply]
      exact (chartAt (Coordinates n) (e.symm y)).right_inv hz
    exact contDiffWithinAt_id.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
      (by simpa using hev.eq_of_nhds)

/-- Unconditional universe-lowering transfer: proving `mo-461467` for `M₀ : Type 0` implies it for
every `M : Type u`. -/
private theorem main_of_type0 {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (h0 : ∀ (M₀ : Type) [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀]
      [ChartedSpace (Coordinates n) M₀] [IsManifold (𝓡 n) ∞ M₀]
      (g₀ γ₀ : SmoothMetric n M₀) (γSeq₀ : ℕ → SmoothMetric n M₀)
      (F₀ : ℕ → SmoothDiffeomorphism n M₀) (u₀ : ℕ → M₀ → ℝ),
      (∀ i x, 0 < u₀ i x) →
      (∀ i, IsRescaledPullback g₀ (γSeq₀ i) (F₀ i) (u₀ i)) →
      MetricsConvergeSmoothly γSeq₀ γ₀ →
      ∃ (subseq : ℕ → ℕ) (C₀ : ℕ → SmoothDiffeomorphism n M₀)
          (limitMap₀ : SmoothDiffeomorphism n M₀),
        StrictMono subseq ∧
        (∀ i, IsConformalSelfMap g₀ (C₀ i)) ∧
        MapsConvergeSmoothly (n := n) (fun i x => C₀ i (F₀ (subseq i) x)) limitMap₀)
    (g γ : SmoothMetric n M) (γSeq : ℕ → SmoothMetric n M)
    (F : ℕ → SmoothDiffeomorphism n M) (u : ℕ → M → ℝ)
    (hu : ∀ i x, 0 < u i x)
    (hF : ∀ i, IsRescaledPullback g (γSeq i) (F i) (u i))
    (hconv : MetricsConvergeSmoothly γSeq γ) :
    ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism n M)
        (limitMap : SmoothDiffeomorphism n M),
      StrictMono subseq ∧
      (∀ i, IsConformalSelfMap g (C i)) ∧
      MapsConvergeSmoothly (n := n) (fun i x => C i (F (subseq i) x)) limitMap := by
  have : Small.{0} M := small_of_compact_chartedSpace (n := n)
  let M₀ : Type := Shrink.{0} M
  let eqv : M ≃ M₀ := equivShrink M
  let : TopologicalSpace M₀ := TopologicalSpace.induced eqv.symm inferInstance
  let e : M ≃ₜ M₀ :=
    { toEquiv := eqv
      continuous_toFun := continuous_induced_rng.mpr (by
        have : (eqv.symm ∘ eqv) = id := by ext x; exact eqv.symm_apply_apply x
        simpa [this] using continuous_id)
      continuous_invFun := continuous_induced_dom }
  have : T2Space M₀ := e.symm.isEmbedding.t2Space
  have : CompactSpace M₀ := e.compactSpace
  let : ChartedSpace (Coordinates n) M₀ := transportChartedSpace e
  let : IsManifold (𝓡 n) ∞ M₀ := transport_hasGroupoid e
  let E : Diffeomorph (𝓡 n) (𝓡 n) M M₀ ∞ := transportDiffeomorph e
  let g₀ : SmoothMetric n M₀ := pullbackMetricDiffeo E.symm g
  let γ₀ : SmoothMetric n M₀ := pullbackMetricDiffeo E.symm γ
  let γSeq₀ : ℕ → SmoothMetric n M₀ := fun i => pullbackMetricDiffeo E.symm (γSeq i)
  let F₀ : ℕ → SmoothDiffeomorphism n M₀ := fun i => (E.symm.trans (F i)).trans E
  let u₀ : ℕ → M₀ → ℝ := fun i y => u i (E.symm y)
  have hu₀ : ∀ i y, 0 < u₀ i y := fun i y => hu i (E.symm y)
  have hF₀ : ∀ i, IsRescaledPullback g₀ (γSeq₀ i) (F₀ i) (u₀ i) := by
    intro i y v w
    dsimp only [g₀, γSeq₀, u₀, pullbackMetricDiffeo]
    rw [pullbackMetric_inner, pullbackMetric_inner]
    have hcomp_eq : (E.symm ∘ F₀ i) = (F i ∘ E.symm) := by
      ext z; exact E.left_inv (F i (E.symm z))
    have hcomp_d : ((mfderiv (𝓡 n) (𝓡 n) E.symm (F₀ i y)).comp (mfderiv (𝓡 n) (𝓡 n) (F₀ i) y) :
        Coordinates n →L[ℝ] Coordinates n) =
        (mfderiv (𝓡 n) (𝓡 n) (F i) (E.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) E.symm y) := by
      have h1 := (mfderiv_comp y (E.symm.mdifferentiable (by simp) (F₀ i y))
        ((F₀ i).mdifferentiable (by simp) y)).symm
      have h2 := mfderiv_comp y ((F i).mdifferentiable (by simp) (E.symm y))
        (E.symm.mdifferentiable (by simp) y)
      rw [hcomp_eq] at h1
      exact h1.trans h2
    have hdv : (mfderiv (𝓡 n) (𝓡 n) E.symm (F₀ i y) (mfderiv (𝓡 n) (𝓡 n) (F₀ i) y v) : Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) (F i) (E.symm y) (mfderiv (𝓡 n) (𝓡 n) E.symm y v) :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) hcomp_d
    have hdw : (mfderiv (𝓡 n) (𝓡 n) E.symm (F₀ i y) (mfderiv (𝓡 n) (𝓡 n) (F₀ i) y w) : Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) (F i) (E.symm y) (mfderiv (𝓡 n) (𝓡 n) E.symm y w) :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L w) hcomp_d
    have hpt : E.symm (F₀ i y) = F i (E.symm y) := E.left_inv (F i (E.symm y))
    have hmain := hF i (E.symm y) (mfderiv (𝓡 n) (𝓡 n) E.symm y v) (mfderiv (𝓡 n) (𝓡 n) E.symm y w)
    rw [hmain]
    congr 1
    have hcast : ∀ (z : M) (_ : z = F i (E.symm y)) (a b : Coordinates n),
        a = mfderiv (𝓡 n) (𝓡 n) (F i) (E.symm y) (mfderiv (𝓡 n) (𝓡 n) E.symm y v) →
        b = mfderiv (𝓡 n) (𝓡 n) (F i) (E.symm y) (mfderiv (𝓡 n) (𝓡 n) E.symm y w) →
        g.inner (F i (E.symm y))
          (mfderiv (𝓡 n) (𝓡 n) (F i) (E.symm y) (mfderiv (𝓡 n) (𝓡 n) E.symm y v))
          (mfderiv (𝓡 n) (𝓡 n) (F i) (E.symm y) (mfderiv (𝓡 n) (𝓡 n) E.symm y w)) =
        g.inner z a b := by
      rintro _ rfl _ _ rfl rfl; rfl
    exact hcast _ hpt _ _ hdv hdw
  have hmc_eq : ∀ (hM : SmoothMetric n M) (p₀ : M₀) (a b : Fin n),
      EqOn (metricCoefficient (pullbackMetricDiffeo E.symm hM) p₀ a b)
        (metricCoefficient hM (E.symm p₀) a b) (chartAt (Coordinates n) p₀).target := by
    intro hM p₀ a b z hz
    unfold metricCoefficient
    simp only [pullbackMetricDiffeo, pullbackMetric_inner]
    have hsymm_eq : (E.symm ∘ (chartAt (Coordinates n) p₀).symm) =
        (chartAt (Coordinates n) (E.symm p₀)).symm := by
      ext w
      change e.symm (e ((chartAt (Coordinates n) (e.symm p₀)).symm w)) =
        (chartAt (Coordinates n) (e.symm p₀)).symm w
      exact e.symm_apply_apply _
    have hpt : E.symm ((chartAt (Coordinates n) p₀).symm z) =
        (chartAt (Coordinates n) (E.symm p₀)).symm z := congrFun hsymm_eq z
    have hmd_chart : MDifferentiableAt (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p₀).symm z :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := p₀)).contMDiffAt
        ((chartAt (Coordinates n) p₀).open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have hcomp_d : ((mfderiv (𝓡 n) (𝓡 n) E.symm ((chartAt (Coordinates n) p₀).symm z)).comp
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p₀).symm z) :
        Coordinates n →L[ℝ] Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) (E.symm p₀)).symm z := by
      have h1 := (mfderiv_comp z (E.symm.mdifferentiable (by simp) _) hmd_chart).symm
      rw [hsymm_eq] at h1
      exact h1
    have hda : (mfderiv (𝓡 n) (𝓡 n) E.symm ((chartAt (Coordinates n) p₀).symm z)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p₀).symm z (EuclideanSpace.single a 1)) :
        Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) (E.symm p₀)).symm z (EuclideanSpace.single a 1) :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L (EuclideanSpace.single a 1)) hcomp_d
    have hdb : (mfderiv (𝓡 n) (𝓡 n) E.symm ((chartAt (Coordinates n) p₀).symm z)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p₀).symm z (EuclideanSpace.single b 1)) :
        Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) (E.symm p₀)).symm z (EuclideanSpace.single b 1) :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L (EuclideanSpace.single b 1)) hcomp_d
    have hcast : ∀ (z' : M) (_ : z' = (chartAt (Coordinates n) (E.symm p₀)).symm z)
        (u₁ u₂ : Coordinates n),
        u₁ = mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) (E.symm p₀)).symm z (EuclideanSpace.single a 1) →
        u₂ = mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) (E.symm p₀)).symm z (EuclideanSpace.single b 1) →
        hM.inner z' u₁ u₂ =
        hM.inner ((chartAt (Coordinates n) (E.symm p₀)).symm z)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) (E.symm p₀)).symm z (EuclideanSpace.single a 1))
          (mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) (E.symm p₀)).symm z (EuclideanSpace.single b 1)) := by
      rintro _ rfl _ _ rfl rfl; rfl
    exact hcast _ hpt _ _ hda hdb
  have hconv₀ : MetricsConvergeSmoothly γSeq₀ γ₀ := by
    intro p₀ a b k K hK hKsub
    have htarget : (chartAt (Coordinates n) p₀).target =
        (chartAt (Coordinates n) (E.symm p₀)).target := by
      change (e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm p₀))).target =
        (chartAt (Coordinates n) (e.symm p₀)).target
      ext z; simp
    have hbase := hconv (E.symm p₀) a b k K hK (htarget ▸ hKsub)
    refine tendstoUniformlyOn_congr_eventually ?_ ?_ hbase
    · refine Eventually.of_forall fun m z hz => ?_
      have hev : metricCoefficient (γSeq m) (E.symm p₀) a b =ᶠ[𝓝 z]
          metricCoefficient (γSeq₀ m) p₀ a b := by
        filter_upwards [(chartAt (Coordinates n) p₀).open_target.mem_nhds (hKsub hz)] with w hw
        exact (hmc_eq (γSeq m) p₀ a b hw).symm
      exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
    · intro z hz
      have hev : metricCoefficient γ (E.symm p₀) a b =ᶠ[𝓝 z]
          metricCoefficient γ₀ p₀ a b := by
        filter_upwards [(chartAt (Coordinates n) p₀).open_target.mem_nhds (hKsub hz)] with w hw
        exact (hmc_eq γ p₀ a b hw).symm
      exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
  obtain ⟨subseq, C₀, limitMap₀, hmono, hC₀, hmaps₀⟩ :=
    h0 M₀ g₀ γ₀ γSeq₀ F₀ u₀ hu₀ hF₀ hconv₀
  let C : ℕ → SmoothDiffeomorphism n M := fun i => (E.trans (C₀ i)).trans E.symm
  let limitMap : SmoothDiffeomorphism n M := (E.trans limitMap₀).trans E.symm
  have hC : ∀ i, IsConformalSelfMap g (C i) := by
    intro i
    obtain ⟨v, hv, hCv⟩ := hC₀ i
    refine ⟨fun x => v (E x), fun x => hv (E x), ?_⟩
    intro x a b
    have h1 := hCv (E x) (mfderiv (𝓡 n) (𝓡 n) E x a) (mfderiv (𝓡 n) (𝓡 n) E x b)
    have hE_inv : ((mfderiv (𝓡 n) (𝓡 n) E.symm (E x)).comp (mfderiv (𝓡 n) (𝓡 n) E x) :
        Coordinates n →L[ℝ] Coordinates n) = ContinuousLinearMap.id ℝ (Coordinates n) := by
      have h0 := (mfderiv_comp x (E.symm.mdifferentiable (by simp) (E x))
        (E.mdifferentiable (by simp) x)).symm
      have hid : (E.symm ∘ E) = id := by ext z; exact E.left_inv z
      rw [hid, mfderiv_id] at h0
      exact h0
    have ha_eq : (mfderiv (𝓡 n) (𝓡 n) E.symm (E x) (mfderiv (𝓡 n) (𝓡 n) E x a) : Coordinates n) = a :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L a) hE_inv
    have hb_eq : (mfderiv (𝓡 n) (𝓡 n) E.symm (E x) (mfderiv (𝓡 n) (𝓡 n) E x b) : Coordinates n) = b :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L b) hE_inv
    have hcompC : (mfderiv (𝓡 n) (𝓡 n) (C i) x : Coordinates n →L[ℝ] Coordinates n) =
        (mfderiv (𝓡 n) (𝓡 n) E.symm (C₀ i (E x))).comp
          ((mfderiv (𝓡 n) (𝓡 n) (C₀ i) (E x)).comp (mfderiv (𝓡 n) (𝓡 n) E x)) := by
      have h1' := mfderiv_comp x
        (E.symm.mdifferentiable (by simp) (C₀ i (E x)))
        ((E.trans (C₀ i)).mdifferentiable (by simp) x)
      have h2' := mfderiv_comp x
        ((C₀ i).mdifferentiable (by simp) (E x))
        (E.mdifferentiable (by simp) x)
      ext v
      have hv1 : (mfderiv (𝓡 n) (𝓡 n) (C i) x v : Coordinates n) =
          mfderiv (𝓡 n) (𝓡 n) E.symm (C₀ i (E x)) (mfderiv (𝓡 n) (𝓡 n) (E.trans (C₀ i)) x v) :=
        congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) h1'
      have hv2 : (mfderiv (𝓡 n) (𝓡 n) (E.trans (C₀ i)) x v : Coordinates n) =
          mfderiv (𝓡 n) (𝓡 n) (C₀ i) (E x) (mfderiv (𝓡 n) (𝓡 n) E x v) :=
        congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) h2'
      exact hv1.trans (congrArg (mfderiv (𝓡 n) (𝓡 n) E.symm (C₀ i (E x))) hv2)
    have hda : (mfderiv (𝓡 n) (𝓡 n) (C i) x a : Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) E.symm (C₀ i (E x))
          (mfderiv (𝓡 n) (𝓡 n) (C₀ i) (E x) (mfderiv (𝓡 n) (𝓡 n) E x a)) :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L a) hcompC
    have hdb : (mfderiv (𝓡 n) (𝓡 n) (C i) x b : Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) E.symm (C₀ i (E x))
          (mfderiv (𝓡 n) (𝓡 n) (C₀ i) (E x) (mfderiv (𝓡 n) (𝓡 n) E x b)) :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L b) hcompC
    have hlhs : g.inner (E.symm (E x))
        (mfderiv (𝓡 n) (𝓡 n) E.symm (E x) (mfderiv (𝓡 n) (𝓡 n) E x a))
        (mfderiv (𝓡 n) (𝓡 n) E.symm (E x) (mfderiv (𝓡 n) (𝓡 n) E x b)) = g.inner x a b := by
      have hcast : ∀ (z : M) (_ : z = x) (u₁ u₂ : Coordinates n),
          u₁ = a → u₂ = b → g.inner z u₁ u₂ = g.inner x a b := by
        rintro _ rfl _ _ rfl rfl; rfl
      exact hcast _ (E.left_inv x) _ _ ha_eq hb_eq
    change g.inner x a b = v (E x) ^ 2 *
      g.inner (E.symm (C₀ i (E x))) (mfderiv (𝓡 n) (𝓡 n) (C i) x a)
        (mfderiv (𝓡 n) (𝓡 n) (C i) x b)
    dsimp only [g₀, pullbackMetricDiffeo] at h1
    rw [pullbackMetric_inner, pullbackMetric_inner] at h1
    rw [← hlhs, h1]
    congr 1
    have hcast : ∀ (u₁ u₂ : Coordinates n),
        u₁ = mfderiv (𝓡 n) (𝓡 n) (C i) x a → u₂ = mfderiv (𝓡 n) (𝓡 n) (C i) x b →
        g.inner (E.symm (C₀ i (E x))) u₁ u₂ =
        g.inner (E.symm (C₀ i (E x))) (mfderiv (𝓡 n) (𝓡 n) (C i) x a)
          (mfderiv (𝓡 n) (𝓡 n) (C i) x b) := by
      rintro _ _ rfl rfl; rfl
    exact hcast _ _ hda.symm hdb.symm
  have hmaps : MapsConvergeSmoothly (n := n) (fun i x => C i (F (subseq i) x)) limitMap := by
    dsimp only [MapsConvergeSmoothly]
    intro p q K hK hKsub hmK
    have htarget : (chartAt (Coordinates n) (E p)).target = (chartAt (Coordinates n) p).target := by
      change (e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm (e p)))).target =
        (chartAt (Coordinates n) p).target
      ext z; simp
    have hsymm : ∀ z, (chartAt (Coordinates n) (E p)).symm z =
        E ((chartAt (Coordinates n) p).symm z) := fun z => by
      change e ((chartAt (Coordinates n) (e.symm (e p))).symm z) =
        e ((chartAt (Coordinates n) p).symm z)
      simp
    have hchartq : ∀ y, chartAt (Coordinates n) (E q) y =
        chartAt (Coordinates n) q (E.symm y) := fun y => by
      change chartAt (Coordinates n) (e.symm (e q)) (e.symm y) = chartAt (Coordinates n) q (e.symm y)
      simp
    have hsrcq : ∀ y, y ∈ (chartAt (Coordinates n) (E q)).source ↔
        E.symm y ∈ (chartAt (Coordinates n) q).source := fun y => by
      change y ∈ (e.symm.toOpenPartialHomeomorph.trans (chartAt (Coordinates n) (e.symm (e q)))).source ↔ _
      simp
      rfl
    have hmK₀ : MapsTo (limitMap₀ ∘ (chartAt (Coordinates n) (E p)).symm) K
        (chartAt (Coordinates n) (E q)).source := by
      intro z hz
      rw [Function.comp_apply, hsymm z, hsrcq]
      exact hmK hz
    obtain ⟨hev₀, hconv_k₀⟩ := hmaps₀ (E p) (E q) K hK (htarget.symm ▸ hKsub) hmK₀
    constructor
    · filter_upwards [hev₀] with m hm z hz
      have h1 := hm hz
      rw [Function.comp_apply, hsymm z, hsrcq] at h1
      change E.symm (C₀ m (E (F (subseq m) (E.symm (E ((chartAt (Coordinates n) p).symm z)))))) ∈
        (chartAt (Coordinates n) q).source at h1
      rwa [E.symm_apply_apply] at h1
    · intro k
      have hfn_m : ∀ m,
          (chartAt (Coordinates n) (E q) ∘ (fun x => C₀ m (F₀ (subseq m) x)) ∘
            (chartAt (Coordinates n) (E p)).symm) =
          (chartAt (Coordinates n) q ∘ (fun x => C m (F (subseq m) x)) ∘
            (chartAt (Coordinates n) p).symm) := by
        intro m; ext z
        simp only [Function.comp_apply, hchartq, hsymm]
        have hstep : C₀ m (F₀ (subseq m) (E ((chartAt (Coordinates n) p).symm z))) =
            C₀ m (E (F (subseq m) ((chartAt (Coordinates n) p).symm z))) := by
          change C₀ m (E (F (subseq m) (E.symm (E ((chartAt (Coordinates n) p).symm z))))) = _
          rw [E.symm_apply_apply]
        rw [hstep]
        rfl
      have hfn_lim :
          (chartAt (Coordinates n) (E q) ∘ limitMap₀ ∘ (chartAt (Coordinates n) (E p)).symm) =
          (chartAt (Coordinates n) q ∘ limitMap ∘ (chartAt (Coordinates n) p).symm) := by
        ext z
        simp only [Function.comp_apply, hchartq, hsymm]
        rfl
      simpa only [hfn_m, hfn_lim] using hconv_k₀ k
  exact ⟨subseq, C, limitMap, hmono, hC, hmaps⟩

/- ============================================================================
SECTION 5: Unconditional Disconnected -> Connected Reduction
============================================================================ -/

private lemma connectedComponents_mk_eq_iff {M : Type*} [TopologicalSpace M] {x y : M} :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      connectedComponent x = connectedComponent y :=
  Quotient.eq (r := connectedComponentSetoid M)

private lemma connectedComponents_mk_surj {M : Type*} [TopologicalSpace M]
    (c : ConnectedComponents M) : ∃ x : M, ConnectedComponents.mk x = c :=
  Quotient.exists_rep c

/-- On a manifold modelled on `Coordinates n`, every connected component is clopen. -/
private lemma isClopen_connectedComponent_manifold {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates n) M] (x : M) :
    IsClopen (connectedComponent x) := by
  refine ⟨isClosed_connectedComponent, ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hcomp_eq : connectedComponent y = connectedComponent x :=
    (connectedComponent_eq hy).symm
  rw [← hcomp_eq]
  set φ := chartAt (Coordinates n) y
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ y)
    (φ.map_source (mem_chart_source _ y))
  have hconn_ball : IsConnected (Metric.ball (φ y) r) :=
    (convex_ball (φ y) r).isConnected (Metric.nonempty_ball.mpr hr)
  have himg_conn : IsConnected (φ.symm '' Metric.ball (φ y) r) :=
    hconn_ball.image φ.symm (φ.continuousOn_symm.mono hball)
  have hy_in : y ∈ φ.symm '' Metric.ball (φ y) r :=
    ⟨φ y, Metric.mem_ball_self hr, φ.left_inv (mem_chart_source _ y)⟩
  have hsub : φ.symm '' Metric.ball (φ y) r ⊆ connectedComponent y :=
    himg_conn.isPreconnected.subset_connectedComponent hy_in
  have hopen_img : IsOpen (φ.symm '' Metric.ball (φ y) r) := by
    have heq : φ.symm '' Metric.ball (φ y) r = φ.source ∩ φ ⁻¹' Metric.ball (φ y) r := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨φ.map_target (hball hw), ?_⟩
        change φ (φ.symm w) ∈ Metric.ball (φ y) r
        rwa [φ.right_inv (hball hw)]
      · rintro ⟨hz, hfz⟩
        exact ⟨φ z, hfz, φ.left_inv hz⟩
    rw [heq]
    exact φ.isOpen_inter_preimage Metric.isOpen_ball
  exact Filter.mem_of_superset (hopen_img.mem_nhds hy_in) hsub

/-- Every compact manifold modelled on `Coordinates n` has finitely many connected components. -/
private lemma finite_connectedComponents_manifold {n : ℕ} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (Coordinates n) M] :
    Finite (ConnectedComponents M) := by
  have hopen : ∀ c : ConnectedComponents M, IsOpen (ConnectedComponents.mk ⁻¹' {c}) := by
    intro c
    obtain ⟨x, rfl⟩ := connectedComponents_mk_surj c
    have heq : ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} = connectedComponent x := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, connectedComponents_mk_eq_iff]
      exact ⟨fun h => h ▸ mem_connectedComponent, fun h => (connectedComponent_eq h).symm⟩
    rw [heq]
    exact (isClopen_connectedComponent_manifold (n := n) x).isOpen
  have hcov : (Set.univ : Set M) ⊆ ⋃ c : ConnectedComponents M, ConnectedComponents.mk ⁻¹' {c} :=
    fun x _ => mem_iUnion.mpr ⟨ConnectedComponents.mk x, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun c : ConnectedComponents M => ConnectedComponents.mk ⁻¹' {c}) hopen hcov
  have hsurj : ∀ c : ConnectedComponents M, c ∈ s := by
    intro c
    obtain ⟨x, rfl⟩ := connectedComponents_mk_surj c
    obtain ⟨c', hc', hmem⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    have hEq : ConnectedComponents.mk x = c' := hmem
    exact hEq ▸ hc'
  let _ : Fintype (ConnectedComponents M) := ⟨s, hsurj⟩
  exact Finite.of_fintype (ConnectedComponents M)

/-- The clopen open-set corresponding to a connected component `c`. -/
private def componentOpen {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] (c : ConnectedComponents M) : TopologicalSpace.Opens M :=
  ⟨ConnectedComponents.mk ⁻¹' {c}, by
    obtain ⟨x, rfl⟩ := connectedComponents_mk_surj c
    have heq : ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} = connectedComponent x := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, connectedComponents_mk_eq_iff]
      exact ⟨fun h => h ▸ mem_connectedComponent, fun h => (connectedComponent_eq h).symm⟩
    rw [heq]
    exact (isClopen_connectedComponent_manifold (n := n) x).isOpen⟩

private lemma isClosed_componentOpen {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] (c : ConnectedComponents M) :
    IsClosed ((componentOpen (n := n) c : Set M)) := by
  obtain ⟨x, rfl⟩ := connectedComponents_mk_surj c
  have heq : (componentOpen (n := n) (ConnectedComponents.mk x) : Set M) = connectedComponent x := by
    ext y
    change ConnectedComponents.mk y = ConnectedComponents.mk x ↔ y ∈ connectedComponent x
    rw [connectedComponents_mk_eq_iff]
    exact ⟨fun h => h ▸ mem_connectedComponent, fun h => (connectedComponent_eq h).symm⟩
  rw [heq]
  exact isClosed_connectedComponent

private lemma connectedSpace_componentOpen {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] (c : ConnectedComponents M) :
    ConnectedSpace (componentOpen (n := n) c) := by
  obtain ⟨x, rfl⟩ := connectedComponents_mk_surj c
  have heq : (componentOpen (n := n) (ConnectedComponents.mk x) : Set M) = connectedComponent x := by
    ext y
    change ConnectedComponents.mk y = ConnectedComponents.mk x ↔ y ∈ connectedComponent x
    rw [connectedComponents_mk_eq_iff]
    exact ⟨fun h => h ▸ mem_connectedComponent, fun h => (connectedComponent_eq h).symm⟩
  exact isConnected_iff_connectedSpace.mp (heq.symm ▸ isConnected_connectedComponent)

private lemma compactSpace_componentOpen {n : ℕ} {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace (Coordinates n) M] (c : ConnectedComponents M) :
    CompactSpace (componentOpen (n := n) c) :=
  isCompact_iff_compactSpace.mp (isClosed_componentOpen (n := n) c).isCompact

private lemma nonempty_componentOpen {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] (c : ConnectedComponents M) :
    Nonempty (componentOpen (n := n) c) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  exact ⟨⟨x, rfl⟩⟩

/-- Inclusion of an open subset `U : Opens M` is smooth with identity differential. -/
private lemma contMDiff_coe_opens {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] (U : TopologicalSpace.Opens M) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (Subtype.val : U → M) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hev : (extChartAt (𝓡 n) x.val ∘ Subtype.val ∘ (extChartAt (𝓡 n) x).symm) =ᶠ[𝓝 (extChartAt (𝓡 n) x x)] id := by
    have hsymm := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := Coordinates n) U (x := x)
    have htgt : (chartAt (Coordinates n) x.val).target ∈
        𝓝 (chartAt (Coordinates n) x.val x.val) :=
      (chartAt (Coordinates n) x.val).open_target.mem_nhds
        ((chartAt (Coordinates n) x.val).map_source (mem_chart_source _ x.val))
    filter_upwards [hsymm, htgt] with z hz1 hz2
    change (chartAt (Coordinates n) x.val) (((chartAt (Coordinates n) x).symm z).val) = z
    have h1 : (chartAt (Coordinates n) x.val).symm z = ((chartAt (Coordinates n) x).symm z).val := hz1
    rw [← h1]
    exact (chartAt (Coordinates n) x.val).right_inv hz2
  exact contDiffWithinAt_id.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
    (by simpa using hev.eq_of_nhds)

private lemma mfderiv_coe_opens {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (U : TopologicalSpace.Opens M) (x : U) :
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x : Coordinates n →L[ℝ] Coordinates n) =
      ContinuousLinearMap.id ℝ (Coordinates n) := by
  have hmd : MDifferentiableAt (𝓡 n) (𝓡 n) (Subtype.val : U → M) x :=
    (contMDiff_coe_opens U x).mdifferentiableAt (by simp)
  have hmf : (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x : Coordinates n →L[ℝ] Coordinates n) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 n) (𝓡 n) x (Subtype.val : U → M))
        (Set.range (𝓡 n)) (extChartAt (𝓡 n) x x) := by
    unfold mfderiv
    exact if_pos hmd
  rw [hmf]
  have hev : (extChartAt (𝓡 n) x.val ∘ Subtype.val ∘ (extChartAt (𝓡 n) x).symm) =ᶠ[𝓝 (extChartAt (𝓡 n) x x)] id := by
    have hsymm := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := Coordinates n) U (x := x)
    have htgt : (chartAt (Coordinates n) x.val).target ∈
        𝓝 (chartAt (Coordinates n) x.val x.val) :=
      (chartAt (Coordinates n) x.val).open_target.mem_nhds
        ((chartAt (Coordinates n) x.val).map_source (mem_chart_source _ x.val))
    filter_upwards [hsymm, htgt] with z hz1 hz2
    change (chartAt (Coordinates n) x.val) (((chartAt (Coordinates n) x).symm z).val) = z
    have h1 : (chartAt (Coordinates n) x.val).symm z = ((chartAt (Coordinates n) x).symm z).val := hz1
    rw [← h1]
    exact (chartAt (Coordinates n) x.val).right_inv hz2
  have hfd : fderivWithin ℝ (extChartAt (𝓡 n) x.val ∘ Subtype.val ∘ (extChartAt (𝓡 n) x).symm)
      (Set.range (𝓡 n)) (extChartAt (𝓡 n) x x) =
      fderivWithin ℝ id (Set.range (𝓡 n)) (extChartAt (𝓡 n) x x) :=
    Filter.EventuallyEq.fderivWithin_eq (hev.filter_mono nhdsWithin_le_nhds)
      (by simpa using hev.eq_of_nhds)
  change fderivWithin ℝ (extChartAt (𝓡 n) x.val ∘ Subtype.val ∘ (extChartAt (𝓡 n) x).symm)
      (Set.range (𝓡 n)) (extChartAt (𝓡 n) x x) = _
  rw [hfd]
  have hr : Set.range (𝓡 n) = Set.univ := by
    ext y; simp [modelWithCornersSelf_coe]
  rw [hr, fderivWithin_univ, fderiv_id]

private lemma mfderiv_coe_opens_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (U : TopologicalSpace.Opens M) (x : U) (v : TangentSpace (𝓡 n) x) :
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v : Coordinates n) = v :=
  congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) (mfderiv_coe_opens U x)

private lemma mfderiv_coe_opens_injective {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (U : TopologicalSpace.Opens M) (x : U) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x) := by
  intro v w h
  have hv := mfderiv_coe_opens_apply U x v
  have hw := mfderiv_coe_opens_apply U x w
  exact hv.symm.trans ((congrArg id h).trans hw)

private def restrictMetric {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (U : TopologicalSpace.Opens M) (g : SmoothMetric n M) : SmoothMetric n U :=
  pullbackMetric (Subtype.val : U → M) (contMDiff_coe_opens U) (mfderiv_coe_opens_injective U) g

private lemma restrictMetric_inner {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (U : TopologicalSpace.Opens M) (g : SmoothMetric n M)
    (x : U) (v w : TangentSpace (𝓡 n) x) :
    (restrictMetric U g).inner x v w = g.inner x.val v w := by
  have h1 := pullbackMetric_inner (Subtype.val : U → M) (contMDiff_coe_opens U)
    (mfderiv_coe_opens_injective U) g x v w
  have hv := mfderiv_coe_opens_apply U x v
  have hw := mfderiv_coe_opens_apply U x w
  have hcast : ∀ (a b : Coordinates n), a = v → b = w → g.inner x.val a b = g.inner x.val v w := by
    rintro _ _ rfl rfl; rfl
  exact h1.trans (hcast _ _ hv hw)

/-- Metric coefficients on an open subset `U` agree with those on `M` on every chart target of `U`. -/
private lemma metricCoefficient_restrictMetric {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (U : TopologicalSpace.Opens M) (g : SmoothMetric n M)
    (p : U) (a b : Fin n) :
    EqOn (metricCoefficient (restrictMetric U g) p a b)
      (metricCoefficient g p.val a b) (chartAt (Coordinates n) p).target := by
  intro z hz
  unfold metricCoefficient
  dsimp only
  rw [restrictMetric_inner]
  have hev : (Subtype.val ∘ (chartAt (Coordinates n) p).symm) =ᶠ[𝓝 z]
      (chartAt (Coordinates n) p.val).symm := by
    filter_upwards [(chartAt (Coordinates n) p).open_target.mem_nhds hz] with w hw
    exact ((chartAt (Coordinates n) p.val).subtypeRestr_symm_eqOn ⟨p⟩ hw).symm
  have hpt : ((chartAt (Coordinates n) p).symm z).val = (chartAt (Coordinates n) p.val).symm z :=
    hev.eq_of_nhds
  have hmd : MDifferentiableAt (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p).symm z :=
    ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := p)).contMDiffAt
      ((chartAt (Coordinates n) p).open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hcomp : (mfderiv (𝓡 n) (𝓡 n) (Subtype.val ∘ (chartAt (Coordinates n) p).symm) z :
      Coordinates n →L[ℝ] Coordinates n) =
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) ((chartAt (Coordinates n) p).symm z)).comp
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p).symm z) :=
    mfderiv_comp z ((contMDiff_coe_opens U _).mdifferentiableAt (by simp)) hmd
  have hder : (mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p).symm z :
      Coordinates n →L[ℝ] Coordinates n) =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p.val).symm z := by
    have h1 : (mfderiv (𝓡 n) (𝓡 n) (Subtype.val ∘ (chartAt (Coordinates n) p).symm) z :
        Coordinates n →L[ℝ] Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p.val).symm z :=
      hev.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)
    ext v
    have hv1 : (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) ((chartAt (Coordinates n) p).symm z)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p).symm z v) : Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p.val).symm z v :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) (hcomp.symm.trans h1)
    rw [mfderiv_coe_opens_apply] at hv1
    exact hv1
  have hda := congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L (EuclideanSpace.single a 1)) hder
  have hdb := congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L (EuclideanSpace.single b 1)) hder
  have hcast : ∀ (z' : M) (_ : z' = (chartAt (Coordinates n) p.val).symm z) (u₁ u₂ : Coordinates n),
      u₁ = mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p.val).symm z (EuclideanSpace.single a 1) →
      u₂ = mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p.val).symm z (EuclideanSpace.single b 1) →
      g.inner z' u₁ u₂ =
      g.inner ((chartAt (Coordinates n) p.val).symm z)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p.val).symm z (EuclideanSpace.single a 1))
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Coordinates n) p.val).symm z (EuclideanSpace.single b 1)) := by
    rintro _ rfl _ _ rfl rfl; rfl
  exact hcast _ hpt _ _ hda hdb

private lemma metricsConvergeSmoothly_restrict {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (U : TopologicalSpace.Opens M) {γSeq : ℕ → SmoothMetric n M} {γ : SmoothMetric n M}
    (hconv : MetricsConvergeSmoothly γSeq γ) :
    MetricsConvergeSmoothly (fun i => restrictMetric U (γSeq i)) (restrictMetric U γ) := by
  intro p a b k K hK hKsub
  have htgt_sub : (chartAt (Coordinates n) p).target ⊆ (chartAt (Coordinates n) p.val).target :=
    (chartAt (Coordinates n) p.val).subtypeRestr_target_subset ⟨p⟩
  have hbase := hconv p.val a b k K hK (hKsub.trans htgt_sub)
  refine tendstoUniformlyOn_congr_eventually ?_ ?_ hbase
  · refine Eventually.of_forall fun m z hz => ?_
    have hev : metricCoefficient (γSeq m) p.val a b =ᶠ[𝓝 z]
        metricCoefficient (restrictMetric U (γSeq m)) p a b := by
      filter_upwards [(chartAt (Coordinates n) p).open_target.mem_nhds (hKsub hz)] with w hw
      exact (metricCoefficient_restrictMetric U (γSeq m) p a b hw).symm
    exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
  · intro z hz
    have hev : metricCoefficient γ p.val a b =ᶠ[𝓝 z]
        metricCoefficient (restrictMetric U γ) p a b := by
      filter_upwards [(chartAt (Coordinates n) p).open_target.mem_nhds (hKsub hz)] with w hw
      exact (metricCoefficient_restrictMetric U γ p a b hw).symm
    exact (hev.iteratedFDeriv ℝ k).eq_of_nhds

/-- Restrict a diffeomorphism preserving an open set `U` to a diffeomorphism of `U`. -/
private def restrictDiffeo {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (U : TopologicalSpace.Opens M) (G : SmoothDiffeomorphism n M)
    (hG : ∀ x : M, x ∈ U ↔ G x ∈ U) : SmoothDiffeomorphism n U where
  toFun x := ⟨G x.val, (hG x.val).mp x.prop⟩
  invFun y := ⟨G.symm y.val, (hG (G.symm y.val)).mpr (by rw [G.apply_symm_apply]; exact y.prop)⟩
  left_inv x := Subtype.ext (G.left_inv x.val)
  right_inv y := Subtype.ext (G.right_inv y.val)
  contMDiff_toFun := by
    intro x
    exact (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 n) (I' := 𝓡 n) U _ x).mp
      ((G.contMDiff x.val).comp x (contMDiff_coe_opens U x))
  contMDiff_invFun := by
    intro y
    exact (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 n) (I' := 𝓡 n) U _ y).mp
      ((G.symm.contMDiff y.val).comp y (contMDiff_coe_opens U y))

private lemma mfderiv_restrictDiffeo {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (U : TopologicalSpace.Opens M) (G : SmoothDiffeomorphism n M)
    (hG : ∀ x : M, x ∈ U ↔ G x ∈ U) (x : U) :
    (mfderiv (𝓡 n) (𝓡 n) (restrictDiffeo U G hG) x : Coordinates n →L[ℝ] Coordinates n) =
      mfderiv (𝓡 n) (𝓡 n) G x.val := by
  have h1 : (Subtype.val ∘ restrictDiffeo U G hG) = (G ∘ Subtype.val) := rfl
  have hl : (mfderiv (𝓡 n) (𝓡 n) (Subtype.val ∘ restrictDiffeo U G hG) x :
      Coordinates n →L[ℝ] Coordinates n) =
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) (restrictDiffeo U G hG x)).comp
        (mfderiv (𝓡 n) (𝓡 n) (restrictDiffeo U G hG) x) :=
    mfderiv_comp x ((contMDiff_coe_opens U _).mdifferentiableAt (by simp))
      ((restrictDiffeo U G hG).mdifferentiable (by simp) x)
  have hr : (mfderiv (𝓡 n) (𝓡 n) (G ∘ Subtype.val) x : Coordinates n →L[ℝ] Coordinates n) =
      (mfderiv (𝓡 n) (𝓡 n) G x.val).comp (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x) :=
    mfderiv_comp x (G.mdifferentiable (by simp) x.val)
      ((contMDiff_coe_opens U x).mdifferentiableAt (by simp))
  rw [h1] at hl
  ext v
  have hlv : (mfderiv (𝓡 n) (𝓡 n) (G ∘ Subtype.val) x v : Coordinates n) =
      mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) (restrictDiffeo U G hG x)
        (mfderiv (𝓡 n) (𝓡 n) (restrictDiffeo U G hG) x v) :=
    congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) hl
  have hrv : (mfderiv (𝓡 n) (𝓡 n) (G ∘ Subtype.val) x v : Coordinates n) =
      mfderiv (𝓡 n) (𝓡 n) G x.val (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v) :=
    congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) hr
  rw [mfderiv_coe_opens_apply] at hlv hrv
  exact hlv.symm.trans hrv

/-- Glue a family of diffeomorphisms of the connected components of `M` into a global
diffeomorphism of `M`. -/
private def glueDiffeos {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (H : ∀ c : ConnectedComponents M, SmoothDiffeomorphism n (componentOpen (n := n) c)) :
    SmoothDiffeomorphism n M where
  toFun x := (H (ConnectedComponents.mk x) ⟨x, rfl⟩).val
  invFun y := ((H (ConnectedComponents.mk y)).symm ⟨y, rfl⟩).val
  left_inv x := by
    set c := ConnectedComponents.mk x
    have hmem : ((H c) ⟨x, rfl⟩).val ∈ componentOpen (n := n) c := ((H c) ⟨x, rfl⟩).prop
    have hceq : ConnectedComponents.mk ((H c) ⟨x, rfl⟩).val = c := hmem
    have hstep : ∀ (c' : ConnectedComponents M) (hc : c' = c) (hx : ((H c) ⟨x, rfl⟩).val ∈ componentOpen (n := n) c'),
        ((H c').symm ⟨((H c) ⟨x, rfl⟩).val, hx⟩).val = x := by
      rintro _ rfl hx
      exact congrArg Subtype.val ((H c).left_inv ⟨x, rfl⟩)
    exact hstep _ hceq rfl
  right_inv y := by
    set c := ConnectedComponents.mk y
    have hmem : ((H c).symm ⟨y, rfl⟩).val ∈ componentOpen (n := n) c := ((H c).symm ⟨y, rfl⟩).prop
    have hceq : ConnectedComponents.mk ((H c).symm ⟨y, rfl⟩).val = c := hmem
    have hstep : ∀ (c' : ConnectedComponents M) (hc : c' = c) (hy : ((H c).symm ⟨y, rfl⟩).val ∈ componentOpen (n := n) c'),
        ((H c') ⟨((H c).symm ⟨y, rfl⟩).val, hy⟩).val = y := by
      rintro _ rfl hy
      exact congrArg Subtype.val ((H c).right_inv ⟨y, rfl⟩)
    exact hstep _ hceq rfl
  contMDiff_toFun := by
    intro x
    set c := ConnectedComponents.mk x
    set U := componentOpen (n := n) c
    have hU : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun z : U => (H c z).val) (⟨x, rfl⟩ : U) :=
      (contMDiff_coe_opens U (H c ⟨x, rfl⟩)).comp (⟨x, rfl⟩ : U) ((H c).contMDiff ⟨x, rfl⟩)
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · have hcont_U : ContinuousAt (fun z : U => (H c z).val) (⟨x, rfl⟩ : U) := hU.continuousAt
      have hcont' : ContinuousAt
          ((fun z : M => (H (ConnectedComponents.mk z) ⟨z, rfl⟩).val) ∘ (Subtype.val : U → M))
          (⟨x, rfl⟩ : U) := by
        refine hcont_U.congr ?_
        filter_upwards with z
        have hcz : ConnectedComponents.mk z.val = c := z.prop
        have hstep : ∀ (c' : ConnectedComponents M) (hc : c' = c) (hz' : z.val ∈ componentOpen (n := n) c'),
            (H c ⟨z.val, z.prop⟩).val = (H c' ⟨z.val, hz'⟩).val := by rintro _ rfl _; rfl
        exact hstep _ hcz rfl
      exact (U.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff).mp hcont'
    · have hU_cd := (contMDiffAt_iff.mp hU).2
      have hsymm := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
        (H := Coordinates n) U (x := (⟨x, rfl⟩ : U))
      have hval_eq : (H c ⟨x, rfl⟩).val = (H (ConnectedComponents.mk x) ⟨x, rfl⟩).val := rfl
      refine hU_cd.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hsymm.filter_mono nhdsWithin_le_nhds] with w hw
        change extChartAt (𝓡 n) ((H c ⟨x, rfl⟩).val)
            ((H (ConnectedComponents.mk ((chartAt (Coordinates n) x).symm w))
              ⟨(chartAt (Coordinates n) x).symm w, rfl⟩).val) =
          extChartAt (𝓡 n) ((H c ⟨x, rfl⟩).val) ((H c ((chartAt (Coordinates n) (⟨x, rfl⟩ : U)).symm w)).val)
        have hpt : (chartAt (Coordinates n) x).symm w =
            ((chartAt (Coordinates n) (⟨x, rfl⟩ : U)).symm w).val := hw
        have hzU : (chartAt (Coordinates n) x).symm w ∈ U :=
          hpt ▸ ((chartAt (Coordinates n) (⟨x, rfl⟩ : U)).symm w).prop
        have hcz : ConnectedComponents.mk ((chartAt (Coordinates n) x).symm w) = c := hzU
        have hstep : ∀ (c' : ConnectedComponents M) (hc : c' = c)
            (hz' : (chartAt (Coordinates n) x).symm w ∈ componentOpen (n := n) c'),
            (H c' ⟨(chartAt (Coordinates n) x).symm w, hz'⟩).val =
              (H c ((chartAt (Coordinates n) (⟨x, rfl⟩ : U)).symm w)).val := by
          rintro _ rfl hz'
          congr 2
          exact Subtype.ext hpt
        rw [hstep _ hcz rfl]
      · have h0 : (chartAt (Coordinates n) x).symm (chartAt (Coordinates n) x x) = x :=
          (chartAt (Coordinates n) x).left_inv (mem_chart_source _ x)
        have h0U : ((chartAt (Coordinates n) (⟨x, rfl⟩ : U)).symm
            (chartAt (Coordinates n) (⟨x, rfl⟩ : U) (⟨x, rfl⟩ : U))) = (⟨x, rfl⟩ : U) :=
          (chartAt (Coordinates n) (⟨x, rfl⟩ : U)).left_inv (mem_chart_source _ (⟨x, rfl⟩ : U))
        change extChartAt (𝓡 n) ((H c ⟨x, rfl⟩).val)
            ((H (ConnectedComponents.mk ((chartAt (Coordinates n) x).symm (chartAt (Coordinates n) x x)))
              ⟨(chartAt (Coordinates n) x).symm (chartAt (Coordinates n) x x), rfl⟩).val) =
          extChartAt (𝓡 n) ((H c ⟨x, rfl⟩).val)
            ((H c ((chartAt (Coordinates n) (⟨x, rfl⟩ : U)).symm
              (chartAt (Coordinates n) (⟨x, rfl⟩ : U) (⟨x, rfl⟩ : U)))).val)
        rw [h0, h0U]
  contMDiff_invFun := by
    intro y
    set c := ConnectedComponents.mk y
    set U := componentOpen (n := n) c
    have hU : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun z : U => ((H c).symm z).val) (⟨y, rfl⟩ : U) :=
      (contMDiff_coe_opens U ((H c).symm ⟨y, rfl⟩)).comp (⟨y, rfl⟩ : U) ((H c).symm.contMDiff ⟨y, rfl⟩)
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · have hcont' : ContinuousAt
          ((fun z : M => ((H (ConnectedComponents.mk z)).symm ⟨z, rfl⟩).val) ∘ (Subtype.val : U → M))
          ⟨y, rfl⟩ := by
        refine hU.continuousAt.congr ?_
        filter_upwards with z
        have hcz : ConnectedComponents.mk z.val = c := z.prop
        have hstep : ∀ (c' : ConnectedComponents M) (hc : c' = c) (hz' : z.val ∈ componentOpen (n := n) c'),
            ((H c).symm ⟨z.val, z.prop⟩).val = ((H c').symm ⟨z.val, hz'⟩).val := by rintro _ rfl _; rfl
        exact hstep _ hcz rfl
      exact (U.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff).mp hcont'
    · have hU_cd := (contMDiffAt_iff.mp hU).2
      have hsymm := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
        (H := Coordinates n) U (x := (⟨y, rfl⟩ : U))
      refine hU_cd.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hsymm.filter_mono nhdsWithin_le_nhds] with w hw
        have hpt : (chartAt (Coordinates n) y).symm w =
            ((chartAt (Coordinates n) (⟨y, rfl⟩ : U)).symm w).val := hw
        have hzU : (chartAt (Coordinates n) y).symm w ∈ U :=
          hpt ▸ ((chartAt (Coordinates n) (⟨y, rfl⟩ : U)).symm w).prop
        have hcz : ConnectedComponents.mk ((chartAt (Coordinates n) y).symm w) = c := hzU
        have hstep : ∀ (c' : ConnectedComponents M) (hc : c' = c)
            (hz' : (chartAt (Coordinates n) y).symm w ∈ componentOpen (n := n) c'),
            ((H c').symm ⟨(chartAt (Coordinates n) y).symm w, hz'⟩).val =
              ((H c).symm ((chartAt (Coordinates n) (⟨y, rfl⟩ : U)).symm w)).val := by
          rintro _ rfl hz'
          congr 2
          exact Subtype.ext hpt
        change extChartAt (𝓡 n) (((H c).symm ⟨y, rfl⟩).val)
            (((H (ConnectedComponents.mk ((chartAt (Coordinates n) y).symm w))).symm
              ⟨(chartAt (Coordinates n) y).symm w, rfl⟩).val) =
          extChartAt (𝓡 n) (((H c).symm ⟨y, rfl⟩).val)
            (((H c).symm ((chartAt (Coordinates n) (⟨y, rfl⟩ : U)).symm w)).val)
        rw [hstep _ hcz rfl]
      · have h0 : (chartAt (Coordinates n) y).symm (chartAt (Coordinates n) y y) = y :=
          (chartAt (Coordinates n) y).left_inv (mem_chart_source _ y)
        have h0U : ((chartAt (Coordinates n) (⟨y, rfl⟩ : U)).symm
            (chartAt (Coordinates n) (⟨y, rfl⟩ : U) (⟨y, rfl⟩ : U))) = (⟨y, rfl⟩ : U) :=
          (chartAt (Coordinates n) (⟨y, rfl⟩ : U)).left_inv (mem_chart_source _ (⟨y, rfl⟩ : U))
        change extChartAt (𝓡 n) (((H c).symm ⟨y, rfl⟩).val)
            (((H (ConnectedComponents.mk ((chartAt (Coordinates n) y).symm (chartAt (Coordinates n) y y)))).symm
              ⟨(chartAt (Coordinates n) y).symm (chartAt (Coordinates n) y y), rfl⟩).val) =
          extChartAt (𝓡 n) (((H c).symm ⟨y, rfl⟩).val)
            (((H c).symm ((chartAt (Coordinates n) (⟨y, rfl⟩ : U)).symm
              (chartAt (Coordinates n) (⟨y, rfl⟩ : U) (⟨y, rfl⟩ : U)))).val)
        rw [h0, h0U]

private lemma glueDiffeos_apply_of_mem {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (H : ∀ c : ConnectedComponents M, SmoothDiffeomorphism n (componentOpen (n := n) c))
    {c : ConnectedComponents M} (x : componentOpen (n := n) c) :
    glueDiffeos H x.val = (H c x).val := by
  have hcx : ConnectedComponents.mk x.val = c := x.prop
  have hstep : ∀ (c' : ConnectedComponents M) (hc : c' = c) (hx' : x.val ∈ componentOpen (n := n) c'),
      (H c' ⟨x.val, hx'⟩).val = (H c x).val := by
    rintro _ rfl hx'; rfl
  exact hstep _ hcx rfl

private lemma mfderiv_glueDiffeos {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (H : ∀ c : ConnectedComponents M, SmoothDiffeomorphism n (componentOpen (n := n) c))
    {c : ConnectedComponents M} (x : componentOpen (n := n) c) :
    (mfderiv (𝓡 n) (𝓡 n) (glueDiffeos H) x.val : Coordinates n →L[ℝ] Coordinates n) =
      mfderiv (𝓡 n) (𝓡 n) (H c) x := by
  have h1 : (glueDiffeos H ∘ (Subtype.val : componentOpen (n := n) c → M)) =
      ((Subtype.val : componentOpen (n := n) c → M) ∘ H c) := by
    ext z; exact glueDiffeos_apply_of_mem H z
  have hl : (mfderiv (𝓡 n) (𝓡 n) (glueDiffeos H ∘ (Subtype.val : componentOpen (n := n) c → M)) x :
      Coordinates n →L[ℝ] Coordinates n) =
      (mfderiv (𝓡 n) (𝓡 n) (glueDiffeos H) x.val).comp
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : componentOpen (n := n) c → M) x) :=
    mfderiv_comp x ((glueDiffeos H).mdifferentiable (by simp) x.val)
      ((contMDiff_coe_opens (componentOpen (n := n) c) x).mdifferentiableAt (by simp))
  have hr : (mfderiv (𝓡 n) (𝓡 n) ((Subtype.val : componentOpen (n := n) c → M) ∘ H c) x :
      Coordinates n →L[ℝ] Coordinates n) =
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : componentOpen (n := n) c → M) (H c x)).comp
        (mfderiv (𝓡 n) (𝓡 n) (H c) x) :=
    mfderiv_comp x
      ((contMDiff_coe_opens (componentOpen (n := n) c) (H c x)).mdifferentiableAt (by simp))
      ((H c).mdifferentiable (by simp) x)
  rw [h1] at hl
  ext v
  have hlv : (mfderiv (𝓡 n) (𝓡 n) ((Subtype.val : componentOpen (n := n) c → M) ∘ H c) x v : Coordinates n) =
      mfderiv (𝓡 n) (𝓡 n) (glueDiffeos H) x.val
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : componentOpen (n := n) c → M) x v) :=
    congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) hl
  have hrv : (mfderiv (𝓡 n) (𝓡 n) ((Subtype.val : componentOpen (n := n) c → M) ∘ H c) x v : Coordinates n) =
      mfderiv (𝓡 n) (𝓡 n) (Subtype.val : componentOpen (n := n) c → M) (H c x)
        (mfderiv (𝓡 n) (𝓡 n) (H c) x v) :=
    congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) hr
  have hcoe_x : (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : componentOpen (n := n) c → M) x v : Coordinates n) = v :=
    mfderiv_coe_opens_apply (componentOpen (n := n) c) x v
  have hcoe_Hx : (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : componentOpen (n := n) c → M) (H c x)
      (mfderiv (𝓡 n) (𝓡 n) (H c) x v) : Coordinates n) = mfderiv (𝓡 n) (𝓡 n) (H c) x v :=
    mfderiv_coe_opens_apply (componentOpen (n := n) c) (H c x) (mfderiv (𝓡 n) (𝓡 n) (H c) x v)
  have hl_simp : (mfderiv (𝓡 n) (𝓡 n) (glueDiffeos H) x.val
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : componentOpen (n := n) c → M) x v) : Coordinates n) =
      mfderiv (𝓡 n) (𝓡 n) (glueDiffeos H) x.val v :=
    congrArg (mfderiv (𝓡 n) (𝓡 n) (glueDiffeos H) x.val) hcoe_x
  rw [hl_simp] at hlv
  rw [hcoe_Hx] at hrv
  exact hlv.symm.trans hrv

/-- Gluing conformal self-maps across connected components yields a global conformal self-map. -/
private lemma isConformalSelfMap_glueDiffeos {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric n M)
    (H : ∀ c : ConnectedComponents M, SmoothDiffeomorphism n (componentOpen (n := n) c))
    (hH : ∀ c, IsConformalSelfMap (restrictMetric (componentOpen (n := n) c) g) (H c)) :
    IsConformalSelfMap g (glueDiffeos H) := by
  choose v hv hres using hH
  refine ⟨fun x => v (ConnectedComponents.mk x) ⟨x, rfl⟩,
    fun x => hv (ConnectedComponents.mk x) ⟨x, rfl⟩, ?_⟩
  intro x a b
  set c := ConnectedComponents.mk x
  let hx : x ∈ componentOpen (n := n) c := rfl
  let x' : componentOpen (n := n) c := ⟨x, hx⟩
  have h1 := hres c x' a b
  have h1' : g.inner x a b = v c x' ^ 2 *
      g.inner (H c x').val (mfderiv (𝓡 n) (𝓡 n) (H c) x' a)
        (mfderiv (𝓡 n) (𝓡 n) (H c) x' b) := by
    have hL := restrictMetric_inner (componentOpen (n := n) c) g x' a b
    have hR := restrictMetric_inner (componentOpen (n := n) c) g (H c x')
      (mfderiv (𝓡 n) (𝓡 n) (H c) x' a) (mfderiv (𝓡 n) (𝓡 n) (H c) x' b)
    exact hL.symm.trans (h1.trans (congrArg (fun t => v c x' ^ 2 * t) hR))
  have hval : glueDiffeos H x = (H c x').val := rfl
  have hder := mfderiv_glueDiffeos H x'
  have hda := congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L a) hder
  have hdb := congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L b) hder
  have hcast : ∀ (u₁ u₂ : Coordinates n),
      u₁ = mfderiv (𝓡 n) (𝓡 n) (H c) x' a → u₂ = mfderiv (𝓡 n) (𝓡 n) (H c) x' b →
      g.inner (glueDiffeos H x) u₁ u₂ =
        g.inner (H c x').val (mfderiv (𝓡 n) (𝓡 n) (H c) x' a)
          (mfderiv (𝓡 n) (𝓡 n) (H c) x' b) := by
    rintro _ _ rfl rfl; rw [hval]
  exact h1'.trans (congrArg (fun t => v c x' ^ 2 * t) (hcast _ _ hda hdb).symm)

/-- If component-preserving smooth maps `hSeq m` converge smoothly to `h` on each connected
component `U_c`, then `hSeq m` converges smoothly to `h` globally on `M`. -/
private lemma mapsConvergeSmoothly_of_components {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    {hSeq : ℕ → M → M} {h : M → M}
    (hhSeq : ∀ m, ContMDiff (𝓡 n) (𝓡 n) ∞ (hSeq m))
    (hh : ContMDiff (𝓡 n) (𝓡 n) ∞ h)
    (hpres : ∀ m (c : ConnectedComponents M) (x : componentOpen (n := n) c),
      hSeq m x.val ∈ componentOpen (n := n) c)
    (hpres_lim : ∀ (c : ConnectedComponents M) (x : componentOpen (n := n) c),
      h x.val ∈ componentOpen (n := n) c)
    (hcomp : ∀ c : ConnectedComponents M,
      MapsConvergeSmoothly (n := n)
        (fun m (x : componentOpen (n := n) c) => (⟨hSeq m x.val, hpres m c x⟩ : componentOpen (n := n) c))
        (fun (x : componentOpen (n := n) c) => (⟨h x.val, hpres_lim c x⟩ : componentOpen (n := n) c))) :
    MapsConvergeSmoothly (n := n) hSeq h := by
  dsimp only [MapsConvergeSmoothly]
  intro p q K hK hKsub hmaps
  set χ := chartAt (Coordinates n) p
  set ψ := chartAt (Coordinates n) q
  have hloc : ∀ z : Coordinates n, ∃ (r : ℝ), 0 < r ∧
      (z ∈ K →
        Metric.closedBall z r ⊆ χ.target ∧
        ∀ w ∈ Metric.closedBall z r,
          χ.symm w ∈ componentOpen (n := n) (ConnectedComponents.mk (χ.symm z)) ∧
          χ.symm w ∈ (chartAt (Coordinates n) (χ.symm z)).source ∧
          h (χ.symm w) ∈ (chartAt (Coordinates n) (h (χ.symm z))).source ∧
          h (χ.symm w) ∈ ψ.source) := by
    intro z
    by_cases hz : z ∈ K
    · set x₀ := χ.symm z
      set c := ConnectedComponents.mk x₀
      set U := componentOpen (n := n) c
      set φx := chartAt (Coordinates n) x₀
      set φy := chartAt (Coordinates n) (h x₀)
      have hopen : IsOpen (χ.target ∩ χ.symm ⁻¹'
          ((U : Set M) ∩ φx.source ∩ h ⁻¹' (φy.source ∩ ψ.source))) :=
        χ.isOpen_inter_preimage_symm
          ((U.isOpen.inter φx.open_source).inter
            ((φy.open_source.inter ψ.open_source).preimage hh.continuous))
      have hz_in : z ∈ χ.target ∩ χ.symm ⁻¹'
          ((U : Set M) ∩ φx.source ∩ h ⁻¹' (φy.source ∩ ψ.source)) :=
        ⟨hKsub hz, ⟨rfl, mem_chart_source _ x₀⟩, ⟨mem_chart_source _ (h x₀), hmaps hz⟩⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hz_in
      refine ⟨r / 2, half_pos hr, fun _ => ⟨fun w hw => (hball (Metric.closedBall_subset_ball (half_lt_self hr) hw)).1, ?_⟩⟩
      intro w hw
      have hmem := (hball (Metric.closedBall_subset_ball (half_lt_self hr) hw)).2
      exact ⟨hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2⟩
    · exact ⟨1, one_pos, fun h' => (hz h').elim⟩
  choose r hr_pos hr_spec using hloc
  have hcover : K ⊆ ⋃ z ∈ K, Metric.ball z (r z) := fun z hz =>
    mem_biUnion hz (Metric.mem_ball_self (hr_pos z))
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun z _ => Metric.isOpen_ball) hcover
  let sf : Finset (Coordinates n) := hs_fin.toFinset
  have hsf_mem : ∀ z, z ∈ sf ↔ z ∈ s := fun z => hs_fin.mem_toFinset
  have hpiece : ∀ z ∈ sf,
      let Kz := K ∩ Metric.closedBall z (r z)
      (∀ᶠ m in atTop, MapsTo (hSeq m ∘ χ.symm) Kz ψ.source) ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun m => iteratedFDeriv ℝ k (ψ ∘ hSeq m ∘ χ.symm))
        (iteratedFDeriv ℝ k (ψ ∘ h ∘ χ.symm)) atTop Kz := by
    intro z hz
    have hzK : z ∈ K := hsK ((hsf_mem z).mp hz)
    obtain ⟨hr_tgt, hr_props⟩ := hr_spec z hzK
    set Kz := K ∩ Metric.closedBall z (r z)
    have hKz_comp : IsCompact Kz := (isCompact_closedBall z _).inter_left hK.isClosed
    have hKz_sub : Kz ⊆ χ.target := fun w hw => hr_tgt hw.2
    set x₀ := χ.symm z
    set c := ConnectedComponents.mk x₀
    set U := componentOpen (n := n) c
    set xU : U := ⟨x₀, rfl⟩
    set yU : U := ⟨h x₀, hpres_lim c xU⟩
    set α : Coordinates n → Coordinates n := chartAt (Coordinates n) x₀ ∘ χ.symm
    have hα_sm : ContDiffOn ℝ ∞ α (χ.target ∩ χ.symm ⁻¹' (chartAt (Coordinates n) x₀).source) :=
      contDiffOn_chart_comp contMDiff_id p x₀
    have hKz_αdom : Kz ⊆ χ.target ∩ χ.symm ⁻¹' (chartAt (Coordinates n) x₀).source :=
      fun w hw => ⟨hKz_sub hw, (hr_props w hw.2).2.1⟩
    have hα_cont : ContinuousOn α Kz := hα_sm.continuousOn.mono hKz_αdom
    have hα_at : ∀ w ∈ Kz, ContDiffAt ℝ ∞ α w := fun w hw =>
      (hα_sm w (hKz_αdom hw)).contDiffAt
        ((χ.isOpen_inter_preimage_symm (chartAt (Coordinates n) x₀).open_source).mem_nhds (hKz_αdom hw))
    set L : Set (Coordinates n) := α '' Kz
    have hL_comp : IsCompact L := hKz_comp.image_of_continuousOn hα_cont
    have hL_tgt : L ⊆ (chartAt (Coordinates n) xU).target := by
      rintro _ ⟨w, hw, rfl⟩
      have hwU : χ.symm w ∈ U := (hr_props w hw.2).1
      have hwx : χ.symm w ∈ (chartAt (Coordinates n) x₀).source := (hr_props w hw.2).2.1
      change (chartAt (Coordinates n) x₀) (χ.symm w) ∈
        ((chartAt (Coordinates n) x₀).subtypeRestr ⟨xU⟩).target
      exact (chartAt (Coordinates n) x₀).map_subtype_source ⟨xU⟩ (x := ⟨χ.symm w, hwU⟩) hwx
    have hL_maps : MapsTo ((fun (x : U) => (⟨h x.val, hpres_lim c x⟩ : U)) ∘ (chartAt (Coordinates n) xU).symm)
        L (chartAt (Coordinates n) yU).source := by
      rintro _ ⟨w, hw, rfl⟩
      have hpt : ((chartAt (Coordinates n) xU).symm (α w)).val = χ.symm w := by
        have hmem := hL_tgt ⟨w, hw, rfl⟩
        have hsym : ((chartAt (Coordinates n) xU).symm (α w)).val =
            (chartAt (Coordinates n) x₀).symm (α w) :=
          ((chartAt (Coordinates n) x₀).subtypeRestr_symm_eqOn ⟨xU⟩ hmem).symm
        rw [hsym]
        exact (chartAt (Coordinates n) x₀).left_inv (hr_props w hw.2).2.1
      change (⟨h (((chartAt (Coordinates n) xU).symm (α w)).val), _⟩ : U) ∈
        ((chartAt (Coordinates n) (h x₀)).subtypeRestr ⟨yU⟩).source
      refine ⟨trivial, ?_⟩
      change h (((chartAt (Coordinates n) xU).symm (α w)).val) ∈ (chartAt (Coordinates n) (h x₀)).source
      rw [hpt]
      exact (hr_props w hw.2).2.2.1
    obtain ⟨hm_yU, hm_conv_U⟩ := hcomp c xU yU L hL_comp hL_tgt hL_maps
    set vSeq : ℕ → Coordinates n → Coordinates n := fun m =>
      chartAt (Coordinates n) yU ∘
        (fun x : U => (⟨hSeq m x.val, hpres m c x⟩ : U)) ∘ (chartAt (Coordinates n) xU).symm
    set v : Coordinates n → Coordinates n :=
      chartAt (Coordinates n) yU ∘
        (fun x : U => (⟨h x.val, hpres_lim c x⟩ : U)) ∘ (chartAt (Coordinates n) xU).symm
    have hSeqU_sm : ∀ m, ContMDiff (𝓡 n) (𝓡 n) ∞
        (fun x : U => (⟨hSeq m x.val, hpres m c x⟩ : U)) := fun m x =>
      (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 n) (I' := 𝓡 n) U _ x).mp
        ((hhSeq m x.val).comp x (contMDiff_coe_opens U x))
    have hlimU_sm : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun x : U => (⟨h x.val, hpres_lim c x⟩ : U)) := fun x =>
      (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 n) (I' := 𝓡 n) U _ x).mp
        ((hh x.val).comp x (contMDiff_coe_opens U x))
    have hv_sm : ∀ᶠ m in atTop, ∀ y ∈ L, ContDiffAt ℝ ∞ (vSeq m) y := by
      filter_upwards [hm_yU] with m hm y hy
      have hO : IsOpen ((chartAt (Coordinates n) xU).target ∩
          (chartAt (Coordinates n) xU).symm ⁻¹'
            ((fun x : U => (⟨hSeq m x.val, hpres m c x⟩ : U)) ⁻¹' (chartAt (Coordinates n) yU).source)) :=
        (chartAt (Coordinates n) xU).isOpen_inter_preimage_symm
          ((chartAt (Coordinates n) yU).open_source.preimage (hSeqU_sm m).continuous)
      exact (contDiffOn_chart_comp (hSeqU_sm m) xU yU y ⟨hL_tgt hy, hm hy⟩).contDiffAt
        (hO.mem_nhds ⟨hL_tgt hy, hm hy⟩)
    have hv0_sm : ∀ y ∈ L, ContDiffAt ℝ ∞ v y := fun y hy => by
      have hO : IsOpen ((chartAt (Coordinates n) xU).target ∩
          (chartAt (Coordinates n) xU).symm ⁻¹'
            ((fun x : U => (⟨h x.val, hpres_lim c x⟩ : U)) ⁻¹' (chartAt (Coordinates n) yU).source)) :=
        (chartAt (Coordinates n) xU).isOpen_inter_preimage_symm
          ((chartAt (Coordinates n) yU).open_source.preimage hlimU_sm.continuous)
      exact (contDiffOn_chart_comp hlimU_sm xU yU y ⟨hL_tgt hy, hL_maps hy⟩).contDiffAt
        (hO.mem_nhds ⟨hL_tgt hy, hL_maps hy⟩)
    have hright : ∀ k : ℕ, TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (vSeq m ∘ α))
        (iteratedFDeriv ℝ k (v ∘ α)) atTop Kz := fun k =>
      tendstoUniformlyOn_iteratedFDeriv_comp_right k hKz_comp hα_at hv_sm hv0_sm
        (fun j _ => hm_conv_U j)
    set φy := chartAt (Coordinates n) (h x₀)
    set β : Coordinates n → Coordinates n := ψ ∘ φy.symm
    set V : Set (Coordinates n) := φy.target ∩ φy.symm ⁻¹' ψ.source
    have hV_open : IsOpen V := φy.isOpen_inter_preimage_symm ψ.open_source
    have hβ_sm : ContDiffOn ℝ ∞ β V := contDiffOn_chart_comp contMDiff_id (h x₀) q
    have hva_eq : ∀ w ∈ Kz, (v ∘ α) w = φy (h (χ.symm w)) := by
      intro w hw
      have hmem := hL_tgt ⟨w, hw, rfl⟩
      have hpt : ((chartAt (Coordinates n) xU).symm (α w)).val = χ.symm w := by
        have hsym : ((chartAt (Coordinates n) xU).symm (α w)).val =
            (chartAt (Coordinates n) x₀).symm (α w) :=
          ((chartAt (Coordinates n) x₀).subtypeRestr_symm_eqOn ⟨xU⟩ hmem).symm
        rw [hsym]
        exact (chartAt (Coordinates n) x₀).left_inv (hr_props w hw.2).2.1
      change φy (h (((chartAt (Coordinates n) xU).symm (α w)).val)) = φy (h (χ.symm w))
      rw [hpt]
    have hvma_eq : ∀ m, ∀ w ∈ Kz, (vSeq m ∘ α) w = φy (hSeq m (χ.symm w)) := by
      intro m w hw
      have hmem := hL_tgt ⟨w, hw, rfl⟩
      have hpt : ((chartAt (Coordinates n) xU).symm (α w)).val = χ.symm w := by
        have hsym : ((chartAt (Coordinates n) xU).symm (α w)).val =
            (chartAt (Coordinates n) x₀).symm (α w) :=
          ((chartAt (Coordinates n) x₀).subtypeRestr_symm_eqOn ⟨xU⟩ hmem).symm
        rw [hsym]
        exact (chartAt (Coordinates n) x₀).left_inv (hr_props w hw.2).2.1
      change φy (hSeq m (((chartAt (Coordinates n) xU).symm (α w)).val)) = φy (hSeq m (χ.symm w))
      rw [hpt]
    have hva_maps : MapsTo (v ∘ α) Kz V := by
      intro w hw
      rw [hva_eq w hw]
      have h1 : h (χ.symm w) ∈ φy.source := (hr_props w hw.2).2.2.1
      have h2 : h (χ.symm w) ∈ ψ.source := (hr_props w hw.2).2.2.2
      exact ⟨φy.map_source h1, by change φy.symm (φy (h (χ.symm w))) ∈ ψ.source; rwa [φy.left_inv h1]⟩
    have hva_sm : ∀ w ∈ Kz, ContDiffAt ℝ ∞ (v ∘ α) w := fun w hw =>
      (hv0_sm (α w) ⟨w, hw, rfl⟩).comp w (hα_at w hw)
    have hvma_sm : ∀ᶠ m in atTop, ∀ w ∈ Kz, ContDiffAt ℝ ∞ (vSeq m ∘ α) w := by
      filter_upwards [hv_sm] with m hm w hw
      exact (hm (α w) ⟨w, hw, rfl⟩).comp w (hα_at w hw)
    have hvma_V : ∀ᶠ m in atTop, MapsTo (vSeq m ∘ α) Kz V := by
      have hcomp_img : IsCompact ((v ∘ α) '' Kz) :=
        hKz_comp.image_of_continuousOn fun w hw => (hva_sm w hw).continuousAt.continuousWithinAt
      obtain ⟨δ, hδ, hthick⟩ := hcomp_img.exists_thickening_subset_open hV_open hva_maps.image_subset
      have h0 := tendstoUniformlyOn_zero_iff.mp (hright 0)
      rw [Metric.tendstoUniformlyOn_iff] at h0
      filter_upwards [h0 δ hδ] with m hm w hw
      exact hthick <| Metric.ball_subset_thickening (E := (v ∘ α) '' Kz)
          (x := (v ∘ α) w) ⟨w, hw, rfl⟩ δ <| by
        rw [Metric.mem_ball, dist_comm]
        exact hm w hw
    have hmaps_ev : ∀ᶠ m in atTop, MapsTo (hSeq m ∘ χ.symm) Kz ψ.source := by
      filter_upwards [hm_yU, hvma_V] with m hm1 hm2 w hw
      have hmem := hL_tgt ⟨w, hw, rfl⟩
      have hpt : ((chartAt (Coordinates n) xU).symm (α w)).val = χ.symm w := by
        have hsym : ((chartAt (Coordinates n) xU).symm (α w)).val =
            (chartAt (Coordinates n) x₀).symm (α w) :=
          ((chartAt (Coordinates n) x₀).subtypeRestr_symm_eqOn ⟨xU⟩ hmem).symm
        rw [hsym]
        exact (chartAt (Coordinates n) x₀).left_inv (hr_props w hw.2).2.1
      have h1 : hSeq m (χ.symm w) ∈ φy.source := by
        have hsrc := (hm1 ⟨w, hw, rfl⟩).2
        change hSeq m (((chartAt (Coordinates n) xU).symm (α w)).val) ∈ φy.source at hsrc
        rwa [hpt] at hsrc
      have h2 : φy.symm (φy (hSeq m (χ.symm w))) ∈ ψ.source := by
        have := (hm2 hw).2
        rwa [hvma_eq m w hw] at this
      rwa [φy.left_inv h1] at h2
    refine ⟨hmaps_ev, fun k => ?_⟩
    have hleft := tendstoUniformlyOn_iteratedFDeriv_comp_left k hV_open hβ_sm hKz_comp
      hvma_sm hva_sm hva_maps hvma_V (fun j _ => hright j)
    refine tendstoUniformlyOn_congr_eventually ?_ ?_ hleft
    · filter_upwards [hm_yU] with m hm w hw
      have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' ((U : Set M) ∩ (chartAt (Coordinates n) x₀).source ∩
          hSeq m ⁻¹' φy.source)) :=
        χ.isOpen_inter_preimage_symm
          ((U.isOpen.inter (chartAt (Coordinates n) x₀).open_source).inter
            (φy.open_source.preimage (hhSeq m).continuous))
      have hmem := hL_tgt ⟨w, hw, rfl⟩
      have hpt : ((chartAt (Coordinates n) xU).symm (α w)).val = χ.symm w := by
        have hsym : ((chartAt (Coordinates n) xU).symm (α w)).val =
            (chartAt (Coordinates n) x₀).symm (α w) :=
          ((chartAt (Coordinates n) x₀).subtypeRestr_symm_eqOn ⟨xU⟩ hmem).symm
        rw [hsym]
        exact (chartAt (Coordinates n) x₀).left_inv (hr_props w hw.2).2.1
      have hw_phi : hSeq m (χ.symm w) ∈ φy.source := by
        have hsrc := (hm ⟨w, hw, rfl⟩).2
        change hSeq m (((chartAt (Coordinates n) xU).symm (α w)).val) ∈ φy.source at hsrc
        rwa [hpt] at hsrc
      have hev : (β ∘ (vSeq m ∘ α)) =ᶠ[𝓝 w] (ψ ∘ hSeq m ∘ χ.symm) := by
        filter_upwards [hO.mem_nhds ⟨hKz_sub hw, ⟨(hr_props w hw.2).1,
            (hr_props w hw.2).2.1⟩, hw_phi⟩] with w' hw'
        have hmem' : α w' ∈ (chartAt (Coordinates n) xU).target :=
          (chartAt (Coordinates n) x₀).map_subtype_source ⟨xU⟩ (x := ⟨χ.symm w', hw'.2.1.1⟩) hw'.2.1.2
        have hpt' : ((chartAt (Coordinates n) xU).symm (α w')).val = χ.symm w' := by
          have hsym' : ((chartAt (Coordinates n) xU).symm (α w')).val =
              (chartAt (Coordinates n) x₀).symm (α w') :=
            ((chartAt (Coordinates n) x₀).subtypeRestr_symm_eqOn ⟨xU⟩ hmem').symm
          rw [hsym']
          exact (chartAt (Coordinates n) x₀).left_inv hw'.2.1.2
        change ψ (φy.symm (φy (hSeq m (((chartAt (Coordinates n) xU).symm (α w')).val)))) =
          ψ (hSeq m (χ.symm w'))
        rw [hpt', φy.left_inv hw'.2.2]
      exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
    · intro w hw
      have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' ((U : Set M) ∩ (chartAt (Coordinates n) x₀).source ∩
          h ⁻¹' φy.source)) :=
        χ.isOpen_inter_preimage_symm
          ((U.isOpen.inter (chartAt (Coordinates n) x₀).open_source).inter
            (φy.open_source.preimage hh.continuous))
      have hev : (β ∘ (v ∘ α)) =ᶠ[𝓝 w] (ψ ∘ h ∘ χ.symm) := by
        filter_upwards [hO.mem_nhds ⟨hKz_sub hw, ⟨(hr_props w hw.2).1,
            (hr_props w hw.2).2.1⟩, (hr_props w hw.2).2.2.1⟩] with w' hw'
        have hmem' : α w' ∈ (chartAt (Coordinates n) xU).target :=
          (chartAt (Coordinates n) x₀).map_subtype_source ⟨xU⟩ (x := ⟨χ.symm w', hw'.2.1.1⟩) hw'.2.1.2
        have hpt' : ((chartAt (Coordinates n) xU).symm (α w')).val = χ.symm w' := by
          have hsym' : ((chartAt (Coordinates n) xU).symm (α w')).val =
              (chartAt (Coordinates n) x₀).symm (α w') :=
            ((chartAt (Coordinates n) x₀).subtypeRestr_symm_eqOn ⟨xU⟩ hmem').symm
          rw [hsym']
          exact (chartAt (Coordinates n) x₀).left_inv hw'.2.1.2
        change ψ (φy.symm (φy (h (((chartAt (Coordinates n) xU).symm (α w')).val)))) =
          ψ (h (χ.symm w'))
        rw [hpt', φy.left_inv hw'.2.2]
      exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
  constructor
  · have hall : ∀ᶠ m in atTop, ∀ z ∈ sf,
        MapsTo (hSeq m ∘ χ.symm) (K ∩ Metric.closedBall z (r z)) ψ.source :=
      (Finset.eventually_all sf).mpr fun z hz => (hpiece z hz).1
    filter_upwards [hall] with m hm w hw
    obtain ⟨z, hzs, hball⟩ := mem_iUnion₂.mp (hs_cov hw)
    exact hm z ((hsf_mem z).mpr hzs) ⟨hw, Metric.ball_subset_closedBall hball⟩
  · intro k
    have hunion : TendstoUniformlyOn
        (fun m => iteratedFDeriv ℝ k (ψ ∘ hSeq m ∘ χ.symm))
        (iteratedFDeriv ℝ k (ψ ∘ h ∘ χ.symm)) atTop
        (⋃ z ∈ (sf : Set (Coordinates n)), K ∩ Metric.closedBall z (r z)) :=
      tendstoUniformlyOn_finset_biUnion sf (fun z => K ∩ Metric.closedBall z (r z))
        fun z hz => (hpiece z hz).2 k
    refine hunion.mono fun w hw => ?_
    obtain ⟨z, hzs, hball⟩ := mem_iUnion₂.mp (hs_cov hw)
    exact mem_biUnion ((hsf_mem z).mpr hzs) ⟨hw, Metric.ball_subset_closedBall hball⟩

/-- Subsequence invariance of `MetricsConvergeSmoothly`. -/
private lemma metricsConvergeSmoothly_comp_strictMono {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    {γSeq : ℕ → SmoothMetric n M} {γ : SmoothMetric n M}
    (hconv : MetricsConvergeSmoothly γSeq γ) {subseq : ℕ → ℕ} (hmono : StrictMono subseq) :
    MetricsConvergeSmoothly (fun i => γSeq (subseq i)) γ := fun p a b k K hK hKsub u hu =>
  hmono.tendsto_atTop.eventually (hconv p a b k K hK hKsub u hu)

/-- Subsequence invariance of `MapsConvergeSmoothly`. -/
private lemma mapsConvergeSmoothly_comp_strictMono {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    {hSeq : ℕ → M → M} {h : M → M}
    (hconv : MapsConvergeSmoothly (n := n) hSeq h) {subseq : ℕ → ℕ} (hmono : StrictMono subseq) :
    MapsConvergeSmoothly (n := n) (fun i => hSeq (subseq i)) h := by
  dsimp only [MapsConvergeSmoothly] at hconv ⊢
  intro p q K hK hKsub hmaps
  obtain ⟨hev, hk⟩ := hconv p q K hK hKsub hmaps
  exact ⟨hmono.tendsto_atTop.eventually hev,
    fun k u hu => hmono.tendsto_atTop.eventually (hk k u hu)⟩

/-- Unconditional Disconnected -> Connected reduction on `Type 0`: proving the conjecture for
every compact connected nonempty smooth `n`-manifold proves it for every compact smooth
`n`-manifold. -/
private theorem main_of_connected {n : ℕ}
    (hconn : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [Nonempty M]
      [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
      (g γ : SmoothMetric n M) (γSeq : ℕ → SmoothMetric n M)
      (F : ℕ → SmoothDiffeomorphism n M) (u : ℕ → M → ℝ),
      (∀ i x, 0 < u i x) →
      (∀ i, IsRescaledPullback g (γSeq i) (F i) (u i)) →
      MetricsConvergeSmoothly γSeq γ →
      ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism n M)
          (limitMap : SmoothDiffeomorphism n M),
        StrictMono subseq ∧
        (∀ i, IsConformalSelfMap g (C i)) ∧
        MapsConvergeSmoothly (n := n) (fun i x => C i (F (subseq i) x)) limitMap)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    (g γ : SmoothMetric n M) (γSeq : ℕ → SmoothMetric n M)
    (F : ℕ → SmoothDiffeomorphism n M) (u : ℕ → M → ℝ)
    (hu : ∀ i x, 0 < u i x)
    (hF : ∀ i, IsRescaledPullback g (γSeq i) (F i) (u i))
    (hconv : MetricsConvergeSmoothly γSeq γ) :
    ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism n M)
        (limitMap : SmoothDiffeomorphism n M),
      StrictMono subseq ∧
      (∀ i, IsConformalSelfMap g (C i)) ∧
      MapsConvergeSmoothly (n := n) (fun i x => C i (F (subseq i) x)) limitMap := by
  classical
  have : Finite (ConnectedComponents M) := finite_connectedComponents_manifold (n := n)
  let : Fintype (ConnectedComponents M) := Fintype.ofFinite _
  -- Each diffeomorphism F i induces a map on ConnectedComponents M; stabilize it by pigeonhole.
  let compMap : ℕ → ConnectedComponents M → ConnectedComponents M :=
    fun i => Quotient.lift (fun x : M => ConnectedComponents.mk (F i x)) (fun x y hxy => by
      have hconn_img : IsConnected ((F i) '' connectedComponent x) :=
        isConnected_connectedComponent.image (F i) (F i).continuous.continuousOn
      have hmem_x : F i x ∈ (F i) '' connectedComponent x := ⟨x, mem_connectedComponent, rfl⟩
      have hxy' : connectedComponent x = connectedComponent y := hxy
      have hmem_y : F i y ∈ (F i) '' connectedComponent x :=
        ⟨y, connectedComponent_eq_iff_mem.mp hxy'.symm, rfl⟩
      exact connectedComponents_mk_eq_iff.mpr
        (connectedComponent_eq
          (hconn_img.isPreconnected.subset_connectedComponent hmem_x hmem_y)))
  obtain ⟨subseq₀, hmono₀, hconst₀⟩ := exists_strictMono_const_of_finite compMap
  let F₀ : SmoothDiffeomorphism n M := F (subseq₀ 0)
  let g' : SmoothMetric n M := pullbackMetricDiffeo F₀ g
  let G : ℕ → SmoothDiffeomorphism n M := fun i => (F (subseq₀ i)).trans F₀.symm
  -- Each G i preserves every connected component of M.
  have hG_pres : ∀ i (c : ConnectedComponents M) (x : M),
      x ∈ componentOpen (n := n) c ↔ G i x ∈ componentOpen (n := n) c := by
    have hG_mk : ∀ i (x : M), ConnectedComponents.mk (G i x) = ConnectedComponents.mk x := by
      intro i x
      have h1 : ConnectedComponents.mk (F₀ (G i x)) = ConnectedComponents.mk (F (subseq₀ i) x) := by
        change ConnectedComponents.mk (F₀ (F₀.symm (F (subseq₀ i) x))) = _
        rw [F₀.apply_symm_apply]
      have h2 : compMap (subseq₀ 0) (ConnectedComponents.mk (G i x)) =
          compMap (subseq₀ i) (ConnectedComponents.mk x) := h1
      rw [hconst₀ i] at h2
      have hinj : Function.Injective (compMap (subseq₀ 0)) := by
        intro c₁ c₂ heq
        obtain ⟨a, rfl⟩ := Quotient.exists_rep c₁
        obtain ⟨b, rfl⟩ := Quotient.exists_rep c₂
        have hconn_eq : connectedComponent (F₀ a) = connectedComponent (F₀ b) :=
          connectedComponents_mk_eq_iff.mp heq
        have hpre : IsConnected (F₀.symm '' connectedComponent (F₀ a)) :=
          isConnected_connectedComponent.image F₀.symm F₀.symm.continuous.continuousOn
        have ha : a ∈ F₀.symm '' connectedComponent (F₀ a) :=
          ⟨F₀ a, mem_connectedComponent, F₀.left_inv a⟩
        have hb : b ∈ F₀.symm '' connectedComponent (F₀ a) :=
          ⟨F₀ b, hconn_eq ▸ mem_connectedComponent, F₀.left_inv b⟩
        exact connectedComponents_mk_eq_iff.mpr
          (connectedComponent_eq
            (hpre.isPreconnected.subset_connectedComponent ha hb))
      exact hinj h2
    intro i c x
    change ConnectedComponents.mk x = c ↔ ConnectedComponents.mk (G i x) = c
    rw [hG_mk i x]
  have hG_pull : ∀ i, IsRescaledPullback g' (γSeq (subseq₀ i)) (G i) (u (subseq₀ i)) := by
    intro i x a b
    have hcomp : ((mfderiv (𝓡 n) (𝓡 n) F₀ (G i x)).comp (mfderiv (𝓡 n) (𝓡 n) (G i) x) :
        Coordinates n →L[ℝ] Coordinates n) = mfderiv (𝓡 n) (𝓡 n) (F (subseq₀ i)) x := by
      have h0 := (mfderiv_comp x (F₀.mdifferentiable (by simp) (G i x))
        ((G i).mdifferentiable (by simp) x)).symm
      have heq : (F₀ ∘ G i) = F (subseq₀ i) := by
        ext z; exact F₀.right_inv (F (subseq₀ i) z)
      rw [heq] at h0
      exact h0
    have hpt : F₀ (G i x) = F (subseq₀ i) x := F₀.right_inv _
    have hda : (mfderiv (𝓡 n) (𝓡 n) F₀ (G i x) (mfderiv (𝓡 n) (𝓡 n) (G i) x a) : Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) (F (subseq₀ i)) x a :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L a) hcomp
    have hdb : (mfderiv (𝓡 n) (𝓡 n) F₀ (G i x) (mfderiv (𝓡 n) (𝓡 n) (G i) x b) : Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) (F (subseq₀ i)) x b :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L b) hcomp
    have h1 := hF (subseq₀ i) x a b
    dsimp only [g', pullbackMetricDiffeo] at h1 ⊢
    rw [pullbackMetric_inner, h1]
    congr 1
    have hcast : ∀ (z : M) (_ : z = F (subseq₀ i) x) (u₁ u₂ : Coordinates n),
        u₁ = mfderiv (𝓡 n) (𝓡 n) (F (subseq₀ i)) x a →
        u₂ = mfderiv (𝓡 n) (𝓡 n) (F (subseq₀ i)) x b →
        g.inner (F (subseq₀ i) x) (mfderiv (𝓡 n) (𝓡 n) (F (subseq₀ i)) x a)
          (mfderiv (𝓡 n) (𝓡 n) (F (subseq₀ i)) x b) = g.inner z u₁ u₂ := by
      rintro _ rfl _ _ rfl rfl; rfl
    exact hcast _ hpt _ _ hda hdb
  have hconv' : MetricsConvergeSmoothly (fun i => γSeq (subseq₀ i)) γ :=
    metricsConvergeSmoothly_comp_strictMono hconv hmono₀
  -- Finite induction over subsets of ConnectedComponents M to extract ONE common subsequence!
  have hfin_ind : ∀ (S : Finset (ConnectedComponents M)),
      ∃ (sub : ℕ → ℕ), StrictMono sub ∧
        ∀ c ∈ S,
          ∃ (Cc : ℕ → SmoothDiffeomorphism n (componentOpen (n := n) c))
            (Lc : SmoothDiffeomorphism n (componentOpen (n := n) c)),
            (∀ i, IsConformalSelfMap (restrictMetric (componentOpen (n := n) c) g') (Cc i)) ∧
            MapsConvergeSmoothly (n := n)
              (fun i (x : componentOpen (n := n) c) =>
                Cc i (restrictDiffeo (componentOpen (n := n) c) (G (sub i)) (hG_pres (sub i) c) x))
              Lc := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨id, strictMono_id, fun _ hc => (Finset.notMem_empty _ hc).elim⟩
    | @insert c₀ S' hc₀ ih =>
      obtain ⟨sub₁, hmono₁, hS'⟩ := ih
      set U := componentOpen (n := n) c₀
      have : CompactSpace U := compactSpace_componentOpen (n := n) c₀
      have : ConnectedSpace U := connectedSpace_componentOpen (n := n) c₀
      have : Nonempty U := nonempty_componentOpen (n := n) c₀
      let Gc : ℕ → SmoothDiffeomorphism n U :=
        fun i => restrictDiffeo U (G (sub₁ i)) (hG_pres (sub₁ i) c₀)
      have hGc_pull : ∀ i, IsRescaledPullback (restrictMetric U g')
          (restrictMetric U (γSeq (subseq₀ (sub₁ i)))) (Gc i)
          (fun x : U => u (subseq₀ (sub₁ i)) x.val) := by
        intro i x a b
        dsimp only
        rw [restrictMetric_inner, restrictMetric_inner]
        have hder := mfderiv_restrictDiffeo U (G (sub₁ i)) (hG_pres (sub₁ i) c₀) x
        have hda : (mfderiv (𝓡 n) (𝓡 n) (Gc i) x a : Coordinates n) =
            mfderiv (𝓡 n) (𝓡 n) (G (sub₁ i)) x.val a :=
          congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L a) hder
        have hdb : (mfderiv (𝓡 n) (𝓡 n) (Gc i) x b : Coordinates n) =
            mfderiv (𝓡 n) (𝓡 n) (G (sub₁ i)) x.val b :=
          congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L b) hder
        have hcast : ∀ (u₁ u₂ : Coordinates n),
            u₁ = mfderiv (𝓡 n) (𝓡 n) (G (sub₁ i)) x.val a →
            u₂ = mfderiv (𝓡 n) (𝓡 n) (G (sub₁ i)) x.val b →
            g'.inner (Gc i x).val u₁ u₂ =
              g'.inner (G (sub₁ i) x.val) (mfderiv (𝓡 n) (𝓡 n) (G (sub₁ i)) x.val a)
                (mfderiv (𝓡 n) (𝓡 n) (G (sub₁ i)) x.val b) := by
          rintro _ _ rfl rfl; rfl
        have h2 := hcast (mfderiv (𝓡 n) (𝓡 n) (Gc i) x a) (mfderiv (𝓡 n) (𝓡 n) (Gc i) x b) hda hdb
        have hmain := hG_pull (sub₁ i) x.val a b
        dsimp only at hmain
        exact hmain.trans (congrArg (fun t => u (subseq₀ (sub₁ i)) x.val ^ 2 * t) h2.symm)
      have hconv_U : MetricsConvergeSmoothly
          (fun i => restrictMetric U (γSeq (subseq₀ (sub₁ i)))) (restrictMetric U γ) :=
        metricsConvergeSmoothly_restrict U (metricsConvergeSmoothly_comp_strictMono hconv' hmono₁)
      obtain ⟨sub₂, Cc₀, Lc₀, hmono₂, hCc₀, hmaps_c₀⟩ :=
        hconn U (restrictMetric U g') (restrictMetric U γ)
          (fun i => restrictMetric U (γSeq (subseq₀ (sub₁ i)))) Gc
          (fun i x => u (subseq₀ (sub₁ i)) x.val)
          (fun i x => hu (subseq₀ (sub₁ i)) x.val) hGc_pull hconv_U
      refine ⟨sub₁ ∘ sub₂, hmono₁.comp hmono₂, fun c hc => ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hcS'
      · exact ⟨Cc₀, Lc₀, hCc₀, hmaps_c₀⟩
      · obtain ⟨Cc, Lc, hCc, hmaps_c⟩ := hS' c hcS'
        exact ⟨fun i => Cc (sub₂ i), Lc, fun i => hCc (sub₂ i),
          mapsConvergeSmoothly_comp_strictMono hmaps_c hmono₂⟩
  obtain ⟨sub₁, hmono₁, hall⟩ := hfin_ind Finset.univ
  choose Cc Lc hCc hmaps_c using fun c => hall c (Finset.mem_univ c)
  let C' : ℕ → SmoothDiffeomorphism n M := fun i => glueDiffeos (fun c => Cc c i)
  let L' : SmoothDiffeomorphism n M := glueDiffeos Lc
  have hC'_conf : ∀ i, IsConformalSelfMap g' (C' i) :=
    fun i => isConformalSelfMap_glueDiffeos g' (fun c => Cc c i) (fun c => hCc c i)
  have hmaps' : MapsConvergeSmoothly (n := n) (fun i x => C' i (G (sub₁ i) x)) L' := by
    have hpres : ∀ i (c : ConnectedComponents M) (x : componentOpen (n := n) c),
        C' i (G (sub₁ i) x.val) ∈ componentOpen (n := n) c := by
      intro i c x
      have hxG : G (sub₁ i) x.val ∈ componentOpen (n := n) c := (hG_pres (sub₁ i) c x.val).mp x.prop
      have heq : C' i (G (sub₁ i) x.val) = (Cc c i ⟨G (sub₁ i) x.val, hxG⟩).val :=
        glueDiffeos_apply_of_mem (fun d => Cc d i) ⟨G (sub₁ i) x.val, hxG⟩
      rw [heq]
      exact (Cc c i ⟨G (sub₁ i) x.val, hxG⟩).prop
    have hpres_lim : ∀ (c : ConnectedComponents M) (x : componentOpen (n := n) c),
        L' x.val ∈ componentOpen (n := n) c := by
      intro c x
      rw [glueDiffeos_apply_of_mem Lc x]
      exact (Lc c x).prop
    refine mapsConvergeSmoothly_of_components
      (fun i => (C' i).contMDiff.comp (G (sub₁ i)).contMDiff) L'.contMDiff
      hpres hpres_lim fun c => ?_
    have hfn_i : (fun i (x : componentOpen (n := n) c) =>
        (⟨C' i (G (sub₁ i) x.val), hpres i c x⟩ : componentOpen (n := n) c)) =
        fun i x => Cc c i (restrictDiffeo (componentOpen (n := n) c) (G (sub₁ i)) (hG_pres (sub₁ i) c) x) := by
      ext i x
      exact glueDiffeos_apply_of_mem (fun d => Cc d i) ⟨G (sub₁ i) x.val, (hG_pres (sub₁ i) c x.val).mp x.prop⟩
    have hfn_lim : (fun x : componentOpen (n := n) c =>
        (⟨L' x.val, hpres_lim c x⟩ : componentOpen (n := n) c)) = Lc c := by
      ext x
      exact glueDiffeos_apply_of_mem Lc x
    rw [hfn_i, hfn_lim]
    exact hmaps_c c
  -- Conjugate back by F₀: C i := F₀⁻¹ ∘ C' i ∘ F₀ (written as F₀.symm.trans ((C' i).trans F₀)).
  let C : ℕ → SmoothDiffeomorphism n M := fun i => F₀.symm.trans ((C' i).trans F₀)
  let limitMap : SmoothDiffeomorphism n M := L'.trans F₀
  have hC_conf : ∀ i, IsConformalSelfMap g (C i) := by
    intro i
    obtain ⟨v, hv, hCv⟩ := hC'_conf i
    refine ⟨fun y => v (F₀.symm y), fun y => hv (F₀.symm y), ?_⟩
    intro y a b
    have h1 := hCv (F₀.symm y) (mfderiv (𝓡 n) (𝓡 n) F₀.symm y a) (mfderiv (𝓡 n) (𝓡 n) F₀.symm y b)
    have hcomp_id : ((mfderiv (𝓡 n) (𝓡 n) F₀ (F₀.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) F₀.symm y) :
        Coordinates n →L[ℝ] Coordinates n) = ContinuousLinearMap.id ℝ (Coordinates n) := by
      have h0 := (mfderiv_comp y (F₀.mdifferentiable (by simp) (F₀.symm y))
        (F₀.symm.mdifferentiable (by simp) y)).symm
      have hid : (F₀ ∘ F₀.symm) = id := by ext z; exact F₀.right_inv z
      rw [hid, mfderiv_id] at h0
      exact h0
    have ha_id : (mfderiv (𝓡 n) (𝓡 n) F₀ (F₀.symm y) (mfderiv (𝓡 n) (𝓡 n) F₀.symm y a) : Coordinates n) = a :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L a) hcomp_id
    have hb_id : (mfderiv (𝓡 n) (𝓡 n) F₀ (F₀.symm y) (mfderiv (𝓡 n) (𝓡 n) F₀.symm y b) : Coordinates n) = b :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L b) hcomp_id
    have hcomp_C : (mfderiv (𝓡 n) (𝓡 n) (C i) y : Coordinates n →L[ℝ] Coordinates n) =
        (mfderiv (𝓡 n) (𝓡 n) F₀ (C' i (F₀.symm y))).comp
          ((mfderiv (𝓡 n) (𝓡 n) (C' i) (F₀.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) F₀.symm y)) := by
      have h1' := mfderiv_comp y
        ((C' i).trans F₀ |>.mdifferentiable (by simp) (F₀.symm y))
        (F₀.symm.mdifferentiable (by simp) y)
      have h2' := mfderiv_comp (F₀.symm y)
        (F₀.mdifferentiable (by simp) (C' i (F₀.symm y)))
        ((C' i).mdifferentiable (by simp) (F₀.symm y))
      ext v
      have hv1 : (mfderiv (𝓡 n) (𝓡 n) (C i) y v : Coordinates n) =
          mfderiv (𝓡 n) (𝓡 n) ((C' i).trans F₀) (F₀.symm y) (mfderiv (𝓡 n) (𝓡 n) F₀.symm y v) :=
        congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) h1'
      have hv2 : (mfderiv (𝓡 n) (𝓡 n) ((C' i).trans F₀) (F₀.symm y)
          (mfderiv (𝓡 n) (𝓡 n) F₀.symm y v) : Coordinates n) =
          mfderiv (𝓡 n) (𝓡 n) F₀ (C' i (F₀.symm y))
            (mfderiv (𝓡 n) (𝓡 n) (C' i) (F₀.symm y) (mfderiv (𝓡 n) (𝓡 n) F₀.symm y v)) :=
        congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L (mfderiv (𝓡 n) (𝓡 n) F₀.symm y v)) h2'
      exact hv1.trans hv2
    have hda : (mfderiv (𝓡 n) (𝓡 n) (C i) y a : Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) F₀ (C' i (F₀.symm y))
          (mfderiv (𝓡 n) (𝓡 n) (C' i) (F₀.symm y) (mfderiv (𝓡 n) (𝓡 n) F₀.symm y a)) :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L a) hcomp_C
    have hdb : (mfderiv (𝓡 n) (𝓡 n) (C i) y b : Coordinates n) =
        mfderiv (𝓡 n) (𝓡 n) F₀ (C' i (F₀.symm y))
          (mfderiv (𝓡 n) (𝓡 n) (C' i) (F₀.symm y) (mfderiv (𝓡 n) (𝓡 n) F₀.symm y b)) :=
      congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L b) hcomp_C
    have hlhs : g.inner (F₀ (F₀.symm y))
        (mfderiv (𝓡 n) (𝓡 n) F₀ (F₀.symm y) (mfderiv (𝓡 n) (𝓡 n) F₀.symm y a))
        (mfderiv (𝓡 n) (𝓡 n) F₀ (F₀.symm y) (mfderiv (𝓡 n) (𝓡 n) F₀.symm y b)) = g.inner y a b := by
      have hcast : ∀ (z : M) (_ : z = y) (u₁ u₂ : Coordinates n),
          u₁ = a → u₂ = b → g.inner z u₁ u₂ = g.inner y a b := by
        rintro _ rfl _ _ rfl rfl; rfl
      exact hcast _ (F₀.right_inv y) _ _ ha_id hb_id
    change g.inner y a b = v (F₀.symm y) ^ 2 *
      g.inner (F₀ (C' i (F₀.symm y))) (mfderiv (𝓡 n) (𝓡 n) (C i) y a)
        (mfderiv (𝓡 n) (𝓡 n) (C i) y b)
    dsimp only [g', pullbackMetricDiffeo] at h1
    rw [pullbackMetric_inner, pullbackMetric_inner] at h1
    rw [← hlhs, h1]
    congr 1
    have hcast : ∀ (u₁ u₂ : Coordinates n),
        u₁ = mfderiv (𝓡 n) (𝓡 n) (C i) y a → u₂ = mfderiv (𝓡 n) (𝓡 n) (C i) y b →
        g.inner (F₀ (C' i (F₀.symm y))) u₁ u₂ =
        g.inner (F₀ (C' i (F₀.symm y))) (mfderiv (𝓡 n) (𝓡 n) (C i) y a)
          (mfderiv (𝓡 n) (𝓡 n) (C i) y b) := by
      rintro _ _ rfl rfl; rfl
    exact hcast _ _ hda.symm hdb.symm
  have hmaps_final :
      MapsConvergeSmoothly (n := n) (fun i x => C i (F (subseq₀ (sub₁ i)) x)) limitMap :=
    mapsConvergeSmoothly_postcomp
      (fun i => (C' i).contMDiff.comp (G (sub₁ i)).contMDiff) L'.contMDiff F₀ hmaps'
  exact ⟨subseq₀ ∘ sub₁, C, limitMap, hmono₀.comp hmono₁, hC_conf, hmaps_final⟩

/- ============================================================================
SECTION 6: Public Hypotheses H1, H2, H3 and Main Reduction Theorem
============================================================================ -/

/-- Two-dimensional compact connected surfaces (`n = 2`): Uniformization, Teichmuller space,
and elliptic Beltrami PDE regime. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [Nonempty M]
    [ChartedSpace (Coordinates 2) M] [IsManifold (𝓡 2) ∞ M]
    (g γ : SmoothMetric 2 M) (γSeq : ℕ → SmoothMetric 2 M)
    (F : ℕ → SmoothDiffeomorphism 2 M) (u : ℕ → M → ℝ),
    (∀ i x, 0 < u i x) →
    (∀ i, IsRescaledPullback g (γSeq i) (F i) (u i)) →
    MetricsConvergeSmoothly γSeq γ →
    ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism 2 M)
        (limitMap : SmoothDiffeomorphism 2 M),
      StrictMono subseq ∧
      (∀ i, IsConformalSelfMap g (C i)) ∧
      MapsConvergeSmoothly (n := 2) (fun i x => C i (F (subseq i) x)) limitMap

/-- Higher-dimensional (`n ≥ 3`) compact connected manifolds with normalized inessential conformal
group (`Conf(M, g) = Isom(M, g)`): Ferrand non-spherical / Myers-Steenrod / Ebin-Palais regime. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [Nonempty M]
      [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
      (g γ : SmoothMetric n M) (γSeq : ℕ → SmoothMetric n M)
      (F : ℕ → SmoothDiffeomorphism n M) (u : ℕ → M → ℝ),
      (∀ C : SmoothDiffeomorphism n M,
        IsConformalSelfMap g C → IsRescaledPullback g g C (fun _ => 1)) →
      (∀ i x, 0 < u i x) →
      (∀ i, IsRescaledPullback g (γSeq i) (F i) (u i)) →
      MetricsConvergeSmoothly γSeq γ →
      ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism n M)
          (limitMap : SmoothDiffeomorphism n M),
        StrictMono subseq ∧
        (∀ i, IsConformalSelfMap g (C i)) ∧
        MapsConvergeSmoothly (n := n) (fun i x => C i (F (subseq i) x)) limitMap

/-- Higher-dimensional (`n ≥ 3`) compact connected manifolds with essential conformal group (no
conformally equivalent smooth metric makes all conformal self-maps isometric): Ferrand-Obata
conformal sphere `S^n` / Mobius renormalization regime. -/
def H3 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [Nonempty M]
      [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
      (g γ : SmoothMetric n M) (γSeq : ℕ → SmoothMetric n M)
      (F : ℕ → SmoothDiffeomorphism n M) (u : ℕ → M → ℝ),
      (¬ ∃ (g₀ : SmoothMetric n M) (w : M → ℝ),
        (∀ x, 0 < w x) ∧
        IsRescaledPullback g g₀ (Diffeomorph.refl (𝓡 n) M ∞) w ∧
        ∀ C : SmoothDiffeomorphism n M,
          IsConformalSelfMap g₀ C → IsRescaledPullback g₀ g₀ C (fun _ => 1)) →
      (∀ i x, 0 < u i x) →
      (∀ i, IsRescaledPullback g (γSeq i) (F i) (u i)) →
      MetricsConvergeSmoothly γSeq γ →
      ∃ (subseq : ℕ → ℕ) (C : ℕ → SmoothDiffeomorphism n M)
          (limitMap : SmoothDiffeomorphism n M),
        StrictMono subseq ∧
        (∀ i, IsConformalSelfMap g (C i)) ∧
        MapsConvergeSmoothly (n := n) (fun i x => C i (F (subseq i) x)) limitMap

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_461467.main := by
  intro h1 h2 h3 n M _ _ _ _ _ g γ γSeq F u hu hF hconv
  -- Step 1: Discharge empty manifolds and dimensions 0 and 1 unconditionally.
  by_cases hne : IsEmpty M
  · exact main_of_isEmpty g F
  · rcases n with _ | _ | k
    · exact main_dim_zero g F
    · exact main_dim_one g F
    · -- Step 2: Lower universe from Type u to Type 0, then reduce to connected manifolds.
      refine main_of_type0 (fun M₀ _ _ _ _ _ g₀ γ₀ γSeq₀ F₀ u₀ hu₀ hF₀ hconv₀ => ?_)
        g γ γSeq F u hu hF hconv
      refine main_of_connected (fun Mc _ _ _ _ _ _ _ gc γc γSeqc Fc uc huc hFc hconvc => ?_)
        M₀ g₀ γ₀ γSeq₀ F₀ u₀ hu₀ hF₀ hconv₀
      rcases k with _ | k'
      · -- Dimension 2: H1
        exact h1 Mc gc γc γSeqc Fc uc huc hFc hconvc
      · -- Dimension n = k' + 3 >= 3: dispatch via conformal gauge normalization (H2 vs H3).
        have hn3 : 3 ≤ k' + 3 := by omega
        by_cases hiness :
            ∃ (g' : SmoothMetric (k' + 3) Mc) (w : Mc → ℝ),
              (∀ x, 0 < w x) ∧
              IsRescaledPullback gc g' (Diffeomorph.refl (𝓡 (k' + 3)) Mc ∞) w ∧
              ∀ C : SmoothDiffeomorphism (k' + 3) Mc,
                IsConformalSelfMap g' C → IsRescaledPullback g' g' C (fun _ => 1)
        · rcases hiness with ⟨g', w, hw, hg', hisom⟩
          have hu' : ∀ i x, 0 < uc i x / w (Fc i x) :=
            fun i x => div_pos (huc i x) (hw (Fc i x))
          have hF' : ∀ i, IsRescaledPullback g' (γSeqc i) (Fc i) (fun x => uc i x / w (Fc i x)) :=
            fun i => isRescaledPullback_of_conformal_metric hw hg' (hFc i)
          obtain ⟨subseq, C, limitMap, hmono, hC', hmaps⟩ :=
            h2 (k' + 3) hn3 Mc g' γc γSeqc Fc (fun i x => uc i x / w (Fc i x))
              hisom hu' hF' hconvc
          exact ⟨subseq, C, limitMap, hmono,
            fun i => isConformalSelfMap_of_conformal_metric hw hg' (hC' i), hmaps⟩
        · exact h3 (k' + 3) hn3 Mc gc γc γSeqc Fc uc hiness huc hFc hconvc

end

end OMA.R_mo_461467_R1
