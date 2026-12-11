import OMAStatements.S_mo_498365
import Mathlib

/-!
A complex regular zero set has a complex-invariant tangent kernel. A smooth
bump extends each defining map in real coordinates to all of the chart model
without changing its zero set or its derivative near the chosen point.
-/

namespace OMA.R_mo_498365_R1

open OMA.S_mo_498365 Set Metric Filter
open scoped ContDiff Topology

private abbrev CCoord (k : ℕ) := EuclideanSpace ℂ (Fin k)
private abbrev RCoord (k : ℕ) := EuclideanSpace ℝ (Fin k)

private noncomputable def realCoords (k : ℕ) (hk : 2 * k ≤ 6) :
    CCoord k ≃L[ℝ] RCoord (6 - (6 - 2 * k)) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [← Module.finrank_mul_finrank ℝ ℂ (CCoord k), Complex.finrank_real_complex,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega)

private theorem regular_near {k : ℕ} {O : Set C3} (hO : IsOpen O) {z : C3}
    (hz : z ∈ O) {f : C3 → CCoord k} (hf : ContDiffOn ℝ ∞ f O)
    (hs : Function.Surjective (fderiv ℝ f z)) :
    ∀ᶠ w in 𝓝 z, w ∈ O ∧ Function.Surjective (fderiv ℝ f w) := by
  obtain ⟨R, hR⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  let m (w : C3) : CCoord k →L[ℝ] CCoord k := (fderiv ℝ f w).comp R
  have hmz : m z = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    exact hR y
  have hm : ContinuousAt m z := by
    have hD := (hf.continuousOn_fderiv_of_isOpen hO (by simp : (1 : WithTop ℕ∞) ≤ ∞)) z hz
    exact ((ContinuousLinearMap.compL ℝ (CCoord k) C3 (CCoord k)).flip R).continuous.continuousAt.comp
      (hD.continuousAt (hO.mem_nhds hz))
  have huz : IsUnit (m z) := by rw [hmz]; exact isUnit_one
  have hunit : ∀ᶠ w in 𝓝 z, IsUnit (m w) := hm (Units.isOpen.mem_nhds huz)
  filter_upwards [hO.mem_nhds hz, hunit] with w hw hu
  refine ⟨hw, fun y => ?_⟩
  obtain ⟨U, hU⟩ := hu
  refine ⟨R ((↑U⁻¹ : CCoord k →L[ℝ] CCoord k) y), ?_⟩
  change m w ((↑U⁻¹ : CCoord k →L[ℝ] CCoord k) y) = y
  rw [← hU]
  exact congrArg (fun F : CCoord k →L[ℝ] CCoord k => F y) (Units.mul_inv U)

private theorem regular_real_chart {k : ℕ} (hk : k = 1 ∨ k = 2)
    {O : Set C3} (hO : IsOpen O) {z : C3} (hz : z ∈ O) {f : C3 → CCoord k}
    (hreal : ContDiffOn ℝ ∞ f O) (hhol : DifferentiableOn ℂ f O)
    (hsurj : Function.Surjective (fderiv ℂ f z)) :
    ∃ V ∈ 𝓝 z, ∃ G : C3 → RCoord (6 - (6 - 2 * k)),
      V ⊆ O ∧ ContDiff ℝ ∞ G ∧ (∀ w ∈ V, G w = 0 ↔ f w = 0) ∧
      ∀ w ∈ V, Function.Surjective (fderiv ℝ G w) ∧
        ∀ v : C3, fderiv ℝ G w v = 0 → fderiv ℝ G w (Complex.I • v) = 0 := by
  have hz' := (hhol z hz).differentiableAt (hO.mem_nhds hz)
  have hs : Function.Surjective (fderiv ℝ f z) := by
    rw [hz'.fderiv_restrictScalars ℝ]
    exact hsurj
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (regular_near hO hz hreal hs)
  let b : ContDiffBump z := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let e := realCoords k (by omega)
  let G : C3 → RCoord (6 - (6 - 2 * k)) := fun w => b w • e (f w)
  have hcO : closedBall z b.rOut ⊆ O := by
    intro w hw
    have hw' : dist w z ≤ r / 2 := hw
    exact (hrO (show dist w z < r by linarith)).1
  have hG : ContDiff ℝ ∞ G := by
    refine contDiff_iff_contDiffAt.mpr fun w => ?_
    by_cases hw : w ∈ O
    · exact b.contDiffAt.smul (e.contDiff.contDiffAt.comp w (hreal.contDiffAt (hO.mem_nhds hw)))
    · have hw' : w ∈ (closedBall z b.rOut)ᶜ := fun h => hw (hcO h)
      refine (contDiffAt_const (c := (0 : RCoord (6 - (6 - 2 * k))))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw'] with y hy
      have hby : b y = 0 := b.zero_of_le_dist (le_of_not_ge (show ¬ dist y z ≤ b.rOut from hy))
      simp [G, hby]
  let V := ball z b.rIn
  have hvO : V ⊆ O := by
    intro w hw
    apply hcO
    have hw' : dist w z < r / 4 := hw
    exact show dist w z ≤ r / 2 by linarith
  have heq (w : C3) (hw : w ∈ V) : G w = e (f w) := by
    have hb1 := b.one_of_mem_closedBall (ball_subset_closedBall hw)
    simp [G, hb1]
  refine ⟨V, ball_mem_nhds _ b.rIn_pos, G, hvO, hG, ?_, ?_⟩
  · intro w hw
    rw [heq w hw, ← e.map_zero]
    exact e.injective.eq_iff
  · intro w hw
    have hloc : G =ᶠ[𝓝 w] fun u => e (f u) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu using heq u hu
    have hd := (hhol w (hvO hw)).differentiableAt (hO.mem_nhds (hvO hw))
    let D := fderiv ℂ f w
    have hdG : fderiv ℝ G w = e.toContinuousLinearMap.comp (D.restrictScalars ℝ) := by
      rw [hloc.fderiv_eq]
      exact (e.toContinuousLinearMap.hasFDerivAt.comp w
        (hd.hasFDerivAt.restrictScalars ℝ)).fderiv
    rw [hdG]
    have hDw : Function.Surjective (D.restrictScalars ℝ) := by
      rw [← hd.fderiv_restrictScalars ℝ]
      have hw' : dist w z < r / 4 := hw
      exact (hrO (show dist w z < r by linarith)).2
    refine ⟨e.surjective.comp hDw, fun v hv => ?_⟩
    change e (D v) = 0 at hv
    have hDv : D v = 0 := e.injective (hv.trans e.map_zero.symm)
    change e (D (Complex.I • v)) = 0
    rw [map_smul, hDv, smul_zero, map_zero]

/-- Find a nonempty closed subset of the sphere that is locally the regular
zero set of one or two holomorphic functions in the complex atlas. -/
def H1 : Prop :=
  ∀ (ι : Type) (U : ι → Set C3) (ψ : ι → C3 → E7), IsComplexAtlas ι U ψ →
    ∃ (N : Set E7) (k : ℕ), (k = 1 ∨ k = 2) ∧ N.Nonempty ∧ N ⊆ sphere6 ∧ IsClosed N ∧
      ∀ a, ∀ z ∈ U a, ψ a z ∈ N →
        ∃ (O : Set C3) (f : C3 → CCoord k),
          IsOpen O ∧ z ∈ O ∧ O ⊆ U a ∧ DifferentiableOn ℂ f O ∧
          (∀ w ∈ O, ψ a w ∈ N ↔ f w = 0) ∧
          Function.Surjective (fderiv ℂ f z)

/-- Scalar holomorphic functions on open subsets of the complex chart space
are smooth as maps of real normed spaces. -/
def H2 : Prop :=
  ∀ (O : Set C3) (f : C3 → ℂ), IsOpen O →
    DifferentiableOn ℂ f O → ContDiffOn ℝ ∞ f O

theorem main : H1 → H2 → type_of% @OMA.S_mo_498365.main := by
  intro hN hsmooth ι U ψ hAtlas
  obtain ⟨N, k, hk, hn, hsub, hclosed, hlocal⟩ := hN ι U ψ hAtlas
  refine ⟨N, 6 - 2 * k, ?_, hn, hsub, hclosed, ?_⟩
  · rcases hk with rfl | rfl <;> decide
  · intro a z hz hmem
    obtain ⟨O, f, ho, hzo, hOU, hhol, hzero, hsurj⟩ := hlocal a z hz hmem
    have hf : ContDiffOn ℝ ∞ f O := by
      apply (contDiffOn_piLp 2).mpr
      intro i
      let p : CCoord k →L[ℂ] ℂ := EuclideanSpace.proj i
      exact hsmooth O (p ∘ f) ho
        (p.differentiable.differentiableOn.comp hhol (mapsTo_univ _ _))
    obtain ⟨V, hV, G, hVO, hg, heq, hd⟩ :=
      regular_real_chart hk ho hzo hf hhol hsurj
    exact ⟨V, hV, G, hVO.trans hOU, hg,
      fun w hw => (hzero w (hVO hw)).trans (heq w hw).symm,
      fun w hw _ => hd w hw⟩

end OMA.R_mo_498365_R1
