import OMAReductions.R_arxiv_2504_03562_R1
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic

-- Reduction arxiv-2504.03562.R1.H1.R1 of step arxiv-2504.03562.R1.H1
-- Credit: @para1lel

/-!
# Functional-analytic reduction of L² existence for the ∂̄-Neumann problem

Target: `OMA.R_arxiv_2504_03562_R1.H1`, Hörmander L² existence for the ∂̄-Neumann problem on
bounded connected smooth pseudoconvex domains with Diederich-Fornæss index one.

We prove the full Hilbert-space functional analysis unconditionally in this file:
1. Exact a.e.-invariance and Hilbert-space identification of `squareIntegrableForm` with
   `L2Form Ω = PiLp 2 (fun _ : Finset (Fin n) => Lp ℂ 2 (volume.restrict Ω))`, showing
   `pairing Ω u v = inner ℂ V U` and `(pairing Ω u u).re = ‖U‖ ^ 2`.
2. Linearity and sequential closedness of both the maximal distributional `dbarGraph` and its
   Hilbert adjoint `adjointGraph` in `L2Form Ω` (using compactness of test-function supports
   and continuity of `inner` on `Lp ℂ 2`).
3. Extension of the L² basic estimate from smooth forms to the full joint graph domain
   `Dom(∂̄_q) ∩ Dom(∂̄_{q-1}*)` using smooth-form density (`H1`) and the smooth basic estimate
   (`H2`).
4. Construction of the closed image Hilbert subspace
   `W ⊆ PiLp 2 (fun _ : Bool => L2Form Ω)` of pairs `(∂̄ u, ∂̄* u)`, uniqueness and boundedness
   of the inverse map `(∂̄ u, ∂̄* u) ↦ u`, and existence of a weak ∂̄-Neumann solution
   `neumannSolution Ω q f u` via Mathlib's Riesz representation theorem
   (`InnerProductSpace.toDual`).

The two remaining analytic hypotheses are the two classical pillars of the Morrey-Kohn-Hörmander
theory:
* `H1`: Density of smooth forms in `Dom(∂̄_q) ∩ Dom(∂̄_{q-1}*)` in the graph norm
  (Hörmander 1965 Prop. 2.1.1 / Straube Prop. 2.3 / Chen-Shaw Lemma 4.3.2).
* `H2`: The Morrey-Kohn-Hörmander L² basic estimate on smooth forms in
  `Dom(∂̄_q) ∩ Dom(∂̄_{q-1}*)` on bounded smooth pseudoconvex domains
  (Straube Theorem 2.9 & Corollary 2.13 / Chen-Shaw Theorem 4.3.4).
-/

namespace OMA.R_arxiv_2504_03562_R1_H1_R1

open Set MeasureTheory Filter
open scoped ContDiff ComplexConjugate Topology

open OMA.S_arxiv_2504_03562
  (E Form definingFunction pseudoconvex dfIndexOne squareIntegrableForm dbarCoeff
   dbarGraph pairing adjointGraph neumannSolution)

/-! ### Part 1: Hilbert space of L² forms and a.e.-invariance -/

private abbrev L2Form {n : ℕ} (Ω : Set (E n)) :=
  PiLp 2 (fun _ : Finset (Fin n) => Lp ℂ 2 (volume.restrict Ω))

private abbrev PairForm {n : ℕ} (Ω : Set (E n)) :=
  PiLp 2 (fun _ : Bool => L2Form Ω)

private noncomputable def toL2Form {n q : ℕ} (Ω : Set (E n)) (u : Form n)
    (hu : squareIntegrableForm Ω q u) : L2Form Ω :=
  WithLp.toLp 2 (fun J => (hu.1 J).toLp (u J))

private noncomputable def fromL2Form {n : ℕ} (Ω : Set (E n)) (U : L2Form Ω) : Form n :=
  fun J => (U.ofLp J : E n → ℂ)

private lemma fromL2Form_toL2Form_ae {n q : ℕ} (Ω : Set (E n)) (u : Form n)
    (hu : squareIntegrableForm Ω q u) (J : Finset (Fin n)) :
    fromL2Form Ω (toL2Form Ω u hu) J =ᵐ[volume.restrict Ω] u J :=
  (hu.1 J).coeFn_toLp

private lemma squareIntegrableForm_congr {n q : ℕ} {Ω : Set (E n)} {u₁ u₂ : Form n}
    (h : ∀ J, u₁ J =ᵐ[volume.restrict Ω] u₂ J) :
    squareIntegrableForm Ω q u₁ ↔ squareIntegrableForm Ω q u₂ := by
  constructor
  · rintro ⟨hm, hz⟩
    refine ⟨fun J => (hm J).ae_eq (h J), fun J hJ => ?_⟩
    exact (h J).symm.trans (hz J hJ)
  · rintro ⟨hm, hz⟩
    refine ⟨fun J => (hm J).ae_eq (h J).symm, fun J hJ => ?_⟩
    exact (h J).trans (hz J hJ)

private lemma dbarGraph_congr {n q : ℕ} {Ω : Set (E n)} {u₁ u₂ w₁ w₂ : Form n}
    (hu : ∀ J, u₁ J =ᵐ[volume.restrict Ω] u₂ J)
    (hw : ∀ J, w₁ J =ᵐ[volume.restrict Ω] w₂ J) :
    dbarGraph Ω q u₁ w₁ ↔ dbarGraph Ω q u₂ w₂ := by
  have himp : ∀ {a₁ a₂ b₁ b₂ : Form n},
      (∀ J, a₁ J =ᵐ[volume.restrict Ω] a₂ J) →
      (∀ J, b₁ J =ᵐ[volume.restrict Ω] b₂ J) →
      dbarGraph Ω q a₁ b₁ → dbarGraph Ω q a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb ⟨hsa, hsb, heq⟩
    refine ⟨(squareIntegrableForm_congr ha).mp hsa,
      (squareIntegrableForm_congr hb).mp hsb, fun J hJ φ hφ hc hs => ?_⟩
    have hl : (∫ z in Ω, b₂ J z * φ z) = ∫ z in Ω, b₁ J z * φ z :=
      integral_congr_ae ((hb J).symm.mono fun z hz => by simp [hz])
    have hr : (∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun k => k < j)).card) *
        ∫ z in Ω, a₂ (J.erase j) z * dbarCoeff j φ z) =
      (∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun k => k < j)).card) *
        ∫ z in Ω, a₁ (J.erase j) z * dbarCoeff j φ z) := by
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      exact integral_congr_ae ((ha (J.erase j)).symm.mono fun z hz => by simp [hz])
    rw [hl, hr]
    exact heq J hJ φ hφ hc hs
  exact ⟨himp hu hw, himp (fun J => (hu J).symm) (fun J => (hw J).symm)⟩

private lemma pairing_congr {n : ℕ} {Ω : Set (E n)} {u₁ u₂ v₁ v₂ : Form n}
    (hu : ∀ J, u₁ J =ᵐ[volume.restrict Ω] u₂ J)
    (hv : ∀ J, v₁ J =ᵐ[volume.restrict Ω] v₂ J) :
    pairing Ω u₁ v₁ = pairing Ω u₂ v₂ := by
  unfold pairing
  refine Finset.sum_congr rfl fun J _ => integral_congr_ae ?_
  filter_upwards [hu J, hv J] with z hzu hzv
  rw [hzu, hzv]

private lemma adjointGraph_congr {n q : ℕ} {Ω : Set (E n)} {u₁ u₂ a₁ a₂ : Form n}
    (hu : ∀ J, u₁ J =ᵐ[volume.restrict Ω] u₂ J)
    (ha : ∀ J, a₁ J =ᵐ[volume.restrict Ω] a₂ J) :
    adjointGraph Ω q u₁ a₁ ↔ adjointGraph Ω q u₂ a₂ := by
  have himp : ∀ {u₁ u₂ a₁ a₂ : Form n},
      (∀ J, u₁ J =ᵐ[volume.restrict Ω] u₂ J) →
      (∀ J, a₁ J =ᵐ[volume.restrict Ω] a₂ J) →
      adjointGraph Ω q u₁ a₁ → adjointGraph Ω q u₂ a₂ := by
    intro u₁ u₂ a₁ a₂ hu ha ⟨hsu, hsa, hpair⟩
    refine ⟨(squareIntegrableForm_congr hu).mp hsu,
      (squareIntegrableForm_congr ha).mp hsa, fun v w hvw => ?_⟩
    rw [pairing_congr (fun _ => Filter.EventuallyEq.rfl) (fun J => (hu J).symm),
      pairing_congr (fun _ => Filter.EventuallyEq.rfl) (fun J => (ha J).symm)]
    exact hpair v w hvw
  exact ⟨himp hu ha, himp (fun J => (hu J).symm) (fun J => (ha J).symm)⟩

private lemma pairing_fromL2Form {n : ℕ} (Ω : Set (E n)) (U V : L2Form Ω) :
    pairing Ω (fromL2Form Ω U) (fromL2Form Ω V) = inner ℂ V U := by
  unfold pairing fromL2Form
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact (RCLike.inner_apply (V.ofLp J z) (U.ofLp J z)).symm

private lemma ofReal_sq_re (r : ℝ) : (((r : ℂ) ^ 2)).re = r ^ 2 := by
  rw [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma pairing_self_re_eq_norm_sq {n : ℕ} (Ω : Set (E n)) (U : L2Form Ω) :
    (pairing Ω (fromL2Form Ω U) (fromL2Form Ω U)).re = ‖U‖ ^ 2 := by
  rw [pairing_fromL2Form, inner_self_eq_norm_sq_to_K]
  exact ofReal_sq_re ‖U‖

private lemma pairing_toL2Form {n q₁ q₂ : ℕ} (Ω : Set (E n))
    (u : Form n) (hu : squareIntegrableForm Ω q₁ u)
    (v : Form n) (hv : squareIntegrableForm Ω q₂ v) :
    pairing Ω u v = inner ℂ (toL2Form Ω v hv) (toL2Form Ω u hu) := by
  rw [← pairing_fromL2Form]
  exact pairing_congr (fun J => (fromL2Form_toL2Form_ae Ω u hu J).symm)
    (fun J => (fromL2Form_toL2Form_ae Ω v hv J).symm)

private lemma pairing_self_re_toL2Form {n q : ℕ} (Ω : Set (E n))
    (u : Form n) (hu : squareIntegrableForm Ω q u) :
    (pairing Ω u u).re = ‖toL2Form Ω u hu‖ ^ 2 := by
  rw [pairing_toL2Form Ω u hu u hu, inner_self_eq_norm_sq_to_K]
  exact ofReal_sq_re ‖toL2Form Ω u hu‖

private lemma sub_squareIntegrableForm {n q : ℕ} {Ω : Set (E n)} {u v : Form n}
    (hu : squareIntegrableForm Ω q u) (hv : squareIntegrableForm Ω q v) :
    squareIntegrableForm Ω q (fun J z => u J z - v J z) := by
  refine ⟨fun J => (hu.1 J).sub (hv.1 J), fun J hJ => ?_⟩
  filter_upwards [hu.2 J hJ, hv.2 J hJ] with z hzu hzv
  simp [hzu, hzv]

private lemma toL2Form_sub {n q : ℕ} (Ω : Set (E n))
    (u : Form n) (hu : squareIntegrableForm Ω q u)
    (v : Form n) (hv : squareIntegrableForm Ω q v) :
    toL2Form Ω (fun J z => u J z - v J z) (sub_squareIntegrableForm hu hv) =
      toL2Form Ω u hu - toL2Form Ω v hv := by
  apply PiLp.ext
  intro J
  apply Lp.ext
  have h1 := ((sub_squareIntegrableForm hu hv).1 J).coeFn_toLp
  have h2 := Lp.coeFn_sub ((hu.1 J).toLp (u J)) ((hv.1 J).toLp (v J))
  have h3 := (hu.1 J).coeFn_toLp
  have h4 := (hv.1 J).coeFn_toLp
  filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
  change (((sub_squareIntegrableForm hu hv).1 J).toLp (fun z => u J z - v J z) z) =
    (((hu.1 J).toLp (u J) - (hv.1 J).toLp (v J)) z)
  rw [hz1, hz2, Pi.sub_apply, hz3, hz4]

private lemma pairing_sub_self_re {n q : ℕ} (Ω : Set (E n))
    (u : Form n) (hu : squareIntegrableForm Ω q u)
    (v : Form n) (hv : squareIntegrableForm Ω q v) :
    (pairing Ω (fun J z => u J z - v J z) (fun J z => u J z - v J z)).re =
      ‖toL2Form Ω u hu - toL2Form Ω v hv‖ ^ 2 := by
  rw [← toL2Form_sub Ω u hu v hv]
  exact pairing_self_re_toL2Form Ω _ (sub_squareIntegrableForm hu hv)

/-! ### Part 2: Linearity of `squareIntegrableForm`, `dbarGraph`, and `adjointGraph` on `L2Form` -/

private lemma fromL2Form_zero_ae {n : ℕ} (Ω : Set (E n)) (J : Finset (Fin n)) :
    fromL2Form Ω (0 : L2Form Ω) J =ᵐ[volume.restrict Ω] (0 : E n → ℂ) :=
  Lp.coeFn_zero ℂ 2 (volume.restrict Ω)

private lemma fromL2Form_add_ae {n : ℕ} (Ω : Set (E n)) (U V : L2Form Ω) (J : Finset (Fin n)) :
    fromL2Form Ω (U + V) J =ᵐ[volume.restrict Ω] fun z => fromL2Form Ω U J z + fromL2Form Ω V J z :=
  Lp.coeFn_add (U.ofLp J) (V.ofLp J)

private lemma fromL2Form_smul_ae {n : ℕ} (Ω : Set (E n)) (c : ℂ) (U : L2Form Ω)
    (J : Finset (Fin n)) :
    fromL2Form Ω (c • U) J =ᵐ[volume.restrict Ω] fun z => c * fromL2Form Ω U J z :=
  Lp.coeFn_smul c (U.ofLp J)

private lemma squareIntegrableForm_fromL2Form_zero {n q : ℕ} (Ω : Set (E n)) :
    squareIntegrableForm Ω q (fromL2Form Ω (0 : L2Form Ω)) := by
  refine ⟨fun J => Lp.memLp _, fun J _ => ?_⟩
  exact fromL2Form_zero_ae Ω J

private lemma squareIntegrableForm_fromL2Form_add {n q : ℕ} {Ω : Set (E n)} {U V : L2Form Ω}
    (hU : squareIntegrableForm Ω q (fromL2Form Ω U))
    (hV : squareIntegrableForm Ω q (fromL2Form Ω V)) :
    squareIntegrableForm Ω q (fromL2Form Ω (U + V)) := by
  refine ⟨fun J => Lp.memLp _, fun J hJ => ?_⟩
  filter_upwards [fromL2Form_add_ae Ω U V J, hU.2 J hJ, hV.2 J hJ] with z hadd hzu hzv
  simp [hadd, hzu, hzv]

private lemma squareIntegrableForm_fromL2Form_smul {n q : ℕ} {Ω : Set (E n)} (c : ℂ)
    {U : L2Form Ω} (hU : squareIntegrableForm Ω q (fromL2Form Ω U)) :
    squareIntegrableForm Ω q (fromL2Form Ω (c • U)) := by
  refine ⟨fun J => Lp.memLp _, fun J hJ => ?_⟩
  filter_upwards [fromL2Form_smul_ae Ω c U J, hU.2 J hJ] with z hsmul hzu
  simp [hsmul, hzu]

private lemma dbarCoeff_memLp {n : ℕ} (Ω : Set (E n)) (j : Fin n) {φ : E n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp (dbarCoeff j φ) 2 (volume.restrict Ω) := by
  have hcont_fd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have h1_cont : Continuous (fun z => fderiv ℝ φ z (EuclideanSpace.single j (1 : ℂ))) :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℂ))).continuous.comp hcont_fd
  have h2_cont : Continuous (fun z => fderiv ℝ φ z (EuclideanSpace.single j Complex.I)) :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j Complex.I)).continuous.comp hcont_fd
  have h_cont : Continuous (dbarCoeff j φ) :=
    (h1_cont.add (continuous_const.mul h2_cont)).div_const 2
  have h_cs : HasCompactSupport (dbarCoeff j φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hc.isCompact ?_
    intro z hz
    by_contra hnot
    have hfd : fderiv ℝ φ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hnot (tsupport_fderiv_subset ℝ h))
    exact hz (by simp [dbarCoeff, hfd])
  exact h_cont.memLp_of_hasCompactSupport h_cs

private lemma test_mul_integrable {n : ℕ} (Ω : Set (E n)) (U : L2Form Ω) (J : Finset (Fin n))
    {ψ : E n → ℂ} (hψ : MemLp ψ 2 (volume.restrict Ω)) :
    Integrable (fun z => fromL2Form Ω U J z * ψ z) (volume.restrict Ω) :=
  (Lp.memLp (U.ofLp J)).integrable_mul hψ

private lemma dbarGraph_fromL2Form_zero {n q : ℕ} (Ω : Set (E n)) :
    dbarGraph Ω q (fromL2Form Ω (0 : L2Form Ω)) (fromL2Form Ω (0 : L2Form Ω)) := by
  refine ⟨squareIntegrableForm_fromL2Form_zero Ω, squareIntegrableForm_fromL2Form_zero Ω,
    fun J _ φ _ _ _ => ?_⟩
  have hl : (∫ z in Ω, fromL2Form Ω (0 : L2Form Ω) J z * φ z) = 0 := by
    trans (∫ _ in Ω, (0 : ℂ))
    · exact integral_congr_ae ((fromL2Form_zero_ae Ω J).mono fun z hz => by simp [hz])
    · simp
  have hr : (∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun k => k < j)).card) *
      ∫ z in Ω, fromL2Form Ω (0 : L2Form Ω) (J.erase j) z * dbarCoeff j φ z) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : (∫ z in Ω, fromL2Form Ω (0 : L2Form Ω) (J.erase j) z * dbarCoeff j φ z) = 0 := by
      trans (∫ _ in Ω, (0 : ℂ))
      · exact integral_congr_ae ((fromL2Form_zero_ae Ω (J.erase j)).mono fun z hz => by simp [hz])
      · simp
    rw [hz, mul_zero]
  rw [hl, hr, neg_zero]

private lemma dbarGraph_fromL2Form_add {n q : ℕ} {Ω : Set (E n)}
    {U₁ U₂ W₁ W₂ : L2Form Ω}
    (h1 : dbarGraph Ω q (fromL2Form Ω U₁) (fromL2Form Ω W₁))
    (h2 : dbarGraph Ω q (fromL2Form Ω U₂) (fromL2Form Ω W₂)) :
    dbarGraph Ω q (fromL2Form Ω (U₁ + U₂)) (fromL2Form Ω (W₁ + W₂)) := by
  refine ⟨squareIntegrableForm_fromL2Form_add h1.1 h2.1,
    squareIntegrableForm_fromL2Form_add h1.2.1 h2.2.1, fun J hJ φ hφ hc hs => ?_⟩
  have hφ_mem : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hc
  have hl : (∫ z in Ω, fromL2Form Ω (W₁ + W₂) J z * φ z) =
      (∫ z in Ω, fromL2Form Ω W₁ J z * φ z) + (∫ z in Ω, fromL2Form Ω W₂ J z * φ z) := by
    rw [← integral_add (test_mul_integrable Ω W₁ J hφ_mem) (test_mul_integrable Ω W₂ J hφ_mem)]
    exact integral_congr_ae ((fromL2Form_add_ae Ω W₁ W₂ J).mono fun z hz => by simp [hz, add_mul])
  have hr : (∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun k => k < j)).card) *
        ∫ z in Ω, fromL2Form Ω (U₁ + U₂) (J.erase j) z * dbarCoeff j φ z) =
      (∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun k => k < j)).card) *
        ∫ z in Ω, fromL2Form Ω U₁ (J.erase j) z * dbarCoeff j φ z) +
      (∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun k => k < j)).card) *
        ∫ z in Ω, fromL2Form Ω U₂ (J.erase j) z * dbarCoeff j φ z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdb := dbarCoeff_memLp Ω j hφ hc
    have hi : (∫ z in Ω, fromL2Form Ω (U₁ + U₂) (J.erase j) z * dbarCoeff j φ z) =
        (∫ z in Ω, fromL2Form Ω U₁ (J.erase j) z * dbarCoeff j φ z) +
        (∫ z in Ω, fromL2Form Ω U₂ (J.erase j) z * dbarCoeff j φ z) := by
      rw [← integral_add (test_mul_integrable Ω U₁ (J.erase j) hdb)
        (test_mul_integrable Ω U₂ (J.erase j) hdb)]
      exact integral_congr_ae ((fromL2Form_add_ae Ω U₁ U₂ (J.erase j)).mono fun z hz => by
        simp [hz, add_mul])
    rw [hi, mul_add]
  rw [hl, hr, neg_add, h1.2.2 J hJ φ hφ hc hs, h2.2.2 J hJ φ hφ hc hs]

private lemma dbarGraph_fromL2Form_smul {n q : ℕ} {Ω : Set (E n)} (c : ℂ)
    {U W : L2Form Ω} (h : dbarGraph Ω q (fromL2Form Ω U) (fromL2Form Ω W)) :
    dbarGraph Ω q (fromL2Form Ω (c • U)) (fromL2Form Ω (c • W)) := by
  refine ⟨squareIntegrableForm_fromL2Form_smul c h.1,
    squareIntegrableForm_fromL2Form_smul c h.2.1, fun J hJ φ hφ hc hs => ?_⟩
  have hl : (∫ z in Ω, fromL2Form Ω (c • W) J z * φ z) =
      c * (∫ z in Ω, fromL2Form Ω W J z * φ z) := by
    rw [← integral_const_mul]
    exact integral_congr_ae ((fromL2Form_smul_ae Ω c W J).mono fun z hz => by simp [hz, mul_assoc])
  have hr : (∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun k => k < j)).card) *
        ∫ z in Ω, fromL2Form Ω (c • U) (J.erase j) z * dbarCoeff j φ z) =
      c * (∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun k => k < j)).card) *
        ∫ z in Ω, fromL2Form Ω U (J.erase j) z * dbarCoeff j φ z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : (∫ z in Ω, fromL2Form Ω (c • U) (J.erase j) z * dbarCoeff j φ z) =
        c * (∫ z in Ω, fromL2Form Ω U (J.erase j) z * dbarCoeff j φ z) := by
      rw [← integral_const_mul]
      exact integral_congr_ae ((fromL2Form_smul_ae Ω c U (J.erase j)).mono fun z hz => by
        simp [hz, mul_assoc])
    rw [hi]
    ring
  rw [hl, hr, h.2.2 J hJ φ hφ hc hs, mul_neg]

private lemma adjointGraph_fromL2Form_zero {n q : ℕ} (Ω : Set (E n)) :
    adjointGraph Ω q (fromL2Form Ω (0 : L2Form Ω)) (fromL2Form Ω (0 : L2Form Ω)) := by
  refine ⟨squareIntegrableForm_fromL2Form_zero Ω, squareIntegrableForm_fromL2Form_zero Ω,
    fun v w hvw => ?_⟩
  rw [pairing_congr (fun J => (fromL2Form_toL2Form_ae Ω w hvw.2.1 J).symm)
      (fun _ => Filter.EventuallyEq.rfl),
    pairing_congr (fun J => (fromL2Form_toL2Form_ae Ω v hvw.1 J).symm)
      (fun _ => Filter.EventuallyEq.rfl),
    pairing_fromL2Form, pairing_fromL2Form]
  simp

private lemma adjointGraph_fromL2Form_add {n q : ℕ} {Ω : Set (E n)}
    {U₁ U₂ A₁ A₂ : L2Form Ω}
    (h1 : adjointGraph Ω q (fromL2Form Ω U₁) (fromL2Form Ω A₁))
    (h2 : adjointGraph Ω q (fromL2Form Ω U₂) (fromL2Form Ω A₂)) :
    adjointGraph Ω q (fromL2Form Ω (U₁ + U₂)) (fromL2Form Ω (A₁ + A₂)) := by
  refine ⟨squareIntegrableForm_fromL2Form_add h1.1 h2.1,
    squareIntegrableForm_fromL2Form_add h1.2.1 h2.2.1, fun v w hvw => ?_⟩
  have heq : ∀ U : L2Form Ω,
      pairing Ω w (fromL2Form Ω U) = inner ℂ U (toL2Form Ω w hvw.2.1) := fun U => by
    rw [← pairing_fromL2Form]
    exact pairing_congr (fun J => (fromL2Form_toL2Form_ae Ω w hvw.2.1 J).symm)
      (fun _ => Filter.EventuallyEq.rfl)
  have heq' : ∀ A : L2Form Ω,
      pairing Ω v (fromL2Form Ω A) = inner ℂ A (toL2Form Ω v hvw.1) := fun A => by
    rw [← pairing_fromL2Form]
    exact pairing_congr (fun J => (fromL2Form_toL2Form_ae Ω v hvw.1 J).symm)
      (fun _ => Filter.EventuallyEq.rfl)
  rw [heq (U₁ + U₂), heq' (A₁ + A₂), inner_add_left, inner_add_left,
    ← heq U₁, ← heq U₂, ← heq' A₁, ← heq' A₂, h1.2.2 v w hvw, h2.2.2 v w hvw]

private lemma adjointGraph_fromL2Form_smul {n q : ℕ} {Ω : Set (E n)} (c : ℂ)
    {U A : L2Form Ω} (h : adjointGraph Ω q (fromL2Form Ω U) (fromL2Form Ω A)) :
    adjointGraph Ω q (fromL2Form Ω (c • U)) (fromL2Form Ω (c • A)) := by
  refine ⟨squareIntegrableForm_fromL2Form_smul c h.1,
    squareIntegrableForm_fromL2Form_smul c h.2.1, fun v w hvw => ?_⟩
  have heq : ∀ U : L2Form Ω,
      pairing Ω w (fromL2Form Ω U) = inner ℂ U (toL2Form Ω w hvw.2.1) := fun U => by
    rw [← pairing_fromL2Form]
    exact pairing_congr (fun J => (fromL2Form_toL2Form_ae Ω w hvw.2.1 J).symm)
      (fun _ => Filter.EventuallyEq.rfl)
  have heq' : ∀ A : L2Form Ω,
      pairing Ω v (fromL2Form Ω A) = inner ℂ A (toL2Form Ω v hvw.1) := fun A => by
    rw [← pairing_fromL2Form]
    exact pairing_congr (fun J => (fromL2Form_toL2Form_ae Ω v hvw.1 J).symm)
      (fun _ => Filter.EventuallyEq.rfl)
  rw [heq (c • U), heq' (c • A), inner_smul_left, inner_smul_left,
    ← heq U, ← heq' A, h.2.2 v w hvw]

/-! ### Part 3: Sequential closedness of `squareIntegrableForm`, `dbarGraph`, and `adjointGraph` -/

private lemma integral_mul_eq_inner {n : ℕ} (Ω : Set (E n)) (U : L2Form Ω) (J : Finset (Fin n))
    {ψ : E n → ℂ} (hψ : MemLp ψ 2 (volume.restrict Ω)) :
    (∫ z in Ω, fromL2Form Ω U J z * ψ z) =
      inner ℂ ((hψ.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap).toLp
        (fun z => Complex.conjCLE.toContinuousLinearMap (ψ z))) (U.ofLp J) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hψ.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap).coeFn_toLp]
    with z hz
  rw [RCLike.inner_apply, hz]
  simp [fromL2Form]

private lemma tendsto_squareIntegrableForm {n q : ℕ} {Ω : Set (E n)}
    {Useq : ℕ → L2Form Ω} {U : L2Form Ω}
    (hlim : Tendsto Useq atTop (𝓝 U))
    (hmem : ∀ k, squareIntegrableForm Ω q (fromL2Form Ω (Useq k))) :
    squareIntegrableForm Ω q (fromL2Form Ω U) := by
  refine ⟨fun J => Lp.memLp _, fun J hJ => ?_⟩
  have hcomp : Tendsto (fun k => (Useq k).ofLp J) atTop (𝓝 (U.ofLp J)) :=
    ((PiLp.continuous_apply 2 _ J).tendsto U).comp hlim
  have hzero : ∀ k, (Useq k).ofLp J = 0 := fun k => by
    apply Lp.ext
    filter_upwards [(hmem k).2 J hJ, Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with z hz1 hz2
    change fromL2Form Ω (Useq k) J z = (0 : Lp ℂ 2 (volume.restrict Ω)) z
    rw [hz1, hz2]
    rfl
  have hU0 : U.ofLp J = 0 := by
    have hconst : Tendsto (fun _ : ℕ => (0 : Lp ℂ 2 (volume.restrict Ω))) atTop (𝓝 (U.ofLp J)) := by
      simpa [hzero] using hcomp
    exact tendsto_nhds_unique hconst tendsto_const_nhds
  rw [fromL2Form, hU0]
  exact Lp.coeFn_zero ℂ 2 (volume.restrict Ω)

private lemma tendsto_dbarGraph {n q : ℕ} {Ω : Set (E n)}
    {Useq Wseq : ℕ → L2Form Ω} {U W : L2Form Ω}
    (hUlim : Tendsto Useq atTop (𝓝 U)) (hWlim : Tendsto Wseq atTop (𝓝 W))
    (hdb : ∀ k, dbarGraph Ω q (fromL2Form Ω (Useq k)) (fromL2Form Ω (Wseq k))) :
    dbarGraph Ω q (fromL2Form Ω U) (fromL2Form Ω W) := by
  refine ⟨tendsto_squareIntegrableForm hUlim (fun k => (hdb k).1),
    tendsto_squareIntegrableForm hWlim (fun k => (hdb k).2.1), fun J hJ φ hφ hc hs => ?_⟩
  have hφ_mem : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hc
  have hl_lim : Tendsto (fun k => ∫ z in Ω, fromL2Form Ω (Wseq k) J z * φ z) atTop
      (𝓝 (∫ z in Ω, fromL2Form Ω W J z * φ z)) := by
    simp_rw [integral_mul_eq_inner Ω _ J hφ_mem]
    have hcomp : Tendsto (fun k => (Wseq k).ofLp J) atTop (𝓝 (W.ofLp J)) :=
      ((PiLp.continuous_apply 2 _ J).tendsto W).comp hWlim
    exact ((continuous_const.inner continuous_id).tendsto (W.ofLp J)).comp hcomp
  have hr_lim : Tendsto (fun k => -(∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun m => m < j)).card) *
        ∫ z in Ω, fromL2Form Ω (Useq k) (J.erase j) z * dbarCoeff j φ z)) atTop
      (𝓝 (-(∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun m => m < j)).card) *
        ∫ z in Ω, fromL2Form Ω U (J.erase j) z * dbarCoeff j φ z))) := by
    apply Tendsto.neg
    refine tendsto_finsetSum J fun j _ => Tendsto.const_mul _ ?_
    have hdb_mem := dbarCoeff_memLp Ω j hφ hc
    simp_rw [integral_mul_eq_inner Ω _ (J.erase j) hdb_mem]
    have hcomp : Tendsto (fun k => (Useq k).ofLp (J.erase j)) atTop (𝓝 (U.ofLp (J.erase j))) :=
      ((PiLp.continuous_apply 2 _ (J.erase j)).tendsto U).comp hUlim
    exact ((continuous_const.inner continuous_id).tendsto (U.ofLp (J.erase j))).comp hcomp
  have heq_seq : (fun k => ∫ z in Ω, fromL2Form Ω (Wseq k) J z * φ z) =
      (fun k => -(∑ j ∈ J, ((-1 : ℂ) ^ (J.filter (fun m => m < j)).card) *
        ∫ z in Ω, fromL2Form Ω (Useq k) (J.erase j) z * dbarCoeff j φ z)) :=
    funext fun k => (hdb k).2.2 J hJ φ hφ hc hs
  rw [heq_seq] at hl_lim
  exact tendsto_nhds_unique hl_lim hr_lim

private lemma tendsto_adjointGraph {n q : ℕ} {Ω : Set (E n)}
    {Useq Aseq : ℕ → L2Form Ω} {U A : L2Form Ω}
    (hUlim : Tendsto Useq atTop (𝓝 U)) (hAlim : Tendsto Aseq atTop (𝓝 A))
    (hadj : ∀ k, adjointGraph Ω q (fromL2Form Ω (Useq k)) (fromL2Form Ω (Aseq k))) :
    adjointGraph Ω q (fromL2Form Ω U) (fromL2Form Ω A) := by
  refine ⟨tendsto_squareIntegrableForm hUlim (fun k => (hadj k).1),
    tendsto_squareIntegrableForm hAlim (fun k => (hadj k).2.1), fun v w hvw => ?_⟩
  have hpair_w : ∀ X : L2Form Ω,
      pairing Ω w (fromL2Form Ω X) = inner ℂ X (toL2Form Ω w hvw.2.1) := fun X => by
    rw [← pairing_fromL2Form]
    exact pairing_congr (fun J => (fromL2Form_toL2Form_ae Ω w hvw.2.1 J).symm)
      (fun _ => Filter.EventuallyEq.rfl)
  have hpair_v : ∀ X : L2Form Ω,
      pairing Ω v (fromL2Form Ω X) = inner ℂ X (toL2Form Ω v hvw.1) := fun X => by
    rw [← pairing_fromL2Form]
    exact pairing_congr (fun J => (fromL2Form_toL2Form_ae Ω v hvw.1 J).symm)
      (fun _ => Filter.EventuallyEq.rfl)
  have hl_lim : Tendsto (fun k => pairing Ω w (fromL2Form Ω (Useq k))) atTop
      (𝓝 (pairing Ω w (fromL2Form Ω U))) := by
    simp_rw [hpair_w]
    exact ((continuous_id.inner continuous_const).tendsto U).comp hUlim
  have hr_lim : Tendsto (fun k => pairing Ω v (fromL2Form Ω (Aseq k))) atTop
      (𝓝 (pairing Ω v (fromL2Form Ω A))) := by
    simp_rw [hpair_v]
    exact ((continuous_id.inner continuous_const).tendsto A).comp hAlim
  have heq_seq : (fun k => pairing Ω w (fromL2Form Ω (Useq k))) =
      (fun k => pairing Ω v (fromL2Form Ω (Aseq k))) :=
    funext fun k => (hadj k).2.2 v w hvw
  rw [heq_seq] at hl_lim
  exact tendsto_nhds_unique hl_lim hr_lim

/-! ### Part 4: Extension of the basic estimate and Riesz representation on the closed image space -/

private lemma sqrt_sum_sq_tri {a b a' b' d₁ d₂ : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (h1 : a' ≤ a + d₁) (h2 : b' ≤ b + d₂) :
    Real.sqrt (a' ^ 2 + b' ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + d₁ + d₂ := by
  have hs : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have ha_le : a ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg b))
  have hb_le : b ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg a))
  have h1sq : a' ^ 2 ≤ (a + d₁) ^ 2 := pow_le_pow_left₀ ha' h1 2
  have h2sq : b' ^ 2 ≤ (b + d₂) ^ 2 := pow_le_pow_left₀ hb' h2 2
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  nlinarith

private lemma basic_estimate_extend {n q : ℕ} {Ω : Set (E n)} {C : ℝ} (hC : 0 < C)
    (hdens : ∀ u du au : Form n, dbarGraph Ω q u du → adjointGraph Ω q u au →
      ∀ ε : ℝ, 0 < ε →
        ∃ v dv av : Form n,
          (∀ J, ContDiff ℝ ∞ (v J)) ∧ (∀ J, ContDiff ℝ ∞ (dv J)) ∧ (∀ J, ContDiff ℝ ∞ (av J)) ∧
          dbarGraph Ω q v dv ∧ adjointGraph Ω q v av ∧
          (pairing Ω (fun J z => v J z - u J z) (fun J z => v J z - u J z)).re < ε ∧
          (pairing Ω (fun J z => dv J z - du J z) (fun J z => dv J z - du J z)).re < ε ∧
          (pairing Ω (fun J z => av J z - au J z) (fun J z => av J z - au J z)).re < ε)
    (hsm : ∀ v dv av : Form n,
      (∀ J, ContDiff ℝ ∞ (v J)) → (∀ J, ContDiff ℝ ∞ (dv J)) → (∀ J, ContDiff ℝ ∞ (av J)) →
      dbarGraph Ω q v dv → adjointGraph Ω q v av →
      (pairing Ω v v).re ≤ C * ((pairing Ω dv dv).re + (pairing Ω av av).re))
    {U DU AU : L2Form Ω}
    (hdb : dbarGraph Ω q (fromL2Form Ω U) (fromL2Form Ω DU))
    (hadj : adjointGraph Ω q (fromL2Form Ω U) (fromL2Form Ω AU)) :
    ‖U‖ ^ 2 ≤ C * (‖DU‖ ^ 2 + ‖AU‖ ^ 2) := by
  have hnorm_le : ‖U‖ ≤ Real.sqrt C * Real.sqrt (‖DU‖ ^ 2 + ‖AU‖ ^ 2) := by
    by_contra hlt
    push Not at hlt
    set δ := ‖U‖ - Real.sqrt C * Real.sqrt (‖DU‖ ^ 2 + ‖AU‖ ^ 2)
    have hδ : 0 < δ := sub_pos.mpr hlt
    set M := 1 + 2 * Real.sqrt C
    have hM : 0 < M := by positivity
    set ε := (δ / (2 * M)) ^ 2
    have hε : 0 < ε := by positivity
    obtain ⟨v, dv, av, hv_cd, hdv_cd, hav_cd, hv_db, hv_adj, he_v, he_dv, he_av⟩ :=
      hdens (fromL2Form Ω U) (fromL2Form Ω DU) (fromL2Form Ω AU) hdb hadj ε hε
    let V := toL2Form Ω v hv_db.1
    let DV := toL2Form Ω dv hv_db.2.1
    let AV := toL2Form Ω av hv_adj.2.1
    have hU_eq : toL2Form Ω (fromL2Form Ω U) hdb.1 = U :=
      PiLp.ext fun J => Lp.ext (hdb.1.1 J).coeFn_toLp
    have hDU_eq : toL2Form Ω (fromL2Form Ω DU) hdb.2.1 = DU :=
      PiLp.ext fun J => Lp.ext (hdb.2.1.1 J).coeFn_toLp
    have hAU_eq : toL2Form Ω (fromL2Form Ω AU) hadj.2.1 = AU :=
      PiLp.ext fun J => Lp.ext (hadj.2.1.1 J).coeFn_toLp
    have hv_sq : ‖V - U‖ ^ 2 < ε := by
      rw [← hU_eq, ← pairing_sub_self_re Ω v hv_db.1 (fromL2Form Ω U) hdb.1]; exact he_v
    have hdv_sq : ‖DV - DU‖ ^ 2 < ε := by
      rw [← hDU_eq, ← pairing_sub_self_re Ω dv hv_db.2.1 (fromL2Form Ω DU) hdb.2.1]; exact he_dv
    have hav_sq : ‖AV - AU‖ ^ 2 < ε := by
      rw [← hAU_eq, ← pairing_sub_self_re Ω av hv_adj.2.1 (fromL2Form Ω AU) hadj.2.1]; exact he_av
    have hsqε : Real.sqrt ε = δ / (2 * M) := Real.sqrt_sq (by positivity)
    have hvu : ‖V - U‖ < δ / (2 * M) := by
      rw [← hsqε]; exact (Real.lt_sqrt (norm_nonneg _)).mpr hv_sq
    have hdvdu : ‖DV - DU‖ < δ / (2 * M) := by
      rw [← hsqε]; exact (Real.lt_sqrt (norm_nonneg _)).mpr hdv_sq
    have havau : ‖AV - AU‖ < δ / (2 * M) := by
      rw [← hsqε]; exact (Real.lt_sqrt (norm_nonneg _)).mpr hav_sq
    have hV_est : ‖V‖ ^ 2 ≤ C * (‖DV‖ ^ 2 + ‖AV‖ ^ 2) := by
      rw [← pairing_self_re_toL2Form Ω v hv_db.1,
        ← pairing_self_re_toL2Form Ω dv hv_db.2.1,
        ← pairing_self_re_toL2Form Ω av hv_adj.2.1]
      exact hsm v dv av hv_cd hdv_cd hav_cd hv_db hv_adj
    have hV_norm : ‖V‖ ≤ Real.sqrt C * Real.sqrt (‖DV‖ ^ 2 + ‖AV‖ ^ 2) := by
      have h1 : ‖V‖ ≤ Real.sqrt (C * (‖DV‖ ^ 2 + ‖AV‖ ^ 2)) :=
        Real.le_sqrt_of_sq_le hV_est
      rwa [Real.sqrt_mul hC.le] at h1
    have hDV_le : ‖DV‖ ≤ ‖DU‖ + ‖DV - DU‖ := by
      simpa [sub_add_cancel] using (norm_add_le (DV - DU) DU).trans_eq (add_comm _ _)
    have hAV_le : ‖AV‖ ≤ ‖AU‖ + ‖AV - AU‖ := by
      simpa [sub_add_cancel] using (norm_add_le (AV - AU) AU).trans_eq (add_comm _ _)
    have htri_pair : Real.sqrt (‖DV‖ ^ 2 + ‖AV‖ ^ 2) ≤
        Real.sqrt (‖DU‖ ^ 2 + ‖AU‖ ^ 2) + ‖DV - DU‖ + ‖AV - AU‖ :=
      sqrt_sum_sq_tri (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) (norm_nonneg _) hDV_le hAV_le
    have hU_le : ‖U‖ ≤ ‖V‖ + ‖V - U‖ := by
      simpa [sub_sub_cancel] using norm_sub_le V (V - U)
    have hsqrtC : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
    have h1 : Real.sqrt C * Real.sqrt (‖DV‖ ^ 2 + ‖AV‖ ^ 2) ≤
        Real.sqrt C * (Real.sqrt (‖DU‖ ^ 2 + ‖AU‖ ^ 2) + ‖DV - DU‖ + ‖AV - AU‖) :=
      mul_le_mul_of_nonneg_left htri_pair hsqrtC
    have h2 : Real.sqrt C * ‖DV - DU‖ + Real.sqrt C * ‖AV - AU‖ + ‖V - U‖ ≤
        M * (δ / (2 * M)) := by
      have ha1 : Real.sqrt C * ‖DV - DU‖ ≤ Real.sqrt C * (δ / (2 * M)) :=
        mul_le_mul_of_nonneg_left hdvdu.le hsqrtC
      have ha2 : Real.sqrt C * ‖AV - AU‖ ≤ Real.sqrt C * (δ / (2 * M)) :=
        mul_le_mul_of_nonneg_left havau.le hsqrtC
      linarith
    have hhalf : M * (δ / (2 * M)) = δ / 2 := by
      field_simp [hM.ne']
    linarith
  calc ‖U‖ ^ 2 ≤ (Real.sqrt C * Real.sqrt (‖DU‖ ^ 2 + ‖AU‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = (Real.sqrt C) ^ 2 * (Real.sqrt (‖DU‖ ^ 2 + ‖AU‖ ^ 2)) ^ 2 := mul_pow _ _ 2
    _ = C * (‖DU‖ ^ 2 + ‖AU‖ ^ 2) := by
      rw [Real.sq_sqrt hC.le, Real.sq_sqrt (by positivity)]

private lemma pairForm_norm_sq {n : ℕ} (Ω : Set (E n)) (p : PairForm Ω) :
    ‖p‖ ^ 2 = ‖p.ofLp false‖ ^ 2 + ‖p.ofLp true‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) p
  rw [PiLp.inner_apply, Fintype.sum_bool] at h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hre := congrArg Complex.re h
  rw [Complex.add_re] at hre
  change ((‖p.ofLp true‖ : ℂ) ^ 2).re + ((‖p.ofLp false‖ : ℂ) ^ 2).re = ((‖p‖ : ℂ) ^ 2).re at hre
  rw [ofReal_sq_re, ofReal_sq_re, ofReal_sq_re] at hre
  linarith

private noncomputable def imageSubmodule {n : ℕ} (Ω : Set (E n)) (q : ℕ) :
    Submodule ℂ (PairForm Ω) where
  carrier := {p | ∃ U : L2Form Ω,
    dbarGraph Ω q (fromL2Form Ω U) (fromL2Form Ω (p.ofLp false)) ∧
    adjointGraph Ω q (fromL2Form Ω U) (fromL2Form Ω (p.ofLp true))}
  zero_mem' := ⟨0, dbarGraph_fromL2Form_zero Ω, adjointGraph_fromL2Form_zero Ω⟩
  add_mem' := by
    rintro p₁ p₂ ⟨U₁, hdb₁, hadj₁⟩ ⟨U₂, hdb₂, hadj₂⟩
    exact ⟨U₁ + U₂, dbarGraph_fromL2Form_add hdb₁ hdb₂,
      adjointGraph_fromL2Form_add hadj₁ hadj₂⟩
  smul_mem' := by
    rintro c p ⟨U, hdb, hadj⟩
    exact ⟨c • U, dbarGraph_fromL2Form_smul c hdb, adjointGraph_fromL2Form_smul c hadj⟩

private lemma imageSubmodule_unique_witness {n q : ℕ} {Ω : Set (E n)} {C : ℝ}
    (hest : ∀ U DU AU : L2Form Ω,
      dbarGraph Ω q (fromL2Form Ω U) (fromL2Form Ω DU) →
      adjointGraph Ω q (fromL2Form Ω U) (fromL2Form Ω AU) →
      ‖U‖ ^ 2 ≤ C * (‖DU‖ ^ 2 + ‖AU‖ ^ 2))
    {p : PairForm Ω} {U₁ U₂ : L2Form Ω}
    (hdb₁ : dbarGraph Ω q (fromL2Form Ω U₁) (fromL2Form Ω (p.ofLp false)))
    (hadj₁ : adjointGraph Ω q (fromL2Form Ω U₁) (fromL2Form Ω (p.ofLp true)))
    (hdb₂ : dbarGraph Ω q (fromL2Form Ω U₂) (fromL2Form Ω (p.ofLp false)))
    (hadj₂ : adjointGraph Ω q (fromL2Form Ω U₂) (fromL2Form Ω (p.ofLp true))) :
    U₁ = U₂ := by
  have hdb_sub : dbarGraph Ω q (fromL2Form Ω (U₁ + (-1 : ℂ) • U₂))
      (fromL2Form Ω (p.ofLp false + (-1 : ℂ) • p.ofLp false)) :=
    dbarGraph_fromL2Form_add hdb₁ (dbarGraph_fromL2Form_smul (-1 : ℂ) hdb₂)
  have hadj_sub : adjointGraph Ω q (fromL2Form Ω (U₁ + (-1 : ℂ) • U₂))
      (fromL2Form Ω (p.ofLp true + (-1 : ℂ) • p.ofLp true)) :=
    adjointGraph_fromL2Form_add hadj₁ (adjointGraph_fromL2Form_smul (-1 : ℂ) hadj₂)
  have h0f : p.ofLp false + (-1 : ℂ) • p.ofLp false = 0 := by simp
  have h0t : p.ofLp true + (-1 : ℂ) • p.ofLp true = 0 := by simp
  rw [h0f] at hdb_sub
  rw [h0t] at hadj_sub
  have hsq := hest _ _ _ hdb_sub hadj_sub
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_zero] at hsq
  have hnorm0 : ‖U₁ + (-1 : ℂ) • U₂‖ = 0 := by nlinarith [sq_nonneg ‖U₁ + (-1 : ℂ) • U₂‖]
  have hzero : U₁ + (-1 : ℂ) • U₂ = 0 := norm_eq_zero.mp hnorm0
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hzero
  exact hzero

private lemma isClosed_imageSubmodule {n q : ℕ} {Ω : Set (E n)} {C : ℝ} (hC : 0 < C)
    (hest : ∀ U DU AU : L2Form Ω,
      dbarGraph Ω q (fromL2Form Ω U) (fromL2Form Ω DU) →
      adjointGraph Ω q (fromL2Form Ω U) (fromL2Form Ω AU) →
      ‖U‖ ^ 2 ≤ C * (‖DU‖ ^ 2 + ‖AU‖ ^ 2)) :
    IsClosed (imageSubmodule Ω q : Set (PairForm Ω)) := by
  apply IsSeqClosed.isClosed
  intro pseq p hpseq hlim
  choose Useq hdb_seq hadj_seq using hpseq
  have hUcauchy : CauchySeq Useq := by
    have hp_cauchy : CauchySeq pseq := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hp_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hp_cauchy (ε / Real.sqrt C) (div_pos hε (Real.sqrt_pos.mpr hC))
    refine ⟨N, fun k hk m hm => ?_⟩
    have hdist_p : ‖pseq k - pseq m‖ < ε / Real.sqrt C := by
      simpa [dist_eq_norm] using hN k hk m hm
    have hsub_db : dbarGraph Ω q (fromL2Form Ω (Useq k + (-1 : ℂ) • Useq m))
        (fromL2Form Ω ((pseq k).ofLp false + (-1 : ℂ) • (pseq m).ofLp false)) :=
      dbarGraph_fromL2Form_add (hdb_seq k) (dbarGraph_fromL2Form_smul (-1 : ℂ) (hdb_seq m))
    have hsub_adj : adjointGraph Ω q (fromL2Form Ω (Useq k + (-1 : ℂ) • Useq m))
        (fromL2Form Ω ((pseq k).ofLp true + (-1 : ℂ) • (pseq m).ofLp true)) :=
      adjointGraph_fromL2Form_add (hadj_seq k) (adjointGraph_fromL2Form_smul (-1 : ℂ) (hadj_seq m))
    have hsub_eq : Useq k + (-1 : ℂ) • Useq m = Useq k - Useq m := by simp [sub_eq_add_neg]
    have hsub_f : (pseq k).ofLp false + (-1 : ℂ) • (pseq m).ofLp false =
        (pseq k - pseq m).ofLp false := by simp [sub_eq_add_neg]
    have hsub_t : (pseq k).ofLp true + (-1 : ℂ) • (pseq m).ofLp true =
        (pseq k - pseq m).ofLp true := by simp [sub_eq_add_neg]
    rw [hsub_eq, hsub_f] at hsub_db
    rw [hsub_eq, hsub_t] at hsub_adj
    have hsq := hest _ _ _ hsub_db hsub_adj
    rw [← pairForm_norm_sq Ω (pseq k - pseq m)] at hsq
    have hle : ‖Useq k - Useq m‖ ≤ Real.sqrt C * ‖pseq k - pseq m‖ := by
      have h1 := Real.le_sqrt_of_sq_le hsq
      rw [Real.sqrt_mul hC.le, Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1
    rw [dist_eq_norm]
    calc ‖Useq k - Useq m‖ ≤ Real.sqrt C * ‖pseq k - pseq m‖ := hle
      _ < Real.sqrt C * (ε / Real.sqrt C) :=
        mul_lt_mul_of_pos_left hdist_p (Real.sqrt_pos.mpr hC)
      _ = ε := mul_div_cancel₀ ε (Real.sqrt_pos.mpr hC).ne'
  obtain ⟨U, hUlim⟩ := cauchySeq_tendsto_of_complete hUcauchy
  have hflim : Tendsto (fun k => (pseq k).ofLp false) atTop (𝓝 (p.ofLp false)) :=
    ((PiLp.continuous_apply 2 _ false).tendsto p).comp hlim
  have htlim : Tendsto (fun k => (pseq k).ofLp true) atTop (𝓝 (p.ofLp true)) :=
    ((PiLp.continuous_apply 2 _ true).tendsto p).comp hlim
  exact ⟨U, tendsto_dbarGraph hUlim hflim hdb_seq, tendsto_adjointGraph hUlim htlim hadj_seq⟩

private lemma exists_riesz_witness {n q : ℕ} {Ω : Set (E n)} {C : ℝ} (hC : 0 < C)
    (hest : ∀ U DU AU : L2Form Ω,
      dbarGraph Ω q (fromL2Form Ω U) (fromL2Form Ω DU) →
      adjointGraph Ω q (fromL2Form Ω U) (fromL2Form Ω AU) →
      ‖U‖ ^ 2 ≤ C * (‖DU‖ ^ 2 + ‖AU‖ ^ 2))
    (F : L2Form Ω) :
    ∃ x₀ : ↥(imageSubmodule Ω q),
      ∀ (y : ↥(imageSubmodule Ω q)) (V : L2Form Ω),
        dbarGraph Ω q (fromL2Form Ω V) (fromL2Form Ω (y.1.ofLp false)) →
        adjointGraph Ω q (fromL2Form Ω V) (fromL2Form Ω (y.1.ofLp true)) →
        inner ℂ x₀.1 y.1 = inner ℂ F V := by
  have hW_closed : IsClosed (imageSubmodule Ω q : Set (PairForm Ω)) :=
    isClosed_imageSubmodule hC hest
  have : CompleteSpace ↥(imageSubmodule Ω q) := hW_closed.completeSpace_coe
  let wit : ↥(imageSubmodule Ω q) → L2Form Ω := fun y => y.2.choose
  have hwit_db : ∀ y : ↥(imageSubmodule Ω q),
      dbarGraph Ω q (fromL2Form Ω (wit y)) (fromL2Form Ω (y.1.ofLp false)) :=
    fun y => y.2.choose_spec.1
  have hwit_adj : ∀ y : ↥(imageSubmodule Ω q),
      adjointGraph Ω q (fromL2Form Ω (wit y)) (fromL2Form Ω (y.1.ofLp true)) :=
    fun y => y.2.choose_spec.2
  have hwit_add : ∀ y₁ y₂ : ↥(imageSubmodule Ω q), wit (y₁ + y₂) = wit y₁ + wit y₂ := by
    intro y₁ y₂
    have h1 : dbarGraph Ω q (fromL2Form Ω (wit y₁ + wit y₂))
        (fromL2Form Ω ((y₁ + y₂).1.ofLp false)) :=
      dbarGraph_fromL2Form_add (hwit_db y₁) (hwit_db y₂)
    have h2 : adjointGraph Ω q (fromL2Form Ω (wit y₁ + wit y₂))
        (fromL2Form Ω ((y₁ + y₂).1.ofLp true)) :=
      adjointGraph_fromL2Form_add (hwit_adj y₁) (hwit_adj y₂)
    exact imageSubmodule_unique_witness hest (hwit_db (y₁ + y₂)) (hwit_adj (y₁ + y₂)) h1 h2
  have hwit_smul : ∀ (c : ℂ) (y : ↥(imageSubmodule Ω q)), wit (c • y) = c • wit y := by
    intro c y
    have h1 : dbarGraph Ω q (fromL2Form Ω (c • wit y))
        (fromL2Form Ω ((c • y).1.ofLp false)) :=
      dbarGraph_fromL2Form_smul c (hwit_db y)
    have h2 : adjointGraph Ω q (fromL2Form Ω (c • wit y))
        (fromL2Form Ω ((c • y).1.ofLp true)) :=
      adjointGraph_fromL2Form_smul c (hwit_adj y)
    exact imageSubmodule_unique_witness hest (hwit_db (c • y)) (hwit_adj (c • y)) h1 h2
  have hwit_norm : ∀ y : ↥(imageSubmodule Ω q), ‖wit y‖ ≤ Real.sqrt C * ‖y‖ := fun y => by
    have hsq := hest _ _ _ (hwit_db y) (hwit_adj y)
    rw [← pairForm_norm_sq Ω y.1] at hsq
    have h1 := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul hC.le, Real.sqrt_sq (norm_nonneg _)] at h1
    exact h1
  let Llin : ↥(imageSubmodule Ω q) →ₗ[ℂ] ℂ := {
    toFun := fun y => inner ℂ F (wit y)
    map_add' := fun y₁ y₂ => by rw [hwit_add, inner_add_right]
    map_smul' := fun c y => by rw [hwit_smul, inner_smul_right]; rfl
  }
  let L : StrongDual ℂ ↥(imageSubmodule Ω q) := Llin.mkContinuous (‖F‖ * Real.sqrt C) fun y => by
    calc ‖Llin y‖ = ‖inner ℂ F (wit y)‖ := rfl
      _ ≤ ‖F‖ * ‖wit y‖ := norm_inner_le_norm F (wit y)
      _ ≤ ‖F‖ * (Real.sqrt C * ‖y‖) := mul_le_mul_of_nonneg_left (hwit_norm y) (norm_nonneg F)
      _ = (‖F‖ * Real.sqrt C) * ‖y‖ := by ring
  refine ⟨(InnerProductSpace.toDual ℂ ↥(imageSubmodule Ω q)).symm L, ?_⟩
  intro y V hdb hadj
  have hwit_V : wit y = V :=
    imageSubmodule_unique_witness hest (hwit_db y) (hwit_adj y) hdb hadj
  calc inner ℂ ((InnerProductSpace.toDual ℂ ↥(imageSubmodule Ω q)).symm L).1 y.1
      = inner ℂ ((InnerProductSpace.toDual ℂ ↥(imageSubmodule Ω q)).symm L) y := rfl
    _ = L y := InnerProductSpace.toDual_symm_apply
    _ = inner ℂ F (wit y) := rfl
    _ = inner ℂ F V := congrArg (inner ℂ F) hwit_V

private lemma neumannSolution_of_basic_estimate {n q : ℕ} {Ω : Set (E n)} {C : ℝ} (hC : 0 < C)
    (hest : ∀ U DU AU : L2Form Ω,
      dbarGraph Ω q (fromL2Form Ω U) (fromL2Form Ω DU) →
      adjointGraph Ω q (fromL2Form Ω U) (fromL2Form Ω AU) →
      ‖U‖ ^ 2 ≤ C * (‖DU‖ ^ 2 + ‖AU‖ ^ 2))
    (f : Form n) (hf : squareIntegrableForm Ω q f) :
    ∃ u : Form n, neumannSolution Ω q f u := by
  obtain ⟨x₀, hx₀⟩ := exists_riesz_witness hC hest (toL2Form Ω f hf)
  obtain ⟨U₀, hU₀_db, hU₀_adj⟩ := x₀.2
  refine ⟨fromL2Form Ω U₀, fromL2Form Ω (x₀.1.ofLp false), fromL2Form Ω (x₀.1.ofLp true),
    hU₀_db, hU₀_adj, ?_⟩
  intro v dv av hv_db hv_adj
  let V : L2Form Ω := toL2Form Ω v hv_db.1
  let DV : L2Form Ω := toL2Form Ω dv hv_db.2.1
  let AV : L2Form Ω := toL2Form Ω av hv_adj.2.1
  let pV : PairForm Ω := WithLp.toLp 2 (fun b => if b then AV else DV)
  have hpV_db : dbarGraph Ω q (fromL2Form Ω V) (fromL2Form Ω (pV.ofLp false)) :=
    (dbarGraph_congr (fromL2Form_toL2Form_ae Ω v hv_db.1)
      (fromL2Form_toL2Form_ae Ω dv hv_db.2.1)).mpr hv_db
  have hpV_adj : adjointGraph Ω q (fromL2Form Ω V) (fromL2Form Ω (pV.ofLp true)) :=
    (adjointGraph_congr (fromL2Form_toL2Form_ae Ω v hv_db.1)
      (fromL2Form_toL2Form_ae Ω av hv_adj.2.1)).mpr hv_adj
  have hriesz : inner ℂ x₀.1 pV = inner ℂ (toL2Form Ω f hf) V :=
    hx₀ ⟨pV, V, hpV_db, hpV_adj⟩ V hpV_db hpV_adj
  have hinner_exp : inner ℂ x₀.1 pV =
      inner ℂ (x₀.1.ofLp false) DV + inner ℂ (x₀.1.ofLp true) AV := by
    rw [PiLp.inner_apply, Fintype.sum_bool]
    rw [add_comm]
    rfl
  rw [hinner_exp] at hriesz
  have hconj := congrArg (starRingEnd ℂ) hriesz
  simp only [map_add, inner_conj_symm] at hconj
  have hp1 : pairing Ω (fromL2Form Ω (x₀.1.ofLp false)) dv = inner ℂ DV (x₀.1.ofLp false) := by
    rw [← pairing_fromL2Form]
    exact pairing_congr (fun _ => Filter.EventuallyEq.rfl)
      (fun J => (fromL2Form_toL2Form_ae Ω dv hv_db.2.1 J).symm)
  have hp2 : pairing Ω (fromL2Form Ω (x₀.1.ofLp true)) av = inner ℂ AV (x₀.1.ofLp true) := by
    rw [← pairing_fromL2Form]
    exact pairing_congr (fun _ => Filter.EventuallyEq.rfl)
      (fun J => (fromL2Form_toL2Form_ae Ω av hv_adj.2.1 J).symm)
  have hpf : pairing Ω f v = inner ℂ V (toL2Form Ω f hf) := pairing_toL2Form Ω f hf v hv_db.1
  rw [hp1, hp2, hpf]
  exact hconj

/-! ### Part 5: Reduction hypotheses and assembly -/

/-- Hörmander-Kohn-Nirenberg density of smooth forms in `Dom(∂̄_q) ∩ Dom(∂̄_{q-1}*)`:
on any bounded smooth domain `Ω ⊆ ℂ^n`, every triple `(u, du, au)` in the joint graph of
`dbarGraph Ω q` and `adjointGraph Ω q` can be approximated arbitrarily closely in the L² graph
norm by smooth forms `(v, dv, av)` in the same joint graph domain. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → Bornology.IsBounded Ω →
    (∃ r, definingFunction Ω r) → ∀ q : ℕ, 1 ≤ q → q ≤ n →
    ∀ u du au : Form n, dbarGraph Ω q u du → adjointGraph Ω q u au →
    ∀ ε : ℝ, 0 < ε →
      ∃ v dv av : Form n,
        (∀ J, ContDiff ℝ ∞ (v J)) ∧ (∀ J, ContDiff ℝ ∞ (dv J)) ∧ (∀ J, ContDiff ℝ ∞ (av J)) ∧
        dbarGraph Ω q v dv ∧ adjointGraph Ω q v av ∧
        (pairing Ω (fun J z => v J z - u J z) (fun J z => v J z - u J z)).re < ε ∧
        (pairing Ω (fun J z => dv J z - du J z) (fun J z => dv J z - du J z)).re < ε ∧
        (pairing Ω (fun J z => av J z - au J z) (fun J z => av J z - au J z)).re < ε

/-- Morrey-Kohn-Hörmander L² basic estimate on smooth forms: on any bounded smooth pseudoconvex
domain `Ω ⊆ ℂ^n` and form degree `1 ≤ q ≤ n`, there exists `C > 0` such that every smooth triple
`(v, dv, av)` in `Dom(∂̄_q) ∩ Dom(∂̄_{q-1}*)` satisfies
`‖v‖² ≤ C (‖dv‖² + ‖av‖²)`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → Bornology.IsBounded Ω →
    pseudoconvex Ω → ∀ q : ℕ, 1 ≤ q → q ≤ n →
    ∃ C : ℝ, 0 < C ∧ ∀ v dv av : Form n,
      (∀ J, ContDiff ℝ ∞ (v J)) → (∀ J, ContDiff ℝ ∞ (dv J)) → (∀ J, ContDiff ℝ ∞ (av J)) →
      dbarGraph Ω q v dv → adjointGraph Ω q v av →
      (pairing Ω v v).re ≤ C * ((pairing Ω dv dv).re + (pairing Ω av av).re)

theorem main : H1 → H2 → OMA.R_arxiv_2504_03562_R1.H1 := by
  intro hdens hbasic n hn Ω hO _ hB hpc _ q hq1 hqn f hf
  obtain ⟨C, hC, hsm⟩ := hbasic n hn Ω hO hB hpc q hq1 hqn
  have hdef : ∃ r, definingFunction Ω r := ⟨hpc.choose, hpc.choose_spec.1⟩
  have hest : ∀ U DU AU : L2Form Ω,
      dbarGraph Ω q (fromL2Form Ω U) (fromL2Form Ω DU) →
      adjointGraph Ω q (fromL2Form Ω U) (fromL2Form Ω AU) →
      ‖U‖ ^ 2 ≤ C * (‖DU‖ ^ 2 + ‖AU‖ ^ 2) := fun U DU AU hdb hadj =>
    basic_estimate_extend hC (hdens n hn Ω hO hB hdef q hq1 hqn) hsm hdb hadj
  exact neumannSolution_of_basic_estimate hC hest f hf

end OMA.R_arxiv_2504_03562_R1_H1_R1
