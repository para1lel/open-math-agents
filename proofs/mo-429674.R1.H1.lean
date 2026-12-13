import OMAReductions.R_mo_429674_R1
import Mathlib

-- Step mo-429674.R1.H1: hypothesis H1 of reduction mo-429674.R1
-- Credit: @para1lel

open MeasureTheory Set Metric
open scoped ENNReal Pointwise Matrix
open OMA.S_mo_429674 (Index Unitary coordinateVolume sphereProbability reshape firstColumn)

private abbrev UnitSphere (ι : Type) [Fintype ι] := ↥(sphere (0 : EuclideanSpace ℂ ι) 1)

-- The Haar and cone arguments and the basis extension are adapted from @pankajarm.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aa41c9f58c811ca5f1d6a516465edfe126aa52a1/proofs/mo-429674.lean#L195-L217 (via LTS Wiki)
private instance coordinateHaar (ι : Type) [Fintype ι] : (coordinateVolume ι).IsAddHaarMeasure := by
  have : ⇑(MeasurableEquiv.toLp 2 (ι → ℂ)) = ⇑(EuclideanSpace.equiv ι ℂ).symm := rfl
  unfold coordinateVolume
  rw [this]
  infer_instance

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def unitaryIso (g : Unitary ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι := by
  refine Unitary.linearIsometryEquiv ⟨Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) g.val, ?_⟩
  rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul,
    Unitary.star_mul_self_of_mem g.2, Unitary.mul_star_self_of_mem g.2, map_one]
  exact ⟨rfl, rfl⟩

private noncomputable def actOnSphere (g : Unitary ι) (x : UnitSphere ι) : UnitSphere ι :=
  ⟨unitaryIso g x.1, by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aa41c9f58c811ca5f1d6a516465edfe126aa52a1/proofs/mo-429674.lean#L220-L242 (via LTS Wiki)
private lemma volume_invariant (g : Unitary ι) :
    (coordinateVolume ι).map (unitaryIso g) = coordinateVolume ι := by
  set μ := coordinateVolume ι
  have hH : (μ.map (unitaryIso g)).IsAddHaarMeasure := by
    have : ⇑(unitaryIso g) = ⇑(unitaryIso g).toContinuousLinearEquiv := rfl
    rw [this]; infer_instance
  have heq := Measure.isAddLeftInvariant_eq_smul (μ.map (unitaryIso g)) μ
  set c := Measure.addHaarScalarFactor (μ.map (unitaryIso g)) μ
  have hball : (μ.map (unitaryIso g)) (ball 0 1) = μ (ball 0 1) := by
    rw [Measure.map_apply (unitaryIso g).continuous.measurable measurableSet_ball]
    congr 1
    ext x
    simp
  have hpos : μ (ball 0 1) ≠ 0 := (isOpen_ball.measure_pos μ (by simp)).ne'
  have htop : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hc : c = 1 := by
    have h1 := congrArg (fun ν : Measure (EuclideanSpace ℂ ι) => ν (ball 0 1)) heq
    simp only [Measure.smul_apply, hball, ENNReal.smul_def, smul_eq_mul] at h1
    have h2 : (c : ℝ≥0∞) = 1 := (ENNReal.mul_eq_right hpos htop).mp h1.symm
    exact_mod_cast h2
  rw [heq, hc, one_smul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aa41c9f58c811ca5f1d6a516465edfe126aa52a1/proofs/mo-429674.lean#L248-L287 (via LTS Wiki)
private lemma angular_invariance (g : Unitary ι) :
    MeasurePreserving (actOnSphere g) (sphereProbability ι) (sphereProbability ι) := by
  have hm : Measurable (actOnSphere g) :=
    ((unitaryIso g).continuous.measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hm, ?_⟩
  unfold sphereProbability
  rw [Measure.map_smul]
  congr 1
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  let e := (unitaryIso g).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : ⇑e = ⇑(unitaryIso g) := rfl
  have smul (r : ℝ) (y : EuclideanSpace ℂ ι) : unitaryIso g (r • y) = r • unitaryIso g y :=
    LinearMap.map_smul_of_tower (unitaryIso g).toLinearEquiv.toLinearMap r y
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' (actOnSphere g ⁻¹' s) : Set (EuclideanSpace ℂ ι)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage, he]
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨r, hr, _, ⟨actOnSphere g y, hy, rfl⟩, ?_⟩
      exact (smul r y.1).symm
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, hx⟩
      let y : UnitSphere ι := ⟨(unitaryIso g).symm z.1, by simp⟩
      have hy : actOnSphere g y = z := by
        apply Subtype.ext; simp [actOnSphere, y]
      refine ⟨r, hr, _, ⟨y, by rw [hy]; exact hz, rfl⟩, ?_⟩
      apply (unitaryIso g).injective
      rw [smul, ← hx]
      simp [y]
  rw [hset, ← MeasurableEquiv.map_apply, he, volume_invariant]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aa41c9f58c811ca5f1d6a516465edfe126aa52a1/proofs/mo-429674.lean#L289-L302 (via LTS Wiki)
private lemma angular_probability (ι : Type) [Fintype ι] [Nonempty ι] :
    IsProbabilityMeasure (sphereProbability ι) := by
  have h0 : (coordinateVolume ι).toSphere univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    refine mul_ne_zero ?_ (isOpen_ball.measure_pos _ (by simp)).ne'
    have : 0 < Module.finrank ℝ (EuclideanSpace ℂ ι) := Module.finrank_pos
    exact_mod_cast this.ne'
  constructor
  simp only [sphereProbability, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)

private lemma joint_measurable :
    Measurable (fun p : Unitary ι × UnitSphere ι => actOnSphere p.1 p.2) := by
  have hU : Measurable (fun U : Unitary ι => fun i j => U i j) :=
    Measurable.of_comap_le le_rfl
  have hx : Measurable (fun x : UnitSphere ι => WithLp.ofLp x.1) :=
    (MeasurableEquiv.toLp 2 (ι → ℂ)).symm.measurable.comp measurable_subtype_coe
  apply Measurable.subtype_mk
  change Measurable (fun p : Unitary ι × UnitSphere ι =>
    MeasurableEquiv.toLp 2 (ι → ℂ) (fun i => ∑ j, p.1 i j * p.2.val j))
  refine (MeasurableEquiv.toLp 2 (ι → ℂ)).measurable.comp (measurable_pi_lambda _ ?_)
  intro i
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hU.comp measurable_fst))).mul
    ((measurable_pi_apply j).comp (hx.comp measurable_snd))

private noncomputable def axis (k : ι) : UnitSphere ι :=
  ⟨EuclideanSpace.single k 1, by simp⟩

private lemma axis_coord (g : Unitary ι) (k i : ι) :
    (actOnSphere g (axis k)).val i = g i k := by
  change (g.val *ᵥ Pi.single k 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aa41c9f58c811ca5f1d6a516465edfe126aa52a1/proofs/mo-429674.lean#L95-L118 (via LTS Wiki)
private lemma transitive (k : ι) (x : UnitSphere ι) : ∃ g : Unitary ι, actOnSphere g (axis k) = x := by
  let v : ι → EuclideanSpace ℂ ι := fun _ => x.val
  have hv : Orthonormal ℂ (({k} : Set ι).domRestrict v) := by
    refine ⟨fun _ => by simp [v], ?_⟩
    intro i j hij
    exact (hij (Subtype.ext (by rw [i.2, j.2]))).elim
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  let B := EuclideanSpace.basisFun ι ℂ
  refine ⟨⟨_, B.toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  apply Subtype.ext
  ext i
  rw [axis_coord]
  change B.toBasis.toMatrix b i k = _
  rw [Module.Basis.toMatrix_apply, hb k rfl]
  simp [B, v]

theorem OMA.solution : OMA.R_mo_429674_R1.H1 := by
  intro d₁ d₂
  refine ⟨angular_probability _, axis (0, 0), actOnSphere, joint_measurable,
    angular_invariance, ?_, ?_⟩
  · intro x
    obtain ⟨g, hg⟩ := transitive (0, 0) x
    refine ⟨g, fun U => ?_⟩
    rw [← hg]
    apply Subtype.ext
    apply WithLp.ofLp_injective
    change U.val *ᵥ (g.val *ᵥ Pi.single (0, 0) 1) = (U.val * g.val) *ᵥ Pi.single (0, 0) 1
    exact Matrix.mulVec_mulVec _ _ _
  · intro U
    funext i j
    exact axis_coord U (0, 0) (i, j)

