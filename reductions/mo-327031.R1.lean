import OMAStatements.S_mo_327031

-- Reduction mo-327031.R1 of On the definition of regular rings
-- Credit: @para1lel

namespace OMA.R_mo_327031_R1

open CategoryTheory

universe u v

private theorem liftWitness (R : CommRingCat.{0}) (f : R →ₗ[R] R × R)
    (hIdeals : ∀ I : Ideal R, I.FG → projectiveDimension (ModuleCat.of R ↥I) < ⊤)
    (hCoker : projectiveDimension (ModuleCat.of R ((R × R) ⧸ LinearMap.range f)) = ⊤) :
    type_of% @OMA.S_mo_327031.main.{u,v} := by
  let S := CommRingCat.of (ULift.{u} R)
  let e : R ≃+* S := ULift.ringEquiv.symm
  let _ : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  let _ : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  let _ : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  let e₂ : (R × R) ≃ₛₗ[e.toRingHom] (S × S) :=
    { toEquiv := e.toEquiv.prodCongr e.toEquiv
      map_add' x y := Prod.ext (e.map_add x.1 y.1) (e.map_add x.2 y.2)
      map_smul' r x := Prod.ext (e.map_mul r x.1) (e.map_mul r x.2) }
  let P : Submodule S (S × S) := (LinearMap.range f).map e₂.toLinearMap
  let q := Submodule.Quotient.equiv (LinearMap.range f) P e₂ rfl
  let _ : Small.{v} S := small_of_injective e.symm.injective
  let _ : Small.{v} ((S × S) ⧸ P) := small_of_injective q.symm.injective
  let M := ModuleCat.of S (Shrink.{v} ((S × S) ⧸ P))
  refine ⟨S, ?_, M, ?_, ?_⟩
  · intro I hI
    let e₁ : S ≃ₛₗ[e.symm.toRingHom] R := { e.symm with map_smul' := e.symm.map_mul }
    let J : Ideal R := Submodule.map e₁.toLinearMap (I : Submodule S S)
    have hJ : J.FG := Submodule.FG.map e₁.toLinearMap hI
    let iso := e₁.submoduleMap I
    have hDim := ModuleCat.projectiveDimension_eq_of_semiLinearEquiv
      (M := ModuleCat.of S ↥I) (N := ModuleCat.of R ↥J) e.symm iso
    exact hDim.trans_lt (hIdeals J hJ)
  · have : Module.FinitePresentation S ((S × S) ⧸ P) := by
      apply Module.finitePresentation_of_free_of_surjective P.mkQ P.mkQ_surjective
      rw [Submodule.ker_mkQ]
      exact (Submodule.fg_range f).map e₂.toLinearMap
    exact Module.FinitePresentation.of_equiv (Shrink.linearEquiv S _).symm
  · let q' := q.trans (Shrink.linearEquiv S _).symm
    exact (ModuleCat.projectiveDimension_eq_of_semiLinearEquiv
      (M := ModuleCat.of R ((R × R) ⧸ LinearMap.range f)) (N := M) e q').symm.trans hCoker

/-- Construct a Bertin-regular ring with two elements whose common annihilator
has infinite projective dimension. The kernel is the ideal of scalars annihilating both entries. -/
def H1 : Prop :=
  ∃ (R : CommRingCat.{0}) (a b : R),
    (∀ I : Ideal R, I.FG → projectiveDimension (ModuleCat.of R ↥I) < ⊤) ∧
    projectiveDimension
      (ModuleCat.of R ↥(LinearMap.ker ((LinearMap.id : R →ₗ[R] R).smulRight (a, b)))) = ⊤

/-- Dimension shifting through a map from a rank-one free module to a rank-two free
module transfers infinite projective dimension from the kernel to the cokernel. -/
def H2 : Prop :=
  ∀ (R : CommRingCat.{0}) (f : R →ₗ[R] R × R),
    projectiveDimension (ModuleCat.of R ↥(LinearMap.ker f)) = ⊤ →
    projectiveDimension (ModuleCat.of R ((R × R) ⧸ LinearMap.range f)) = ⊤

theorem main : H1 → H2 → type_of% @OMA.S_mo_327031.main := by
  intro hRing hShift
  obtain ⟨R, a, b, hIdeals, hAnnihilator⟩ := hRing
  let f : R →ₗ[R] R × R := (LinearMap.id : R →ₗ[R] R).smulRight (a, b)
  exact liftWitness R f hIdeals (hShift R f hAnnihilator)

end OMA.R_mo_327031_R1
