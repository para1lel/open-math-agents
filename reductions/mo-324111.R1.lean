import OMAStatements.S_mo_324111

/-!
Compose two maps reversing the coproduct: the linear antipode and a
conjugate-linear algebra involution. The latter must reverse the coproduct,
so descent to an ordinary real Hopf algebra alone is insufficient. See
Kassel, *Quantum Groups*, Lemma IV.8.2, for the algebraic star criterion.
-/

open scoped TensorProduct
open Bialgebra HopfAlgebra OMA.S_mo_324111

namespace OMA.R_mo_324111_R1

private theorem buildStar {H : Type} [Ring H] [HopfAlgebra ℂ H]
    (σ : H →ₛₗ[starRingEnd ℂ] H)
    (hσmul : ∀ a b : H, σ (a * b) = σ a * σ b)
    (hσsq : Function.Involutive σ)
    (hSsq : Function.Involutive (antipode ℂ (A := H)))
    (hcomm : ∀ a : H, σ (antipode ℂ a) = antipode ℂ (σ a))
    (hSΔ : ∀ a : H, comulAlgHom ℂ H (antipode ℂ a) =
      TensorProduct.map (antipode ℂ) (antipode ℂ)
        (TensorProduct.comm ℂ H H (comulAlgHom ℂ H a)))
    (hσΔ : ∀ a : H, comulAlgHom ℂ H (σ a) =
      TensorProduct.map σ σ (TensorProduct.comm ℂ H H (comulAlgHom ℂ H a))) :
    Nonempty (KacStructure H) := by
  let S : H →ₗ[ℂ] H := antipode ℂ
  let τ : H →ₛₗ[starRingEnd ℂ] H := σ.comp S
  letI starH : StarRing H :=
    { star := τ
      star_involutive := by
        intro a
        change σ (S (σ (S a))) = a
        rw [← hcomm (S a), hσsq, hSsq]
      star_mul := by
        intro a b
        change σ (S (a * b)) = σ (S b) * σ (S a)
        rw [HopfAlgebra.antipode_mul_antidistrib, hσmul]
      star_add := map_add τ }
  letI starScalars : StarModule ℂ H :=
    { star_smul := fun r a => τ.map_smulₛₗ r a }
  refine ⟨⟨starH, starScalars, ?_⟩⟩
  intro a
  have hTensor (z : H ⊗[ℂ] H) :
      TensorProduct.map σ σ (TensorProduct.comm ℂ H H
        (TensorProduct.map S S (TensorProduct.comm ℂ H H z))) = star z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul, TensorProduct.star_tmul]
      rfl
    | add x y hx hy => simp only [map_add, star_add, hx, hy]
  change comulAlgHom ℂ H (σ (S a)) = star (comulAlgHom ℂ H a)
  rw [hσΔ, hSΔ]
  exact hTensor _

/-- The Larson–Radford involutivity theorem for semisimple complex Hopf algebras. -/
def H1 : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [Module.Finite ℂ H] [IsSemisimpleRing H],
    Function.Involutive (antipode ℂ (A := H))

/-- The antipode reverses the order of tensor factors in the coproduct. -/
def H2 : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H],
    ∀ a : H, comulAlgHom ℂ H (antipode ℂ a) =
      TensorProduct.map (antipode ℂ) (antipode ℂ)
        (TensorProduct.comm ℂ H H (comulAlgHom ℂ H a))

/-- Conjugate-linear descent data to the coopposite coalgebra. The involution
is multiplicative and commutes with the antipode. -/
def H3 : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [Module.Finite ℂ H] [IsSemisimpleRing H],
    ∃ σ : H →ₛₗ[starRingEnd ℂ] H,
      Function.Involutive σ ∧ (∀ a b : H, σ (a * b) = σ a * σ b) ∧
      (∀ a : H, σ (antipode ℂ a) = antipode ℂ (σ a)) ∧
      ∀ a : H, comulAlgHom ℂ H (σ a) =
        TensorProduct.map σ σ (TensorProduct.comm ℂ H H (comulAlgHom ℂ H a))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_324111.main := by
  intro h1 h2 h3 H _ _ _ _
  obtain ⟨σ, hσsq, hσmul, hcomm, hσΔ⟩ := h3 H
  exact buildStar σ hσmul hσsq (h1 H) hcomm (h2 H) hσΔ

end OMA.R_mo_324111_R1
