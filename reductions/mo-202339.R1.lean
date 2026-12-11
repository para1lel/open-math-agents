import OMAStatements.S_mo_202339

-- Reduction mo-202339.R1 of Are local finite dimensional Hopf algebras symmetric?
-- Credit: @para1lel

namespace OMA.R_mo_202339_R1

open HopfAlgebra (antipode)
open OMA.S_mo_202339 (IsSymmetricAlgebra)

private theorem uniqueCharacter (K A : Type) [Field K] [Ring A] [Algebra K A]
    [IsLocalRing A] (f g : A →ₐ[K] K) : f = g := by
  ext a
  by_contra h
  let d := a - algebraMap K A (f a)
  let e := algebraMap K A (g a) - a
  have hd : f d = 0 := by simp [d]
  have he : g e = 0 := by simp [e]
  have hde : d + e = algebraMap K A (g a - f a) := by
    dsimp [d, e]
    rw [map_sub]
    abel
  have hu : IsUnit (d + e) := by
    rw [hde]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))).map (algebraMap K A)
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with hdu | heu
  · exact not_isUnit_zero (hd ▸ hdu.map f)
  · exact not_isUnit_zero (he ▸ heu.map g)

-- The symmetric-form construction also appears in @isaiahadams7's desk note.
private theorem symmetryOfTrace (K A : Type) [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (τ : A →ₗ[K] K)
    (hNondegenerate : ∀ a : A, (∀ x : A, τ (x * a) = 0) → a = 0)
    (hTrace : ∀ x y : A, τ (x * y) = τ (y * x)) : IsSymmetricAlgebra K A := by
  let f : A →ₗ[K] (A →ₗ[K] K) := (LinearMap.mul K A).flip.compr₂ τ
  have hf (a x : A) : f a x = τ (x * a) := rfl
  have hInjective : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    apply hNondegenerate a
    intro x
    have hx := LinearMap.congr_fun ha x
    change τ (x * a) = 0 at hx
    exact hx
  let φ := f.linearEquivOfInjective hInjective Subspace.dual_finrank_eq.symm
  refine ⟨φ, ?_, ?_⟩
  · intro a b x
    change f (a * b) x = f b (x * a)
    rw [hf, hf, mul_assoc]
  · intro a b x
    change f (a * b) x = f a (b * x)
    rw [hf, hf, mul_assoc, hTrace b (x * a), mul_assoc]

/-- The Frobenius functional of a finite Hopf algebra whose only character is
its counit has the inverse antipode square as its Nakayama automorphism.
This is the counit case of Schneider, Lectures on Hopf Algebras, Proposition 3.6. -/
def H1 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [HopfAlgebra K A] [FiniteDimensional K A],
    (∀ f : A →ₐ[K] K, f = Bialgebra.counitAlgHom K A) →
    ∃ γ : A →ₗ[K] K,
      (∀ a : A, (∀ x : A, γ (x * a) = 0) → a = 0) ∧
      ∀ x y : A, γ (antipode K (antipode K x) * y) = γ (y * x)

/-- The square of the antipode of a finite-dimensional local Hopf algebra is inner. -/
def H2 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [HopfAlgebra K A]
    [FiniteDimensional K A] [IsLocalRing A],
    ∃ u : Aˣ, ∀ x : A, antipode K (antipode K x) = (u : A) * x * ↑(u⁻¹)

/-- Over a local algebra, finite dimension transfers to a field action admitting
a residue map to that field. The residue map and radical filtration give the
transfer even when the two algebra structures are different. -/
def H3 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [IsLocalRing A] (α β : Algebra K A),
    (letI := β; A →ₐ[K] K) → (letI := α; FiniteDimensional K A) →
    letI := β; FiniteDimensional K A

/-- For a local ring finite-dimensional over two field actions, symmetry transfers
between them. A symmetric functional is a trace nonzero on the simple socle,
and the additive commutator span and the socle are intrinsic to the ring. -/
def H4 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [IsLocalRing A] (α β : Algebra K A),
    (letI := α; FiniteDimensional K A) → (letI := β; FiniteDimensional K A) →
    (letI := α; ∃ τ : A →ₗ[K] K,
      (∀ a : A, (∀ x : A, τ (x * a) = 0) → a = 0) ∧
      ∀ x y : A, τ (x * y) = τ (y * x)) →
    letI := β; ∃ τ : A →ₗ[K] K,
      (∀ a : A, (∀ x : A, τ (x * a) = 0) → a = 0) ∧
      ∀ x y : A, τ (x * y) = τ (y * x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_202339.main := by
  intro hFrobenius hInner hFinite hTransfer K A _ _ α hHopf hDim _
  let β := hHopf.toAlgebra
  letI : Algebra K A := β
  have hβ : FiniteDimensional K A := hFinite K A α β (Bialgebra.counitAlgHom K A) hDim
  letI : FiniteDimensional K A := hβ
  obtain ⟨γ, hNondegenerate, hNakayama⟩ := hFrobenius K A
    (fun f => uniqueCharacter K A f (Bialgebra.counitAlgHom K A))
  obtain ⟨u, hu⟩ := hInner K A
  let τ : A →ₗ[K] K := γ.comp (LinearMap.mul K A (u : A))
  have hTrace : ∃ t : A →ₗ[K] K,
      (∀ a : A, (∀ x : A, t (x * a) = 0) → a = 0) ∧
      ∀ x y : A, t (x * y) = t (y * x) := by
    refine ⟨τ, ?_, ?_⟩
    · intro a ha
      apply hNondegenerate a
      intro x
      have hx := ha ((↑(u⁻¹) : A) * x)
      change γ ((u : A) * ((↑(u⁻¹) * x) * a)) = 0 at hx
      simpa only [← mul_assoc, Units.mul_inv, one_mul] using hx
    · intro x y
      change γ ((u : A) * (x * y)) = γ ((u : A) * (y * x))
      have hCancel : (↑(u⁻¹) : A) * ((u : A) * y) = y := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      simpa only [hu x, mul_assoc, hCancel] using hNakayama x ((u : A) * y)
  obtain ⟨t, hNondegenerate', hTrace'⟩ := hTransfer K A β α hβ hDim hTrace
  exact @symmetryOfTrace K A _ _ α hDim t hNondegenerate' hTrace'

end OMA.R_mo_202339_R1
