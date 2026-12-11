import OMAStatements.S_mo_514693
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- Reduction mo-514693.R1 of Hermitian idempotents over Laurent polynomial rings: exact unitary generators, and the rank $\ge 2$ case
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_514693_R1

open OMA.S_mo_514693
open scoped ComplexOrder

/-- The strict-positive multivariable Fejér–Riesz theorem in rectangular form.
See Dritschel–Rovnyak, The Operator Fejér–Riesz Theorem, Theorem 5.1
(https://arxiv.org/abs/0903.3639). Stacking the finitely many matrix factors gives one rectangle. -/
def H1 : Prop :=
  ∀ d s : ℕ, 0 < d → 2 ≤ s →
    ∀ G : Matrix (Fin s) (Fin s) (Laurent d), dagger G = G →
      (∀ z : Fin d → ℂ, (∀ i, Complex.normSq (z i) = 1) →
        (G.map (evalLaurent z)).PosDef) →
      ∃ (r : ℕ) (A : Matrix (Fin r) (Fin s) (Laurent d)),
        G = A.transpose.map starLaurent * A

/-- Compress a rectangular Laurent factor with invertible Gram matrix to a square factor. -/
def H2 : Prop :=
  ∀ d r s : ℕ, 0 < d → 2 ≤ s →
    ∀ A : Matrix (Fin r) (Fin s) (Laurent d), IsUnit (A.transpose.map starLaurent * A) →
      ∃ C : Matrix (Fin s) (Fin s) (Laurent d), A.transpose.map starLaurent * A = dagger C * C

theorem main : H1 → H2 → type_of% @OMA.S_mo_514693.main := by
  intro hRect hCompress d s hd hs G hUnit hHerm hPos
  obtain ⟨r, A, hGram⟩ := hRect d s hd hs G hHerm hPos
  obtain ⟨C, hSquare⟩ := hCompress d r s hd hs A (hGram ▸ hUnit)
  have hFactor : G = dagger C * C := hGram.trans hSquare
  refine ⟨C, (Matrix.isUnit_iff_isUnit_det C).mpr ?_, hFactor⟩
  have hDet := (Matrix.isUnit_iff_isUnit_det G).mp hUnit
  rw [hFactor, Matrix.det_mul] at hDet
  exact isUnit_of_mul_isUnit_right hDet

end OMA.R_mo_514693_R1
