import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H2.R1.H2.R2.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H2.R1.H2.R2.H2
-- Credit: @para1lel

/-! At modulus `2*N+1` the signed cubic moment counts each integer progression in both
orientations and each diagonal once. Concentration in a small residue fiber already gives
the requested increment. The remaining estimate concerns sets passing every fiber test. -/

open Finset

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop := ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Icc 1 N →
  let f : ZMod (2*N+1) → ℂ := fun t => if t ∈ S.image (fun x : ℕ => (x : ZMod (2*N+1))) then 1 else 0
  (∑ k : ZMod (2*N+1), ZMod.dft f k ^ 2 * ZMod.dft f (-(2*k))).re =
    (2*(N:ℝ)+1) * ((S.card:ℝ)+2*((∑ x ∈ S, ((Icc 1 N).filter
      (fun d => x+d ∈ S ∧ x+2*d ∈ S)).card : ℕ):ℝ))

def H2 : Prop := ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ (N : ℕ) (S : Finset ℕ), 24 ≤ N →
  S ⊆ Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card → 8*S.card ≤ 7*N →
  let F := Real.exp (A * Real.log (4*(N:ℝ)/S.card)^B)
  F ≤ N → (∀ q r : ℕ, 0 < q → r < q → 4*q ≤ N → ((2*q:ℕ):ℝ) ≤ F →
    (S.filter fun x => x%q=r).card ≤ (3*S.card+2*q-1)/(2*q)) →
  (¬ ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧ (∀ j ∈ Icc 1 M, a+d*j ∈ Icc 1 N) ∧ (N:ℝ)/F ≤ M ∧
    ⌈(3/2:ℝ)*((S.card:ℝ)/N)*M⌉₊ ≤ ((Icc 1 M).filter fun j => a+d*j ∈ S).card) →
  let f : ZMod (2*N+1) → ℂ := fun t => if t ∈ S.image (fun x : ℕ => (x : ZMod (2*N+1))) then 1 else 0
  (N:ℝ)*(∑ k : ZMod (2*N+1), ZMod.dft f k ^ 2 * ZMod.dft f (-(2*k))).re ≤
    (2*(N:ℝ)+1)*((N:ℝ)*S.card + 2*(S.card:ℝ)^3)

def H3 : Prop := ∀ (N : ℕ) (S : Finset ℕ) (F : ℝ), S ⊆ Icc 1 N →
  (¬ ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧ (∀ j ∈ Icc 1 M, a+d*j ∈ Icc 1 N) ∧ (N:ℝ)/F ≤ M ∧
    ⌈(3/2:ℝ)*((S.card:ℝ)/N)*M⌉₊ ≤ ((Icc 1 M).filter fun j => a+d*j ∈ S).card) →
  ∀ q r : ℕ, 0 < q → r < q → 4*q ≤ N → ((2*q:ℕ):ℝ) ≤ F →
    (S.filter fun x => x%q=r).card ≤ (3*S.card+2*q-1)/(2*q)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R2.H2 := by
  rintro exactCount ⟨A,B,hA,hB,bound⟩ cap
  refine ⟨A,B,hA,hB,?_⟩
  intro N S hN hs hfree hpos hsize hT _ F hF
  by_contra hbad
  have h := bound N S hN hs hfree hpos hsize hF (cap N S _ hs hbad) hbad
  dsimp only at h
  have he := exactCount N S hs
  dsimp only at he
  rw [he] at h
  let T := ∑ x ∈ S, ((Icc 1 N).filter (fun d => x+d ∈ S ∧ x+2*d ∈ S)).card
  have ht : (S.card:ℝ)^3 < (N:ℝ)*T := by exact_mod_cast hT
  change (N:ℝ)*((2*(N:ℝ)+1)*((S.card:ℝ)+2*(T:ℝ))) ≤ _ at h
  have hn : 0 < 2*(2*(N:ℝ)+1) := by positivity
  nlinarith only [mul_lt_mul_of_pos_left ht hn,h]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1_H2_R2_H2_R1
