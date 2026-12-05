import OMAReductions.R_mo_446494_R3

-- Reduction mo-446494.R3.H2.R1 of step mo-446494.R3.H2
-- Credit: @para1lel

open Polynomial

namespace OMA.R_mo_446494_R3_H2_R1

/-- Cubic and lower degrees are ruled out at precision 27. -/
def H1 : Prop := ∀ d : ℕ, 0 < d → d ≤ 3 → ¬ ∃ a : Fin 4 → Fin (d+1) → ℤ,
  ∀ j : Fin (3*d+1), (3:ℤ)^3 ∣ (∑ i, (∑ l, a i l * (j.val.choose l.val : ℤ))^3) - (j.val+4)

/-- A finite ternary precision obstructs every remaining fixed degree. -/
def H2 : Prop := ∀ d : ℕ, 4 ≤ d → ∃ k : ℕ, ¬ ∃ a : Fin 4 → Fin (d+1) → ℤ,
  ∀ j : Fin (3*d+1), (3:ℤ)^k ∣ (∑ i, (∑ l, a i l * (j.val.choose l.val : ℤ))^3) - (j.val+4)

/-- Integral initial samples of a scaled polynomial give integral Newton coefficients. -/
def H3 : Prop := ∀ (d : ℕ) (f : ℚ[X]) (c : ℤ), f.natDegree ≤ d →
  (∀ j : ℕ, j ≤ d → ∃ v : ℤ, (c:ℚ)*f.eval (j:ℚ) = (v:ℚ)) →
  ∃ a : Fin (d+1) → ℤ, ∀ j : ℕ, (c:ℚ)*f.eval (j:ℚ) = ((∑ l, a l * (j.choose l.val : ℤ) : ℤ) : ℚ)

theorem main : H1 → H2 → H3 → OMA.R_mo_446494_R3.H2 := by
  intro small large interp d hd f hf ⟨c,hc,hi⟩
  by_contra! hall
  choose a ha using fun i => interp d (f i) c (hf i) (hi i)
  obtain ⟨k,hk⟩ : ∃ k : ℕ, ¬ ∃ b : Fin 4 → Fin (d+1) → ℤ,
      ∀ j : Fin (3*d+1), (3:ℤ)^k ∣ (∑ i, (∑ l, b i l * (j.val.choose l.val : ℤ))^3) - (j.val+4) := by
    by_cases h : d ≤ 3
    · exact ⟨3,small d hd h⟩
    · exact large d (by omega)
  obtain ⟨u,v,hu⟩ : IsCoprime c ((3:ℤ)^k) := (Int.prime_three.coprime_iff_not_dvd.mpr hc).symm.pow_right
  apply hk
  refine ⟨fun i l => u * a i l,fun j => ?_⟩
  let A (i : Fin 4) := ∑ l, a i l * (j.val.choose l.val : ℤ)
  have he : (∑ i, A i ^ 3) = c^3 * (j.val + 4 : ℤ) := by
    have hQ : (∑ i, (A i : ℚ)^3) = (c:ℚ)^3 * ((j.val : ℚ)+4) := by
      simp_rw [show ∀ i, (A i : ℚ) = (c:ℚ)*(f i).eval (j.val:ℚ) from fun i => (ha i _).symm,
        mul_pow, ← Finset.mul_sum]
      rw [hall j.val (by have := j.isLt; omega)]
    exact_mod_cast hQ
  have hu' : 1 ≡ u*c [ZMOD (3:ℤ)^k] := Int.modEq_iff_dvd.mpr ⟨-v,by linarith [mul_comm v ((3:ℤ)^k)]⟩
  have he' : (∑ i, (∑ l, u * a i l * (j.val.choose l.val : ℤ))^3) = (u*c)^3 * (j.val+4 : ℤ) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, mul_pow, ← Finset.mul_sum]
    rw [show (∑ i, (∑ l, a i l * (j.val.choose l.val : ℤ))^3) = _ from he]
    ring
  rw [he']
  apply Int.modEq_iff_dvd.mp
  simpa using (hu'.pow 3).mul_right (j.val+4 : ℤ)

end OMA.R_mo_446494_R3_H2_R1
