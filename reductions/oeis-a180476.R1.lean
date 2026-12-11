import OMAStatements.S_oeis_a180476

-- Reduction oeis-a180476.R1 of A180476.
-- Credit: @para1lel

namespace OMA.R_oeis_a180476_R1

open Polynomial
open OMA.S_oeis_a180476 (Good)

private theorem not_dvd_six {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : ¬ (p : ℤ) ∣ 6 := by
  intro h
  have hd : p ∣ 2 * 3 := by exact_mod_cast h
  rcases hp.dvd_mul.mp hd with h2 | h3
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega

private theorem not_dvd_shift {p : ℕ} {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) (b : ℤ) :
    ¬ (p : ℤ) ∣ b * (p : ℤ) + a := by
  intro h
  have hdiv : (p : ℤ) ∣ b * (p : ℤ) := dvd_mul_left _ _
  exact ha (by simpa using dvd_sub h hdiv)

private theorem linear_irreducible {p : ℕ} (hp : p.Prime) {a c : ℤ} (ha : a ≠ 0)
    (hd : ¬ (p : ℤ) ∣ a) (hc : c.natAbs = p) : Irreducible (C a * X + C c) := by
  apply irreducible_C_mul_X_add_C ha
  apply IsCoprime.isRelPrime
  rw [Int.isCoprime_iff_nat_coprime, hc, Nat.coprime_comm]
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  apply hd
  apply Int.dvd_natAbs.mp
  exact_mod_cast h

/-- Every prime admits a residue simultaneously avoiding the five polynomial zeros. -/
theorem local_admissibility (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (l : ℕ) (hl : l.Prime) :
    ∃ x : ℤ, ¬ (l : ℤ) ∣ 6 * x + (p : ℤ) ∧
      ¬ (l : ℤ) ∣ 6 * ((p : ℤ) + 1) * x + (p : ℤ) ∧
      ¬ (l : ℤ) ∣ 6 * ((p : ℤ) - 1) * x - (p : ℤ) ∧
      ¬ (l : ℤ) ∣ 36 * x ^ 2 + 6 * (p : ℤ) * x + (p : ℤ) ∧
      ¬ (l : ℤ) ∣ 36 * x ^ 2 + 6 * (p : ℤ) * x - (p : ℤ) := by
  by_cases he : l = p
  · subst l
    have h6 := not_dvd_six hp hp3
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have h36 : ¬ (p : ℤ) ∣ 36 := by
      intro hd
      have hsq : (p : ℤ) ∣ 6 * 6 := hd
      exact (hpZ.dvd_mul.mp hsq).elim h6 h6
    have hneg : ¬ (p : ℤ) ∣ (-6 : ℤ) := by simpa using h6
    refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [add_comm] using not_dvd_shift h6 1
    · rw [mul_one, show 6 * ((p : ℤ) + 1) + p = 7 * (p : ℤ) + 6 by ring]
      exact not_dvd_shift h6 7
    · rw [mul_one, show 6 * ((p : ℤ) - 1) - p = 5 * (p : ℤ) + -6 by ring]
      exact not_dvd_shift hneg 5
    · rw [one_pow, mul_one, mul_one, show 36 + 6 * (p : ℤ) + p = 7 * (p : ℤ) + 36 by ring]
      exact not_dvd_shift h36 7
    · rw [one_pow, mul_one, mul_one, show 36 + 6 * (p : ℤ) - p = 5 * (p : ℤ) + 36 by ring]
      exact not_dvd_shift h36 5
  · have hnp : ¬ (l : ℤ) ∣ (p : ℤ) := by
      intro hd
      exact he ((Nat.prime_dvd_prime_iff_eq hl hp).mp (Int.natCast_dvd_natCast.mp hd))
    exact ⟨0, by simpa using hnp, by simpa using hnp, by simpa using hnp,
      by simpa using hnp, by simpa using hnp⟩

/-- A five-polynomial prime-values principle for integer polynomials growing at least linearly. -/
def H1 : Prop := ∀ F : Fin 5 → ℤ[X],
  (∀ i, Irreducible (F i)) →
  (∀ i (k : ℕ), 0 < k → (k : ℤ) < (F i).eval (k : ℤ)) →
  (∀ l : ℕ, l.Prime → ∃ x : ℤ, ∀ i, ¬ (l : ℤ) ∣ (F i).eval x) →
  ∃ k : ℕ, 0 < k ∧ ∀ i, ((F i).eval (k : ℤ)).natAbs.Prime

/-- Irreducibility for the two quadratics with opposite constant terms. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 3 < p →
  Irreducible (C 36 * X ^ 2 + C (6 * (p : ℤ)) * X + C (p : ℤ)) ∧
    Irreducible (C 36 * X ^ 2 + C (6 * (p : ℤ)) * X + C (-(p : ℤ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a180476.main := by
  intro h₁ h₂ p hp hp3
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp5 : 5 ≤ p := by
    have hne : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  have hp5i : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have h6 := not_dvd_six hp hp3
  have hplus : ¬ (p : ℤ) ∣ (p : ℤ) + 1 := by
    simpa using not_dvd_shift hpZ.not_dvd_one 1
  have hminus : ¬ (p : ℤ) ∣ (p : ℤ) - 1 := by
    simpa [sub_eq_add_neg] using not_dvd_shift (by simpa using hpZ.not_dvd_one : ¬ (p : ℤ) ∣ (-1 : ℤ)) 1
  have hdplus : ¬ (p : ℤ) ∣ 6 * ((p : ℤ) + 1) := fun hd => (hpZ.dvd_mul.mp hd).elim h6 hplus
  have hdminus : ¬ (p : ℤ) ∣ 6 * ((p : ℤ) - 1) := fun hd => (hpZ.dvd_mul.mp hd).elim h6 hminus
  let F : Fin 5 → ℤ[X] := ![C 6 * X + C (p : ℤ),
    C (6 * ((p : ℤ) + 1)) * X + C (p : ℤ),
    C (6 * ((p : ℤ) - 1)) * X + C (-(p : ℤ)),
    C 36 * X ^ 2 + C (6 * (p : ℤ)) * X + C (p : ℤ),
    C 36 * X ^ 2 + C (6 * (p : ℤ)) * X + C (-(p : ℤ))]
  have hir (i : Fin 5) : Irreducible (F i) := by
    fin_cases i
    · exact linear_irreducible hp (by norm_num) h6 (by simp)
    · exact linear_irreducible hp (by positivity) hdplus (by simp)
    · exact linear_irreducible hp (by omega) hdminus (by simp)
    · exact (h₂ p hp hp3).1
    · exact (h₂ p hp hp3).2
  have hg (i : Fin 5) (k : ℕ) (hk : 0 < k) : (k : ℤ) < (F i).eval (k : ℤ) := by
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hm := mul_nonneg (sub_nonneg.mpr hp5i) (sub_nonneg.mpr hk1)
    fin_cases i <;> simp [F] <;> nlinarith [sq_nonneg (k : ℤ)]
  have hlc (l : ℕ) (hl : l.Prime) : ∃ x : ℤ, ∀ i, ¬ (l : ℤ) ∣ (F i).eval x := by
    obtain ⟨x, h0, h1, h2, h3, h4⟩ := local_admissibility p hp hp3 l hl
    refine ⟨x, fun i => ?_⟩
    fin_cases i
    · simpa [F] using h0
    · simpa [F] using h1
    · simpa [F, sub_eq_add_neg] using h2
    · simpa [F] using h3
    · simpa [F, sub_eq_add_neg] using h4
  obtain ⟨k, hk, hv⟩ := h₁ F hir hg hlc
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  have h₃ := hv 3
  have h₄ := hv 4
  simp [F] at h₀ h₁ h₂ h₃ h₄
  have hminus₁ : p + 6 * k ≤ 6 * k * p := by nlinarith
  have hminus₂ : p ≤ 6 * k * (p + 6 * k) := by nlinarith
  have e₀ : (6 * (k : ℤ) + p) = ((p + 6 * k : ℕ) : ℤ) := by push_cast; ring
  have e₁ : (6 * ((p : ℤ) + 1) * k + p) = ((6 * k * p + (p + 6 * k) : ℕ) : ℤ) := by push_cast; ring
  have e₂ : (6 * ((p : ℤ) - 1) * k + -(p : ℤ)) = ((6 * k * p - (p + 6 * k) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hminus₁]
    push_cast
    ring
  have e₃ : (36 * (k : ℤ) ^ 2 + 6 * (p : ℤ) * k + p) = ((6 * k * (p + 6 * k) + p : ℕ) : ℤ) := by
    push_cast
    ring
  have e₄ : (36 * (k : ℤ) ^ 2 + 6 * (p : ℤ) * k + -(p : ℤ)) = ((6 * k * (p + 6 * k) - p : ℕ) : ℤ) := by
    rw [Nat.cast_sub hminus₂]
    push_cast
    ring
  exact ⟨k, hk, by simpa only [e₀, Int.natAbs_natCast] using h₀,
    by simpa only [e₁, Int.natAbs_natCast] using h₁,
    by simpa only [e₂, Int.natAbs_natCast] using h₂,
    by simpa only [e₃, Int.natAbs_natCast] using h₃,
    by simpa only [e₄, Int.natAbs_natCast] using h₄⟩

end OMA.R_oeis_a180476_R1
