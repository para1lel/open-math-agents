import OMAReductions.R_mse_5097283_R1

-- Reduction mse-5097283.R1.H2.R2 of step mse-5097283.R1.H2
-- Credit: @para1lel

namespace OMA.R_mse_5097283_R1_H2_R2

/-- A finite block adjoining the original cutoff. -/
def H1 : Prop := ∀ n : ℕ, 5000 ≤ n → n ≤ 8192 →
  3^(n+1) % 2^n * 2^n + 3^n ≤ 4^n

/-- Starting beyond any safe boundary, a failure has a primitive coprime witness. -/
def H2 : Prop := ∀ B : ℕ, 1 ≤ B → 3^(B+1) % 2^B * 2^B + 3^B ≤ 4^B →
  (∃ j > B, 4^j < 3^(j+1) % 2^j * 2^j + 3^j) →
  ∃ n > B, ∃ m d : ℕ, 0 < d ∧ Odd d ∧ ¬ 3 ∣ m ∧ m.Coprime d ∧
    3^(n+1) + d = 2^n*m ∧ 2^n*d < 3^n

/-- One-sided lower bound for primitive coprime solutions of the exponential equation. -/
def H3 : Prop := ∀ n > 8192, ∀ m d : ℕ, 0 < d → Odd d → ¬ 3 ∣ m → m.Coprime d →
  3^(n+1) + d = 2^n*m → 3^n ≤ 2^n*d

theorem main : H1 → H2 → H3 → OMA.R_mse_5097283_R1.H2 := by
  intro finite descend primitive n hn
  by_cases small : n ≤ 8192
  · exact finite n hn.le small
  by_contra! bad
  obtain ⟨k,hk,m,d,hd,odd,hp,hcop,he,lt⟩ := descend 8192 (by decide)
    (finite 8192 (by decide) le_rfl) ⟨n,by omega,bad⟩
  exact (Nat.not_lt_of_ge (primitive k hk m d hd odd hp hcop he)) lt

end OMA.R_mse_5097283_R1_H2_R2
