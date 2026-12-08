import OMAReductions.R_OeisA108301_conjecture_R1

-- Step OeisA108301.conjecture.R1.H2: hypothesis H2 of reduction OeisA108301.conjecture.R1
-- Credit: @para1lel
-- H2 := ∀ n > 11, 2 ≤ a n

theorem OMA.solution : OMA.R_OeisA108301_conjecture_R1.H2 := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    have hfour : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hpow : (2 : ℕ) ^ (2 ^ (n + 1)) ≡ 1 [MOD 3] := by
      rw [pow_succ (2 : ℕ) n, mul_comm (2 ^ n) 2, pow_mul]
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide, one_pow] using hfour.pow (2 ^ n)
    have hsum := (Nat.modEq_three_digits_sum (2 ^ (2 ^ (n + 1)) + 1)).symm.trans
      (hpow.add_right 1)
    change OeisA108301.a (n + 1) % 3 = 2 at hsum
    omega

