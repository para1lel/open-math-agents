import OMAStatements.S_oeis_a295196

-- Reduction oeis-a295196.R1 of A295196: Numbers n > 1 such that 2^(n-1) and (2*n-m)*2^(((n-1)/2) - floor(log_2(n))) are congruent to 1 (mod n) for at least one of m = 3, 
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a295196_R1

/-- The positive-offset candidates cannot be composite if they pass the half-exponent test. -/
def H1 : Prop := ∀ k m : ℕ, 4 ≤ k → (m = 3 ∨ m = 7 ∨ m = 15) →
  (2 : ZMod (2 ^ k + m)) ^ ((2 ^ k + m - 1) / 2) = 1 → (2 ^ k + m).Prime

/-- Exclude mixed-factor candidates passing the normalized half-exponent test. -/
def H2 : Prop := ∀ n k m : ℕ, 4 ≤ k → (m = 3 ∨ m = 7 ∨ m = 15) →
  2 ^ k ≤ n → n < 2 ^ (k + 1) →
  n ∣ (2 ^ k - m) * (2 ^ k + m) → ¬ n ∣ 2 ^ k - m → ¬ n ∣ 2 ^ k + m →
  ((2 : ZMod n) ^ ((n - 1) / 2)) ^ 2 = 1 →
  -(m : ZMod n) * (2 : ZMod n) ^ ((n - 1) / 2) = (2 : ZMod n) ^ k → False

open OMA.S_oeis_a295196 (cond mem)

private theorem twice_le_pow (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k => rw [pow_succ]; omega

private theorem odd_of_test {n : ℕ} (hn : 1 < n) (h : 2 ^ (n - 1) ≡ 1 [MOD n]) :
    n % 2 = 1 := by
  by_contra hodd
  have hd : 2 ∣ n := by omega
  have hmod := h.of_dvd hd
  have hd' : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_zero_of_dvd hd'] at hmod
  exact (by decide : ¬ (0 : ℕ) = 1 % 2) hmod

/-- The half-exponent congruence and the offset product from the desk factorization. -/
private theorem normalize {n k m : ℕ} (hn : 1 < n) (hk : k = Nat.log 2 n)
    (hm : m ≤ 2 ^ k) (hf : 2 ^ (n - 1) ≡ 1 [MOD n]) (hc : cond m n) :
    ((2 : ZMod n) ^ ((n - 1) / 2)) ^ 2 = 1 ∧
    -(m : ZMod n) * (2 : ZMod n) ^ ((n - 1) / 2) = (2 : ZMod n) ^ k ∧
    n ∣ (2 ^ k - m) * (2 ^ k + m) := by
  have hodd := odd_of_test hn hf
  have hlow : 2 ^ k ≤ n := by rw [hk]; exact Nat.pow_log_le_self 2 (by omega)
  have htwice := twice_le_pow k
  have hsum : (n - 1) / 2 - k + k = (n - 1) / 2 := by omega
  have hmul : ((n - 1) / 2) * 2 = n - 1 := by omega
  have hcast : (2 : ZMod n) ^ (n - 1) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ n).mpr hf
  have hsquare : ((2 : ZMod n) ^ ((n - 1) / 2)) ^ 2 = 1 := by
    rwa [← pow_mul, hmul]
  have hfirst : -(m : ZMod n) * (2 : ZMod n) ^ ((n - 1) / 2 - k) = 1 := by
    unfold OMA.S_oeis_a295196.cond at hc
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Int.cast_pow,
      Int.cast_one, ZMod.natCast_self, mul_zero, zero_sub, ← hk] using
        (ZMod.intCast_eq_intCast_iff _ _ n).mpr hc
  have hhalf : -(m : ZMod n) * (2 : ZMod n) ^ ((n - 1) / 2) = (2 : ZMod n) ^ k := by
    rw [← hsum, pow_add, ← mul_assoc, hfirst, one_mul]
  have hs : ((2 : ZMod n) ^ k) ^ 2 = (m : ZMod n) ^ 2 := by
    calc
      ((2 : ZMod n) ^ k) ^ 2 = (-(m : ZMod n) * (2 : ZMod n) ^ ((n - 1) / 2)) ^ 2 := by rw [hhalf]
      _ = (m : ZMod n) ^ 2 * ((2 : ZMod n) ^ ((n - 1) / 2)) ^ 2 := by ring
      _ = (m : ZMod n) ^ 2 := by rw [hsquare, mul_one]
  refine ⟨hsquare, hhalf, (ZMod.natCast_eq_zero_iff _ n).mp ?_⟩
  rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  calc
    ((2 : ZMod n) ^ k - (m : ZMod n)) * ((2 : ZMod n) ^ k + (m : ZMod n)) =
        ((2 : ZMod n) ^ k) ^ 2 - (m : ZMod n) ^ 2 := by ring
    _ = 0 := by rw [hs, sub_self]

private theorem small_test (n : Fin 16) : mem n.val → n.val.Prime := by
  unfold OMA.S_oeis_a295196.mem OMA.S_oeis_a295196.cond
  revert n
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295196.main := by
  intro h₁ h₂ n hmem
  by_cases hsmall : n < 16
  · exact small_test ⟨n, hsmall⟩ hmem
  obtain ⟨hn, hf, htest⟩ := hmem
  obtain ⟨m, hm, hc⟩ : ∃ m : ℕ, (m = 3 ∨ m = 7 ∨ m = 15) ∧ cond m n := by
    rcases htest with h | h | h
    · exact ⟨3, Or.inl rfl, h⟩
    · exact ⟨7, Or.inr (Or.inl rfl), h⟩
    · exact ⟨15, Or.inr (Or.inr rfl), h⟩
  obtain ⟨k, hk_def⟩ : ∃ k, k = Nat.log 2 n := ⟨_, rfl⟩
  have hk : 4 ≤ k := by
    rw [hk_def]
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n ≠ 0)).mpr
      (show 2 ^ 4 ≤ n by omega)
  have hlow : 2 ^ k ≤ n := by rw [hk_def]; exact Nat.pow_log_le_self 2 (by omega)
  have hupp : n < 2 ^ (k + 1) := by
    rw [hk_def]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h16 : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have hm_pos : 0 < m := by rcases hm with h | h | h <;> omega
  have hm_lt : m < 2 ^ k := by rcases hm with h | h | h <;> omega
  obtain ⟨hsquare, hhalf, hprod⟩ := normalize hn hk_def hm_lt.le hf hc
  by_cases hex : n = 2 ^ k + m
  · have hsum : (2 : ZMod n) ^ k + (m : ZMod n) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using
        (show ((2 ^ k + m : ℕ) : ZMod n) = 0 by rw [← hex, ZMod.natCast_self])
    have hnz : IsUnit ((2 : ZMod n) ^ k) := by
      have hpow : (2 : ZMod n) ^ (n - 1) = 1 := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
          (ZMod.natCast_eq_natCast_iff _ _ n).mpr hf
      exact ((isUnit_pow_iff (by omega : n - 1 ≠ 0)).mp (hpow ▸ isUnit_one)).pow k
    have hsub : -(m : ZMod n) = (2 : ZMod n) ^ k := by
      calc
        -(m : ZMod n) = ((2 : ZMod n) ^ k + (m : ZMod n)) - (m : ZMod n) := by rw [hsum, zero_sub]
        _ = (2 : ZMod n) ^ k := by ring
    rw [hsub] at hhalf
    have hone : (2 : ZMod n) ^ ((n - 1) / 2) = 1 := hnz.mul_left_cancel (by rwa [mul_one])
    subst n
    exact h₁ k m hk hm hone
  have hminus : ¬ n ∣ 2 ^ k - m := by
    intro h
    have hle := Nat.le_of_dvd (show 0 < 2 ^ k - m by omega) h
    omega
  have hplus : ¬ n ∣ 2 ^ k + m := by
    rintro ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      by_contra! h
      have hzero : q = 0 := by omega
      simp [hzero] at hq
    have hq2 : 2 ≤ q := by
      by_contra! h
      have hqone : q = 1 := by omega
      simp [hqone] at hq
      exact hex hq.symm
    have hle := Nat.mul_le_mul_left n hq2
    omega
  exact (h₂ n k m hk hm hlow hupp hprod hminus hplus hsquare hhalf).elim

end OMA.R_oeis_a295196_R1
