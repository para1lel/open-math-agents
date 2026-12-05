import OMAReductions.R_mse_5097283_R1_H2_R2

private def checkRow (p d : ℕ) : Bool :=
  Nat.ble ((p*3) % d * d + p) (d*d)

-- From the powers at the start of a short block, advance by multiplication only.
private def checkRows : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, p, d => checkRow p d && checkRows k (p*3) (d*2)

private theorem checkRows_sound {k p d : ℕ} (h : checkRows k p d = true)
    {j : ℕ} (hj : j < k) : checkRow (p*3^j) (d*2^j) = true := by
  induction k generalizing p d j with
  | zero => omega
  | succ k ih =>
    simp only [checkRows, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      simpa only [pow_succ', Nat.mul_assoc] using ih h.2 (j := j) (by omega)

-- Decompose the seed and jump exponents into powers within the default reduction limit.
private def blockPower (b n : ℕ) : ℕ := (b^128)^(n/128) * b^(n%128)

private theorem blockPower_eq (b n : ℕ) : blockPower b n = b^n := by
  unfold blockPower
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

-- The balanced split keeps kernel reduction shallow. Each right half starts at a power jump.
private def checkInterval : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, p, d => checkRows k p d
  | depth+1, k, p, d =>
      let half := k/2
      checkInterval depth half p d &&
        checkInterval depth (k-half) (p*blockPower 3 half) (d*blockPower 2 half)

private theorem checkInterval_sound {depth k p d : ℕ} (h : checkInterval depth k p d = true)
    {j : ℕ} (hj : j < k) : checkRow (p*3^j) (d*2^j) = true := by
  induction depth generalizing k p d j with
  | zero => exact checkRows_sound h hj
  | succ depth ih =>
    simp only [checkInterval, Bool.and_eq_true, blockPower_eq] at h
    by_cases hhalf : j < k/2
    · exact ih h.1 hhalf
    · have hle : k/2 ≤ j := by omega
      have hright := ih h.2 (j := j-k/2) (by omega)
      simpa only [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hle] using hright

private theorem interval_certificate : checkInterval 6 3193 (3^5000) (2^5000) = true := by
  rw [← blockPower_eq 3 5000, ← blockPower_eq 2 5000]
  decide +kernel

theorem OMA.solution : OMA.R_mse_5097283_R1_H2_R2.H1 := by
  intro n hlo hhi
  have h := checkInterval_sound interval_certificate (j := n-5000) (by omega)
  have hn : 5000+(n-5000) = n := by omega
  rw [← pow_add, ← pow_add, hn] at h
  have hs : (4 : ℕ)^n = 2^n*2^n := by rw [← mul_pow]; rfl
  rw [hs]
  simpa only [checkRow, Nat.ble_eq, ← pow_succ] using h
