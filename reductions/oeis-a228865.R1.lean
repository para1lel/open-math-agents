import OMAStatements.S_oeis_a228865

-- Reduction oeis-a228865.R1 of A228865.
-- Credit: @para1lel
-- Earlier desk work identified the prime-counting plateaux and a partial sieve.

namespace OMA.R_oeis_a228865_R1

/-- The count includes the left endpoint of a prime gap and excludes its right endpoint. -/
theorem plateau_iff (j n : ℕ) : Nat.primeCounting n = j + 1 ↔
    Nat.nth Nat.Prime j ≤ n ∧ n < Nat.nth Nat.Prime (j + 1) := by
  have h₁ := Nat.lt_nth_iff_count_lt (p := Nat.Prime) Nat.infinite_setOfPred_prime
    (a := j) (b := n + 1)
  have h₂ := Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime
    (a := n + 1) (b := j + 1)
  change j < Nat.primeCounting n ↔ _ at h₁
  change Nat.primeCounting n ≤ j + 1 ↔ _ at h₂
  omega

private theorem count_bound (n : ℕ) : Nat.primeCounting n ≤ n + 1 := Nat.count_le Nat.Prime

/-- Trial division up to the input index is sufficient for this family. -/
theorem prime_iff_trial (n : ℕ) (hn : 2 ≤ n) : (n ^ 2 + Nat.primeCounting n).Prime ↔
    ∀ p : ℕ, p.Prime → p ≤ n → ¬ p ∣ n ^ 2 + Nat.primeCounting n := by
  let v := n ^ 2 + Nat.primeCounting n
  have hn2 : n < v := by dsimp [v]; nlinarith
  have hv2 : 2 ≤ v := hn.trans hn2.le
  constructor
  · intro hp p hpp hpn hd
    have heq := (Nat.prime_dvd_prime_iff_eq hpp hp).mp hd
    omega
  · intro h
    by_contra hnot
    have hmf := Nat.minFac_sq_le_self (show 0 < v by omega) hnot
    have hvhi : v < (n + 1) ^ 2 := by
      have hπ := count_bound n
      dsimp [v]
      nlinarith
    have hle : v.minFac ≤ n := by
      by_contra! hgt
      exact (not_le_of_gt hvhi) ((Nat.pow_le_pow_left (show n + 1 ≤ v.minFac by omega) 2).trans hmf)
    exact h v.minFac (Nat.minFac_prime (by omega)) hle (Nat.minFac_dvd v)

/-- Arbitrarily late points of the prime-counting plateaux survive the sieve up to half the index. -/
def H1 : Prop := ∀ N : ℕ, ∃ j n : ℕ, max N 1 < n ∧
  Nat.nth Nat.Prime j ≤ n ∧ n < Nat.nth Nat.Prime (j + 1) ∧
  (∀ p : ℕ, p.Prime → p ≤ n / 2 → ¬ p ∣ n ^ 2 + (j + 1))

/-- Each survivor can be followed by one avoiding the other possible prime divisors as well. -/
def H2 : Prop := ∀ j n : ℕ, 2 ≤ n → Nat.nth Nat.Prime j ≤ n → n < Nat.nth Nat.Prime (j + 1) →
  (∀ p : ℕ, p.Prime → p ≤ n / 2 → ¬ p ∣ n ^ 2 + (j + 1)) →
  ∃ k m : ℕ, n ≤ m ∧ Nat.nth Nat.Prime k ≤ m ∧ m < Nat.nth Nat.Prime (k + 1) ∧
    (∀ p : ℕ, p.Prime → p ≤ m / 2 → ¬ p ∣ m ^ 2 + (k + 1)) ∧
    (∀ p : ℕ, p.Prime → m / 2 < p → p ≤ m → ¬ p ∣ m ^ 2 + (k + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228865.main := by
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨j, n, hn, hnl, hnu, hsmall⟩ := h₁ N
  obtain ⟨k, m, hnm, hml, hmu, hsmall', hlarge⟩ := h₂ j n (by omega) hnl hnu hsmall
  have hπ := (plateau_iff k m).mpr ⟨hml, hmu⟩
  have hp : (m ^ 2 + Nat.primeCounting m).Prime := (prime_iff_trial m (by omega)).mpr (by
    intro p hp hpm
    rw [hπ]
    by_cases h : p ≤ m / 2
    · exact hsmall' p hp h
    · exact hlarge p hp (lt_of_not_ge h) hpm)
  have hlarge : N < m ^ 2 + Nat.primeCounting m := by
    have hNm : N < m := by omega
    nlinarith
  exact ⟨m ^ 2 + Nat.primeCounting m, ⟨hp, m, rfl⟩, hlarge⟩

private theorem arbitrarily_late_prime_indices (h : type_of% @OMA.S_oeis_a228865.main) (N : ℕ) :
    ∃ j n : ℕ, max N 1 < n ∧ Nat.nth Nat.Prime j ≤ n ∧ n < Nat.nth Nat.Prime (j + 1) ∧
      (n ^ 2 + (j + 1)).Prime := by
  let B := max N 1
  obtain ⟨v, ⟨hp, n, hv⟩, hvB⟩ := h.exists_gt (B ^ 2 + B + 1)
  have hBn : B < n := by
    by_contra! hn
    have hsq := Nat.pow_le_pow_left hn 2
    have hπ := count_bound n
    omega
  have hπ : 0 < Nat.primeCounting n := by
    have htwo : 2 ≤ n := by omega
    exact Nat.pos_of_ne_zero (fun h => by have := Nat.primeCounting_eq_zero_iff.mp h; omega)
  let j := Nat.primeCounting n - 1
  have heq : Nat.primeCounting n = j + 1 := by dsimp [j]; omega
  obtain ⟨hl, hu⟩ := (plateau_iff j n).mp heq
  exact ⟨j, n, hBn, hl, hu, by rwa [hv, heq] at hp⟩

/-- Infinitely many prime outputs imply both plateau sieve conditions. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a228865.main) : H1 ∧ H2 := by
  have hex (N : ℕ) : ∃ j n : ℕ, max N 1 < n ∧ Nat.nth Nat.Prime j ≤ n ∧ n < Nat.nth Nat.Prime (j + 1) ∧
      (∀ p : ℕ, p.Prime → p ≤ n → ¬ p ∣ n ^ 2 + (j + 1)) := by
    obtain ⟨j, n, hn, hl, hu, hp⟩ := arbitrarily_late_prime_indices h N
    have hπ := (plateau_iff j n).mpr ⟨hl, hu⟩
    have hprime : (n ^ 2 + Nat.primeCounting n).Prime := by rwa [hπ]
    have hs := (prime_iff_trial n (by omega)).mp hprime
    rw [hπ] at hs
    exact ⟨j, n, hn, hl, hu, hs⟩
  constructor
  · intro N
    obtain ⟨j, n, hn, hl, hu, hs⟩ := hex N
    exact ⟨j, n, hn, hl, hu, fun p hp hpn => hs p hp (hpn.trans (Nat.div_le_self _ _))⟩
  · intro j n _ _ _ _
    obtain ⟨k, m, hm, hl, hu, hs⟩ := hex n
    exact ⟨k, m, by omega, hl, hu, fun p hp hpn => hs p hp (hpn.trans (Nat.div_le_self _ _)),
      fun p hp _ hpm => hs p hp hpm⟩

end OMA.R_oeis_a228865_R1
