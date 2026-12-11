import OMAStatements.S_oeis_a178815

-- Reduction oeis-a178815.R1 of the least nonzero Fermat quotient conjecture.
-- Credit: Sudharsan Rajendiran

namespace OMA.R_oeis_a178815_R1

open OMA.S_oeis_a178815 (a p)

private theorem p_prime (n : ℕ) : (p n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)

private theorem lift_iff_dvd {b q : ℕ} (hb : 0 < b) :
    (b : ZMod (q ^ 2)) ^ (q - 1) = 1 ↔ q ^ 2 ∣ b ^ (q - 1) - 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (q ^ 2)), ZMod.natCast_eq_natCast_iff]
  have hpow := Nat.one_le_pow (q - 1) b hb
  exact ⟨fun h => (Nat.modEq_iff_dvd' hpow).mp h.symm,
    fun h => ((Nat.modEq_iff_dvd' hpow).mpr h).symm⟩

/-- Under the base-two Wieferich condition, base three is the least admissible base
exactly when its own Fermat lift fails. -/
theorem least_base_three_iff {n : ℕ} (hlarge : 3 < p n)
    (hw : (p n) ^ 2 ∣ 2 ^ (p n - 1) - 1) :
    a n = 3 ↔ ¬ (p n) ^ 2 ∣ 3 ^ (p n - 1) - 1 := by
  let good : Set ℕ := {m | 0 < m ∧ Nat.Coprime m (p n) ∧ ¬ (p n) ^ 2 ∣ m ^ (p n - 1) - 1}
  change sInf good = 3 ↔ _
  constructor
  · intro heq
    have hne : good.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty] at heq
      omega
    have hmem := Nat.sInf_mem hne
    rw [heq] at hmem
    exact hmem.2.2
  · intro hfail
    have hcop : Nat.Coprime 3 (p n) := Nat.prime_three.coprime_iff_not_dvd.mpr (by
      intro hd
      have heq := ((Nat.dvd_prime (p_prime n)).mp hd).resolve_left (by decide)
      omega)
    have hmem : 3 ∈ good := ⟨by decide, hcop, hfail⟩
    have hle := Nat.sInf_le hmem
    have hmin := Nat.sInf_mem ⟨3, hmem⟩
    have hlo : 0 < sInf good := hmin.1
    have h1 : sInf good ≠ 1 := by
      intro heq
      rw [heq] at hmin
      exact hmin.2.2 (by simp)
    have h2 : sInf good ≠ 2 := by
      intro heq
      rw [heq] at hmin
      exact hmin.2.2 hw
    omega

/-- When two lifts, three lifts exactly when six lifts. -/
theorem base_six_iff {q : ℕ} (hw : (2 : ZMod (q ^ 2)) ^ (q - 1) = 1) :
    (6 : ZMod (q ^ 2)) ^ (q - 1) = 1 ↔ (3 : ZMod (q ^ 2)) ^ (q - 1) = 1 := by
  rw [show (6 : ZMod (q ^ 2)) = 2 * 3 by norm_num, mul_pow, hw, one_mul]

private theorem small_no_base_two {q : ℕ} (hq : q.Prime) (hq31 : q ≤ 31) :
    ¬ q ^ 2 ∣ 2 ^ (q - 1) - 1 := by
  have hq2 := hq.two_le
  interval_cases q <;> decide +kernel

/-- The two known base-two Wieferich primes fail the base-three lift. -/
theorem known_base_three_failures :
    ((3 : ZMod (1093 ^ 2)) ^ (1093 - 1) ≠ 1) ∧
    ((3 : ZMod (3511 ^ 2)) ^ (3511 - 1) ≠ 1) := by
  constructor <;> norm_num <;> reduce_mod_char <;> decide +kernel

private theorem target_excludes_six (ht : type_of% @OMA.S_oeis_a178815.main)
    {q : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hw : (2 : ZMod (q ^ 2)) ^ (q - 1) = 1) :
    (6 : ZMod (q ^ 2)) ^ (q - 1) ≠ 1 := by
  let n := Nat.count Nat.Prime q + 1
  have heq : p n = q := by
    simpa [p, n] using (Nat.nth_count hq)
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hw' : (p n) ^ 2 ∣ 2 ^ (p n - 1) - 1 := by
    rw [heq]
    exact (lift_iff_dvd (b := 2) (by decide)).mp hw
  have hfail := (least_base_three_iff (by omega) hw').mp (ht n hn hw')
  rw [heq] at hfail
  intro hs
  exact hfail ((lift_iff_dvd (b := 3) (by decide)).mp ((base_six_iff hw).mp hs))

/-- Remaining primes in the residue class `1 mod 4` cannot lift in both bases two and six. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 31 < q → q % 4 = 1 → q ≠ 1093 →
  (2 : ZMod (q ^ 2)) ^ (q - 1) = 1 → (6 : ZMod (q ^ 2)) ^ (q - 1) ≠ 1

/-- Remaining primes in the residue class `3 mod 4` cannot lift in both bases two and six. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 31 < q → q % 4 = 3 → q ≠ 3511 →
  (2 : ZMod (q ^ 2)) ^ (q - 1) = 1 → (6 : ZMod (q ^ 2)) ^ (q - 1) ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a178815.main := by
  intro h₁ h₂ n _ hw
  have hq := p_prime n
  have hlarge : 31 < p n := by
    by_contra! hsmall
    exact small_no_base_two hq hsmall hw
  apply (least_base_three_iff (by omega) hw).mpr
  intro hthree
  have hthree' := (lift_iff_dvd (b := 3) (by decide)).mpr hthree
  by_cases h1093 : p n = 1093
  · exact known_base_three_failures.1 (h1093 ▸ hthree')
  by_cases h3511 : p n = 3511
  · exact known_base_three_failures.2 (h3511 ▸ hthree')
  have htwo := (lift_iff_dvd (b := 2) (by decide)).mpr hw
  have hsix := (base_six_iff htwo).mpr hthree'
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  by_cases hr : p n % 4 = 1
  · exact h₁ (p n) hq hlarge hr h1093 htwo hsix
  · exact h₂ (p n) hq hlarge (by omega) h3511 htwo hsix

/-- The two residue-class obstructions together are equivalent to the exact least-base conjecture. -/
theorem target_iff_lift_classes : (type_of% @OMA.S_oeis_a178815.main) ↔ H1 ∧ H2 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  intro ht
  constructor
  · intro q hq hq31 _ _ hw
    exact target_excludes_six ht hq (by omega) hw
  · intro q hq hq31 _ _ hw
    exact target_excludes_six ht hq (by omega) hw

end OMA.R_oeis_a178815_R1
