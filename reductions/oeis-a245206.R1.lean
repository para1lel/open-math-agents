import OMAStatements.S_oeis_a245206

-- Reduction oeis-a245206.R1 of A245206.
-- Credit: @para1lel

namespace OMA.R_oeis_a245206_R1

open OMA.S_oeis_a245206 (eulerAtQuarter)
open scoped BigOperators

/-- An alternating power sum computes the scaled Euler recurrence modulo odd primes. -/
def H1 : Prop := ∀ (p : ℕ) (u : ℕ → ℤ), p.Prime → 3 < p →
  (∀ n : ℕ, u n = 1 - ∑ j : Fin n,
    (n.choose j.val : ℤ) * (2 * 4 ^ (n - 1 - j.val)) * u j.val) →
  (u (p - 3) : ZMod p) =
    ∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * (4 * (k : ZMod p) + 1) ^ (p - 3)

/-- The alternating reciprocal-square sum vanishes for infinitely many prime moduli. -/
def H2 : Prop := Set.Infinite {p : ℕ | p.Prime ∧ 3 < p ∧
  (∑ k ∈ Finset.range p, (-1 : ZMod p) ^ k * ((4 * (k : ZMod p) + 1) ^ 2)⁻¹) = 0}

private theorem scaled_recurrence (n : ℕ) :
    (4 : ℚ) ^ n * eulerAtQuarter n = 1 - ∑ j : Fin n,
      (n.choose j.val : ℚ) * (2 * 4 ^ (n - 1 - j.val)) *
        ((4 : ℚ) ^ j.val * eulerAtQuarter j.val) := by
  rw [eulerAtQuarter]
  have hone : (4 : ℚ) ^ n * (1 / 4) ^ n = 1 := by
    rw [← mul_pow, show (4 : ℚ) * (1 / 4) = 1 by norm_num, one_pow]
  rw [mul_sub, hone, sub_right_inj, div_eq_mul_inv, mul_left_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hindex : n = (n - 1 - j.val) + j.val + 1 := by have := j.isLt; omega
  have hpow : (4 : ℚ) ^ n = 4 ^ (n - 1 - j.val) * 4 ^ j.val * 4 := by
    conv_lhs => rw [hindex]
    rw [pow_succ, pow_add]
  rw [hpow]
  ring

/-- Scaling by `4^n` gives an integer for every index. -/
theorem scaled_integer (n : ℕ) : ∃ z : ℤ, (z : ℚ) = (4 : ℚ) ^ n * eulerAtQuarter n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hj (j : Fin n) := ih j.val j.isLt
    choose z hz using hj
    refine ⟨1 - ∑ j : Fin n, (n.choose j.val : ℤ) * (2 * 4 ^ (n - 1 - j.val)) * z j, ?_⟩
    push_cast
    rw [scaled_recurrence]
    simp only [hz]

private theorem scaled_integer_recurrence : ∃ u : ℕ → ℤ,
    (∀ n, (u n : ℚ) = (4 : ℚ) ^ n * eulerAtQuarter n) ∧
    (∀ n : ℕ, u n = 1 - ∑ j : Fin n,
      (n.choose j.val : ℤ) * (2 * 4 ^ (n - 1 - j.val)) * u j.val) := by
  choose u hu using scaled_integer
  refine ⟨u, hu, fun n => ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [hu, scaled_recurrence]
  simp only [hu]

/-- At odd prime moduli, scaling preserves divisibility of the reduced numerator. -/
theorem scaled_dvd_iff {p n : ℕ} {z : ℤ} (hp : p.Prime) (hodd : Odd p)
    (hz : (z : ℚ) = (4 : ℚ) ^ n * eulerAtQuarter n) :
    (p : ℤ) ∣ z ↔ (p : ℤ) ∣ (eulerAtQuarter n).num := by
  have hp4 : ¬ p ∣ 4 := by
    intro hd
    have h2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by exact hd)
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    exact hodd.not_two_dvd_nat (by simp [he])
  have hp_pow : ¬ (p : ℤ) ∣ (4 : ℤ) ^ n := by
    intro hd
    have hd' : p ∣ 4 ^ n := by exact_mod_cast hd
    exact hp4 (hp.dvd_of_dvd_pow hd')
  have hrat : eulerAtQuarter n = (z : ℚ) / ((4 : ℤ) ^ n : ℚ) := by
    push_cast
    apply (eq_div_iff (by positivity)).2
    rw [hz, mul_comm]
  obtain ⟨c, hcnum, hcden⟩ := Rat.num_den_mk (n := z)
    (show (4 : ℤ) ^ n ≠ 0 by positivity) (by simpa only [Rat.divInt_eq_div, Int.cast_pow] using hrat)
  have hpc : ¬ (p : ℤ) ∣ c := by
    intro hc
    apply hp_pow
    rw [hcden]
    exact dvd_mul_of_dvd_left hc _
  have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  rw [hcnum]
  exact ⟨fun hd => (hprime.dvd_mul.mp hd).resolve_left hpc, fun hd => dvd_mul_of_dvd_right hd _⟩

private theorem power_eq_inv_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a : ZMod p) :
    a ^ (p - 3) = (a ^ 2)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : a = 0
  · simp [ha, show p - 3 ≠ 0 by omega]
  · rw [inv_eq_one_div]
    apply (eq_div_iff (pow_ne_zero 2 ha)).2
    rw [← pow_add, show p - 3 + 2 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one ha]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245206.main := by
  intro h₁ h₂
  obtain ⟨u, hu, hrec⟩ := scaled_integer_recurrence
  apply h₂.mono
  rintro p ⟨hp, hp3, hsum⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hz := h₁ p u hp hp3 hrec
  simp only [power_eq_inv_sq hp hp3] at hz
  exact ⟨hp, hodd, (scaled_dvd_iff hp hodd (hu (p - 3))).mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hz.trans hsum))⟩

/-- Under the finite sum identity, the conjecture also implies infinitely many zero sums. -/
theorem zero_sums_of_target (hid : H1) (h : type_of% @OMA.S_oeis_a245206.main) : H2 := by
  obtain ⟨u, hu, hrec⟩ := scaled_integer_recurrence
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, ⟨hp, hodd, hnum⟩, hlt⟩ := h.exists_gt (max N 3)
  have hp3 : 3 < p := lt_of_le_of_lt (le_max_right _ _) hlt
  have hz := hid p u hp hp3 hrec
  simp only [power_eq_inv_sq hp hp3] at hz
  have hpdvd := (scaled_dvd_iff hp hodd (hu (p - 3))).mpr hnum
  exact ⟨p, ⟨hp, hp3, hz.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpdvd)⟩,
    lt_of_le_of_lt (le_max_left _ _) hlt⟩

end OMA.R_oeis_a245206_R1
