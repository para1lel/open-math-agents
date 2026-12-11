import OMAStatements.S_oeis_a302988

-- Reduction oeis-a302988.R1 of A302988.
-- Credit: @Dugongue
-- Earlier desk work by @AllInStride established the coprime cancellation and order formulation.

namespace OMA.R_oeis_a302988_R1

open OMA.S_oeis_a302988 (S)

private theorem normalized {d : ℕ} (hp : (d + 3).Prime) (hd : 0 < d) :
    d + 3 ∈ S ↔ 3 ^ (d + 2) ≡ 1 [MOD d] := by
  have hcop : d.Coprime 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have hdiv : 3 ∣ d + 3 := dvd_add h dvd_rfl
    have he := (hp.eq_one_or_self_of_dvd 3 hdiv).resolve_left (by decide)
    omega
  have he : ((d + 3 : ℕ) : ℤ) - 3 = (d : ℤ) := by push_cast; ring
  constructor
  · intro hm
    have hdiv := hm.2
    rw [he] at hdiv
    change (d : ℤ) ∣ ((3 : ℕ) : ℤ) ^ (d + 3) - ((3 : ℕ) : ℤ) at hdiv
    rw [← Nat.cast_pow,
      ← Nat.cast_sub (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ d + 3)),
      Int.natCast_dvd_natCast] at hdiv
    have hm' : 3 ≡ 3 ^ (d + 3) [MOD d] :=
      (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ d + 3))).mpr hdiv
    have hcancel : 3 * 1 ≡ 3 * 3 ^ (d + 2) [MOD d] := by
      simpa [pow_succ, mul_comm] using hm'
    exact (Nat.ModEq.cancel_left_of_coprime hcop hcancel).symm
  · intro hm
    have hm' : 3 ≡ 3 ^ (d + 3) [MOD d] := by
      simpa [pow_succ, mul_comm] using hm.symm.mul_left 3
    refine ⟨hp, ?_⟩
    rw [he]
    exact_mod_cast hm'.dvd

private theorem pow_even_mod_eight (e : ℕ) (he : Even e) : 3 ^ e ≡ 1 [MOD 8] := by
  obtain ⟨k, rfl⟩ := he
  have hbase : 3 ^ 2 ≡ 1 [MOD 8] := by decide
  simpa [← two_mul, pow_mul] using hbase.pow k

/-- A prime in the sequence above 3 cannot have `16 ∣ p - 3`. -/
theorem not_sixteen_dvd_shift {d : ℕ} (h : d + 3 ∈ S) (hd : 0 < d) : ¬ 16 ∣ d := by
  rintro ⟨t, ht⟩
  have hnorm := ((normalized h.1 hd).mp h).of_dvd (show 16 ∣ d from ⟨t, ht⟩)
  have hbase : 3 ^ 4 ≡ 1 [MOD 16] := by decide
  have hex : d + 2 = 4 * (4 * t) + 2 := by omega
  have hpower : 3 ^ (d + 2) ≡ 9 [MOD 16] := by
    rw [hex, pow_add, pow_mul]
    change (3 ^ 4) ^ (4 * t) * 9 ≡ 9 [MOD 16]
    simpa only [one_pow, one_mul] using (hbase.pow (4 * t)).mul_right 9
  exact (by decide : ¬ 9 ≡ 1 [MOD 16]) (hpower.symm.trans hnorm)

private theorem shift_forms {d : ℕ} (he : Even d) (h16 : ¬ 16 ∣ d) :
    ∃ e m : ℕ, 1 ≤ e ∧ e ≤ 3 ∧ Odd m ∧ d = 2 ^ e * m := by
  have hmod : d % 16 ≠ 0 := fun h => h16 (Nat.dvd_of_mod_eq_zero h)
  have he' : d % 2 = 0 := Nat.mod_eq_zero_of_dvd he.two_dvd
  by_cases h4 : d % 4 = 0
  · by_cases h8 : d % 8 = 0
    · refine ⟨3, d / 8, by decide, by decide, Nat.odd_iff.mpr (by omega), ?_⟩
      norm_num
      omega
    · refine ⟨2, d / 4, by decide, by decide, Nat.odd_iff.mpr (by omega), ?_⟩
      norm_num
      omega
  · refine ⟨1, d / 2, by decide, by decide, Nat.odd_iff.mpr (by omega), ?_⟩
    norm_num
    omega

/-- After the factor of two is removed, the order condition is tested only at the odd modulus. -/
theorem odd_part_order {e m : ℕ} (he : 1 ≤ e) (he' : e ≤ 3) (hm : Odd m)
    (hp : (2 ^ e * m + 3).Prime) :
    2 ^ e * m + 3 ∈ S ↔ orderOf (9 : ZMod m) ∣ 2 ^ (e - 1) * m + 1 := by
  have hmp : 0 < m := by
    rw [Nat.odd_iff] at hm
    omega
  have hd : 0 < 2 ^ e * m := Nat.mul_pos (by positivity) hmp
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat).pow_left e
  have htwo : 2 ^ e ∣ 8 := (show 8 = 2 ^ 3 by decide) ▸ pow_dvd_pow 2 he'
  have heq : 2 ^ e * m + 2 = 2 * (2 ^ (e - 1) * m + 1) := by
    have hs : e = e - 1 + 1 := by omega
    calc
      _ = 2 ^ (e - 1 + 1) * m + 2 := by rw [← hs]
      _ = _ := by rw [pow_succ]; ring
  have heven : Even (2 ^ e * m + 2) := by
    rw [heq, even_iff_two_dvd]
    exact dvd_mul_right _ _
  have hmod : 3 ^ (2 ^ e * m + 2) ≡ 1 [MOD 2 ^ e] := (pow_even_mod_eight _ heven).of_dvd htwo
  rw [normalized hp hd, ← Nat.modEq_and_modEq_iff_modEq_mul hcop, and_iff_right hmod,
    ← ZMod.natCast_eq_natCast_iff, heq, pow_mul]
  simpa using (orderOf_dvd_iff_pow_eq_one (x := (9 : ZMod m))
    (n := 2 ^ (e - 1) * m + 1)).symm

/-- Every term above 3 is recovered from one of the three odd-part order conditions. -/
theorem term_iff_odd_part {p : ℕ} (hp : 3 < p) : p ∈ S ↔
    ∃ e m : ℕ, 1 ≤ e ∧ e ≤ 3 ∧ Odd m ∧ p = 2 ^ e * m + 3 ∧ p.Prime ∧
      orderOf (9 : ZMod m) ∣ 2 ^ (e - 1) * m + 1 := by
  constructor
  · intro h
    have hodd := h.1.odd_of_ne_two (by omega)
    have he : Even (p - 3) := by
      obtain ⟨t, ht⟩ := hodd
      exact ⟨t - 1, by omega⟩
    have hs : p - 3 + 3 = p := by omega
    have hn : ¬ 16 ∣ p - 3 := not_sixteen_dvd_shift (hs.symm ▸ h) (by omega)
    obtain ⟨e, m, he1, he3, hm, hd⟩ := shift_forms he hn
    have heq : p = 2 ^ e * m + 3 := by omega
    have hprime : (2 ^ e * m + 3).Prime := heq ▸ h.1
    exact ⟨e, m, he1, he3, hm, heq, h.1, (odd_part_order he1 he3 hm hprime).mp (heq ▸ h)⟩
  · rintro ⟨e, m, he1, he3, hm, rfl, hprime, hord⟩
    exact (odd_part_order he1 he3 hm hprime).mpr hord

private theorem prime_iff_sqrt_sieve {p : ℕ} (hp : 2 ≤ p) :
    p.Prime ↔ ∀ q : ℕ, q.Prime → q ^ 2 ≤ p → ¬ q ∣ p := by
  constructor
  · intro h q hq hsq hd
    rcases h.eq_one_or_self_of_dvd q hd with h1 | he
    · exact hq.ne_one h1
    · have hq2 := hq.two_le
      subst q
      nlinarith
  · intro hs
    by_contra h
    exact hs p.minFac (Nat.minFac_prime (by omega))
      (Nat.minFac_sq_le_self (by omega) h) (Nat.minFac_dvd p)

/-- The odd-part order candidates that clear the sieve up to the fourth root are unbounded. -/
def H1 : Prop := ∀ B : ℕ, ∃ p : ℕ, B < p ∧
  (∃ e m : ℕ, 1 ≤ e ∧ e ≤ 3 ∧ Odd m ∧ p = 2 ^ e * m + 3 ∧
    orderOf (9 : ZMod m) ∣ 2 ^ (e - 1) * m + 1) ∧
  ∀ q : ℕ, q.Prime → q ^ 4 ≤ p → ¬ q ∣ p

/-- Past arbitrarily large cutoffs, the first lower-sieve candidate also clears the upper sieve. -/
def H2 : Prop :=
  let lowerSieve := fun p : ℕ =>
    (∃ e m : ℕ, 1 ≤ e ∧ e ≤ 3 ∧ Odd m ∧ p = 2 ^ e * m + 3 ∧
      orderOf (9 : ZMod m) ∣ 2 ^ (e - 1) * m + 1) ∧
    ∀ q : ℕ, q.Prime → q ^ 4 ≤ p → ¬ q ∣ p
  ∀ B : ℕ, ∃ C : ℕ, B ≤ C ∧ ∀ p : ℕ, C < p → lowerSieve p →
    (∀ r : ℕ, C < r → lowerSieve r → p ≤ r) →
    ∀ q : ℕ, q.Prime → q ^ 2 ≤ p → p < q ^ 4 → ¬ q ∣ p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302988.main := by
  classical
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨C, hBC, hu⟩ := h₂ B
  let p := Nat.find (h₁ C)
  obtain ⟨hCp, ⟨⟨e, m, he, he3, hm, heq, ho⟩, hl⟩⟩ := Nat.find_spec (h₁ C)
  have hupper := hu p hCp ⟨⟨e, m, he, he3, hm, heq, ho⟩, hl⟩
    (fun r hr hc => Nat.find_min' (h₁ C) ⟨hr, hc⟩)
  have hp3 : 3 < p := by
    have hmpos : 0 < m := by rw [Nat.odd_iff] at hm; omega
    have hpos : 0 < 2 ^ e * m := Nat.mul_pos (by positivity) hmpos
    omega
  have hp := (prime_iff_sqrt_sieve (by omega : 2 ≤ p)).mpr (by
    intro q hq hsq
    by_cases hq4 : q ^ 4 ≤ p
    · exact hl q hq hq4
    · exact hupper q hq hsq (by omega))
  exact ⟨p, (term_iff_odd_part hp3).mpr ⟨e, m, he, he3, hm, heq, hp, ho⟩, by omega⟩

/-- A large sequence prime gives a lower-sieve witness and a cutoff that makes it the first one. -/
theorem target_iff_sieve : (type_of% @OMA.S_oeis_a302988.main) ↔ H1 ∧ H2 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  intro h
  constructor
  · intro B
    obtain ⟨p, hp, hBp⟩ := h.exists_gt (max B 3)
    obtain ⟨e, m, he, he3, hm, heq, hpr, ho⟩ := (term_iff_odd_part (by omega)).mp hp
    refine ⟨p, by omega, ⟨e, m, he, he3, hm, heq, ho⟩, ?_⟩
    intro q hq hq4
    have hs : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right (by have := hq.two_le; omega) (by decide)
    exact (prime_iff_sqrt_sieve hpr.two_le).mp hpr q hq (hs.trans hq4)
  · intro B
    obtain ⟨p, hp, hBp⟩ := h.exists_gt (max B 3)
    obtain ⟨e, m, he, he3, hm, heq, hpr, ho⟩ := (term_iff_odd_part (by omega)).mp hp
    have hl (q : ℕ) (hq : q.Prime) (hq4 : q ^ 4 ≤ p) : ¬ q ∣ p := by
      have hs : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right (by have := hq.two_le; omega) (by decide)
      exact (prime_iff_sqrt_sieve hpr.two_le).mp hpr q hq (hs.trans hq4)
    refine ⟨p - 1, by omega, ?_⟩
    intro r hr _ hmin q hq hsq _
    have hrp := hmin p (by omega) ⟨⟨e, m, he, he3, hm, heq, ho⟩, hl⟩
    have heq' : r = p := by omega
    subst r
    exact (prime_iff_sqrt_sieve hpr.two_le).mp hpr q hq hsq

end OMA.R_oeis_a302988_R1
