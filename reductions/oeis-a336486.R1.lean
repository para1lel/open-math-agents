import OMAStatements.S_oeis_a336486

namespace OMA.R_oeis_a336486_R1

open OMA.S_oeis_a336486 (Similar)
open ArithmeticFunction

private theorem count_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]

private theorem count_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  simpa only [pow_one] using count_pow hp 1

private theorem coprime_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    p.Coprime q := (Nat.coprime_primes hp hq).mpr h

/-- Equal divisor counts force the prime factors on each side to be distinct. -/
theorem distinct_factors {n s p q r : ℕ} (hn : 0 < n) (hs : s.Prime)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : (p * q * s ^ n).divisors.card = (r * s ^ (2 * n + 1)).divisors.card) :
    p ≠ q ∧ p ≠ s ∧ q ≠ s ∧ r ≠ s := by
  have right_cases : (r * s ^ (2 * n + 1)).divisors.card = 2 * n + 3 ∨
      (r * s ^ (2 * n + 1)).divisors.card = 4 * (n + 1) := by
    by_cases he : r = s
    · subst r
      left
      rw [← pow_succ', count_pow hs]
    · right
      rw [((coprime_of_ne hr hs he).pow_right _).card_divisors_mul, count_prime hr, count_pow hs]
      omega
  have single {u : ℕ} (hu : u.Prime) (he : u ≠ s) :
      (u * s ^ (n + 1)).divisors.card = 2 * (n + 2) := by
    rw [((coprime_of_ne hu hs he).pow_right _).card_divisors_mul, count_prime hu, count_pow hs]
  have hp_s : p ≠ s := by
    intro hp_s
    subst p
    by_cases hq_s : q = s
    · subst q
      have he : s * s * s ^ n = s ^ (n + 2) := by rw [pow_add, pow_two, Nat.mul_comm]
      rw [he, count_pow hs] at h
      rcases right_cases with he' | he' <;> omega
    · have he : s * q * s ^ n = q * s ^ (n + 1) := by rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm q s]
      rw [he, single hq hq_s] at h
      rcases right_cases with he' | he' <;> omega
  have hq_s : q ≠ s := by
    intro hq_s
    subst q
    have he : p * s * s ^ n = p * s ^ (n + 1) := by rw [pow_succ', Nat.mul_assoc]
    rw [he, single hp hp_s] at h
    rcases right_cases with he' | he' <;> omega
  have hpq : p ≠ q := by
    intro hpq
    subst q
    have hc := (coprime_of_ne hp hs hp_s).pow 2 n
    rw [← pow_two, hc.card_divisors_mul, count_pow hp, count_pow hs] at h
    rcases right_cases with he | he <;> omega
  have hpcs := coprime_of_ne hp hs hp_s
  have hqcs := coprime_of_ne hq hs hq_s
  have hpcq := coprime_of_ne hp hq hpq
  refine ⟨hpq, hp_s, hq_s, fun he => ?_⟩
  subst r
  have hc : (p * q).Coprime (s ^ n) := (Nat.coprime_mul_iff_left.mpr ⟨hpcs, hqcs⟩).pow_right _
  rw [hc.card_divisors_mul, hpcq.card_divisors_mul, count_prime hp, count_prime hq,
    count_pow hs, ← pow_succ', count_pow hs] at h
  omega

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, zero_add,
    Nat.add_comm] using (sigma_one_apply_prime_pow (i := 1) hp)

private theorem sigma_double {s : ℕ} (hs : s.Prime) (n : ℕ) :
    sigma 1 (s ^ (2 * n + 1)) = sigma 1 (s ^ n) * (s ^ (n + 1) + 1) := by
  rw [sigma_one_apply_prime_pow hs, sigma_one_apply_prime_pow hs,
    show 2 * n + 1 + 1 = (n + 1) + (n + 1) by omega, Finset.sum_range_add]
  simp_rw [pow_add, ← Finset.mul_sum]
  ring

private theorem algebra (u p q r : ℤ) :
    ((p - 1) * (q - 1) = (r - 1) * u ∧ (p + 1) * (q + 1) = (r + 1) * (u + 1)) ↔
    (r + (2 * u + 1) = 2 * (p + q) ∧
      (p - (2 * u + 1)) * (q - (2 * u + 1)) = 2 * u * (u + 1)) := by
  constructor
  · rintro ⟨hφ, hσ⟩
    have hlin : r + (2 * u + 1) = 2 * (p + q) := by linear_combination hφ - hσ
    exact ⟨hlin, by linear_combination hφ + u * hlin⟩
  · rintro ⟨hlin, hprod⟩
    have hφ : (p - 1) * (q - 1) = (r - 1) * u := by linear_combination hprod - u * hlin
    exact ⟨hφ, by linear_combination hφ - hlin⟩

/-- For distinct prime factors, similarity is equivalent to a centered complementary
factor pair. The linear equation determines the third prime. -/
theorem centered_iff {n s p q r : ℕ} (hn : 0 < n) (hs : s.Prime)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s) :
    let u : ℤ := (s : ℤ) ^ (n + 1)
    Similar (p * q * s ^ n) (r * s ^ (2 * n + 1)) ↔
      (r : ℤ) + (2 * u + 1) = 2 * ((p : ℤ) + q) ∧
      ((p : ℤ) - (2 * u + 1)) * ((q : ℤ) - (2 * u + 1)) = 2 * u * (u + 1) := by
  dsimp only
  have hpq' := coprime_of_ne hp hq hpq
  have hpqs : (p * q).Coprime (s ^ n) :=
    (Nat.coprime_mul_iff_left.mpr ⟨coprime_of_ne hp hs hps, coprime_of_ne hq hs hqs⟩).pow_right _
  have hrs' := (coprime_of_ne hr hs hrs).pow_right (2 * n + 1)
  have hcount : (p * q * s ^ n).divisors.card = (r * s ^ (2 * n + 1)).divisors.card := by
    rw [hpqs.card_divisors_mul, hpq'.card_divisors_mul, hrs'.card_divisors_mul,
      count_prime hp, count_prime hq, count_prime hr, count_pow hs, count_pow hs]
    omega
  have hpow : s ^ (2 * n + 1 - 1) = s ^ (n + 1) * s ^ (n - 1) := by
    rw [← pow_add, show n + 1 + (n - 1) = 2 * n + 1 - 1 by omega]
  have hphi : Nat.totient (p * q * s ^ n) = Nat.totient (r * s ^ (2 * n + 1)) ↔
      (p - 1) * (q - 1) = (r - 1) * s ^ (n + 1) := by
    rw [Nat.totient_mul hpqs, Nat.totient_mul hpq', Nat.totient_mul hrs',
      Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr,
      Nat.totient_prime_pow hs hn, Nat.totient_prime_pow hs (by omega), hpow]
    have hpos : 0 < s ^ (n - 1) * (s - 1) := Nat.mul_pos (pow_pos hs.pos _) (by have := hs.two_le; omega)
    rw [show (r - 1) * (s ^ (n + 1) * s ^ (n - 1) * (s - 1)) =
      ((r - 1) * s ^ (n + 1)) * (s ^ (n - 1) * (s - 1)) by ring]
    exact ⟨Nat.mul_right_cancel hpos, fun h => congrArg (· * (s ^ (n - 1) * (s - 1))) h⟩
  have hsig : sigma 1 (p * q * s ^ n) = sigma 1 (r * s ^ (2 * n + 1)) ↔
      (p + 1) * (q + 1) = (r + 1) * (s ^ (n + 1) + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hpqs,
      isMultiplicative_sigma.map_mul_of_coprime hpq', isMultiplicative_sigma.map_mul_of_coprime hrs',
      sigma_prime hp, sigma_prime hq, sigma_prime hr, sigma_double hs n]
    have hpos : 0 < sigma 1 (s ^ n) := sigma_pos_iff.mpr (pow_pos hs.pos n)
    rw [show (r + 1) * (sigma 1 (s ^ n) * (s ^ (n + 1) + 1)) =
      ((r + 1) * (s ^ (n + 1) + 1)) * sigma 1 (s ^ n) by ring]
    exact ⟨Nat.mul_right_cancel hpos, fun h => congrArg (· * sigma 1 (s ^ n)) h⟩
  simp only [OMA.S_oeis_a336486.Similar, hphi, hsig, hcount, true_and]
  rw [← algebra]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hr1 : 1 ≤ r := hr.one_lt.le
  exact_mod_cast Iff.rfl

/-- Every signed divisor pair lies in a finite search box whose bound is explicit. -/
theorem bounded_candidates {u p q : ℕ} (hu : 0 < u)
    (h : ((p : ℤ) - (2 * (u : ℤ) + 1)) * ((q : ℤ) - (2 * (u : ℤ) + 1)) =
      2 * (u : ℤ) * ((u : ℤ) + 1)) :
    p ≤ 2 * u + 1 + 2 * u * (u + 1) ∧ q ≤ 2 * u + 1 + 2 * u * (u + 1) := by
  let a : ℤ := (p : ℤ) - (2 * (u : ℤ) + 1)
  let b : ℤ := (q : ℤ) - (2 * (u : ℤ) + 1)
  let D : ℕ := 2 * u * (u + 1)
  have hD : 0 < D := Nat.mul_pos (by omega) (by omega)
  have hpq : a.natAbs * b.natAbs = D := by
    rw [← Int.natAbs_mul]
    change ( ((p : ℤ) - _) * ((q : ℤ) - _)).natAbs = _
    rw [h, show 2 * (u : ℤ) * ((u : ℤ) + 1) = (D : ℤ) by simp [D]]
    exact Int.natAbs_natCast D
  have ha : a.natAbs ≤ D := Nat.le_of_dvd hD ⟨_, hpq.symm⟩
  have hb : b.natAbs ≤ D := Nat.le_of_dvd hD ⟨_, hpq.symm.trans (Nat.mul_comm _ _)⟩
  have ha' : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
  have hb' : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
  dsimp [a, b, D] at *
  omega

private theorem eligible_iff {n s : ℕ} (hn : 0 < n) (hs : s.Prime) :
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ Similar (p * q * s ^ n) (r * s ^ (2 * n + 1))) ↔
      (let u : ℤ := (s : ℤ) ^ (n + 1)
       ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ s ∧ q ≠ s ∧ r ≠ s ∧
        (r : ℤ) + (2 * u + 1) = 2 * ((p : ℤ) + q) ∧
        ((p : ℤ) - (2 * u + 1)) * ((q : ℤ) - (2 * u + 1)) = 2 * u * (u + 1)) := by
  constructor
  · rintro ⟨p, q, r, hp, hq, hr, h⟩
    obtain ⟨hpq, hps, hqs, hrs⟩ := distinct_factors hn hs hp hq hr h.2.1
    exact ⟨p, q, r, hp, hq, hr, hpq, hps, hqs, hrs, (centered_iff hn hs hp hq hr hpq hps hqs hrs).mp h⟩
  · rintro ⟨p, q, r, hp, hq, hr, hpq, hps, hqs, hrs, h⟩
    exact ⟨p, q, r, hp, hq, hr, (centered_iff hn hs hp hq hr hpq hps hqs hrs).mpr h⟩

/-- For odd exponents, infinitely many prime bases admit a centered divisor pair
shifting to distinct primes and making the determined third value prime. -/
def H1 : Prop := ∀ n : ℕ, Odd n → Set.Infinite {s : ℕ | s.Prime ∧
  let u : ℤ := (s : ℤ) ^ (n + 1)
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ s ∧ q ≠ s ∧ r ≠ s ∧
    (r : ℤ) + (2 * u + 1) = 2 * ((p : ℤ) + q) ∧
    ((p : ℤ) - (2 * u + 1)) * ((q : ℤ) - (2 * u + 1)) = 2 * u * (u + 1)}

/-- The corresponding centered divisor-pair assertion for positive even exponents. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Even n → Set.Infinite {s : ℕ | s.Prime ∧
  let u : ℤ := (s : ℤ) ^ (n + 1)
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ s ∧ q ≠ s ∧ r ≠ s ∧
    (r : ℤ) + (2 * u + 1) = 2 * ((p : ℤ) + q) ∧
    ((p : ℤ) - (2 * u + 1)) * ((q : ℤ) - (2 * u + 1)) = 2 * u * (u + 1)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336486.main := by
  intro h₁ h₂ n hn
  have ht := (Nat.even_or_odd n).elim (h₂ n hn) (h₁ n)
  apply ht.mono
  intro s hs
  exact ⟨hs.1, (eligible_iff hn hs.1).mpr hs.2⟩

/-- The odd and even divisor-pair problems together are equivalent to the conjecture. -/
theorem target_iff_centered : (type_of% @OMA.S_oeis_a336486.main) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => main h₁ h₂⟩
  · intro n ho
    have hn : 0 < n := by obtain ⟨j, rfl⟩ := ho; omega
    apply (h n hn).mono
    intro s hs
    exact ⟨hs.1, (eligible_iff hn hs.1).mp hs.2⟩
  · intro n hn _
    apply (h n hn).mono
    intro s hs
    exact ⟨hs.1, (eligible_iff hn hs.1).mp hs.2⟩

end OMA.R_oeis_a336486_R1
