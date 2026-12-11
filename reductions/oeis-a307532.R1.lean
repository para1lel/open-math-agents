import OMAStatements.S_oeis_a307532

-- Reduction of A307532, the least admissible Fermat candidate.
-- Credit: Amiram Eldar and Thomas Ordowski (conjecture), @para1lel (formal statement).
-- The product modulus imposes coprimality in addition to the exponent stride
-- and the base-2 Fermat test. The geometric sum detects the extra condition.

namespace OMA.R_oeis_a307532_R1

private theorem exponent_multiple {m j : ℕ} (h : 2 ^ m - 1 ∣ 2 ^ j - 1) : m ∣ j := by
  have hz := Nat.mod_eq_zero_of_dvd h
  rw [Nat.pow_sub_one_mod_pow_sub_one] at hz
  apply Nat.dvd_of_mod_eq_zero
  by_contra hm
  have hlt : 1 < (2 : ℕ) ^ (j % m) := Nat.one_lt_pow hm (by decide)
  omega

private theorem sum_modEq_length {p a : ℕ} (ha : a ≡ 1 [MOD p]) (t : ℕ) :
    (∑ i ∈ Finset.range t, a ^ i) ≡ t [MOD p] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (by simpa using ha.pow t)

private theorem admissible_coprime {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    (hstride : m ∣ k - 1) (hprod : (2 ^ m - 1) * k ∣ 2 ^ (k - 1) - 1) :
    (2 ^ m - 1).Coprime k := by
  obtain ⟨t, ht⟩ := hstride
  have hpow : 2 ≤ (2 : ℕ) ^ m := Nat.one_lt_pow hm.ne' (by decide)
  have hsum := Nat.dvd_div_of_mul_dvd hprod
  rw [ht, pow_mul, ← Nat.geomSum_eq hpow t] at hsum
  apply Nat.coprime_of_dvd
  intro p hp hpm hpk
  have ha : (2 : ℕ) ^ m ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ (2 : ℕ) ^ m)).mpr hpm).symm
  have hs := Nat.modEq_zero_iff_dvd.mpr (hpk.trans hsum)
  have hpt : p ∣ t := Nat.modEq_zero_iff_dvd.mp ((sum_modEq_length ha t).symm.trans hs)
  have hpred : p ∣ k - 1 := ht ▸ hpt.mul_left m
  have hk' : p ∣ (k - 1) + 1 := by simpa only [Nat.sub_add_cancel hk] using hpk
  exact hp.not_dvd_one (by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hk' hpred)

private theorem product_criterion {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    (2 ^ m - 1) * k ∣ 2 ^ (k - 1) - 1 ↔
      m ∣ k - 1 ∧ (2 ^ m - 1).Coprime k ∧ k.ProbablePrime 2 := by
  constructor
  · intro h
    have hstride := exponent_multiple ((dvd_mul_right (2 ^ m - 1) k).trans h)
    exact ⟨hstride, admissible_coprime hm hk hstride h,
      (dvd_mul_left k (2 ^ m - 1)).trans h⟩
  · rintro ⟨hstride, hcop, hprob⟩
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.pow_sub_one_dvd_pow_sub_one 2 hstride) hprob

private theorem prime_admissible {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hb : 2 ^ m + 1 < p) (hs : m ∣ p - 1) :
    (2 ^ m - 1) * p ∣ 2 ^ (p - 1) - 1 := by
  have hpow : 2 ≤ (2 : ℕ) ^ m := Nat.one_lt_pow hm.ne' (by decide)
  have hcop : ∀ a : ℕ, 0 < a → a < p → a.Coprime p := by
    intro a ha hlt
    exact ((hp.coprime_iff_not_dvd).mpr fun h => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd ha h)).symm
  exact (product_criterion hm hp.one_lt.le).mpr ⟨hs, hcop _ (by omega) (by omega),
    Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp (hcop 2 (by decide) (by omega)))⟩

private theorem least_of_no_earlier {n k p : ℕ}
    (h : IsLeast {j : ℕ | 2 ^ (2 ^ n) + 1 < j ∧ (2 ^ (2 ^ n) - 1) * j ∣ 2 ^ (j - 1) - 1} k)
    (hp : p.Prime) (hb : 2 ^ (2 ^ n) + 1 < p) (hs : 2 ^ n ∣ p - 1)
    (exclude : ∀ j : ℕ, 2 ^ (2 ^ n) + 1 < j → j < p → 2 ^ n ∣ j - 1 →
      (2 ^ (2 ^ n) - 1).Coprime j → j.ProbablePrime 2 → False) : k.Prime := by
  have hmem : 2 ^ (2 ^ n) + 1 < k ∧ (2 ^ (2 ^ n) - 1) * k ∣ 2 ^ (k - 1) - 1 := h.1
  have hm : 0 < (2 : ℕ) ^ n := by positivity
  have hle : k ≤ p := h.2 ⟨hb, prime_admissible hm hp hb hs⟩
  have hk : 1 < k := (Nat.succ_le_succ (Nat.zero_le _)).trans_lt hmem.1
  obtain ⟨hstride, hcop, hprob⟩ := (product_criterion hm hk.le).mp hmem.2
  rcases hle.lt_or_eq with hlt | rfl
  · exact (exclude k hmem.1 hlt hstride hcop hprob).elim
  · exact hp

private theorem first_five {n k : ℕ} (hn : n ≤ 4)
    (h : IsLeast {j : ℕ | 2 ^ (2 ^ n) + 1 < j ∧ (2 ^ (2 ^ n) - 1) * j ∣ 2 ^ (j - 1) - 1} k) :
    k.Prime := by
  interval_cases n
  · refine least_of_no_earlier h (p := 5) (by decide) (by decide) (by decide) ?_
    intro j hj hlt _ _ hprob
    change 3 < j at hj
    have : j = 4 := by omega
    subst j
    exact absurd hprob (by decide)
  · refine least_of_no_earlier h (p := 7) (by decide) (by decide) (by decide) ?_
    intro j hj hlt hs _ _
    change 5 < j at hj
    have hm := Nat.mod_eq_zero_of_dvd hs
    change (j - 1) % 2 = 0 at hm
    omega
  · refine least_of_no_earlier h (p := 29) (by decide) (by decide) (by decide) ?_
    intro j hj hlt hs hc _
    change 17 < j at hj
    have hm := Nat.mod_eq_zero_of_dvd hs
    change (j - 1) % 4 = 0 at hm
    have : j = 21 ∨ j = 25 := by omega
    rcases this with rfl | rfl <;> exact absurd hc (by decide)
  · refine least_of_no_earlier h (p := 281) (by norm_num) (by decide) (by decide) ?_
    intro j hj hlt hs hc _
    change 257 < j at hj
    have hm := Nat.mod_eq_zero_of_dvd hs
    change (j - 1) % 8 = 0 at hm
    have : j = 265 ∨ j = 273 := by omega
    rcases this with rfl | rfl <;> exact absurd hc (by decide)
  · refine least_of_no_earlier h (p := 65617) (by norm_num) (by decide) (by decide) ?_
    intro j hj hlt hs hc _
    change 65537 < j at hj
    have hm := Nat.mod_eq_zero_of_dvd hs
    change (j - 1) % 16 = 0 at hm
    have : j = 65553 ∨ j = 65569 ∨ j = 65585 ∨ j = 65601 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact absurd hc (by decide)

/-- Every squarefree admissible pseudoprime beyond the first five cases has
an earlier prime in the progression above the Fermat number. -/
def H1 : Prop :=
  ∀ n k : ℕ, 5 ≤ n → 2 ^ (2 ^ n) + 1 < k → 2 ^ n ∣ k - 1 →
    (2 ^ (2 ^ n) - 1).Coprime k → k.FermatPsp 2 → Squarefree k →
    ∃ p : ℕ, p.Prime ∧ 2 ^ (2 ^ n) + 1 < p ∧ p < k ∧ 2 ^ n ∣ p - 1

/-- The same prime predecessor property for admissible pseudoprimes with a
repeated prime factor. -/
def H2 : Prop :=
  ∀ n k : ℕ, 5 ≤ n → 2 ^ (2 ^ n) + 1 < k → 2 ^ n ∣ k - 1 →
    (2 ^ (2 ^ n) - 1).Coprime k → k.FermatPsp 2 → ¬ Squarefree k →
    ∃ p : ℕ, p.Prime ∧ 2 ^ (2 ^ n) + 1 < p ∧ p < k ∧ 2 ^ n ∣ p - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307532.main := by
  intro hsf hrep n k h
  by_cases hn : n ≤ 4
  · exact first_five hn h
  have hmem : 2 ^ (2 ^ n) + 1 < k ∧ (2 ^ (2 ^ n) - 1) * k ∣ 2 ^ (k - 1) - 1 := h.1
  have hm : 0 < (2 : ℕ) ^ n := by positivity
  have hk : 1 < k := (Nat.succ_le_succ (Nat.zero_le _)).trans_lt hmem.1
  obtain ⟨hstride, hcop, hprob⟩ := (product_criterion hm hk.le).mp hmem.2
  by_contra hnp
  have hpsp : k.FermatPsp 2 := ⟨hprob, hnp, hk⟩
  obtain ⟨p, hprime, hlo, hhi, hpstride⟩ :
      ∃ p : ℕ, p.Prime ∧ 2 ^ (2 ^ n) + 1 < p ∧ p < k ∧ 2 ^ n ∣ p - 1 := by
    by_cases hs : Squarefree k
    · exact hsf n k (by omega) hmem.1 hstride hcop hpsp hs
    · exact hrep n k (by omega) hmem.1 hstride hcop hpsp hs
  exact (Nat.not_le_of_gt hhi) (h.2 ⟨hlo, prime_admissible hm hprime hlo hpstride⟩)

end OMA.R_oeis_a307532_R1
