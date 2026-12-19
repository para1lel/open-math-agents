import OMAReductions.R_oeis_a262136_R1
import Mathlib

-- Reduction oeis-a262136.R1.H1.R1 of step oeis-a262136.R1.H1
-- Credit: @para1lel

/-
# Reduction `oeis-a262136.R1.H1.R1`

Reduction of Part (i) of Zhi-Wei Sun's alternating harmonic fractional-part conjecture
(`OMA.R_oeis_a262136_R1.H1`) to three mutually orthogonal, strictly necessary Diophantine
hypotheses (`H1`, `H2`, `H3`).

Unconditional results proved in this file:
1. Exact alternating-series Leibniz brackets for `P a b = (-1)^a * S a b` (`1 ≤ a ≤ b`):
   `1 / (a * (a + 1)) ≤ P a b ≤ 1 / a`, with strictness characterizations at `b = a` and
   `b = a + 1`, plus the length-3 bound `1 / (a + 1) < P a (a + 2)`.
2. Sharp parity-dependent telescoping bounds:
   - Even length (`Odd (b - a)`): `P a b < 1 / (2 * a - 1) - 1 / (2 * b + 1) < 1 / (2 * a - 1)`.
   - Odd length (`Even (b - a)`): `1 / (2 * a) < P a b`.
   This yields unconditional cross-parity exclusion (`Even (b - a)` and `Odd (d - c)` cannot
   match for disjoint `[a, b]`, `[c, d]`) and unconditional length-3 exclusion (`b = a + 2`).
3. Exact 2-adic valuation theorem: every interval `[a, b]` (`1 ≤ a ≤ b`) has a unique
   2-adic valuation maximizer `i0`, forcing `2^(v2 i0) * M * S a b` to be an odd integer for
   the odd-part product `M`. Consequently `|S a b| = |S c d|` forces identical 2-adic
   divisibility spectra across `[a, b]` and `[c, d]`.
4. Dyadic-barrier localization: for disjoint odd-length segments with `|S a b| = |S c d|`,
   the unique power of two `2^E ∈ [a, 2 * a)` avoids both intervals (`b < 2^E`,
   `d < 2^E ∨ 2^E < c`), with `c < 2 * a` and `d < 2 ^ (E + 1)`.
5. Unconditional exclusion of length-3 and length-4 unit fractions (`P a (a + 2) ≠ 1 / N`
   and `P a (a + 3) ≠ 1 / N` for all `a ≥ 2`, `N ≥ 1`).
6. Unconditional proof of fractional-part rigidity (`Int.fract (S j k) = Int.fract (S s t)`
   implies `S j k = S s t` for all admissible pairs) and complete algebraic recovery of all
   three infinite collision families from disjoint cancellation of overlapping and disjoint
   segments.

Remaining open content is split orthogonally into:
- `H1`: No alternating harmonic segment of length at least 5 equals a unit fraction `1 / N`
  with matching 2-adic valuation and `a < N` (with `b < N` or `N = j * (j + 1)`).
- `H2`: No two disjoint odd-length segments in a single dyadic window
  `a + 4 ≤ b < c`, `b < 2^E`, `d < 2^E ∨ 2^E < c`, `c < 2 * a`, `c + 2 ≤ d < 2^(E + 1)`
  with `a % 2 = c % 2` and matching 2-adic spectrum are equal.
- `H3`: No disjoint even-length segment `[a, b]` (length at least 4) matches the magnitude
  of a later segment `[c, d]` of length at least 3 with `2 * c < (a + 2) * (a + 3)` and
  matching 2-adic spectrum.
-/

namespace OMA.R_oeis_a262136_R1_H1_R1

open scoped BigOperators

/-- No alternating harmonic segment `[a, b]` of length at least 5 equals a unit fraction `1 / N`
with matching 2-adic valuation, `a < N`, and either `b < N` or `N = j * (j + 1)` (`2 ≤ j`,
`j + 2 ≤ a`). -/
def H1 : Prop :=
  ∀ a b N : ℕ, 2 ≤ a → a + 4 ≤ b → a < N →
    (b < N ∨ ∃ j : ℕ, 2 ≤ j ∧ j + 2 ≤ a ∧ N = j * (j + 1)) →
    (∀ e : ℕ, (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ i) ↔ 2 ^ e ∣ N) →
    |OMA.S_oeis_a262136.S a b| ≠ 1 / (N : ℚ)

/-- No two disjoint odd-length alternating harmonic segments avoiding the unique power
of two `2^E ∈ [a, 2 * a)` (`b < 2^E`, `d < 2^E ∨ 2^E < c`, `c < 2 * a`, `d < 2^(E + 1)`)
with matching parity and matching 2-adic spectrum are equal. -/
def H2 : Prop :=
  ∀ a b c d E : ℕ, 2 ≤ a → a + 4 ≤ b → Even (b - a) → Even (d - c) →
    a % 2 = c % 2 → b < c → b < 2 ^ E → (d < 2 ^ E ∨ 2 ^ E < c) →
    c < 2 * a → c + 2 ≤ d → d < 2 ^ (E + 1) →
    (∀ e : ℕ, (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ i) ↔ (∃ i ∈ Finset.Icc c d, 2 ^ e ∣ i)) →
    OMA.S_oeis_a262136.S a b ≠ OMA.S_oeis_a262136.S c d

/-- No disjoint even-length alternating harmonic segment `[a, b]` (length at least 4) has the
same magnitude as a later segment `[c, d]` of length at least 3 with `2 * c < (a + 2) * (a + 3)`
and matching 2-adic spectrum. -/
def H3 : Prop :=
  ∀ a b c d : ℕ, 2 ≤ a → a + 3 ≤ b → Odd (b - a) → b < c → c + 2 ≤ d →
    2 * c < (a + 2) * (a + 3) →
    (∀ e : ℕ, (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ i) ↔ (∃ i ∈ Finset.Icc c d, 2 ^ e ∣ i)) →
    |OMA.S_oeis_a262136.S a b| ≠ |OMA.S_oeis_a262136.S c d|

section

private abbrev S (a b : ℕ) : ℚ := OMA.S_oeis_a262136.S a b

/-- Positive-started alternating harmonic segment `(-1)^a * S a b`. -/
private def P (a b : ℕ) : ℚ := (-1 : ℚ) ^ a * S a b

private lemma neg_one_pow_mul_self (a : ℕ) : (-1 : ℚ) ^ a * (-1 : ℚ) ^ a = 1 := by
  rw [← mul_pow]
  norm_num

private lemma S_eq_mul_P (a b : ℕ) : S a b = (-1 : ℚ) ^ a * P a b := by
  unfold P
  rw [← mul_assoc, neg_one_pow_mul_self, one_mul]

private lemma S_self (a : ℕ) : S a a = (-1 : ℚ) ^ a / (a : ℚ) := by
  unfold S OMA.S_oeis_a262136.S
  simp

private lemma P_self (a : ℕ) : P a a = 1 / (a : ℚ) := by
  unfold P
  rw [S_self, mul_div_assoc', neg_one_pow_mul_self]

private lemma S_split {a m b : ℕ} (ham : a ≤ m) (hmb : m < b) :
    S a b = S a m + S (m + 1) b := by
  unfold S OMA.S_oeis_a262136.S
  have hunion : Finset.Icc a b = Finset.Icc a m ∪ Finset.Icc (m + 1) b := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc a m) (Finset.Icc (m + 1) b) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma P_split_one {a b : ℕ} (hab : a < b) :
    P a b = 1 / (a : ℚ) - P (a + 1) b := by
  unfold P
  rw [S_split le_rfl hab, mul_add, S_self, mul_div_assoc', neg_one_pow_mul_self, pow_succ]
  ring

private lemma P_pair {a : ℕ} (ha : 1 ≤ a) :
    P a (a + 1) = 1 / ((a * (a + 1) : ℕ) : ℚ) := by
  rw [P_split_one (by omega : a < a + 1), P_self]
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have ha1 : (a : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [ha0, ha1]
  ring

private lemma P_split_two {a b : ℕ} (ha1 : 1 ≤ a) (hab : a + 2 ≤ b) :
    P a b = 1 / ((a * (a + 1) : ℕ) : ℚ) + P (a + 2) b := by
  have ha : a < b := by omega
  have ha1' : a + 1 < b := by omega
  rw [P_split_one ha, P_split_one ha1']
  have hqa : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hqa1 : (a : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  have hdiff : (1 : ℚ) / (a : ℚ) - 1 / ((a : ℚ) + 1) = 1 / ((a : ℚ) * ((a : ℚ) + 1)) := by
    field_simp [hqa, hqa1]
    ring
  linarith

private lemma P_pos : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → 0 < P a b := by
  intro a b
  induction hlen : b - a using Nat.strong_induction_on generalizing a b with
  | h d ih =>
    intro ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [P_self]
      have : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
      positivity
    · rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with rfl | hlt2
      · rw [P_pair ha]
        have : (0 : ℚ) < ((a * (a + 1) : ℕ) : ℚ) := by
          exact_mod_cast Nat.mul_pos ha (Nat.succ_pos a)
        positivity
      · rw [P_split_two ha (by omega : a + 2 ≤ b)]
        have h1 : (0 : ℚ) < 1 / ((a * (a + 1) : ℕ) : ℚ) := by
          have : (0 : ℚ) < ((a * (a + 1) : ℕ) : ℚ) := by
            exact_mod_cast Nat.mul_pos ha (Nat.succ_pos a)
          positivity
        have h2 : 0 < P (a + 2) b :=
          ih (b - (a + 2)) (by omega) rfl (by omega) (by omega)
        linarith

private lemma abs_S_eq_P {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    |S a b| = P a b := by
  rw [S_eq_mul_P, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (P_pos ha hab)]

private lemma S_pos_of_even {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hev : Even a) :
    0 < S a b := by
  rw [S_eq_mul_P, hev.neg_one_pow, one_mul]
  exact P_pos ha hab

private lemma S_neg_of_odd {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hodd : Odd a) :
    S a b < 0 := by
  rw [S_eq_mul_P, hodd.neg_one_pow, neg_one_mul, neg_lt_zero]
  exact P_pos ha hab

private lemma S_ne_zero {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : S a b ≠ 0 := by
  rcases Nat.even_or_odd a with hev | hodd
  · exact (S_pos_of_even ha hab hev).ne'
  · exact (S_neg_of_odd ha hab hodd).ne

private lemma P_le_inv {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    P a b ≤ 1 / (a : ℚ) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [P_self]
  · rw [P_split_one hlt]
    have hpos := P_pos (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ b)
    linarith

private lemma P_lt_inv {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    P a b < 1 / (a : ℚ) := by
  rw [P_split_one hab]
  have hpos := P_pos (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ b)
  linarith

private lemma inv_mul_succ_le_P {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    1 / ((a * (a + 1) : ℕ) : ℚ) ≤ P a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [P_self]
    have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
    have hmul : (a : ℚ) ≤ ((a * (a + 1) : ℕ) : ℚ) := by
      have : a ≤ a * (a + 1) := Nat.le_mul_of_pos_right a (Nat.succ_pos a)
      exact_mod_cast this
    exact one_div_le_one_div_of_le ha_pos hmul
  · rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with rfl | hlt2
    · rw [P_pair ha]
    · rw [P_split_two ha (by omega : a + 2 ≤ b)]
      have hpos := P_pos (by omega : 1 ≤ a + 2) (by omega : a + 2 ≤ b)
      linarith

private lemma P_ge_two_pairs {a b : ℕ} (ha : 1 ≤ a) (hab : a + 3 ≤ b) :
    1 / ((a * (a + 1) : ℕ) : ℚ) + 1 / (((a + 2) * (a + 3) : ℕ) : ℚ) ≤ P a b := by
  rw [P_split_two ha (by omega : a + 2 ≤ b)]
  have h2 := inv_mul_succ_le_P (by omega : 1 ≤ a + 2) (by omega : a + 2 ≤ b)
  linarith

private lemma P_len3_gt {a : ℕ} (ha : 1 ≤ a) :
    1 / ((a + 1 : ℕ) : ℚ) < P a (a + 2) := by
  rw [P_split_two ha (by omega : a + 2 ≤ a + 2), P_self]
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have ha1 : (0 : ℚ) < (a : ℚ) + 1 := by linarith
  have ha2 : (0 : ℚ) < (a : ℚ) + 2 := by linarith
  push_cast
  have hdiff :
      (1 : ℚ) / ((a : ℚ) * ((a : ℚ) + 1)) + 1 / ((a : ℚ) + 2) - 1 / ((a : ℚ) + 1) =
        2 / ((a : ℚ) * ((a : ℚ) + 1) * ((a : ℚ) + 2)) := by
    field_simp [ha0.ne', ha1.ne', ha2.ne']
    ring
  have hpos : (0 : ℚ) < 2 / ((a : ℚ) * ((a : ℚ) + 1) * ((a : ℚ) + 2)) := by positivity
  linarith

/- Sharp parity-dependent telescoping bounds -/

private lemma pair_lt_tele {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n * (n + 1) : ℕ) : ℚ) <
      1 / ((2 * n - 1 : ℕ) : ℚ) - 1 / ((2 * n + 3 : ℕ) : ℚ) := by
  have hnq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hsub : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    ring
  rw [hsub]
  push_cast
  have h1 : (0 : ℚ) < (n : ℚ) * ((n : ℚ) + 1) := by positivity
  have h2 : (0 : ℚ) < 2 * (n : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < 2 * (n : ℚ) + 3 := by positivity
  have hdiff :
      1 / (2 * (n : ℚ) - 1) - 1 / (2 * (n : ℚ) + 3) - 1 / ((n : ℚ) * ((n : ℚ) + 1)) =
        3 / ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) + 3) * ((n : ℚ) * ((n : ℚ) + 1))) := by
    field_simp [h1.ne', h2.ne', h3.ne']
    ring
  have hpos :
      (0 : ℚ) < 3 / ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) + 3) * ((n : ℚ) * ((n : ℚ) + 1))) := by
    positivity
  linarith

private lemma P_even_len_lt :
    ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → Odd (b - a) →
      P a b < 1 / ((2 * a - 1 : ℕ) : ℚ) - 1 / ((2 * b + 1 : ℕ) : ℚ) := by
  intro a b
  induction hlen : b - a using Nat.strong_induction_on generalizing a b with
  | h d ih =>
    intro ha hab hodd
    rcases hodd with ⟨m, hm⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · have hba : b = a + 1 := by omega
      subst hba
      rw [P_pair ha]
      have htele := pair_lt_tele ha
      have h2b : 2 * (a + 1) + 1 = 2 * a + 3 := by omega
      rw [h2b]
      exact htele
    · have hab2 : a + 2 ≤ b := by omega
      rw [P_split_two ha hab2]
      have h1 := pair_lt_tele ha
      have h2 := ih (b - (a + 2)) (by omega) rfl (by omega) (by omega) ⟨m - 1, by omega⟩
      have hmatch : 2 * (a + 2) - 1 = 2 * a + 3 := by omega
      rw [hmatch] at h2
      linarith

private lemma P_even_len_lt_inv {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hodd : Odd (b - a)) :
    P a b < 1 / ((2 * a - 1 : ℕ) : ℚ) := by
  have h1 := P_even_len_lt ha hab hodd
  have h2 : (0 : ℚ) < 1 / ((2 * b + 1 : ℕ) : ℚ) := by
    have : (0 : ℚ) < ((2 * b + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * b + 1)
    positivity
  linarith

private lemma P_odd_len_gt {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hev : Even (b - a)) :
    1 / ((2 * a : ℕ) : ℚ) < P a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [P_self]
    have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
    have hlt2 : (a : ℚ) < ((2 * a : ℕ) : ℚ) := by
      have : a < 2 * a := by omega
      exact_mod_cast this
    exact one_div_lt_one_div_of_lt ha_pos hlt2
  · rw [P_split_one hlt]
    have hodd : Odd (b - (a + 1)) := by
      rcases hev with ⟨m, hm⟩
      exact ⟨m - 1, by omega⟩
    have hlt1 := P_even_len_lt_inv (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ b) hodd
    have h2a : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
    rw [h2a] at hlt1
    have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
    have h2a1 : (0 : ℚ) < 2 * (a : ℚ) + 1 := by positivity
    have h2a0 : (0 : ℚ) < 2 * (a : ℚ) := by positivity
    push_cast at hlt1 ⊢
    have hdiff :
        1 / (a : ℚ) - 1 / (2 * (a : ℚ) + 1) - 1 / (2 * (a : ℚ)) =
          1 / (2 * (a : ℚ) * (2 * (a : ℚ) + 1)) := by
      field_simp [ha_pos.ne', h2a1.ne', h2a0.ne']
      ring
    have hpos : (0 : ℚ) < 1 / (2 * (a : ℚ) * (2 * (a : ℚ) + 1)) := by positivity
    linarith

private lemma P_ne_of_even_odd {a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b < c)
    (hcd : c ≤ d) (hev : Even (b - a)) (hodd : Odd (d - c)) :
    P a b ≠ P c d := by
  have h1 := P_odd_len_gt ha hab hev
  have h2 := P_even_len_lt_inv (by omega : 1 ≤ c) hcd hodd
  have hcmp : 1 / ((2 * c - 1 : ℕ) : ℚ) ≤ 1 / ((2 * a : ℕ) : ℚ) := by
    have hpos : (0 : ℚ) < ((2 * a : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * a)
    have hle : ((2 * a : ℕ) : ℚ) ≤ ((2 * c - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 2 * a ≤ 2 * c - 1)
    exact one_div_le_one_div_of_le hpos hle
  linarith

/- Unconditional length-3 and length-4 unit-fraction exclusions -/

private lemma P_len3_ne_unit {a N : ℕ} (ha : 2 ≤ a) (hN : 1 ≤ N) :
    P a (a + 2) ≠ 1 / (N : ℚ) := by
  intro heq
  rw [P_split_two (by omega : 1 ≤ a) (by omega : a + 2 ≤ a + 2), P_self] at heq
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have ha1 : (a : ℚ) + 1 ≠ 0 := by positivity
  have ha2 : (a : ℚ) + 2 ≠ 0 := by positivity
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  push_cast at heq
  have hrat : (a : ℚ) * ((a : ℚ) + 1) * ((a : ℚ) + 2) =
      ((a : ℚ) ^ 2 + 2 * (a : ℚ) + 2) * (N : ℚ) := by
    field_simp [ha0, ha1, ha2, hN0] at heq
    linarith
  have hnat : a * (a + 1) * (a + 2) = (a ^ 2 + 2 * a + 2) * N := by
    exact_mod_cast hrat
  rcases le_or_gt N a with hle | hgt
  · have : (a ^ 2 + 2 * a + 2) * N ≤ (a ^ 2 + 2 * a + 2) * a := Nat.mul_le_mul_left _ hle
    nlinarith
  · have : (a ^ 2 + 2 * a + 2) * (a + 1) ≤ (a ^ 2 + 2 * a + 2) * N :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith

private lemma P_len4_ne_unit {a N : ℕ} (ha : 2 ≤ a) (hN : 1 ≤ N) :
    P a (a + 3) ≠ 1 / (N : ℚ) := by
  intro heq
  rw [P_split_two (by omega : 1 ≤ a) (by omega : a + 2 ≤ a + 3), P_pair (by omega : 1 ≤ a + 2)] at heq
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have ha1 : (a : ℚ) + 1 ≠ 0 := by positivity
  have ha2 : (a : ℚ) + 2 ≠ 0 := by positivity
  have ha3 : (a : ℚ) + 3 ≠ 0 := by positivity
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  push_cast at heq
  have hrat : (a : ℚ) * ((a : ℚ) + 1) * ((a : ℚ) + 2) * ((a : ℚ) + 3) =
      2 * ((a : ℚ) ^ 2 + 3 * (a : ℚ) + 3) * (N : ℚ) := by
    field_simp [ha0, ha1, ha2, ha3, hN0] at heq
    linarith
  have hnat : a * (a + 1) * (a + 2) * (a + 3) = 2 * (a ^ 2 + 3 * a + 3) * N := by
    exact_mod_cast hrat
  set u := a ^ 2 + 3 * a
  have hu : 10 ≤ u := by dsimp [u]; nlinarith
  have hprod : a * (a + 1) * (a + 2) * (a + 3) = u * (u + 2) := by
    dsimp [u]
    ring
  rw [hprod] at hnat
  have hnat' : u * (u + 2) = (u + 3) * (2 * N) := by
    dsimp [u] at hnat ⊢
    linarith
  rcases le_or_gt (2 * N) (u - 1) with hle | hgt
  · have h1 : (u + 3) * (2 * N) ≤ (u + 3) * (u - 1) := Nat.mul_le_mul_left _ hle
    have h2 : (u + 3) * (u - 1) + 3 = u * (u + 2) := by
      zify [show 1 ≤ u by omega]
      ring
    omega
  · have h1 : (u + 3) * u ≤ (u + 3) * (2 * N) := Nat.mul_le_mul_left _ (by omega)
    nlinarith

/- Exact 2-adic valuation theorem -/

private def v2 (n : ℕ) : ℕ := n.factorization 2

private def oddPart (n : ℕ) : ℕ := n / 2 ^ v2 n

private lemma two_pow_v2_dvd (n : ℕ) : 2 ^ v2 n ∣ n :=
  Nat.ordProj_dvd n 2

private lemma two_pow_v2_mul_oddPart (n : ℕ) : 2 ^ v2 n * oddPart n = n :=
  Nat.mul_div_cancel' (two_pow_v2_dvd n)

private lemma odd_oddPart {n : ℕ} (hn : 1 ≤ n) : Odd (oddPart n) := by
  have hndvd : ¬ (2 ∣ oddPart n) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  exact Nat.odd_iff.mpr (by omega)

private lemma pow_two_dvd_iff_le_v2 {n e : ℕ} (hn : 1 ≤ n) :
    2 ^ e ∣ n ↔ e ≤ v2 n :=
  Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)

private lemma exists_unique_max_v2 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∃ i0 ∈ Finset.Icc a b, ∀ i ∈ Finset.Icc a b, i ≠ i0 → v2 i < v2 i0 := by
  have hne : (Finset.Icc a b).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.Icc a b) v2 hne
  refine ⟨i0, hi0, fun i hi hne_i => ?_⟩
  have hle : v2 i ≤ v2 i0 := hmax i hi
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    set e := v2 i0
    have hi_pos : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
    have hi0_pos : 1 ≤ i0 := by have := (Finset.mem_Icc.mp hi0).1; omega
    have hm1_odd : Odd (oddPart i) := odd_oddPart hi_pos
    have hm2_odd : Odd (oddPart i0) := odd_oddPart hi0_pos
    have hi_eq : 2 ^ e * oddPart i = i := by rw [← heq]; exact two_pow_v2_mul_oddPart i
    have hi0_eq : 2 ^ e * oddPart i0 = i0 := two_pow_v2_mul_oddPart i0
    have hm_ne : oddPart i ≠ oddPart i0 := by
      intro h
      apply hne_i
      rw [← hi_eq, ← hi0_eq, h]
    have hmid : ∃ k ∈ Finset.Icc a b, 2 ^ (e + 1) ∣ k := by
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · refine ⟨2 ^ e * (oddPart i + 1), ?_, ?_⟩
        · rw [Finset.mem_Icc]
          have hi_mem := Finset.mem_Icc.mp hi
          have hi0_mem := Finset.mem_Icc.mp hi0
          have hpow : 0 < 2 ^ e := Nat.two_pow_pos e
          have h1 : i < 2 ^ e * (oddPart i + 1) := by
            calc i = 2 ^ e * oddPart i := hi_eq.symm
              _ < 2 ^ e * (oddPart i + 1) := by nlinarith
          have h2 : 2 ^ e * (oddPart i + 1) ≤ i0 := by
            rw [← hi0_eq]
            exact Nat.mul_le_mul_left (2 ^ e) (by omega)
          omega
        · rcases hm1_odd with ⟨t, ht⟩
          refine ⟨t + 1, ?_⟩
          rw [ht, pow_succ]
          ring
      · refine ⟨2 ^ e * (oddPart i0 + 1), ?_, ?_⟩
        · rw [Finset.mem_Icc]
          have hi_mem := Finset.mem_Icc.mp hi
          have hi0_mem := Finset.mem_Icc.mp hi0
          have hpow : 0 < 2 ^ e := Nat.two_pow_pos e
          have h1 : i0 < 2 ^ e * (oddPart i0 + 1) := by
            calc i0 = 2 ^ e * oddPart i0 := hi0_eq.symm
              _ < 2 ^ e * (oddPart i0 + 1) := by nlinarith
          have h2 : 2 ^ e * (oddPart i0 + 1) ≤ i := by
            rw [← hi_eq]
            exact Nat.mul_le_mul_left (2 ^ e) (by omega)
          omega
        · rcases hm2_odd with ⟨t, ht⟩
          refine ⟨t + 1, ?_⟩
          rw [ht, pow_succ]
          ring
    obtain ⟨k, hk, hdvd⟩ := hmid
    have hk_pos : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkv : e + 1 ≤ v2 k := (pow_two_dvd_iff_le_v2 hk_pos).mp hdvd
    have hkmax : v2 k ≤ e := hmax k hk
    omega

private lemma odd_prod_oddPart {s : Finset ℕ} (hs : ∀ i ∈ s, 1 ≤ i) :
    Odd (∏ i ∈ s, oddPart i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx]
    exact (odd_oddPart (hs x (Finset.mem_insert_self x t))).mul
      (ih fun y hy => hs y (Finset.mem_insert_of_mem hy))

private lemma odd_int_mul_S {a b i0 : ℕ} (ha : 1 ≤ a) (hi0 : i0 ∈ Finset.Icc a b)
    (hmax : ∀ i ∈ Finset.Icc a b, i ≠ i0 → v2 i < v2 i0) :
    let e := v2 i0
    let M := ∏ i ∈ Finset.Icc a b, oddPart i
    Odd M ∧ ∃ z : ℤ, Odd z ∧ ((2 ^ e * M : ℕ) : ℚ) * S a b = (z : ℚ) := by
  intro e M
  have hM_odd : Odd M := odd_prod_oddPart fun i hi => by
    have := (Finset.mem_Icc.mp hi).1; omega
  refine ⟨hM_odd, ?_⟩
  let qNat : ℕ → ℕ := fun i => 2 ^ (e - v2 i) * (M / oddPart i)
  let termZ : ℕ → ℤ := fun i => (-1 : ℤ) ^ i * (qNat i : ℤ)
  have hterm_eq : ∀ i ∈ Finset.Icc a b,
      ((2 ^ e * M : ℕ) : ℚ) * ((-1 : ℚ) ^ i / (i : ℚ)) = (termZ i : ℚ) := by
    intro i hi
    have hi_pos : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
    have hvi : v2 i ≤ e := by
      by_cases h : i = i0
      · subst h; exact le_rfl
      · exact (hmax i hi h).le
    have hdvd_M : oddPart i ∣ M := Finset.dvd_prod_of_mem oddPart hi
    have hnat_mul : 2 ^ e * M = i * qNat i := by
      have h1 : 2 ^ e = 2 ^ v2 i * 2 ^ (e - v2 i) := by
        rw [← pow_add, Nat.add_sub_of_le hvi]
      have h2 : oddPart i * (M / oddPart i) = M := Nat.mul_div_cancel' hdvd_M
      have h3 : 2 ^ v2 i * oddPart i = i := two_pow_v2_mul_oddPart i
      dsimp [qNat]
      calc 2 ^ e * M
          = (2 ^ v2 i * 2 ^ (e - v2 i)) * (oddPart i * (M / oddPart i)) := by rw [h1, h2]
        _ = (2 ^ v2 i * oddPart i) * (2 ^ (e - v2 i) * (M / oddPart i)) := by ring
        _ = i * (2 ^ (e - v2 i) * (M / oddPart i)) := by rw [h3]
    have hi_ne : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
    have hq_mul : ((2 ^ e * M : ℕ) : ℚ) = (i : ℚ) * (qNat i : ℚ) := by
      exact_mod_cast hnat_mul
    rw [hq_mul]
    dsimp [termZ]
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    field_simp [hi_ne]
  refine ⟨∑ i ∈ Finset.Icc a b, termZ i, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ hi0]
    have hodd0 : Odd (termZ i0) := by
      dsimp [termZ]
      have hq0 : qNat i0 = M / oddPart i0 := by
        dsimp [qNat]
        have he0 : e - v2 i0 = 0 := Nat.sub_self _
        rw [he0, pow_zero, one_mul]
      rw [hq0]
      have hdvd0 : oddPart i0 ∣ M := Finset.dvd_prod_of_mem oddPart hi0
      have hq_odd : Odd (M / oddPart i0) := by
        have hmul : oddPart i0 * (M / oddPart i0) = M := Nat.mul_div_cancel' hdvd0
        rw [← hmul] at hM_odd
        exact (Nat.odd_mul.mp hM_odd).2
      have hq_oddZ : Odd ((M / oddPart i0 : ℕ) : ℤ) := by
        rcases hq_odd with ⟨t, ht⟩
        exact ⟨t, by exact_mod_cast ht⟩
      have hsign : Odd ((-1 : ℤ) ^ i0) := by
        rcases Nat.even_or_odd i0 with hev | hodd
        · rw [hev.neg_one_pow]; exact odd_one
        · rw [hodd.neg_one_pow]; exact ⟨-1, by norm_num⟩
      exact hsign.mul hq_oddZ
    have heven_rest : Even (∑ i ∈ (Finset.Icc a b).erase i0, termZ i) := by
      have hterm_even : ∀ i ∈ (Finset.Icc a b).erase i0, Even (termZ i) := by
        intro i hi
        have hi_mem : i ∈ Finset.Icc a b := Finset.mem_of_mem_erase hi
        have hi_ne : i ≠ i0 := Finset.ne_of_mem_erase hi
        have hlt : v2 i < e := hmax i hi_mem hi_ne
        have h2dvd : 2 ∣ 2 ^ (e - v2 i) := dvd_pow_self 2 (by omega : e - v2 i ≠ 0)
        rcases h2dvd with ⟨k, hk⟩
        dsimp [termZ]
        have hnat_eq : qNat i = 2 * (k * (M / oddPart i)) := by
          dsimp [qNat]; rw [hk]; ring
        refine ⟨(-1 : ℤ) ^ i * ((k * (M / oddPart i) : ℕ) : ℤ), ?_⟩
        rw [hnat_eq, Nat.cast_mul, Nat.cast_ofNat]
        ring
      have hsum_even : ∀ T : Finset ℕ, (∀ i ∈ T, Even (termZ i)) → Even (∑ i ∈ T, termZ i) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.sum_insert hx]
          exact (hT x (Finset.mem_insert_self x s)).add
            (ih fun y hy => hT y (Finset.mem_insert_of_mem hy))
      exact hsum_even _ hterm_even
    exact hodd0.add_even heven_rest
  · unfold S OMA.S_oeis_a262136.S
    rw [Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl hterm_eq

private lemma two_pow_dvd_iff_eq_of_abs_S_eq {a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 1 ≤ c) (hcd : c ≤ d) (heq : |S a b| = |S c d|) :
    ∀ e : ℕ, (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ i) ↔ (∃ i ∈ Finset.Icc c d, 2 ^ e ∣ i) := by
  obtain ⟨i0, hi0, hmax1⟩ := exists_unique_max_v2 ha hab
  obtain ⟨j0, hj0, hmax2⟩ := exists_unique_max_v2 hc hcd
  have h1 := odd_int_mul_S ha hi0 hmax1
  have h2 := odd_int_mul_S hc hj0 hmax2
  dsimp only at h1 h2
  obtain ⟨hM1_odd, z1, hz1_odd, hz1_eq⟩ := h1
  obtain ⟨hM2_odd, z2, hz2_odd, hz2_eq⟩ := h2
  set e1 := v2 i0
  set e2 := v2 j0
  set M1 := ∏ i ∈ Finset.Icc a b, oddPart i
  set M2 := ∏ i ∈ Finset.Icc c d, oddPart i
  have he_eq : e1 = e2 := by
    have hpm : S a b = S c d ∨ S a b = -S c d := abs_eq_abs.mp heq
    have hM1Z : Odd (M1 : ℤ) := by rcases hM1_odd with ⟨t, ht⟩; exact ⟨t, by exact_mod_cast ht⟩
    have hM2Z : Odd (M2 : ℤ) := by rcases hM2_odd with ⟨t, ht⟩; exact ⟨t, by exact_mod_cast ht⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℚ) ^ e2 = (2 : ℚ) ^ (e2 - e1) * (2 : ℚ) ^ e1 := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le]
      have hlhs : ((2 ^ e2 * (M1 * M2) : ℕ) : ℚ) * S a b =
          (((2 ^ (e2 - e1) : ℕ) : ℤ) * (M2 : ℤ) * z1 : ℤ) := by
        have hstep : ((2 ^ e2 * (M1 * M2) : ℕ) : ℚ) * S a b =
            ((2 ^ (e2 - e1) : ℕ) : ℚ) * (M2 : ℚ) * (((2 ^ e1 * M1 : ℕ) : ℚ) * S a b) := by
          push_cast
          rw [hpow]
          ring
        rw [hstep, hz1_eq]
        push_cast
        ring
      have hrhs : ((2 ^ e2 * (M1 * M2) : ℕ) : ℚ) * S c d =
          ((M1 : ℤ) * z2 : ℤ) := by
        have hstep : ((2 ^ e2 * (M1 * M2) : ℕ) : ℚ) * S c d =
            (M1 : ℚ) * (((2 ^ e2 * M2 : ℕ) : ℚ) * S c d) := by
          push_cast
          ring
        rw [hstep, hz2_eq]
        push_cast
        ring
      have hevenL : Even (((2 ^ (e2 - e1) : ℕ) : ℤ) * (M2 : ℤ) * z1) := by
        have h2d : 2 ∣ 2 ^ (e2 - e1) := dvd_pow_self 2 (by omega)
        rcases h2d with ⟨k, hk⟩
        refine ⟨(k : ℤ) * (M2 : ℤ) * z1, ?_⟩
        rw [hk]
        push_cast
        ring
      have hoddR : Odd ((M1 : ℤ) * z2) := hM1Z.mul hz2_odd
      rcases hpm with hEq | hNeg
      · have hZ : ((2 ^ (e2 - e1) : ℕ) : ℤ) * (M2 : ℤ) * z1 = (M1 : ℤ) * z2 := by
          exact_mod_cast (by rw [← hlhs, ← hrhs, hEq] :
            ((((2 ^ (e2 - e1) : ℕ) : ℤ) * (M2 : ℤ) * z1 : ℤ) : ℚ) = (((M1 : ℤ) * z2 : ℤ) : ℚ))
        rw [hZ] at hevenL
        exact (Int.not_even_iff_odd.mpr hoddR) hevenL
      · have hZ : ((2 ^ (e2 - e1) : ℕ) : ℤ) * (M2 : ℤ) * z1 = -((M1 : ℤ) * z2) := by
          exact_mod_cast (by rw [← hlhs, hNeg, mul_neg, hrhs]; push_cast; ring :
            ((((2 ^ (e2 - e1) : ℕ) : ℤ) * (M2 : ℤ) * z1 : ℤ) : ℚ) = ((-((M1 : ℤ) * z2) : ℤ) : ℚ))
        rw [hZ] at hevenL
        exact (Int.not_even_iff_odd.mpr hoddR.neg) hevenL
    · have hpow : (2 : ℚ) ^ e1 = (2 : ℚ) ^ (e1 - e2) * (2 : ℚ) ^ e2 := by
        rw [← pow_add, Nat.sub_add_cancel hgt.le]
      have hlhs : ((2 ^ e1 * (M1 * M2) : ℕ) : ℚ) * S a b =
          ((M2 : ℤ) * z1 : ℤ) := by
        have hstep : ((2 ^ e1 * (M1 * M2) : ℕ) : ℚ) * S a b =
            (M2 : ℚ) * (((2 ^ e1 * M1 : ℕ) : ℚ) * S a b) := by
          push_cast
          ring
        rw [hstep, hz1_eq]
        push_cast
        ring
      have hrhs : ((2 ^ e1 * (M1 * M2) : ℕ) : ℚ) * S c d =
          (((2 ^ (e1 - e2) : ℕ) : ℤ) * (M1 : ℤ) * z2 : ℤ) := by
        have hstep : ((2 ^ e1 * (M1 * M2) : ℕ) : ℚ) * S c d =
            ((2 ^ (e1 - e2) : ℕ) : ℚ) * (M1 : ℚ) * (((2 ^ e2 * M2 : ℕ) : ℚ) * S c d) := by
          push_cast
          rw [hpow]
          ring
        rw [hstep, hz2_eq]
        push_cast
        ring
      have hoddL : Odd ((M2 : ℤ) * z1) := hM2Z.mul hz1_odd
      have hevenR : Even (((2 ^ (e1 - e2) : ℕ) : ℤ) * (M1 : ℤ) * z2) := by
        have h2d : 2 ∣ 2 ^ (e1 - e2) := dvd_pow_self 2 (by omega)
        rcases h2d with ⟨k, hk⟩
        refine ⟨(k : ℤ) * (M1 : ℤ) * z2, ?_⟩
        rw [hk]
        push_cast
        ring
      rcases hpm with hEq | hNeg
      · have hZ : (M2 : ℤ) * z1 = ((2 ^ (e1 - e2) : ℕ) : ℤ) * (M1 : ℤ) * z2 := by
          exact_mod_cast (by rw [← hlhs, ← hrhs, hEq] :
            (((M2 : ℤ) * z1 : ℤ) : ℚ) = ((((2 ^ (e1 - e2) : ℕ) : ℤ) * (M1 : ℤ) * z2 : ℤ) : ℚ))
        rw [← hZ] at hevenR
        exact (Int.not_even_iff_odd.mpr hoddL) hevenR
      · have hZ : (M2 : ℤ) * z1 = -(((2 ^ (e1 - e2) : ℕ) : ℤ) * (M1 : ℤ) * z2) := by
          exact_mod_cast (by rw [← hlhs, hNeg, mul_neg, hrhs]; push_cast; ring :
            (((M2 : ℤ) * z1 : ℤ) : ℚ) = ((-(((2 ^ (e1 - e2) : ℕ) : ℤ) * (M1 : ℤ) * z2) : ℤ) : ℚ))
        rw [hZ] at hoddL
        exact (Int.not_even_iff_odd.mpr hoddL) hevenR.neg
  intro e
  have hiff1 : (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ i) ↔ e ≤ e1 := by
    constructor
    · rintro ⟨i, hi, hdvd⟩
      have hi_pos : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
      have hle := (pow_two_dvd_iff_le_v2 hi_pos).mp hdvd
      by_cases h : i = i0
      · subst h; exact hle
      · exact hle.trans (hmax1 i hi h).le
    · intro hle
      have hi0_pos : 1 ≤ i0 := by have := (Finset.mem_Icc.mp hi0).1; omega
      exact ⟨i0, hi0, (pow_two_dvd_iff_le_v2 hi0_pos).mpr hle⟩
  have hiff2 : (∃ i ∈ Finset.Icc c d, 2 ^ e ∣ i) ↔ e ≤ e2 := by
    constructor
    · rintro ⟨j, hj, hdvd⟩
      have hj_pos : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hle := (pow_two_dvd_iff_le_v2 hj_pos).mp hdvd
      by_cases h : j = j0
      · subst h; exact hle
      · exact hle.trans (hmax2 j hj h).le
    · intro hle
      have hj0_pos : 1 ≤ j0 := by have := (Finset.mem_Icc.mp hj0).1; omega
      exact ⟨j0, hj0, (pow_two_dvd_iff_le_v2 hj0_pos).mpr hle⟩
  rw [hiff1, hiff2, he_eq]

private lemma two_pow_dvd_iff_unit {a b N : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hN : 1 ≤ N)
    (heq : |S a b| = 1 / (N : ℚ)) :
    ∀ e : ℕ, (∃ i ∈ Finset.Icc a b, 2 ^ e ∣ i) ↔ 2 ^ e ∣ N := by
  have hSN : |S N N| = 1 / (N : ℚ) := by
    rw [abs_S_eq_P hN le_rfl, P_self]
  have hiff := two_pow_dvd_iff_eq_of_abs_S_eq ha hab hN le_rfl (heq.trans hSN.symm)
  intro e
  simpa using hiff e

/- Dyadic-barrier localization for disjoint odd-length collisions -/

private lemma dyadic_barrier_of_odd_len {a b c d : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hev : Even (b - a)) (heq : P a b = P c d) :
    Even (d - c) ∧ c < 2 * a ∧
      ∃ E : ℕ, b < 2 ^ E ∧ (d < 2 ^ E ∨ 2 ^ E < c) ∧ d < 2 ^ (E + 1) := by
  have hodd_c : Even (d - c) := by
    rcases Nat.even_or_odd (d - c) with h | h
    · exact h
    · exact absurd heq (P_ne_of_even_odd (by omega) hab hbc hcd hev h)
  have hc_lt : c < 2 * a := by
    have h1 := P_odd_len_gt (by omega : 1 ≤ a) hab hev
    have h2 := P_le_inv (by omega : 1 ≤ c) hcd
    have hlt : (1 : ℚ) / ((2 * a : ℕ) : ℚ) < 1 / (c : ℚ) := by linarith
    have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (by omega : 0 < c)
    have h2a_pos : (0 : ℚ) < ((2 * a : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * a)
    have hq : (c : ℚ) < ((2 * a : ℕ) : ℚ) := by
      have := (one_div_lt_one_div h2a_pos hc_pos).mp hlt
      exact this
    exact_mod_cast hq
  have habs : |S a b| = |S c d| := by
    rw [abs_S_eq_P (by omega) hab, abs_S_eq_P (by omega) hcd, heq]
  have hspec := two_pow_dvd_iff_eq_of_abs_S_eq (by omega) hab (by omega) hcd habs
  let E := Nat.log 2 (2 * a - 1)
  have hE_le : 2 ^ E ≤ 2 * a - 1 := Nat.pow_log_le_self 2 (by omega)
  have hE_lt : 2 * a - 1 < 2 ^ (E + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * a - 1)
  have ha_le_E : a ≤ 2 ^ E := by
    have : 2 * a - 1 < 2 * 2 ^ E := by simpa [pow_succ, mul_comm] using hE_lt
    omega
  have h2a_le_E1 : 2 * a ≤ 2 ^ (E + 1) := by omega
  have hb_lt_E : b < 2 ^ E := by
    by_contra hge
    push Not at hge
    have hmem1 : ∃ i ∈ Finset.Icc a b, 2 ^ E ∣ i :=
      ⟨2 ^ E, Finset.mem_Icc.mpr ⟨ha_le_E, hge⟩, dvd_refl _⟩
    obtain ⟨j, hj, hdvd⟩ := (hspec E).mp hmem1
    have hj_mem := Finset.mem_Icc.mp hj
    have hj_gt : 2 ^ E < j := by omega
    rcases hdvd with ⟨q, hq⟩
    have hq2 : 2 ≤ q := by
      by_contra hq1
      have : q ≤ 1 := by omega
      have : 2 ^ E * q ≤ 2 ^ E := by nlinarith
      omega
    have hd_ge : 2 ^ (E + 1) ≤ d := by
      have : 2 ^ (E + 1) = 2 ^ E * 2 := by rw [pow_succ]
      have : 2 ^ (E + 1) ≤ j := by rw [this, hq]; exact Nat.mul_le_mul_left _ hq2
      omega
    have hmem2 : ∃ k ∈ Finset.Icc c d, 2 ^ (E + 1) ∣ k :=
      ⟨2 ^ (E + 1), Finset.mem_Icc.mpr ⟨by omega, hd_ge⟩, dvd_refl _⟩
    obtain ⟨i, hi, hi_dvd⟩ := (hspec (E + 1)).mpr hmem2
    have hi_mem := Finset.mem_Icc.mp hi
    have hi_ge : 2 ^ (E + 1) ≤ i := Nat.le_of_dvd (by omega) hi_dvd
    omega
  have hE_not_cd : d < 2 ^ E ∨ 2 ^ E < c := by
    by_contra hnot
    push Not at hnot
    have hmem2 : ∃ j ∈ Finset.Icc c d, 2 ^ E ∣ j :=
      ⟨2 ^ E, Finset.mem_Icc.mpr ⟨hnot.2, hnot.1⟩, dvd_refl _⟩
    obtain ⟨i, hi, hi_dvd⟩ := (hspec E).mpr hmem2
    have hi_mem := Finset.mem_Icc.mp hi
    have hi_ge : 2 ^ E ≤ i := Nat.le_of_dvd (by omega) hi_dvd
    omega
  have hd_lt_E1 : d < 2 ^ (E + 1) := by
    by_contra hge
    push Not at hge
    have hmem2 : ∃ j ∈ Finset.Icc c d, 2 ^ (E + 1) ∣ j :=
      ⟨2 ^ (E + 1), Finset.mem_Icc.mpr ⟨by omega, hge⟩, dvd_refl _⟩
    obtain ⟨i, hi, hi_dvd⟩ := (hspec (E + 1)).mpr hmem2
    have hi_mem := Finset.mem_Icc.mp hi
    have hi_ge : 2 ^ (E + 1) ≤ i := Nat.le_of_dvd (by omega) hi_dvd
    have : 2 ^ E < 2 ^ (E + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  exact ⟨hodd_c, hc_lt, E, hb_lt_E, hE_not_cd, hd_lt_E1⟩

/- Fractional-part rigidity: Int.fract (S j k) = Int.fract (S s t) -> S j k = S s t -/

private lemma S_bounds_of_ge_two {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    -(1 : ℚ) / 3 ≤ S a b ∧ S a b ≤ 1 / 2 := by
  have hP := P_le_inv (by omega : 1 ≤ a) hab
  have hPpos := P_pos (by omega : 1 ≤ a) hab
  rcases Nat.even_or_odd a with hev | hodd
  · have hS : S a b = P a b := by rw [S_eq_mul_P, hev.neg_one_pow, one_mul]
    have hinv : (1 : ℚ) / (a : ℚ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha)
    rw [hS]
    constructor <;> linarith
  · have ha3 : 3 ≤ a := by
      rcases hodd with ⟨m, hm⟩
      omega
    have hS : S a b = -P a b := by rw [S_eq_mul_P, hodd.neg_one_pow, neg_one_mul]
    have hinv : (1 : ℚ) / (a : ℚ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha3)
    rw [hS]
    constructor <;> linarith

private lemma fract_S_ne_zero_of_ge_two {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Int.fract (S a b) ≠ 0 := by
  intro h0
  rw [Int.fract_eq_zero_iff] at h0
  rcases h0 with ⟨z, hz⟩
  have hbd := S_bounds_of_ge_two ha hab
  have hne := S_ne_zero (by omega : 1 ≤ a) hab
  have hz_lt : (z : ℚ) < 1 := by linarith
  have hz_gt : (-1 : ℚ) < (z : ℚ) := by linarith
  have hz1 : z < 1 := by exact_mod_cast hz_lt
  have hz2 : -1 < z := by exact_mod_cast hz_gt
  have hz0 : z = 0 := by omega
  subst hz0
  exact hne (by simpa using hz.symm)

private lemma eq_of_fract_eq_of_ge_two {j k s t : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
    (hs : 2 ≤ s) (hst : s ≤ t) (hf : Int.fract (S j k) = Int.fract (S s t)) :
    S j k = S s t := by
  have hdiff : S j k - S s t = ((⌊S j k⌋ - ⌊S s t⌋ : ℤ) : ℚ) := by
    have h1 : Int.fract (S j k) = S j k - (⌊S j k⌋ : ℚ) := rfl
    have h2 : Int.fract (S s t) = S s t - (⌊S s t⌋ : ℚ) := rfl
    push_cast
    linarith
  have hbd1 := S_bounds_of_ge_two hj hjk
  have hbd2 := S_bounds_of_ge_two hs hst
  have hlt1 : ((⌊S j k⌋ - ⌊S s t⌋ : ℤ) : ℚ) < 1 := by linarith
  have hgt1 : (-1 : ℚ) < ((⌊S j k⌋ - ⌊S s t⌋ : ℤ) : ℚ) := by linarith
  have hz1 : ⌊S j k⌋ - ⌊S s t⌋ < 1 := by exact_mod_cast hlt1
  have hz2 : -1 < ⌊S j k⌋ - ⌊S s t⌋ := by exact_mod_cast hgt1
  have hz0 : ⌊S j k⌋ - ⌊S s t⌋ = 0 := by omega
  rw [hz0, Int.cast_zero] at hdiff
  linarith

private lemma adm_cases {a b : ℕ} (h : OMA.S_oeis_a262136.Adm a b) :
    (a = 1 ∧ b = 1) ∨ (2 ≤ a ∧ a ≤ b) := by
  rcases h with ⟨hpos, hmin, hab⟩
  by_cases hb1 : b = 1
  · subst hb1
    left
    have : min 2 1 = 1 := by decide
    rw [this] at hmin
    omega
  · right
    have hb2 : 2 ≤ b := by omega
    have : min 2 b = 2 := min_eq_left hb2
    rw [this] at hmin
    exact ⟨hmin, hab⟩

/- Master handler for disjoint equal-magnitude segments with left length >= 3 -/

private lemma disjoint_ge3_elim (h1 : H1) (h2 : H2) (h3 : H3)
    {a b c d : ℕ} (ha : 2 ≤ a) (hab : a + 2 ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (heq : P a b = P c d) (hsign : Even (b - a) → a % 2 = c % 2) : False := by
  have habs : |S a b| = |S c d| := by
    rw [abs_S_eq_P (by omega) (by omega), abs_S_eq_P (by omega) hcd, heq]
  have hspec := two_pow_dvd_iff_eq_of_abs_S_eq (by omega) (by omega) (by omega) hcd habs
  -- Rule out b = a + 2 unconditionally via P a (a + 2) > 1 / (a + 1) > 1 / c >= P c d
  rcases eq_or_lt_of_le hab with rfl | hab3
  · have hgt := P_len3_gt (by omega : 1 ≤ a)
    have hle := P_le_inv (by omega : 1 ≤ c) hcd
    have hcmp : (1 : ℚ) / (c : ℚ) < 1 / ((a + 1 : ℕ) : ℚ) := by
      apply one_div_lt_one_div_of_lt
      · exact_mod_cast (by omega : 0 < a + 1)
      · exact_mod_cast (by omega : a + 1 < c)
    linarith
  -- Now a + 3 <= b. Split on c = d, d = c + 1, or c + 2 <= d.
  rcases eq_or_lt_of_le hcd with rfl | hcd1
  · -- c = d: unit fraction P a b = 1 / c with b < c
    rw [P_self] at heq
    rcases eq_or_lt_of_le (show a + 3 ≤ b by omega) with rfl | hab4
    · exact P_len4_ne_unit ha (by omega) heq
    · have hunit : |S a b| = 1 / (c : ℚ) := by
        rw [abs_S_eq_P (by omega) (by omega), heq]
      exact h1 a b c ha (by omega) (by omega) (Or.inl hbc)
        (two_pow_dvd_iff_unit (by omega) (by omega) (by omega) hunit) hunit
  · rcases eq_or_lt_of_le (show c + 1 ≤ d by omega) with rfl | hcd2
    · -- d = c + 1: unit fraction P a b = 1 / (c * (c + 1)) with b < c * (c + 1)
      rw [P_pair (by omega : 1 ≤ c)] at heq
      rcases eq_or_lt_of_le (show a + 3 ≤ b by omega) with rfl | hab4
      · exact P_len4_ne_unit ha (Nat.mul_pos (by omega) (by omega)) heq
      · have hN : b < c * (c + 1) := by nlinarith
        have hunit : |S a b| = 1 / ((c * (c + 1) : ℕ) : ℚ) := by
          rw [abs_S_eq_P (by omega) (by omega), heq]
        exact h1 a b (c * (c + 1)) ha (by omega) (by omega) (Or.inl hN)
          (two_pow_dvd_iff_unit (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) hunit)
          hunit
    · -- c + 2 <= d: split on parity of b - a
      rcases Nat.even_or_odd (b - a) with hev | hodd
      · -- Even (b - a) and a + 3 <= b implies a + 4 <= b
        have hab4 : a + 4 ≤ b := by
          rcases hev with ⟨m, hm⟩
          omega
        obtain ⟨hev_c, hc_lt, E, hbE, hEnot, hdE1⟩ :=
          dyadic_barrier_of_odd_len ha (by omega) hbc hcd hev heq
        have hpar : a % 2 = c % 2 := hsign hev
        have hSeq : S a b = S c d := by
          rw [S_eq_mul_P, S_eq_mul_P, heq]
          congr 1
          rcases Nat.even_or_odd a with hae | hao
          · have hce : Even c := Nat.even_iff.mpr (by have := Nat.even_iff.mp hae; omega)
            rw [hae.neg_one_pow, hce.neg_one_pow]
          · have hco : Odd c := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hao; omega)
            rw [hao.neg_one_pow, hco.neg_one_pow]
        exact h2 a b c d E ha hab4 hev hev_c hpar hbc hbE hEnot hc_lt (by omega) hdE1 hspec hSeq
      · -- Odd (b - a): prove 2 * c < (a + 2) * (a + 3) and apply H3
        have h2c : 2 * c < (a + 2) * (a + 3) := by
          have hlow := P_ge_two_pairs (by omega : 1 ≤ a) (by omega : a + 3 ≤ b)
          have hhi := P_le_inv (by omega : 1 ≤ c) hcd
          have hlt_pair : (1 : ℚ) / (((a + 2) * (a + 3) : ℕ) : ℚ) <
              1 / ((a * (a + 1) : ℕ) : ℚ) := by
            apply one_div_lt_one_div_of_lt
            · exact_mod_cast Nat.mul_pos (by omega : 0 < a) (by omega : 0 < a + 1)
            · exact_mod_cast (by nlinarith : a * (a + 1) < (a + 2) * (a + 3))
          have hsum_gt : (2 : ℚ) / (((a + 2) * (a + 3) : ℕ) : ℚ) < 1 / (c : ℚ) := by
            have : (2 : ℚ) / (((a + 2) * (a + 3) : ℕ) : ℚ) =
                1 / (((a + 2) * (a + 3) : ℕ) : ℚ) + 1 / (((a + 2) * (a + 3) : ℕ) : ℚ) := by ring
            linarith
          have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (by omega : 0 < c)
          have hden_pos : (0 : ℚ) < (((a + 2) * (a + 3) : ℕ) : ℚ) := by
            exact_mod_cast Nat.mul_pos (by omega : 0 < a + 2) (by omega : 0 < a + 3)
          have hcross : (2 : ℚ) * (c : ℚ) < (((a + 2) * (a + 3) : ℕ) : ℚ) := by
            rw [div_lt_div_iff₀ hden_pos hc_pos, one_mul] at hsum_gt
            exact hsum_gt
          exact_mod_cast hcross
        exact h3 a b c d ha (by omega) hodd hbc (by omega) h2c hspec habs

/- Helper for the 2-term left segment P j (j + 1) = P a b with j + 2 <= a < b -/

private lemma pair_eq_tail_elim (h1 : H1) {j a b : ℕ} (hj : 2 ≤ j) (hja : j + 2 ≤ a)
    (hab : a < b) (heq : P j (j + 1) = P a b) : False := by
  rw [P_pair (by omega : 1 ≤ j)] at heq
  rcases eq_or_lt_of_le (show a + 1 ≤ b by omega) with rfl | hab2
  · rw [P_pair (by omega : 1 ≤ a)] at heq
    have hlt : (1 : ℚ) / ((a * (a + 1) : ℕ) : ℚ) < 1 / ((j * (j + 1) : ℕ) : ℚ) := by
      apply one_div_lt_one_div_of_lt
      · exact_mod_cast Nat.mul_pos (by omega : 0 < j) (by omega : 0 < j + 1)
      · exact_mod_cast (by nlinarith : j * (j + 1) < a * (a + 1))
    linarith
  · rcases eq_or_lt_of_le (show a + 2 ≤ b by omega) with rfl | hab3
    · exact P_len3_ne_unit (by omega) (Nat.mul_pos (by omega) (by omega)) heq.symm
    · rcases eq_or_lt_of_le (show a + 3 ≤ b by omega) with rfl | hab4
      · exact P_len4_ne_unit (by omega) (Nat.mul_pos (by omega) (by omega)) heq.symm
      · have hlt_inv := P_lt_inv (by omega : 1 ≤ a) hab
        have ha_lt_N : a < j * (j + 1) := by
          have h1' : (1 : ℚ) / ((j * (j + 1) : ℕ) : ℚ) < 1 / (a : ℚ) := by linarith
          have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
          have hN_pos : (0 : ℚ) < ((j * (j + 1) : ℕ) : ℚ) := by
            exact_mod_cast Nat.mul_pos (by omega : 0 < j) (by omega : 0 < j + 1)
          have hq := (one_div_lt_one_div hN_pos ha_pos).mp h1'
          exact_mod_cast hq
        have hunit : |S a b| = 1 / ((j * (j + 1) : ℕ) : ℚ) := by
          rw [abs_S_eq_P (by omega) (by omega), ← heq]
        exact h1 a b (j * (j + 1)) (by omega) (by omega) ha_lt_N
          (Or.inr ⟨j, hj, hja, rfl⟩)
          (two_pow_dvd_iff_unit (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) hunit)
          hunit

private lemma same_parity_of_S_eq {a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 1 ≤ c) (hcd : c ≤ d) (heq : S a b = S c d) : a % 2 = c % 2 := by
  rcases Nat.even_or_odd a with hae | hao
  · rcases Nat.even_or_odd c with hce | hco
    · have := Nat.even_iff.mp hae; have := Nat.even_iff.mp hce; omega
    · exfalso
      have h1 := S_pos_of_even ha hab hae
      have h2 := S_neg_of_odd hc hcd hco
      linarith
  · rcases Nat.even_or_odd c with hce | hco
    · exfalso
      have h1 := S_neg_of_odd ha hab hao
      have h2 := S_pos_of_even hc hcd hce
      linarith
    · have := Nat.odd_iff.mp hao; have := Nat.odd_iff.mp hco; omega

private lemma opp_parity_of_S_eq_neg {a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 1 ≤ c) (hcd : c ≤ d) (heq : S a b = -S c d) : a % 2 ≠ c % 2 := by
  rcases Nat.even_or_odd a with hae | hao
  · rcases Nat.even_or_odd c with hce | hco
    · exfalso
      have h1 := S_pos_of_even ha hab hae
      have h2 := S_pos_of_even hc hcd hce
      linarith
    · have := Nat.even_iff.mp hae; have := Nat.odd_iff.mp hco; omega
  · rcases Nat.even_or_odd c with hce | hco
    · have := Nat.odd_iff.mp hao; have := Nat.even_iff.mp hce; omega
    · exfalso
      have h1 := S_neg_of_odd ha hab hao
      have h2 := S_neg_of_odd hc hcd hco
      linarith

private lemma P_eq_of_S_eq {a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 1 ≤ c) (hcd : c ≤ d) (heq : S a b = S c d) : P a b = P c d := by
  have := congrArg abs heq
  rwa [abs_S_eq_P ha hab, abs_S_eq_P hc hcd] at this

private lemma P_eq_of_S_eq_neg {a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : 1 ≤ c) (hcd : c ≤ d) (heq : S a b = -S c d) : P a b = P c d := by
  have := congrArg abs heq
  rw [abs_neg, abs_S_eq_P ha hab, abs_S_eq_P hc hcd] at this
  exact this

end

/-- Main reduction: `H1`, `H2`, and `H3` imply Part (i) of Zhi-Wei Sun's conjecture
(`OMA.R_oeis_a262136_R1.H1`). -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a262136_R1.H1 := by
  intro h1 h2 h3 j k s t hadm1 hadm2 hjs hne hfract
  -- Eliminate (1, 1) cases unconditionally
  have hj2 : 2 ≤ j ∧ j ≤ k := by
    rcases adm_cases hadm1 with ⟨rfl, rfl⟩ | h
    · exfalso
      rcases adm_cases hadm2 with ⟨rfl, rfl⟩ | ⟨hs2, hst⟩
      · exact hne rfl
      · have hS11 : Int.fract (S 1 1) = 0 := by
          rw [S_self]
          norm_num
        rw [hS11] at hfract
        exact fract_S_ne_zero_of_ge_two hs2 hst hfract.symm
    · exact h
  have hs2 : 2 ≤ s ∧ s ≤ t := by
    rcases adm_cases hadm2 with ⟨rfl, rfl⟩ | h
    · omega
    · exact h
  have hSeq : S j k = S s t := eq_of_fract_eq_of_ge_two hj2.1 hj2.2 hs2.1 hs2.2 hfract
  -- Common structural consequences of S j k = S s t with 2 <= j <= s and (j, k) != (s, t)
  have hpar : j % 2 = s % 2 := same_parity_of_S_eq (by omega) hj2.2 (by omega) hs2.2 hSeq
  have hjs_lt : j < s := by
    rcases eq_or_lt_of_le hjs with rfl | hlt
    · exfalso
      have hkt : k ≠ t := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hkt with hlt | hgt
      · have hsp := S_split hj2.2 hlt
        have h0 : S (k + 1) t = 0 := by linarith
        exact S_ne_zero (by omega) (by omega) h0
      · have hsp := S_split hs2.2 hgt
        have h0 : S (t + 1) k = 0 := by linarith
        exact S_ne_zero (by omega) (by omega) h0
    · exact hlt
  have hjs2 : j + 2 ≤ s := by omega
  -- Prove the structural classification once, then discharge both parity branches
  have hclass :
      (Odd j ∧ 1 < j ∧ k = j * (j + 1) ∧ s = j + 2 ∧ t = j * (j + 1) - 1) ∨
      (Even j ∧ ((k = j + 1 ∧ s = j * (j + 1) ∧ t = j * (j + 1)) ∨
        (k = j * (j + 1) - 1 ∧ s = j + 2 ∧ t = j * (j + 1)))) := by
    by_cases hks : k < s
    · -- Case 1: Disjoint intervals [j, k] and [s, t]
      have hPeq : P j k = P s t := P_eq_of_S_eq (by omega) hj2.2 (by omega) hs2.2 hSeq
      rcases eq_or_lt_of_le hj2.2 with rfl | hjk1
      · -- k = j impossible: 1 / j > 1 / s >= P s t
        exfalso
        rw [P_self] at hPeq
        have hle := P_le_inv (by omega : 1 ≤ s) hs2.2
        have hlt : (1 : ℚ) / (s : ℚ) < 1 / (j : ℚ) :=
          one_div_lt_one_div_of_lt (by exact_mod_cast (by omega : 0 < j)) (by exact_mod_cast hjs_lt)
        linarith
      · rcases eq_or_lt_of_le (show j + 1 ≤ k by omega) with rfl | hjk2
        · -- k = j + 1
          rcases eq_or_lt_of_le hs2.2 with rfl | hst1
          · -- s = t -> Family #2 (Even j, k = j + 1, s = t = j * (j + 1))
            rw [P_pair (by omega : 1 ≤ j), P_self] at hPeq
            have hs_eq : s = j * (j + 1) := by
              have hinv : ((j * (j + 1) : ℕ) : ℚ)⁻¹ = (s : ℚ)⁻¹ := by
                simpa only [one_div] using hPeq
              have hq : ((j * (j + 1) : ℕ) : ℚ) = (s : ℚ) := inv_injective hinv
              exact_mod_cast hq.symm
            have hse : Even s := by
              rw [hs_eq]
              rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
              · exact ⟨m * (j + 1), by nlinarith⟩
              · exact ⟨j * (m + 1), by nlinarith⟩
            have hje : Even j := Nat.even_iff.mpr (by have := Nat.even_iff.mp hse; omega)
            exact Or.inr ⟨hje, Or.inl ⟨rfl, hs_eq, hs_eq⟩⟩
          · -- s < t -> ruled out by pair_eq_tail_elim
            exact False.elim (pair_eq_tail_elim h1 hj2.1 hjs2 hst1 hPeq)
        · -- k >= j + 2 -> ruled out by disjoint_ge3_elim
          exact False.elim (disjoint_ge3_elim h1 h2 h3 hj2.1 (by omega) hks hs2.2 hPeq (fun _ => hpar))
    · -- Case 2: Overlapping intervals (s <= k)
      push Not at hks
      have hkt : k ≠ t := by
        intro hkt_eq
        subst hkt_eq
        have hsp := S_split (by omega : j ≤ s - 1) (by omega : s - 1 < k)
        have hs1 : s - 1 + 1 = s := by omega
        rw [hs1] at hsp
        have h0 : S j (s - 1) = 0 := by linarith
        exact S_ne_zero (by omega) (by omega) h0
      rcases lt_or_gt_of_ne hkt with hlt | hgt
      · -- Subcase 2a: k < t -> S j (s - 1) = S (k + 1) t
        have hsp1 := S_split (by omega : j ≤ s - 1) (by omega : s - 1 < k)
        have hsp2 := S_split hks hlt
        have hs1 : s - 1 + 1 = s := by omega
        rw [hs1] at hsp1
        have hdiff : S j (s - 1) = S (k + 1) t := by linarith
        have hPeq : P j (s - 1) = P (k + 1) t :=
          P_eq_of_S_eq (by omega) (by omega) (by omega) (by omega) hdiff
        have hpar_k1 : j % 2 = (k + 1) % 2 :=
          same_parity_of_S_eq (by omega) (by omega) (by omega) (by omega) hdiff
        rcases eq_or_lt_of_le hjs2 with rfl | hjs3
        · -- s = j + 2 -> s - 1 = j + 1
          have hs1' : j + 2 - 1 = j + 1 := by omega
          rw [hs1'] at hPeq
          rcases eq_or_lt_of_le (show k + 1 ≤ t by omega) with hk1t | hk1t
          · -- k + 1 = t -> Family #3 (Even j, k = j * (j + 1) - 1, s = j + 2, t = j * (j + 1))
            rw [← hk1t, P_pair (by omega : 1 ≤ j), P_self] at hPeq
            have ht_eq : k + 1 = j * (j + 1) := by
              have hinv : ((j * (j + 1) : ℕ) : ℚ)⁻¹ = ((k + 1 : ℕ) : ℚ)⁻¹ := by
                simpa only [one_div] using hPeq
              have hq : ((j * (j + 1) : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) := inv_injective hinv
              exact_mod_cast hq.symm
            have hte : Even (k + 1) := by
              rw [ht_eq]
              rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
              · exact ⟨m * (j + 1), by nlinarith⟩
              · exact ⟨j * (m + 1), by nlinarith⟩
            have hje : Even j := Nat.even_iff.mpr (by have := Nat.even_iff.mp hte; omega)
            exact Or.inr ⟨hje, Or.inr ⟨by omega, rfl, by omega⟩⟩
          · -- k + 1 < t -> ruled out by pair_eq_tail_elim
            exact False.elim (pair_eq_tail_elim h1 hj2.1 (by omega) hk1t hPeq)
        · -- s >= j + 4 (since j % 2 = s % 2) -> j + 2 <= s - 1
          exact False.elim (disjoint_ge3_elim h1 h2 h3 hj2.1 (by omega) (by omega) (by omega) hPeq
            (fun _ => hpar_k1))
      · -- Subcase 2b: t < k -> S j (s - 1) = - S (t + 1) k
        have hsp1 := S_split (by omega : j ≤ s - 1) (by omega : s - 1 < k)
        have hsp2 := S_split hs2.2 hgt
        have hs1 : s - 1 + 1 = s := by omega
        rw [hs1] at hsp1
        have hdiff : S j (s - 1) = -S (t + 1) k := by linarith
        have hPeq : P j (s - 1) = P (t + 1) k :=
          P_eq_of_S_eq_neg (by omega) (by omega) (by omega) (by omega) hdiff
        have hpar_t1 : j % 2 ≠ (t + 1) % 2 :=
          opp_parity_of_S_eq_neg (by omega) (by omega) (by omega) (by omega) hdiff
        rcases eq_or_lt_of_le hjs2 with rfl | hjs3
        · -- s = j + 2 -> s - 1 = j + 1
          have hs1' : j + 2 - 1 = j + 1 := by omega
          rw [hs1'] at hPeq
          rcases eq_or_lt_of_le (show t + 1 ≤ k by omega) with ht1k | ht1k
          · -- t + 1 = k -> Family #1 (Odd j, 1 < j, k = j * (j + 1), s = j + 2, t = j * (j + 1) - 1)
            rw [← ht1k, P_pair (by omega : 1 ≤ j), P_self] at hPeq
            have hk_eq : t + 1 = j * (j + 1) := by
              have hinv : ((j * (j + 1) : ℕ) : ℚ)⁻¹ = ((t + 1 : ℕ) : ℚ)⁻¹ := by
                simpa only [one_div] using hPeq
              have hq : ((j * (j + 1) : ℕ) : ℚ) = ((t + 1 : ℕ) : ℚ) := inv_injective hinv
              exact_mod_cast hq.symm
            have hke : Even (t + 1) := by
              rw [hk_eq]
              rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
              · exact ⟨m * (j + 1), by nlinarith⟩
              · exact ⟨j * (m + 1), by nlinarith⟩
            have hjo : Odd j := Nat.odd_iff.mpr (by have := Nat.even_iff.mp hke; omega)
            exact Or.inl ⟨hjo, by omega, by omega, rfl, by omega⟩
          · -- t + 1 < k -> ruled out by pair_eq_tail_elim
            exact False.elim (pair_eq_tail_elim h1 hj2.1 (by omega) ht1k hPeq)
        · -- s >= j + 4 -> j + 2 <= s - 1 and Odd ((s - 1) - j)
          have hodd_left : Odd (s - 1 - j) := by
            refine Nat.odd_iff.mpr ?_
            omega
          exact False.elim (disjoint_ge3_elim h1 h2 h3 hj2.1 (by omega) (by omega) (by omega) hPeq
            (fun hev => absurd hev (Nat.not_even_iff_odd.mpr hodd_left)))
  refine ⟨hSeq, ?_, ?_⟩
  · intro hjo
    rcases hclass with ⟨_, h1', hk, hs, ht⟩ | ⟨hje, _⟩
    · exact ⟨h1', hk, hs, ht⟩
    · exact False.elim ((Nat.not_even_iff_odd.mpr hjo) hje)
  · intro hje
    rcases hclass with ⟨hjo, _⟩ | ⟨_, hdisj⟩
    · exact False.elim ((Nat.not_even_iff_odd.mpr hjo) hje)
    · exact hdisj

end OMA.R_oeis_a262136_R1_H1_R1
