import OMAStatements.S_oeis_a179234

-- Reduction oeis-a179234.R1 of A179234: a(n) is the smallest prime q such that, for the previous prime p and the following prime r, the fraction (r-q)/(q-p) has denominat
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a179234_R1

/-- A consecutive prime pattern with final gap two, in the classes without a modulo-three obstruction. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 3 ≠ 1 → ∃ p : ℕ, 3 < p ∧
    p.Prime ∧ (p + 2 * n).Prime ∧ (p + 2 * n + 2).Prime ∧
    (∀ t : ℕ, p < t → t < p + 2 * n → ¬t.Prime) ∧
    (∀ t : ℕ, p + 2 * n < t → t < p + 2 * n + 2 → ¬t.Prime)

/-- A consecutive prime pattern with final gap six, in the class where the final gap two is obstructed. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 3 = 1 → ∃ p : ℕ, 3 < p ∧
    p.Prime ∧ (p + 6 * n).Prime ∧ (p + 6 * n + 6).Prime ∧
    (∀ t : ℕ, p < t → t < p + 6 * n → ¬t.Prime) ∧
    (∀ t : ℕ, p + 6 * n < t → t < p + 6 * n + 6 → ¬t.Prime)

private theorem not_prime_of_three_dvd {p : ℕ} (hp : 3 < p) (hd : p % 3 = 0) :
    ¬p.Prime := by
  intro hprime
  exact (Nat.ne_of_lt hp) ((Nat.dvd_prime_two_le hprime (by decide : 2 ≤ 3)).mp
    (Nat.dvd_of_mod_eq_zero hd))

/-- The three offsets occupy all residue classes modulo three when `n ≡ 1 (mod 3)`. -/
theorem gap_two_obstruction {p n : ℕ} (hp : 3 < p) (hn : n % 3 = 1) :
    ¬(p.Prime ∧ (p + 2 * n).Prime ∧ (p + 2 * n + 2).Prime) := by
  rintro ⟨hleft, hmid, hright⟩
  have hm : (p + 2 * n) % 3 = (p % 3 + 2) % 3 := by
    rw [Nat.add_mod p (2 * n) 3, Nat.mul_mod 2 n 3, hn]
  have hr : (p + 2 * n + 2) % 3 = ((p % 3 + 2) % 3 + 2) % 3 := by
    rw [Nat.add_mod (p + 2 * n) 2 3, hm]
  rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
  · exact not_prime_of_three_dvd hp h hleft
  · exact not_prime_of_three_dvd (by omega) (by simpa [h] using hm) hmid
  · exact not_prime_of_three_dvd (by omega) (by simpa [h] using hr) hright

private theorem consecutive_indices {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hleft : ∀ t : ℕ, p < t → t < q → ¬t.Prime)
    (hright : ∀ t : ℕ, q < t → t < r → ¬t.Prime) :
    ∃ i : ℕ, 1 ≤ i ∧ Nat.nth Nat.Prime (i - 1) = p ∧ Nat.nth Nat.Prime i = q ∧
      Nat.nth Nat.Prime (i + 1) = r := by
  have hinf := Nat.infinite_setOf_prime
  have hmono := Nat.nth_strictMono hinf
  have adjacent (a b : ℕ) (hab : a < b)
      (h : ∀ t : ℕ, Nat.nth Nat.Prime a < t → t < Nat.nth Nat.Prime b → ¬t.Prime) :
      b = a + 1 := by
    by_contra hne
    have hlt : a + 1 < b := by omega
    exact h _ (hmono (by omega : a < a + 1)) (hmono hlt)
      (Nat.nth_mem_of_infinite hinf (a + 1))
  obtain ⟨a, _, rfl⟩ := Nat.exists_lt_card_nth_eq hp
  obtain ⟨b, _, rfl⟩ := Nat.exists_lt_card_nth_eq hq
  obtain ⟨c, _, rfl⟩ := Nat.exists_lt_card_nth_eq hr
  have hab := adjacent a b (hmono.lt_iff_lt.mp hpq) hleft
  have hbc := adjacent b c (hmono.lt_iff_lt.mp hqr) hright
  refine ⟨b, by omega, ?_, rfl, ?_⟩
  · rw [show b - 1 = a by omega]
  · rw [← hbc]

private theorem den_scaled_gaps {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    (((d : ℕ) : ℚ) / ((d * n : ℕ) : ℚ)).den = n := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hratio : (d : ℚ) / ((d * n : ℕ) : ℚ) = (1 : ℚ) / (n : ℚ) := by
    push_cast
    field_simp
  rw [hratio]
  have hden := Rat.den_div_eq_of_coprime (a := 1) (b := (n : ℤ))
    (by exact_mod_cast hn) (by simp)
  exact_mod_cast hden

private theorem witness_of_pattern {p n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (h : p.Prime ∧ (p + d * n).Prime ∧ (p + d * n + d).Prime ∧
      (∀ t : ℕ, p < t → t < p + d * n → ¬t.Prime) ∧
      (∀ t : ℕ, p + d * n < t → t < p + d * n + d → ¬t.Prime)) :
    ∃ i : ℕ, 1 ≤ i ∧
      (((Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i : ℕ) : ℚ) /
        ((Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1) : ℕ) : ℚ)).den = n := by
  obtain ⟨hp, hq, hr, hl, hu⟩ := h
  have hdn : 0 < d * n := Nat.mul_pos hd hn
  obtain ⟨i, hi, hprev, hmid, hnext⟩ :=
    consecutive_indices hp hq hr (by omega) (by omega) hl hu
  refine ⟨i, hi, ?_⟩
  simpa [hprev, hmid, hnext] using den_scaled_gaps hd hn

private theorem nth_prime_at {p i : ℕ} (hp : p.Prime) (hi : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := hi ▸ Nat.nth_count hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179234.main := by
  intro h1 h2 n hn
  by_cases hlarge : 4 ≤ n
  · by_cases hclass : n % 3 = 1
    · obtain ⟨p, _, hp⟩ := h2 n hlarge hclass
      exact witness_of_pattern (by omega) (by decide) hp
    · obtain ⟨p, _, hp⟩ := h1 n hlarge hclass
      exact witness_of_pattern (by omega) (by decide) hp
  · interval_cases n
    · refine ⟨1, by decide, ?_⟩
      norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
    · have h13 : Nat.nth Nat.Prime 5 = 13 := nth_prime_at (by decide) (by decide)
      refine ⟨4, by decide, ?_⟩
      norm_num [Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven, h13]
    · have h23 : Nat.nth Nat.Prime 8 = 23 := nth_prime_at (by decide) (by decide)
      have h29 : Nat.nth Nat.Prime 9 = 29 := nth_prime_at (by decide) (by decide)
      have h31 : Nat.nth Nat.Prime 10 = 31 := nth_prime_at (by decide) (by decide)
      refine ⟨9, by decide, ?_⟩
      norm_num [h23, h29, h31]

end OMA.R_oeis_a179234_R1
