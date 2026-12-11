import OMAStatements.S_oeis_a238733

-- A238733: prime witnesses in bands indexed by triangular numbers.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a238733_R1


private theorem nearPrime_of_le_four_mul {m n : ℕ} (hm : 2 < m) (hn : 2 < n)
    (h : n ≤ 4 * m) : ∃ p : ℕ, p.Prime ∧ p < n ∧ n - p < 2 * m := by
  obtain ⟨p, hp, hpl, hpu⟩ := Nat.exists_prime_lt_and_le_two_mul ((n - 1) / 2) (by omega)
  refine ⟨p, hp, by omega, ?_⟩
  have hne : p ≠ 2 * m := by
    intro heq
    have hd : 2 ∣ p := ⟨m, heq⟩
    have := (Nat.dvd_prime hp).1 hd
    omega
  omega

private theorem fromNearPrime {m n p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hpn : p < n) (hd : n - p < 2 * m) :
    ∃ p q : ℕ, p.Prime ∧ p < n ∧ q.Prime ∧ Odd q ∧
      (n - p) / m = (q - 1) * (q - 3) / 8 := by
  have hq : (n - p) / m < 2 := (Nat.div_lt_iff_lt_mul hm).2 hd
  interval_cases hdigit : (n - p) / m
  · exact ⟨p, 3, hp, hpn, by decide, by decide, hdigit⟩
  · exact ⟨p, 5, hp, hpn, by decide, by decide, hdigit⟩

private theorem fromTriangularBand {m n r p : ℕ} (hm : 0 < m) (hr : 2 ≤ r)
    (hq : (2 * r + 3).Prime) (hp : p.Prime) (hlo : p + m * (r * (r + 1) / 2) ≤ n)
    (hhi : n < p + m * (r * (r + 1) / 2 + 1)) :
    ∃ p q : ℕ, p.Prime ∧ p < n ∧ q.Prime ∧ Odd q ∧
      (n - p) / m = (q - 1) * (q - 3) / 8 := by
  let t := r * (r + 1) / 2
  change p + m * t ≤ n at hlo
  change n < p + m * (t + 1) at hhi
  have ht : 0 < t := by
    have hmul := Nat.mul_le_mul hr (show 3 ≤ r + 1 by omega)
    dsimp [t]
    omega
  have hpband : 0 < m * t := Nat.mul_pos hm ht
  refine ⟨p, 2 * r + 3, hp, by omega, hq, ⟨r + 1, by omega⟩, ?_⟩
  have hl : t ≤ (n - p) / m := (Nat.le_div_iff_mul_le hm).2 (by
    rw [Nat.mul_comm]
    omega)
  have hu : (n - p) / m < t + 1 := (Nat.div_lt_iff_lt_mul hm).2 (by
    rw [Nat.mul_comm]
    omega)
  have hdiv : (n - p) / m = t := by omega
  calc
    (n - p) / m = t := hdiv
    _ = (4 * (r * (r + 1))) / (4 * 2) := by
      unfold t
      rw [Nat.mul_div_mul_left _ _ (by decide : 0 < 4)]
    _ = ((2 * r + 3) - 1) * ((2 * r + 3) - 3) / 8 := by
      rw [show 2 * r + 3 - 1 = 2 * (r + 1) by omega,
        show 2 * r + 3 - 3 = 2 * r by omega]
      congr 1
      ring

/-- If the first two bands are empty, a width-three band has one of these three offsets. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 < n → (∀ p : ℕ, p.Prime → p < n → 6 ≤ n - p) →
    ∃ r p : ℕ, 2 ≤ r ∧ (2 * r + 3).Prime ∧ p.Prime ∧
      let t := r * (r + 1) / 2
      n = p + 3 * t ∨ n = p + 3 * t + 1 ∨ n = p + 3 * t + 2

/-- For greater widths, find a prime in a triangular band when both near bands are empty. -/
def H2 : Prop :=
  ∀ m n : ℕ, 4 ≤ m → 4 * m < n → (∀ p : ℕ, p.Prime → p < n → 2 * m ≤ n - p) →
    ∃ r p : ℕ, 2 ≤ r ∧ (2 * r + 3).Prime ∧ p.Prime ∧
      let t := r * (r + 1) / 2
      p + m * t ≤ n ∧ n < p + m * (t + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238733.main := by
  intro h1 h2 m n hm hn
  by_cases hclose : ∃ p : ℕ, p.Prime ∧ p < n ∧ n - p < 2 * m
  · obtain ⟨p, hp, hpn, hd⟩ := hclose
    exact fromNearPrime (by omega) hp hpn hd
  have hfar : ∀ p : ℕ, p.Prime → p < n → 2 * m ≤ n - p := by
    intro p hp hpn
    exact le_of_not_gt (fun hd => hclose ⟨p, hp, hpn, hd⟩)
  have hlarge : 4 * m < n := lt_of_not_ge (fun h => hclose (nearPrime_of_le_four_mul hm hn h))
  by_cases hthree : m = 3
  · subst m
    obtain ⟨r, p, hr, hq, hp, hn0 | hn1 | hn2⟩ := h1 n (by omega) hfar
    all_goals
      apply fromTriangularBand (m := 3) (r := r) (p := p) (by decide) hr hq hp
      · omega
      · rw [Nat.mul_add]
        omega
  · obtain ⟨r, p, hr, hq, hp, hlo, hhi⟩ := h2 m n (by omega) hlarge hfar
    exact fromTriangularBand (by omega) hr hq hp hlo hhi

end OMA.R_oeis_a238733_R1
