import OMAStatements.S_oeis_a337536

-- Reduction oeis-a337536.R1: Nine-free numbers have prime successors and avoid pronic intervals.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a337536_R1

open OMA.S_oeis_a337536 (hasMaxDigit isTerm)

private theorem maxDigit_of_mod {n b : ℕ} (hb : 3 ≤ b) (hn : 0 < n)
    (hd : n % b = b - 1) : hasMaxDigit n b := by
  refine ⟨b - 1, ?_, rfl⟩
  rw [Nat.digits_of_two_le_of_pos (by omega : 2 ≤ b) hn, List.mem_cons]
  exact Or.inl hd.symm

private theorem maxDigit_of_div_pow {n b j : ℕ} (hb : 3 ≤ b)
    (hd : (n / b ^ j) % b = b - 1) : hasMaxDigit n b := by
  induction j generalizing n with
  | zero =>
      simp only [pow_zero, Nat.div_one] at hd
      have hn : 0 < n := by
        by_contra! h
        obtain rfl : n = 0 := by omega
        simp at hd
        omega
      exact maxDigit_of_mod hb hn hd
  | succ j ih =>
      have hn : 0 < n := by
        by_contra! h
        obtain rfl : n = 0 := by omega
        simp at hd
        omega
      have ht : ((n / b) / b ^ j) % b = b - 1 := by
        simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd
      obtain ⟨d, hm, he⟩ := ih ht
      refine ⟨d, ?_, he⟩
      rw [Nat.digits_of_two_le_of_pos (by omega : 2 ≤ b) hn, List.mem_cons]
      exact Or.inr hm

private theorem prime_succ {k : ℕ} (hk : 9 ≤ k) (ht : isTerm k) : (k + 1).Prime := by
  have hdiv (b : ℕ) (hb : 3 ≤ b) (hbk : b ≤ k) : ¬ b ∣ k + 1 := by
    intro hd
    have hz : (1 + k % b) % b = 0 := by
      rw [Nat.add_mod_mod, Nat.add_comm]
      exact Nat.mod_eq_zero_of_dvd hd
    have hm : k % b < b := Nat.mod_lt _ (by omega)
    have hlast : k % b = b - 1 := by
      by_contra h
      rw [Nat.mod_eq_of_lt (show 1 + k % b < b by omega)] at hz
      omega
    exact ht.2 b hb hbk (maxDigit_of_mod hb (by omega) hlast)
  refine Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩
  intro b hb hbk hd
  by_cases h : b = 2
  · subst b
    exact hdiv ((k + 1) / 2) (by omega) (by omega) (Nat.div_dvd_of_dvd hd)
  · exact hdiv b (by omega) (by omega) hd

private theorem below_pronic {k : ℕ} (hk : 9 ≤ k) (ht : isTerm k) :
    k < k.sqrt * (k.sqrt + 1) := by
  let s := k.sqrt
  have hs : 3 ≤ s := Nat.le_sqrt.mpr (by simpa using hk)
  have hsq : s * s ≤ k := Nat.sqrt_le k
  have hs2 : s + s ≤ s * s := by
    simpa only [Nat.two_mul] using Nat.mul_le_mul_right s (show 2 ≤ s by omega)
  have hssq : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
  by_contra! h
  have hd : k / (s + 1) = s := by
    apply Nat.le_antisymm
    · have := (Nat.div_lt_iff_lt_mul (show 0 < s + 1 by omega)).mpr hssq
      omega
    · exact (Nat.le_div_iff_mul_le (show 0 < s + 1 by omega)).mpr h
  have hm : (k / (s + 1) ^ 1) % (s + 1) = (s + 1) - 1 := by
    rw [pow_one, hd, Nat.mod_eq_of_lt (by omega : s < s + 1)]
    omega
  exact ht.2 (s + 1) (by omega) (by omega) (maxDigit_of_div_pow (j := 1) (by omega) hm)

/-- Boundedness of the residual candidates ending in ternary digit zero.
The quotient tests use nonunits positions in bases at most the square root. -/
def H1 : Prop := ∃ N : ℕ, ∀ k : ℕ, 9 ≤ k → k % 6 = 0 → (k + 1).Prime →
  (∀ d ∈ Nat.digits 3 (k / 3), d ≤ 1) → k < k.sqrt * (k.sqrt + 1) →
  (∀ b j : ℕ, 4 ≤ b → b ≤ k.sqrt → 1 ≤ j → (k / b ^ j) % b ≠ b - 1) → k ≤ N

/-- Boundedness of the residual candidates ending in ternary digit one. -/
def H2 : Prop := ∃ N : ℕ, ∀ k : ℕ, 9 ≤ k → k % 6 = 4 → (k + 1).Prime →
  (∀ d ∈ Nat.digits 3 (k / 3), d ≤ 1) → k < k.sqrt * (k.sqrt + 1) →
  (∀ b j : ℕ, 4 ≤ b → b ≤ k.sqrt → 1 ≤ j → (k / b ^ j) % b ≠ b - 1) → k ≤ N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337536.main := by
  rintro ⟨N₀, h₀⟩ ⟨N₁, h₁⟩
  refine ⟨max 8 (max N₀ N₁), ?_⟩
  intro k hk
  by_cases hsmall : k ≤ 8
  · exact hsmall.trans (le_max_left _ _)
  have hlarge : 9 ≤ k := by omega
  have hp := prime_succ hlarge hk
  have h2 : ¬ 2 ∣ k + 1 := (Nat.prime_def_lt'.mp hp).2 2 (by omega) (by omega)
  have h3 : ¬ 3 ∣ k + 1 := (Nat.prime_def_lt'.mp hp).2 3 (by omega) (by omega)
  have hternary : ∀ d ∈ Nat.digits 3 (k / 3), d ≤ 1 := by
    intro d hd
    have hlt := Nat.digits_lt_base (show 1 < 3 by decide) hd
    by_contra! h
    have he : d = 3 - 1 := by omega
    apply hk.2 3 (by omega) (by omega)
    refine ⟨d, ?_, he⟩
    rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 3) (by omega : 0 < k), List.mem_cons]
    exact Or.inr hd
  have hgap := below_pronic hlarge hk
  have hdigits (b j : ℕ) (hb : 4 ≤ b) (hbk : b ≤ k.sqrt) (_ : 1 ≤ j) :
      (k / b ^ j) % b ≠ b - 1 := fun he =>
    hk.2 b (by omega) (hbk.trans (Nat.sqrt_le_self k)) (maxDigit_of_div_pow (by omega) he)
  have hres : k % 6 = 0 ∨ k % 6 = 4 := by omega
  rcases hres with h | h
  · exact (h₀ k hlarge h hp hternary hgap hdigits).trans
      ((le_max_left N₀ N₁).trans (le_max_right 8 _))
  · exact (h₁ k hlarge h hp hternary hgap hdigits).trans
      ((le_max_right N₀ N₁).trans (le_max_right 8 _))

end OMA.R_oeis_a337536_R1
