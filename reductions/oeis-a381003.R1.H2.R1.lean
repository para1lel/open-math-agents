import OMAReductions.R_oeis_a381003_R1

-- Credit: @para1lel
namespace OMA.R_oeis_a381003_R1_H2_R1

/-- The bounded tree has a least infinite solution. Its finite prefixes are realized
by finite minimizers at arbitrarily large horizons. -/
def H1 : Prop :=
  let valid (a : ℕ → ℕ) := (∀ i, a i ≤ i^2) ∧ ∀ i, 0 < i → 0 < a i ∧ a i + a (i-a i) = a (i+a i)
  let feasible (w : List ℕ) := ∀ i < w.length, w.getD i 0 ≤ i^2 ∧ (0 < i → 0 < w.getD i 0 ∧
    (i+w.getD i 0 < w.length → w.getD i 0 + w.getD (i-w.getD i 0) 0 = w.getD (i+w.getD i 0) 0))
  ∃ a, valid a ∧ (∀ b, valid b → ∀ i, (∀ j < i, a j = b j) → a i ≤ b i) ∧
    ∀ n L : ℕ, ∃ w : List ℕ, max L n < w.length ∧ feasible w ∧ (∀ i ≤ n, w.getD i 0 = a i) ∧
      ∀ v : List ℕ, v.length = w.length → feasible v → ∀ i ≤ n,
        (∀ j < i, w.getD j 0 = v.getD j 0) → w.getD i 0 ≤ v.getD i 0

/-- Only indices outside the image of the earlier forward recurrence need an upper bound. -/
def H2 : Prop :=
  let valid (a : ℕ → ℕ) := (∀ i, a i ≤ i^2) ∧ ∀ i, 0 < i → 0 < a i ∧ a i + a (i-a i) = a (i+a i)
  ∀ a, valid a → (∀ b, valid b → ∀ i, (∀ j < i, a j = b j) → a i ≤ b i) →
    ∀ n : ℕ, 1 < n → (∀ j, 0 < j → j < n → j+a j ≠ n) → a n < n

theorem main : H1 → H2 → OMA.R_oeis_a381003_R1.H2 := by
  intro h1 h2
  obtain ⟨a,ha,hle,hwords⟩ := h1
  have small (n : ℕ) : 1 < n → a n < n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases free : ∀ j, 0 < j → j < n → j+a j ≠ n
      · exact h2 a ha hle n hn free
      push Not at free
      obtain ⟨j,hj,hjn,he⟩ := free
      have prev (i : ℕ) (hi : i<n) : a i ≤ i := by
        by_cases h : 1 < i
        · exact (ih i hi h).le
        have hb := ha.1 i
        interval_cases i <;> simpa using hb
      have hb := prev (j-a j) (by omega)
      have hp := prev j hjn
      have hr := (ha.2 j hj).2
      rw [he] at hr
      omega
  intro n hn L
  obtain ⟨w,hw,hf,he,hmin⟩ := hwords n L
  exact ⟨w,hw,hf,(he n le_rfl).trans_lt (small n hn),hmin⟩

end OMA.R_oeis_a381003_R1_H2_R1
