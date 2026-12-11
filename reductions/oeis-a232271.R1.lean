import OMAStatements.S_oeis_a232271

/-!
A late update into the first 71 positions requires at least four earlier
positive updates into its own position. With exactly four, all four earlier
indices lie in a window of length 71 above half that position.
-/

namespace OMA.R_oeis_a232271_R1

open OMA.S_oeis_a232271 (st stepVal)
open scoped BigOperators

private def forward (n : ℕ) : Finset ℕ :=
  (Finset.range (n - 1)).filter fun i => ((i + 1 : ℕ) : ℤ) + stepVal (i + 1) = n

private def loss (n i : ℕ) : ℤ := (n : ℤ) - ((i + 1 : ℕ) : ℤ)

private def slack (n i : ℕ) : ℤ := 2 * ((i + 1 : ℕ) : ℤ) - (n : ℤ)

private def charge (n i : ℕ) : ℤ :=
  if ((i + 1 : ℕ) : ℤ) + stepVal (i + 1) = n then loss n i else 0

private theorem state_before {n k : ℕ} (hk : k < n) :
    st k n = (n : ℤ) - ∑ i ∈ Finset.range k, charge n i := by
  induction k with
  | zero => simp [st]
  | succ k ih =>
    have hv : st k (k + 1) = stepVal (k + 1) := by simp [stepVal]
    have hs := ih (by omega)
    rw [st, hv, Finset.sum_range_succ]
    by_cases ht : ((k + 1 : ℕ) : ℤ) + stepVal (k + 1) = n
    · have hpos : 0 < ((k + 1 : ℕ) : ℤ) + stepVal (k + 1) := by omega
      rw [if_pos hpos, ht, Int.toNat_natCast, Function.update_self, hs, charge, if_pos ht]
      unfold loss
      omega
    · rw [charge, if_neg ht, add_zero, ← hs]
      split_ifs with hpos
      · rw [Function.update_of_ne]
        intro he
        have hcast := Int.toNat_of_nonneg (le_of_lt hpos)
        omega
      · rfl

private theorem value_formula {n : ℕ} (hn : 0 < n) :
    stepVal n = (n : ℤ) - ∑ i ∈ forward n, loss n i := by
  rw [stepVal, state_before (by omega : n - 1 < n), forward, Finset.sum_filter]
  rfl

private theorem loss_nonneg {n i : ℕ} (hi : i ∈ forward n) : 0 ≤ loss n i := by
  have h := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  unfold loss
  omega

private theorem value_le {n : ℕ} (hn : 0 < n) : stepVal n ≤ n := by
  rw [value_formula hn]
  have h : 0 ≤ ∑ i ∈ forward n, loss n i := Finset.sum_nonneg fun _ hi => loss_nonneg hi
  omega

private theorem predecessor_half {n i : ℕ} (hi : i ∈ forward n) : 0 ≤ slack n i := by
  have ht := (Finset.mem_filter.mp hi).2
  have h := value_le (n := i + 1) (by omega)
  unfold slack
  omega

private theorem twice_loss_le {n : ℕ} :
    2 * (∑ i ∈ forward n, loss n i) ≤ ((forward n).card : ℤ) * n := by
  calc
    _ = ∑ i ∈ forward n, 2 * loss n i := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ forward n, (n : ℤ) := Finset.sum_le_sum fun i hi => by
      have h := predecessor_half hi
      unfold loss slack at *
      omega
    _ = _ := by simp [nsmul_eq_mul]

private theorem four_slack {n : ℕ} (h : (forward n).card = 4) :
    (∑ i ∈ forward n, slack n i) = 4 * (n : ℤ) - 2 * (∑ i ∈ forward n, loss n i) := by
  calc
    _ = ∑ i ∈ forward n, ((n : ℤ) - 2 * loss n i) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold slack loss
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [h, nsmul_eq_mul]

/-- A hit with exactly four predecessors must have a small total slack inside a short window. -/
def H1 : Prop := ∀ n : ℕ, 2 ^ 30 ≤ n → (forward n).card = 4 →
  (∀ i ∈ forward n, (n : ℤ) ≤ 2 * ((i + 1 : ℕ) : ℤ) ∧ 2 * ((i + 1 : ℕ) : ℤ) ≤ (n : ℤ) + 142) →
  ¬ (0 < ∑ i ∈ forward n, slack n i) ∨ 142 < ∑ i ∈ forward n, slack n i

/-- A hit with at least five predecessors requires a total loss in the last 71 integers below twice n. -/
def H2 : Prop := ∀ n : ℕ, 2 ^ 30 ≤ n → 5 ≤ (forward n).card →
  (∑ i ∈ forward n, loss n i) < 2 * (n : ℤ) - 71 ∨
  2 * (n : ℤ) ≤ ∑ i ∈ forward n, loss n i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232271.main := by
  intro h₁ h₂ n hn
  by_contra! hbad
  have hlarge : 142 < n := by omega
  have hv := value_formula (show 0 < n by omega)
  have hcard : 4 ≤ (forward n).card := by
    by_contra! hsmall
    have hc : (((forward n).card : ℤ)) ≤ 3 := by omega
    have hb := (twice_loss_le (n := n)).trans
      (Int.mul_le_mul_of_nonneg_right hc (by omega : (0 : ℤ) ≤ n))
    omega
  by_cases hfour : (forward n).card = 4
  · have hs := four_slack hfour
    have hu : (∑ i ∈ forward n, slack n i) ≤ 142 := by omega
    have hp : 0 < ∑ i ∈ forward n, slack n i := by omega
    have hwindow : ∀ i ∈ forward n,
        (n : ℤ) ≤ 2 * ((i + 1 : ℕ) : ℤ) ∧ 2 * ((i + 1 : ℕ) : ℤ) ≤ (n : ℤ) + 142 := by
      intro i hi
      have hlow := predecessor_half hi
      have hhigh := (Finset.single_le_sum (f := slack n) (fun _ hj => predecessor_half hj) hi).trans hu
      unfold slack at hlow hhigh
      omega
    rcases h₁ n hn hfour hwindow with h | h <;> omega
  · rcases h₂ n hn (by omega) with h | h <;> omega

end OMA.R_oeis_a232271_R1
