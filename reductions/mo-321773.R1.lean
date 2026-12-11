import OMAStatements.S_mo_321773

-- Credit: @para1lel

namespace OMA.R_mo_321773_R1

open OMA.S_mo_321773

private theorem first_row_iterate (n j : ℕ) (hn : 2 ≤ n)
    (hAdvance : ∀ x, 2 ≤ x → x < n → x < op n x 2 ∧ op n x 2 ≤ n) :
    op n 1 (j + 1) = (fun x => op n x 2)^[j] 2 := by
  let m := n - 2
  have hm : n = m + 2 := by dsimp [m]; omega
  have hFinal (x y : ℕ) (hx : 0 < x) : op n x y = rows n (m + 1) x y := by
    unfold op
    rw [congrArg (fun k => rows n k x y) (show n = (m + 1) + 1 by omega), rows.eq_2]
    have h : n - ((m + 1) + 1) < x := by omega
    simpa only [if_pos h]
  have hAbove (x : ℕ) (hx : 2 ≤ x) : op n x 2 = rows n m x 2 := by
    rw [hFinal _ _ (by omega), rows.eq_2]
    have h : n - (m + 1) < x := by omega
    simpa only [if_pos h]
  have hTop (k : ℕ) : rows n k n 2 = 2 := by
    induction k with
    | zero => simp [rows]
    | succ k ih =>
      rw [rows.eq_2]
      simpa only [if_pos (show n - (k + 1) < n by omega)] using ih
  have hAt : op n 1 (j + 1) =
      Nat.rec (motive := fun _ => ℕ) 2 (fun _ acc => rows n m acc 2) j := by
    rw [hFinal _ _ (by decide), rows.eq_2]
    have h : n - (m + 1) = 1 := by omega
    simp [h]
  rw [hAt]
  have hOrbit (i : ℕ) :
      let x := (fun x => op n x 2)^[i] 2
      (Nat.rec (motive := fun _ => ℕ) 2 (fun _ acc => rows n m acc 2) i = x) ∧
        2 ≤ x ∧ x ≤ n := by
    induction i with
    | zero => exact ⟨rfl, le_rfl, hn⟩
    | succ i ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      obtain ⟨hEq, hlo, hhi⟩ := ih
      refine ⟨?_, ?_⟩
      · change rows n m (Nat.rec (motive := fun _ => ℕ) 2
          (fun _ acc => rows n m acc 2) i) 2 = _
        rw [hEq, ← hAbove _ hlo]
      · by_cases ht : ((fun x => op n x 2)^[i] 2) = n
        · rw [ht, hAbove n hn, hTop]
          exact ⟨le_rfl, hn⟩
        · obtain ⟨hr, hb⟩ := hAdvance _ hlo (lt_of_le_of_ne hhi ht)
          exact ⟨hlo.trans hr.le, hb⟩
  exact (hOrbit j).1

/-- The second column strictly advances every row from 2 up to the last row. -/
def H1 : Prop :=
  ∀ n x : ℕ, 2 ≤ x → x < n → x < op n x 2 ∧ op n x 2 ≤ n

/-- In each valuation class, some finite second-column orbit beginning at 2
visits arbitrarily many entries strictly below the top. -/
def H2 : Prop :=
  ∀ N B : ℕ, ∃ (k : ℕ) (a : ℕ → ℕ),
    let n := 2 ^ N * (2 * k + 1)
    2 ≤ n ∧ a 0 = 2 ∧ (∀ j < B, a (j + 1) = op n (a j) 2) ∧
    ∀ j < B, a j < n

theorem main : H1 → H2 → type_of% @OMA.S_mo_321773.main := by
  intro hAdvance hLong N B
  obtain ⟨k, a, hn, ha, hStep, hBelow⟩ := hLong N B
  let n := 2 ^ N * (2 * k + 1)
  let f : ℕ → ℕ := fun x => op n x 2
  let u : ℕ → ℕ := fun j => f^[j] 2
  have hu (j : ℕ) : u (j + 1) = f (u j) := Function.iterate_succ_apply' f j 2
  have hEval (j : ℕ) : op n 1 (j + 1) = u j := first_row_iterate n j hn (hAdvance n)
  have hVisit : ∃ j : ℕ, u j = n := by
    by_contra h
    push Not at h
    have hBounds : ∀ j : ℕ, j + 2 ≤ u j ∧ u j ≤ n := by
      intro j
      induction j with
      | zero => exact ⟨le_rfl, hn⟩
      | succ j ih =>
        obtain ⟨hLower, hUpper⟩ := ih
        have hLt : u j < n := lt_of_le_of_ne hUpper (h j)
        have h2 : 2 ≤ u j := by omega
        obtain ⟨hRise, hCeiling⟩ := hAdvance n (u j) h2 hLt
        rw [hu]
        change u j < f (u j) at hRise
        exact ⟨by omega, hCeiling⟩
    have := hBounds n
    omega
  have hSet : {p : ℕ | 1 ≤ p ∧ op n 1 p = n}.Nonempty := by
    obtain ⟨j, hj⟩ := hVisit
    refine ⟨j + 1, by omega, ?_⟩
    rw [hEval j]
    exact hj
  have hTrack : ∀ j ≤ B, a j = u j := by
    intro j
    induction j with
    | zero => exact fun _ => ha
    | succ j ih =>
      intro hj
      rw [hStep j (by omega), hu]
      exact congrArg f (ih (by omega))
  refine ⟨k, ?_⟩
  change B < sInf {p : ℕ | 1 ≤ p ∧ op n 1 p = n}
  have hMin := Nat.sInf_mem hSet
  by_contra! hSmall
  let p := sInf {p : ℕ | 1 ≤ p ∧ op n 1 p = n}
  change 1 ≤ p ∧ op n 1 p = n at hMin
  change p ≤ B at hSmall
  obtain ⟨hp, hHit⟩ := hMin
  have hEq : p = (p - 1) + 1 := by omega
  have hOut := hBelow (p - 1) (by omega)
  rw [hTrack (p - 1) (by omega)] at hOut
  rw [hEq, hEval (p - 1)] at hHit
  exact (ne_of_lt hOut) hHit

end OMA.R_mo_321773_R1
