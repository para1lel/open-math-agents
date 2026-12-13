import OMAReductions.R_oeis_a262922_R1_H2_R1

-- Step oeis-a262922.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a262922.R1.H2.R1
-- Credit: @para1lel

theorem OMA.solution : OMA.R_oeis_a262922_R1_H2_R1.H1 := by
  intro R u T N d _ _ hT hper hdrift _ hreset hunique _
  obtain ⟨x, hp, hz, he⟩ := hreset
  -- Uniqueness in H1 is over natural indices. The same reset occurs one period later.
  apply (Nat.lt_add_of_pos_right hT : x < x + T).ne
  apply hunique x (x + T) hp hz he
  · rwa [hper]
  · rwa [Nat.add_right_comm x T 1, hper]
  · rw [hper, ← Nat.add_assoc N x T, hdrift, Nat.mul_add, he,
        Nat.add_right_comm (N + x) T 2, Nat.mul_add _ (N + x + 2) T, Nat.mul_comm T]

