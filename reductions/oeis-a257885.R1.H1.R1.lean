import OMAReductions.R_oeis_a257885_R1

-- Reduction oeis-a257885.R1.H1.R1 of step oeis-a257885.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a257885_R1_H1_R1

open OMA.S_oeis_a257885

-- Every magnitude is attained by a signed step. The seed difference counts at index zero.
def H1 : Prop := ∀ a d t : ℤ, 0 ≤ a → 0 ≤ d → 0 < t →
  ∃ i, y a d i = t ∨ y a d i = -t

-- Every descending step has an ascending step of the same magnitude somewhere in the walk.
def H2 : Prop := ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∀ i : ℕ, y a d i < 0 →
  ∃ j, y a d j = -y a d i

theorem main : H1 → H2 → OMA.R_oeis_a257885_R1.H1 := by
  intro magnitude reverse a d t ha hd ht
  obtain ⟨i, h | h⟩ := magnitude a d t ha hd ht
  · exact ⟨i, h⟩
  · obtain ⟨j, hj⟩ := reverse a d ha hd i (by omega)
    exact ⟨j, by omega⟩

end OMA.R_oeis_a257885_R1_H1_R1
