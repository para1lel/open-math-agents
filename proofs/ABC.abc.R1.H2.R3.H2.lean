import OMAReductions.R_ABC_abc_R1_H2_R3

-- Step ABC.abc.R1.H2.R3.H2: hypothesis H2 of reduction ABC.abc.R1.H2.R3
-- Credit: @para1lel

/-- Three integral roots of sum zero cannot all be odd. -/
private lemma even_product {r s t : ℤ} (h : r + s + t = 0) : Even (r * s * t) := by
  rw [Int.even_mul, Int.even_mul]
  simp only [Int.even_iff]
  omega

theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R3.H2 := by
  intro ε _ _
  refine ⟨0, ?_⟩
  rintro X z Y _ _ ⟨v, hv⟩ _ _ _ h ⟨r, s, t, hs, _, hp⟩
  obtain ⟨u, hu⟩ := even_product hs
  rw [← hp, hu, hv] at h
  push_cast at h
  have : (2 : ℤ) ∣ 27 := by
    refine ⟨2 * (X : ℤ) ^ 3 - 2 * u ^ 2 - 54 * ((v : ℤ) ^ 2 + v), ?_⟩
    linarith only [h]
  norm_num at this

