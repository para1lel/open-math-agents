import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R4

/-! A small underpick reduces the two-hole clause to bounded deficits and exactly three holes. -/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H1_R2

open CatchUp

/-- The small-deficit cases that cannot be sent directly to an admissible successor. -/
def H1 : Prop :=
  ∀ (N : ℕ), 4 ≤ N → Even (N * (N + 1) / 2) →
    ∀ (S : Finset ℕ) (d : ℕ), S ⊆ Finset.Icc 1 N → (Finset.Icc 1 N \ S).card ≤ 2 →
      d ≤ N → Even (S.sum id + d) → 7 ≤ d →
      (d ≤ 8 ∨ ((Finset.Icc 1 N \ S).card = 2 ∧
        (d = 9 ∨ (d = 10 ∧ 1 ∉ S) ∨ (d = 11 ∧ 1 ∉ S ∧ 2 ∉ S)))) →
      valueAux S 0 d false ≠ Outcome.loss

/-- Nonloss on a board with exactly three holes. -/
def H2 : Prop :=
  ∀ (N : ℕ), 4 ≤ N → Even (N * (N + 1) / 2) →
    ∀ (S : Finset ℕ) (d : ℕ), S ⊆ Finset.Icc 1 N → (Finset.Icc 1 N \ S).card = 3 →
      d ≤ N → Even (S.sum id + d) → 9 ≤ d → valueAux S 0 d false ≠ Outcome.loss

private theorem exists_pick {S : Finset ℕ} {N k : ℕ} (hk : k ≤ N)
    (hc : (Finset.Icc 1 N \ S).card < k) : ∃ x ∈ S, 1 ≤ x ∧ x ≤ k := by
  by_contra h
  have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 N \ S := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hu.trans hk⟩,
      fun hxS => h ⟨x, hxS, hl, hu⟩⟩
  have hcard := Finset.card_le_card hsub
  simpa using (not_le_of_gt hc) (by simpa using hcard)

private theorem erase_facts {S : Finset ℕ} {N d x : ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hx : x ∈ S) (hxd : x ≤ d) (hp : Even (S.sum id + d)) :
    S.erase x ⊆ Finset.Icc 1 N ∧
    (Finset.Icc 1 N \ S.erase x).card = (Finset.Icc 1 N \ S).card + 1 ∧
    Even ((S.erase x).sum id + (d - x)) := by
  refine ⟨(Finset.erase_subset x S).trans hS, ?_, ?_⟩
  · rw [Finset.sdiff_erase (hS hx), Finset.card_insert_of_notMem]
    simp [hx]
  · have hsum := Finset.add_sum_erase S id hx
    change x + (S.erase x).sum id = S.sum id at hsum
    obtain ⟨k, hk⟩ := hp
    exact ⟨k - x, by omega⟩

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4.H1 := by
  intro hsmall hthree N hN ht
  have two (d : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
      (hh : (Finset.Icc 1 N \ S).card ≤ 2) (hdN : d ≤ N) (hp : Even (S.sum id + d))
      (hd : 7 ≤ d) : valueAux S 0 d false ≠ Outcome.loss := by
    induction d using Nat.strong_induction_on generalizing S with
    | h d ih =>
      by_cases hlow : d ≤ 8
      · exact hsmall N hN ht S d hS hh hdN hp hd (Or.inl hlow)
      by_cases hhole : (Finset.Icc 1 N \ S).card = 2
      · by_cases hexception : d = 9 ∨ (d = 10 ∧ 1 ∉ S) ∨ (d = 11 ∧ 1 ∉ S ∧ 2 ∉ S)
        · exact hsmall N hN ht S d hS hh hdN hp hd (Or.inr ⟨hhole, hexception⟩)
        have hx : ∃ x ∈ S, 1 ≤ x ∧ x + 9 ≤ d := by
          by_cases hlarge : 12 ≤ d
          · obtain ⟨x, hmem, hpos, hle⟩ := exists_pick (S := S) (N := N) (k := 3) (by omega) (by omega)
            exact ⟨x, hmem, hpos, by omega⟩
          have hnot9 : d ≠ 9 := fun h => hexception (Or.inl h)
          by_cases h1 : 1 ∈ S
          · exact ⟨1, h1, by decide, by omega⟩
          have hnot10 : d ≠ 10 := fun h => hexception (Or.inr (Or.inl ⟨h, h1⟩))
          have h11 : d = 11 := by omega
          have h2 : 2 ∈ S := by
            by_contra h2
            exact hexception (Or.inr (Or.inr ⟨h11, h1, h2⟩))
          exact ⟨2, h2, by decide, by omega⟩
        obtain ⟨x, hmem, hpos, hbound⟩ := hx
        obtain ⟨hs, hc, he⟩ := erase_facts hS hmem (by omega) hp
        exact fun hl => hthree N hN ht _ _ hs (by omega) (by omega) he (by omega)
          (OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4.loss_underpick hl hmem (by omega))
      · obtain ⟨x, hmem, hpos, hle⟩ := exists_pick (S := S) (N := N) (k := 2) (by omega) (by omega)
        obtain ⟨hs, hc, he⟩ := erase_facts hS hmem (by omega) hp
        exact fun hl => ih (d - x) (by omega) _ hs (by omega) (by omega) he (by omega)
          (OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4.loss_underpick hl hmem (by omega))
  refine ⟨fun S d hS hh hdN hp hd => two d S hS hh hdN hp hd, ?_⟩
  intro S d hS hh hdN hp hd
  by_cases h : (Finset.Icc 1 N \ S).card = 3
  · exact hthree N hN ht S d hS h hdN hp hd
  · exact two d S hS (by omega) hdN hp (by omega)

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H1_R2
