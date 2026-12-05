import OMAReductions.R_oeis_a353709_R2

-- Reduction oeis-a353709.R2.H1.R1 of step oeis-a353709.R2.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a353709_R2_H1_R1

open Filter OMA.S_oeis_a353709

/-- Arbitrarily many bit positions can recurrently vanish together at two nearby indices. -/
def H1 : Prop := ∀ k : ℕ, ∃ s : Finset ℕ, s.card = k ∧ ∃ᶠ i in atTop,
  (∀ b ∈ s, (a i).testBit b = false) ∧
  ((∀ b ∈ s, (a (i+1)).testBit b = false) ∨ (∀ b ∈ s, (a (i+2)).testBit b = false))

/-- Recurrent joint avoidance persists when a tested bit is shifted down to an empty neighbor. -/
def H2 : Prop :=
  let G (s : Finset ℕ) := ∃ᶠ i in atTop, (∀ b ∈ s, (a i).testBit b = false) ∧
    ((∀ b ∈ s, (a (i+1)).testBit b = false) ∨ (∀ b ∈ s, (a (i+2)).testBit b = false))
  ∀ (s : Finset ℕ) (b : ℕ), b ∉ s → b+1 ∈ s → G s → G (insert b (s.erase (b+1)))

section

private theorem compress_range (G : Finset ℕ → Prop) (k : ℕ)
    (ex : ∃ s : Finset ℕ, s.card = k ∧ G s)
    (shift : ∀ (s : Finset ℕ) (b : ℕ), b ∉ s → b+1 ∈ s → G s → G (insert b (s.erase (b+1)))) :
    G (Finset.range k) := by
  classical
  let P (n : ℕ) := ∃ s : Finset ℕ, s.card = k ∧ G s ∧ s.sum id = n
  have existsP : ∃ n, P n := by obtain ⟨s,hs,hg⟩ := ex; exact ⟨_,s,hs,hg,rfl⟩
  obtain ⟨s,hcard,hG,hmin⟩ := Nat.find_spec existsP
  have down (b : ℕ) (hb : b+1 ∈ s) : b ∈ s := by
    by_contra absent
    let t := s.erase (b+1)
    have ht : b ∉ t := fun h => absent (Finset.mem_of_mem_erase h)
    have hc := Finset.card_erase_add_one hb
    have hsum := Finset.add_sum_erase s id hb
    have hsmall : (insert b t).sum id < Nat.find existsP := by
      rw [Finset.sum_insert ht, ← hmin]; change b + t.sum id < s.sum id
      change b+1 + t.sum id = s.sum id at hsum
      omega
    exact Nat.find_min existsP hsmall ⟨insert b t,by simpa only [Finset.card_insert_of_notMem ht] using hc.trans hcard,
      shift s b absent hb hG,rfl⟩
  have sub : s ⊆ Finset.range k := by
    intro b hb
    have lower : ∀ j ≤ b, j ∈ s := by
      intro j hj
      induction b, hj using Nat.le_induction with
      | base => exact hb
      | succ v _ ih => exact ih (down v hb)
    have le := Finset.card_le_card (show Finset.range (b+1) ⊆ s from
      fun j hj => lower j (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj))
    simpa only [Finset.mem_range, ← hcard, ← Nat.succ_le_iff, Finset.card_range] using le
  have eq := Finset.eq_of_subset_of_card_le sub (by simp [hcard])
  exact eq ▸ hG

private theorem dvd_of_clear {k x : ℕ} (h : ∀ b ∈ Finset.range k, x.testBit b = false) :
    2^k ∣ x := by
  apply Nat.dvd_of_mod_eq_zero
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k <;> simp_all [Nat.testBit_mod_two_pow]

end

theorem main : H1 → H2 → OMA.R_oeis_a353709_R2.H1 := by
  intro spread shift k
  exact (compress_range _ k (spread k) shift).mono fun i hi =>
    ⟨dvd_of_clear hi.1,hi.2.imp dvd_of_clear dvd_of_clear⟩

end OMA.R_oeis_a353709_R2_H1_R1
