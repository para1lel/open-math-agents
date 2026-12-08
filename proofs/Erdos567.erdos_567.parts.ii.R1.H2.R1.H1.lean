import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1_H2_R1

-- Step Erdos567.erdos_567.parts.ii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos567.erdos_567.parts.ii.R1.H2.R1
-- Credit: @para1lel
-- H1 := ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ (n : ℕ), n ≤ 6 → ∀ (H : SimpleGraph (Fin n)),     (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →     ∀ C : SimpleGraph (Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card)),       (∃ a b : Fin 3 → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),         Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) ∨       (∃ g : Fin n → Fin (C₀ * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card),         Function.Injective g ∧ ∀ u v, H.Adj u v → ¬ C.Adj (g u) (g v))

private theorem extend_pairwise {V : Type*} [DecidableEq V] {r : V → V → Prop}
    (hsymm : ∀ ⦃x y⦄, r x y → r y x) {S A : Finset V} {v : V} (hv : v ∈ S)
    (hsub : A ⊆ S) (hpair : (A : Set V).Pairwise r) (hadj : ∀ w ∈ A, r v w) :
    insert v A ⊆ S ∧ ((insert v A : Finset V) : Set V).Pairwise r := by
  refine ⟨Finset.insert_subset hv hsub, ?_⟩
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hxA
  · rcases Finset.mem_insert.mp hy with rfl | hyA
    · exact (hxy rfl).elim
    · exact hadj y hyA
  · rcases Finset.mem_insert.mp hy with rfl | hyA
    · exact hsymm (hadj x hxA)
    · exact hpair hxA hyA hxy

private theorem finite_ramsey {V : Type*} (G : SimpleGraph V) (a b : ℕ)
    (S : Finset V) (hS : 2 ^ (a + b) ≤ S.card) :
    (∃ A : Finset V, A ⊆ S ∧ A.card = a ∧ (A : Set V).Pairwise G.Adj) ∨
    (∃ B : Finset V, B ⊆ S ∧ B.card = b ∧ (B : Set V).Pairwise (fun x y => ¬ G.Adj x y)) := by
  classical
  induction a generalizing b S with
  | zero => exact Or.inl ⟨∅, by simp, by simp, by simp⟩
  | succ a iha =>
    induction b generalizing S with
    | zero => exact Or.inr ⟨∅, by simp, by simp, by simp⟩
    | succ b ihb =>
      have hpos : 0 < 2 ^ (a.succ + b.succ) := by positivity
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (hpos.trans_le hS)
      let A := (S.erase v).filter (G.Adj v)
      let B := (S.erase v).filter (fun w => ¬ G.Adj v w)
      have hcards : A.card + B.card = S.card - 1 := by
        dsimp only [A, B]
        rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
      have hpow : 2 ^ (a.succ + b.succ) = 2 ^ (a + b.succ) * 2 := by
        rw [show a.succ + b.succ = (a + b.succ) + 1 by omega, pow_succ]
      rw [hpow] at hS
      by_cases hA : 2 ^ (a + b.succ) ≤ A.card
      · rcases iha b.succ A hA with ⟨U, hU, hc, hp⟩ | ⟨U, hU, hc, hp⟩
        · have hu : ∀ w ∈ U, w ∈ S.erase v ∧ G.Adj v w :=
            fun w hw => Finset.mem_filter.mp (hU hw)
          have hnot : v ∉ U := fun h => Finset.notMem_erase v S (hu v h).1
          have he := extend_pairwise (fun _ _ h => SimpleGraph.Adj.symm h) hv
            (fun w hw => Finset.mem_of_mem_erase (hu w hw).1) hp (fun w hw => (hu w hw).2)
          exact Or.inl ⟨insert v U, he.1, by simp [Finset.card_insert_of_notMem hnot, hc], he.2⟩
        · exact Or.inr ⟨U, hU.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hc, hp⟩
      · have hB : 2 ^ (a.succ + b) ≤ B.card := by
          rw [show a.succ + b = a + b.succ by omega]
          omega
        rcases ihb B hB with ⟨U, hU, hc, hp⟩ | ⟨U, hU, hc, hp⟩
        · exact Or.inl ⟨U, hU.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hc, hp⟩
        · have hu : ∀ w ∈ U, w ∈ S.erase v ∧ ¬ G.Adj v w :=
            fun w hw => Finset.mem_filter.mp (hU hw)
          have hnot : v ∉ U := fun h => Finset.notMem_erase v S (hu v h).1
          have hsymm : ∀ ⦃x y⦄, ¬ G.Adj x y → ¬ G.Adj y x := fun _ _ h h' => h h'.symm
          have he := extend_pairwise hsymm hv (fun w hw => Finset.mem_of_mem_erase (hu w hw).1)
            hp (fun w hw => (hu w hw).2)
          exact Or.inr ⟨insert v U, he.1, by simp [Finset.card_insert_of_notMem hnot, hc], he.2⟩

private theorem enumeration {V : Type*} {U : Finset V} (hc : U.card = 6) :
    ∃ g : Fin 6 → V, Function.Injective g ∧ ∀ i, g i ∈ U := by
  let e : U ≃ Fin 6 := Fintype.equivFinOfCardEq (by simpa using hc)
  exact ⟨fun i => (e.symm i).1, fun _ _ h => e.symm.injective (Subtype.ext h),
    fun i => (e.symm i).2⟩

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1.H1 := by
  classical
  refine ⟨4096, by decide, ?_⟩
  intro n hn H hH C
  by_cases hn0 : n = 0
  · subst n
    exact Or.inr ⟨Fin.elim0, fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩
  let E := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  change SimpleGraph (Fin (4096 * E.card)) at C
  have he : 1 ≤ E.card := by
    apply Finset.card_pos.mpr
    let v : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
    obtain ⟨w, hw⟩ := hH v
    rcases lt_or_gt_of_ne (H.ne_of_adj hw) with h | h
    · exact ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hw⟩⟩
    · exact ⟨(w, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hw.symm⟩⟩
  have hc : 2 ^ (6 + 6) ≤ (Finset.univ : Finset (Fin (4096 * E.card))).card := by
    simpa using Nat.mul_le_mul_left 4096 he
  rcases finite_ramsey C 6 6 Finset.univ hc with ⟨U, _, hU, hclique⟩ | ⟨U, _, hU, hind⟩
  · obtain ⟨g, hg, hmem⟩ := enumeration hU
    let a : Fin 3 → Fin 6 := fun i => ⟨i.val, by omega⟩
    let b : Fin 3 → Fin 6 := fun i => ⟨3 + i.val, by omega⟩
    have ha : Function.Injective a := fun i j h => Fin.ext (congrArg (fun k : Fin 6 => k.val) h)
    have hb : Function.Injective b := fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    have hab (i j : Fin 3) : a i ≠ b j := by
      intro h
      have hval : i.val = 3 + j.val := congrArg Fin.val h
      omega
    exact Or.inl ⟨g ∘ a, g ∘ b, hg.comp ha, hg.comp hb, fun i j h => hab i j (hg h),
      fun i j => hclique (hmem _) (hmem _) (fun h => hab i j (hg h))⟩
  · obtain ⟨g, hg, hmem⟩ := enumeration hU
    let f : Fin n → Fin 6 := Fin.castLE hn
    have hf : Function.Injective f := fun i j h => Fin.ext (congrArg (fun k : Fin 6 => k.val) h)
    exact Or.inr ⟨g ∘ f, hg.comp hf,
      fun u v h => hind (hmem _) (hmem _) (fun h' => H.ne_of_adj h (hf (hg h')))⟩

