import OMAStatements.S_mo_374167

-- Reduction mo-374167.R1 of Existence of a strong antichain
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_374167_R1

open Cardinal OMA.S_mo_374167

private theorem almost_trans {a b c : Set ℕ} (hab : AlmostSubset a b)
    (hbc : AlmostSubset b c) : AlmostSubset a c := by
  apply (hab.union hbc).subset
  intro x hx
  by_cases h : x ∈ b
  · exact Or.inr ⟨h, hx.2⟩
  · exact Or.inl ⟨hx.1, h⟩

/-- Simultaneously split the designated side of two families indexed by a
set of cardinality below the continuum. -/
def H1 : Prop :=
  ∀ (I : Type) (F G : I → Set ℕ), #I < 𝔠 →
    (∀ i, (F i).Infinite ∧ (G i).Infinite) →
    ∃ s : Set ℕ, ∀ i, (F i ∩ s).Infinite ∧ (G i \ s).Infinite

/-- Enumerate all ordered pairs of sets of naturals in a well-order with
each proper initial segment smaller than the continuum. -/
def H2 : Prop :=
  ∃ (I : Type) (r : I → I → Prop) (e : I → Set ℕ × Set ℕ),
    WellFounded r ∧ (∀ i j, r i j ∨ i = j ∨ r j i) ∧ Function.Surjective e ∧
      ∀ i, Cardinal.mk {j : I // r j i} < 𝔠

theorem main : H1 → H2 → type_of% @OMA.S_mo_374167.main := by
  classical
  intro hSplit hIndex
  obtain ⟨I, r, e, hw, hOrder, hSurj, hSmall⟩ := hIndex
  let eligible (i : I) (prior : ∀ j, r j i → Option (Set ℕ)) (a : Set ℕ) : Prop :=
    IsMiddle a ∧ Comparable a (e i).1 ∧ Comparable a (e i).2 ∧
      ∀ j (hj : r j i) b, prior j hj = some b → ¬ AlmostSubset a b ∧ ¬ AlmostSubset b a
  let step (i : I) (prior : ∀ j, r j i → Option (Set ℕ)) : Option (Set ℕ) :=
    if h : ∃ a, eligible i prior a then some h.choose else none
  let f : I → Option (Set ℕ) := hw.fix step
  have hf (i : I) : f i = step i (fun j _ => f j) := hw.fix_eq step i
  have spec (i : I) (a : Set ℕ) (ha : f i = some a) :
      eligible i (fun j _ => f j) a := by
    rw [hf i] at ha
    by_cases h : ∃ b, eligible i (fun j _ => f j) b
    · have he : h.choose = a := Option.some.inj (by simpa only [step, dif_pos h] using ha)
      exact he ▸ h.choose_spec
    · simp [step, h] at ha
  refine ⟨{a | ∃ i, f i = some a}, ?_, ?_, ?_⟩
  · rintro a ⟨i, hi⟩
    exact (spec i a hi).1
  · rintro a ⟨i, hi⟩ b ⟨j, hj⟩ hab
    rcases hOrder i j with hij | rfl | hji
    · exact ((spec j b hj).2.2.2 i hij a hi).2
    · exact (hab (Option.some.inj (hi.symm.trans hj))).elim
    · exact ((spec i a hi).2.2.2 j hji b hj).1
  · intro p q hp hq hpq
    obtain ⟨i, hi⟩ := hSurj (p, q)
    have hip : (e i).1 = p := congrArg Prod.fst hi
    have hiq : (e i).2 = q := congrArg Prod.snd hi
    by_cases hOld : ∃ (j : I) (_ : r j i) (b : Set ℕ),
        f j = some b ∧ Comparable b p ∧ Comparable b q
    · obtain ⟨j, _, b, hj, hb⟩ := hOld
      exact ⟨b, ⟨j, hj⟩, hb⟩
    · let F (j : {j : I // r j i}) : Set ℕ := (f j.1).elim Set.univ (fun b => q \ b)
      let G (j : {j : I // r j i}) : Set ℕ := (f j.1).elim Set.univ (fun b => b \ p)
      have hInf (j : {j : I // r j i}) : (F j).Infinite ∧ (G j).Infinite := by
        cases h : f j.1 with
        | none => simp [F, G, h, Set.infinite_univ]
        | some b =>
          simp only [F, G, h, Option.elim_some]
          constructor
          · intro hqb
            exact hOld ⟨j.1, j.2, b, h, Or.inr (almost_trans hpq hqb), Or.inr hqb⟩
          · intro hbp
            exact hOld ⟨j.1, j.2, b, h, Or.inl hbp, Or.inl (almost_trans hbp hpq)⟩
      obtain ⟨s, hs⟩ := hSplit _ F G (hSmall i) hInf
      let a := p ∪ (q ∩ s)
      have haq : AlmostSubset a q := by
        apply hpq.subset
        rintro x ⟨hx | hx, hnq⟩
        · exact ⟨hx, hnq⟩
        · exact (hnq hx.1).elim
      have hMid : IsMiddle a := by
        refine ⟨hp.1.mono (fun _ hx => Or.inl hx), ?_⟩
        have hOutside : (qᶜ \ p).Infinite := by
          exact (hq.2.sdiff hpq).mono fun x hx => ⟨hx.1, fun hp' => hx.2 ⟨hp', hx.1⟩⟩
        apply hOutside.mono
        rintro x ⟨hxq, hxp⟩ (hxp' | hxqs)
        · exact hxp hxp'
        · exact hxq hxqs.1
      have hNew : ∃ b, eligible i (fun j _ => f j) b := by
        refine ⟨a, hMid, ?_, ?_, ?_⟩
        · rw [hip]
          exact Or.inr (by
            rw [AlmostSubset, Set.sdiff_eq_empty.mpr (show p ⊆ a from Set.subset_union_left)]
            exact Set.finite_empty)
        · rw [hiq]
          exact Or.inl haq
        · intro j hj b heq
          have hparts := hs ⟨j, hj⟩
          simp only [F, G, heq, Option.elim_some] at hparts
          constructor
          · apply hparts.1.mono
            rintro x ⟨⟨hxq, hxb⟩, hxs⟩
            exact ⟨Or.inr ⟨hxq, hxs⟩, hxb⟩
          · apply hparts.2.mono
            rintro x ⟨⟨hxb, hxp⟩, hxs⟩
            exact ⟨hxb, (fun hx => hx.elim hxp fun h => hxs h.2)⟩
      have hChosen : f i = some hNew.choose := by simp only [hf i, step, dif_pos hNew]
      have hSpec := (spec i hNew.choose hChosen).2
      exact ⟨hNew.choose, ⟨i, hChosen⟩, hip ▸ hSpec.1, hiq ▸ hSpec.2.1⟩

end OMA.R_mo_374167_R1
