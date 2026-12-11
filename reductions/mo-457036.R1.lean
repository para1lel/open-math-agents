import OMAStatements.S_mo_457036

-- Reduction mo-457036.R1 of Two other variants of Arhangel'skii's Problem
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_457036_R1

open OMA.S_mo_457036

private theorem linearlyLindelof_of_tail_accumulation (X : Type) [TopologicalSpace X]
    (accum : ∀ (ι : Type) [PartialOrder ι] [WellFoundedLT ι],
      (∀ i j : ι, i ≤ j ∨ j ≤ i) →
      (∀ s : Set ι, s.Countable → ∃ b : ι, ∀ i ∈ s, i ≤ b) →
      ∀ x : ι → X, ∃ y : X, ∀ U : Set X, IsOpen U → y ∈ U →
        ∀ i : ι, ∃ j : ι, i ≤ j ∧ x j ∈ U) : LinearlyLindelof X := by
  classical
  intro U hopen hcover hchain hleast
  by_contra hbad
  have total (i j : U) : i ≤ j ∨ j ≤ i := hchain.total i.property j.property
  have wf : WellFounded (fun i j : U => i < j) := by
    rw [WellFounded.wellFounded_iff_has_min]
    intro s hs
    obtain ⟨a, ha, hmin⟩ := hleast (Subtype.val '' s)
      (by rintro _ ⟨i, _, rfl⟩; exact i.property) (hs.image Subtype.val)
    obtain ⟨i, hi, rfl⟩ := ha
    refine ⟨i, hi, ?_⟩
    intro j hj hji
    exact (not_le_of_gt hji) (hmin j.val ⟨j, hj, rfl⟩)
  let : WellFoundedLT U := ⟨wf⟩
  have bounded (s : Set U) (hs : s.Countable) : ∃ b : U, ∀ i ∈ s, i ≤ b := by
    by_contra h
    push Not at h
    apply hbad
    refine ⟨Subtype.val '' s, ?_, hs.image Subtype.val, Set.eq_univ_of_forall ?_⟩
    · rintro _ ⟨i, _, rfl⟩
      exact i.property
    intro x
    obtain ⟨V, hV, hx⟩ := Set.mem_sUnion.mp (hcover.symm ▸ Set.mem_univ x)
    obtain ⟨i, hi, hiV⟩ := h ⟨V, hV⟩
    have hVi : V ⊆ i.val := (total ⟨V, hV⟩ i).resolve_right hiV
    exact Set.mem_sUnion.mpr ⟨i.val, ⟨i, hi, rfl⟩, hVi hx⟩
  have exists_outside (i : U) : ∃ x : X, x ∉ i.val := by
    by_contra! hall
    apply hbad
    exact ⟨{i.val}, Set.singleton_subset_iff.mpr i.property, Set.countable_singleton _,
      by simpa using (Set.eq_univ_of_forall hall : i.val = Set.univ)⟩
  choose x hx using exists_outside
  obtain ⟨y, hy⟩ := accum U total bounded x
  obtain ⟨V, hV, hyV⟩ := Set.mem_sUnion.mp (hcover.symm ▸ Set.mem_univ y)
  obtain ⟨j, hj, hxj⟩ := hy V (hopen V hV) hyV ⟨V, hV⟩
  exact hx j (hj hxj)

/-- Construct a large Hausdorff space with points Gδ in which all sequences
indexed by countably bounded well-orders of size at most the continuum
accumulate along their tails. -/
def H1 : Prop :=
  ∃ (X : Type) (t : TopologicalSpace X),
    @T2Space X t ∧ @PointsGδ X t ∧ Cardinal.continuum < Cardinal.mk X ∧
    ∀ (ι : Type) [PartialOrder ι] [WellFoundedLT ι],
      (∀ i j : ι, i ≤ j ∨ j ≤ i) → Cardinal.mk ι ≤ Cardinal.continuum →
      (∀ s : Set ι, s.Countable → ∃ b : ι, ∀ i ∈ s, i ≤ b) →
      ∀ x : ι → X, ∃ y : X, ∀ U : Set X, @IsOpen X t U → y ∈ U →
        ∀ i : ι, ∃ j : ι, i ≤ j ∧ x j ∈ U

/-- Preserve Hausdorff separation and points Gδ while weakening a topology
enough to guarantee tail accumulation for indices larger than the continuum.
The small-index accumulation property provides the starting topology. -/
def H2 : Prop :=
  ∀ (X : Type) (t : TopologicalSpace X),
    @T2Space X t → @PointsGδ X t → Cardinal.continuum < Cardinal.mk X →
    (∀ (ι : Type) [PartialOrder ι] [WellFoundedLT ι],
      (∀ i j : ι, i ≤ j ∨ j ≤ i) → Cardinal.mk ι ≤ Cardinal.continuum →
      (∀ s : Set ι, s.Countable → ∃ b : ι, ∀ i ∈ s, i ≤ b) →
      ∀ x : ι → X, ∃ y : X, ∀ U : Set X, @IsOpen X t U → y ∈ U →
        ∀ i : ι, ∃ j : ι, i ≤ j ∧ x j ∈ U) →
    ∃ t' : TopologicalSpace X, t ≤ t' ∧ @T2Space X t' ∧ @PointsGδ X t' ∧
      ∀ (ι : Type) [PartialOrder ι] [WellFoundedLT ι],
        (∀ i j : ι, i ≤ j ∨ j ≤ i) → Cardinal.continuum < Cardinal.mk ι →
        (∀ s : Set ι, s.Countable → ∃ b : ι, ∀ i ∈ s, i ≤ b) →
        ∀ x : ι → X, ∃ y : X, ∀ U : Set X, @IsOpen X t' U → y ∈ U →
          ∀ i : ι, ∃ j : ι, i ≤ j ∧ x j ∈ U

theorem main : H1 → H2 → type_of% @OMA.S_mo_457036.main := by
  rintro ⟨X, t, hT2, hGδ, hsize, small⟩ refineTopology
  obtain ⟨t', hcoarser, hT2', hGδ', large⟩ := refineTopology X t hT2 hGδ hsize small
  let : TopologicalSpace X := t'
  refine ⟨X, t', hT2', linearlyLindelof_of_tail_accumulation X ?_, hGδ', hsize⟩
  intro ι _ _ total bounded x
  rcases le_or_gt (Cardinal.mk ι) Cardinal.continuum with h | h
  · obtain ⟨y, hy⟩ := small ι total h bounded x
    exact ⟨y, fun U hU hyU i => hy U (hcoarser U hU) hyU i⟩
  · exact large ι total h bounded x

end OMA.R_mo_457036_R1
