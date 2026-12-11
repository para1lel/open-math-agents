import OMAStatements.S_mo_248266

-- Credit: @para1lel

namespace OMA.R_mo_248266_R1

open Set Filter MeasureTheory Topology OMA.S_mo_248266

private theorem countableEssentialCover {ι : Type} (V : ι → Set ℝ)
    (hV : ∀ i, NullMeasurableSet (V i) volume) :
    ∃ K : Set ι, K.Countable ∧ ∀ i, V i ≤ᵐ[volume] ⋃ j ∈ K, V j := by
  classical
  let W (i : ι) := toMeasurable volume (V i)
  obtain ⟨C, hC, hCount, hAE⟩ := Measure.exists_ae_subset_biUnion_countable volume
    (C := range W) (by rintro _ ⟨i, rfl⟩; exact measurableSet_toMeasurable _ _)
  have hIndex (s : C) : ∃ i, W i = s.val := hC s.property
  choose f hf using hIndex
  let _ : Countable C := hCount.to_subtype
  let K : Set ι := range f
  have hK : K.Countable := countable_range f
  have hSub : ⋃₀ C ⊆ ⋃ j ∈ K, W j := by
    rintro x ⟨s, hs, hx⟩
    let a : C := ⟨s, hs⟩
    exact mem_iUnion₂.mpr ⟨f a, mem_range_self a, (hf a).symm ▸ hx⟩
  refine ⟨K, hK, fun i => ?_⟩
  have h₁ : V i ≤ᵐ[volume] W i := (subset_toMeasurable volume _).eventuallyLE
  have h₂ : W i ≤ᵐ[volume] ⋃₀ C := hAE _ (mem_range_self i)
  have h₃ : (⋃₀ C) ≤ᵐ[volume] ⋃ j ∈ K, W j := hSub.eventuallyLE
  have h₄ : (⋃ j ∈ K, W j) =ᵐ[volume] ⋃ j ∈ K, V j :=
    ae_eq_set_biUnion hK (fun j _ => (hV j).toMeasurable_ae_eq)
  exact h₁.trans (h₂.trans (h₃.trans_eq h₄))

/-- An uncountable Sierpiński subset of the real line. -/
def H1 : Prop :=
  ∃ S : Set ℝ, ¬ S.Countable ∧ ∀ N : Set ℝ, volume N = 0 → (S ∩ N).Countable

/-- The regular real density topology and the needed density-point properties. -/
def H2 : Prop :=
  ∃ (t : TopologicalSpace ℝ) (densityPoints : Set ℝ → Set ℝ),
    @T3Space ℝ t ∧ (∀ N : Set ℝ, volume N = 0 → @IsClosed ℝ t N) ∧
    (∀ U : Set ℝ, @IsOpen ℝ t U → NullMeasurableSet U volume ∧ U ⊆ densityPoints U) ∧
    (∀ U V : Set ℝ, U ≤ᵐ[volume] V → densityPoints U ⊆ densityPoints V) ∧
    ∀ U : Set ℝ, NullMeasurableSet U volume → volume (densityPoints U \ U) = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_248266.main := by
  classical
  rintro ⟨S, hUncount, hS⟩ ⟨t, δ, hT3, hNullClosed, hOpenDensity, hMono, hDensityNull⟩
  let _ := t
  let _ := hT3
  have hClosed (A : Set S) (hA : A.Countable) : IsClosed A := by
    let v : S → ℝ := Subtype.val
    exact isClosed_induced_iff.mpr ⟨v '' A, hNullClosed _ ((hA.image v).measure_zero volume),
      preimage_image_eq A Subtype.val_injective⟩
  have hLind : HereditarilyLindelofSpace S := by
    constructor
    intro A _
    rw [isLindelof_iff_countable_subcover]
    intro ι U hU hCover
    have hLift (i : ι) : ∃ V : Set ℝ, IsOpen V ∧ Subtype.val ⁻¹' V = U i :=
      isOpen_induced_iff.mp (hU i)
    choose V hV hEq using hLift
    obtain ⟨K, hK, hAE⟩ := countableEssentialCover V (fun i => (hOpenDensity _ (hV i)).1)
    let B : Set ℝ := ⋃ i ∈ K, V i
    have hBOpen : IsOpen B := isOpen_iUnion fun i => isOpen_iUnion fun _ => hV i
    have hBNull : volume (δ B \ B) = 0 := hDensityNull _ (hOpenDensity _ hBOpen).1
    have hCoverDensity (i : ι) : V i ⊆ δ B := (hOpenDensity _ (hV i)).2.trans (hMono _ _ (hAE i))
    let R : Set S := {x | x ∈ A ∧ (x : ℝ) ∉ B}
    have hR : R.Countable := by
      apply countable_of_injective_of_countable_image (f := Subtype.val) (s := R) Subtype.val_injective.injOn
      apply (hS _ hBNull).mono
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover hx.1)
      have hiV : (x : ℝ) ∈ V i := by rw [← hEq i] at hi; exact hi
      exact ⟨x.property, hCoverDensity i hiV, hx.2⟩
    have hPick (x : R) : ∃ i, x.val ∈ U i := mem_iUnion.mp (hCover x.property.1)
    choose g hg using hPick
    let _ : Countable R := hR.to_subtype
    refine ⟨K ∪ range g, hK.union (countable_range g), ?_⟩
    intro x hx
    by_cases hBx : (x : ℝ) ∈ B
    · obtain ⟨i, hi, hxV⟩ := mem_iUnion₂.mp hBx
      exact mem_iUnion₂.mpr ⟨i, Or.inl hi, (hEq i) ▸ hxV⟩
    · let y : R := ⟨x, hx, hBx⟩
      exact mem_iUnion₂.mpr ⟨g y, Or.inr (mem_range_self y), hg y⟩
  have hUncountS : ¬ Countable S := fun h => hUncount (countable_coe_iff.mp h)
  have hNonsep : ¬ TopologicalSpace.SeparableSpace S := by
    intro hSep
    obtain ⟨A, hAcount, hAdense⟩ := hSep.exists_countable_dense
    have hAeq : A = univ := (hClosed A hAcount).closure_eq.symm.trans hAdense.closure_eq
    exact hUncountS (countable_univ_iff.mp (hAeq ▸ hAcount))
  refine ⟨S, inferInstance, ⟨inferInstance, hLind, ?_⟩, ?_⟩
  · intro h
    let _ := h (univ : Set S)
    let v : ↥(univ : Set S) → S := Subtype.val
    have hv : Function.Surjective v := fun x => ⟨⟨x, mem_univ x⟩, rfl⟩
    exact hNonsep (hv.denseRange.separableSpace continuous_subtype_val)
  · intro u x hx
    let A : Set S := range u \ {x}
    have hA : A.Countable := (countable_range u).mono sdiff_subset
    have hxA : x ∈ Aᶜ := by simp [A]
    filter_upwards [hx ((hClosed A hA).isOpen_compl.mem_nhds hxA)] with n hn
    by_contra hne
    exact hn ⟨mem_range_self n, hne⟩

end OMA.R_mo_248266_R1
