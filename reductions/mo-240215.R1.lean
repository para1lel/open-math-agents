import OMAStatements.S_mo_240215

-- Reduction mo-240215.R1 of Do $G_\delta$-measurable maps preserve dimension?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_240215_R1

open Set TopologicalSpace OMA.S_mo_240215

/-- The countable closed sum theorem, in its equivalent form for Fσ covers. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
    (A : ℕ → Set X), (⋃ k, A k) = univ → (∀ k, IsGδ (A k)ᶜ) →
    ∀ n, CoveringDimensionLE X n ↔ ∀ k, CoveringDimensionLE (A k) n

/-- A decomposition may use paired zero-dimensional pieces even where the
bijection fails to restrict to a homeomorphism. -/
def H2 : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
    [TopologicalSpace Y] [MetrizableSpace Y] [SeparableSpace Y]
    (f : X → Y), Continuous f → Function.Bijective f →
    (∀ U : Set X, IsOpen U → IsGδ (f '' U)) →
    ∃ A : ℕ → Set X, (⋃ k, A k) = univ ∧ (∀ k, IsGδ (A k)ᶜ) ∧
      ∀ k, Nonempty (A k ≃ₜ (f '' A k)) ∨
        (CoveringDimensionLE (A k) 0 ∧ CoveringDimensionLE (f '' A k) 0)

theorem image_compl_isGδ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Function.Bijective f)
    (hopen : ∀ U : Set X, IsOpen U → IsGδ (f '' U))
    {s : Set X} (hs : IsGδ sᶜ) : IsGδ (f '' s)ᶜ := by
  obtain ⟨U, hU, hEq⟩ := hs.eq_iInter_nat
  have hsUnion : s = ⋃ k, (U k)ᶜ := by
    rw [← compl_iInter, ← hEq, compl_compl]
  rw [hsUnion, image_iUnion, compl_iUnion]
  exact IsGδ.iInter fun k => by
    rw [← image_compl_eq hf]
    simpa using hopen (U k) (hU k)

theorem dimension_mono {X : Type} [TopologicalSpace X] {m n : ℕ} (hmn : m ≤ n)
    (h : CoveringDimensionLE X m) : CoveringDimensionLE X n := by
  intro k U hU hCover
  obtain ⟨l, V, hV, hVcover, hRefine, hCard⟩ := h k U hU hCover
  exact ⟨l, V, hV, hVcover, hRefine,
    fun x => (hCard x).trans (Nat.add_le_add_right hmn 1)⟩

theorem dimension_transfer {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {n : ℕ} (h : CoveringDimensionLE X n) : CoveringDimensionLE Y n := by
  intro k U hU hCover
  have hPullback : (⋃ i, e ⁻¹' U i) = univ := by
    rw [← preimage_iUnion, hCover, preimage_univ]
  obtain ⟨l, V, hV, hVcover, hRefine, hCard⟩ :=
    h k (fun i => e ⁻¹' U i) (fun i => (hU i).preimage e.continuous) hPullback
  refine ⟨l, fun j => e.symm ⁻¹' V j, fun j => (hV j).preimage e.symm.continuous, ?_, ?_, ?_⟩
  · rw [← preimage_iUnion, hVcover, preimage_univ]
  · intro j
    obtain ⟨i, hi⟩ := hRefine j
    refine ⟨i, fun y hy => ?_⟩
    simpa only [mem_preimage, e.apply_symm_apply] using hi hy
  · intro y
    exact hCard (e.symm y)

theorem main : H1 → H2 → type_of% @OMA.S_mo_240215.main := by
  intro hSum hPieces X Y _ _ _ _ _ _ f hf hBij hOpen n
  obtain ⟨A, hAcover, hAfσ, hPair⟩ := hPieces X Y f hf hBij hOpen
  have hImageCover : (⋃ k, f '' A k) = univ := by
    rw [← image_iUnion, hAcover, image_univ, hBij.surjective.range_eq]
  have hImageFσ (k : ℕ) : IsGδ (f '' A k)ᶜ := image_compl_isGδ hBij hOpen (hAfσ k)
  rw [hSum X A hAcover hAfσ n, hSum Y (fun k => f '' A k) hImageCover hImageFσ n]
  have hDimension (k : ℕ) : CoveringDimensionLE (A k) n ↔
      CoveringDimensionLE (f '' A k) n := by
    rcases hPair k with hHome | ⟨hX, hY⟩
    · obtain ⟨e⟩ := hHome
      exact ⟨dimension_transfer e, dimension_transfer e.symm⟩
    · exact ⟨fun _ => dimension_mono (Nat.zero_le n) hY,
        fun _ => dimension_mono (Nat.zero_le n) hX⟩
  exact ⟨fun h k => (hDimension k).mp (h k), fun h k => (hDimension k).mpr (h k)⟩

end OMA.R_mo_240215_R1
