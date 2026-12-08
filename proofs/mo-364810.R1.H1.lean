import OMAReductions.R_mo_364810_R1

-- Step mo-364810.R1.H1: hypothesis H1 of reduction mo-364810.R1
-- Credit: @para1lel
-- H1 := ∀ f : U × U → U, Good f → ∀ C ∈ Set.range f, C.1 ⊆ (f (C, C)).1

open MeasureTheory OMA.S_mo_364810
open scoped ENNReal

private theorem admissible_closed (D : U) : IsClosed D.1 := by
  obtain ⟨n, a, b, _, hD⟩ := D.property.2.2
  rw [hD]
  exact isClosed_iUnion_of_finite fun _ => isClosed_Icc

private theorem subset_of_full_overlap (C D : U)
    (h : volume C.1 ≤ volume (D.1 ∩ C.1)) : C.1 ⊆ D.1 := by
  have hEq : volume (D.1 ∩ C.1) = volume C.1 :=
    le_antisymm (measure_mono Set.inter_subset_right) h
  have hFin : volume C.1 ≠ ∞ :=
    (measure_lt_top_of_subset C.property.2.1 (by simp [Real.volume_Icc])).ne
  have hClosed := admissible_closed D
  have hNull : volume (C.1 \ D.1) = 0 := by
    have hSplit := measure_sdiff_add_inter (μ := volume) C.1 hClosed.measurableSet
    rw [Set.inter_comm C.1 D.1, hEq, add_comm] at hSplit
    apply (ENNReal.add_right_inj hFin).mp
    simpa only [add_zero] using hSplit
  obtain ⟨n, a, b, hab, hC⟩ := C.property.2.2
  intro x hx
  rw [hC] at hx
  obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
  have hInside : Set.Ioo (a i) (b i) ⊆ D.1 := by
    intro y hy
    by_contra hn
    have hPos : 0 < volume (Set.Ioo (a i) (b i) \ D.1) :=
      (isOpen_Ioo.sdiff hClosed).measure_pos volume ⟨y, hy, hn⟩
    have hSub : Set.Ioo (a i) (b i) \ D.1 ⊆ C.1 \ D.1 := by
      rintro z ⟨hz, hzD⟩
      exact ⟨hC.symm ▸ Set.mem_iUnion_of_mem i (Set.Ioo_subset_Icc_self hz), hzD⟩
    exact (ne_of_gt (lt_of_lt_of_le hPos (measure_mono hSub))) hNull
  apply closure_minimal hInside hClosed
  rwa [closure_Ioo (hab i).ne]

theorem OMA.solution : OMA.R_mo_364810_R1.H1 := by
  intro f hf C hC
  obtain ⟨⟨A, B⟩, rfl⟩ := hC
  let C := f (A, B)
  have hFirst : C.1 ⊆ (f (C, B)).1 := by
    apply subset_of_full_overlap
    simpa [C] using (hf C B).2.2.2.1 A
  apply subset_of_full_overlap
  simpa only [Set.inter_eq_right.mpr hFirst] using (hf C C).2.2.2.2 B

