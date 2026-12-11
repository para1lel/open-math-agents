import OMAStatements.S_mo_261267

-- Credit: @para1lel

namespace OMA.R_mo_261267_R1

open Set Cardinal MeasureTheory OMA.S_mo_261267

private theorem linePt_injective (p : ℝ × ℝ) (θ : ℝ) : Function.Injective (linePt p θ) := by
  intro s t h
  have hc : s * Real.cos θ = t * Real.cos θ := by
    simpa [linePt] using congrArg Prod.fst h
  have hs : s * Real.sin θ = t * Real.sin θ := by
    simpa [linePt] using congrArg Prod.snd h
  have htrig := Real.sin_sq_add_cos_sq θ
  calc
    s = s * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [htrig, mul_one]
    _ = (s * Real.sin θ) * Real.sin θ + (s * Real.cos θ) * Real.cos θ := by ring
    _ = (t * Real.sin θ) * Real.sin θ + (t * Real.cos θ) * Real.cos θ := by rw [hc, hs]
    _ = t * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = t := by rw [htrig, mul_one]

private theorem range_linePt (p : ℝ × ℝ) (θ : ℝ) :
    range (linePt p θ) = (affineSpan ℝ ({p, linePt p θ 1} : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  have hMap (t : ℝ) : linePt p θ t = AffineMap.lineMap p (linePt p θ 1) t := by
    ext <;> simp [linePt, AffineMap.lineMap_apply_module] <;> ring
  ext x
  rw [mem_range, AffineSubspace.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, (hMap t).symm.trans ht⟩,
    fun ⟨t, ht⟩ => ⟨t, (hMap t).trans ht⟩⟩

private theorem params_on_other_line_subsingleton (p q : ℝ × ℝ) (θ φ : ℝ)
    (hne : range (linePt p θ) ≠ range (linePt q φ)) :
    (linePt p θ ⁻¹' range (linePt q φ)).Subsingleton := by
  intro s hs t ht
  by_contra hst
  have hpts : linePt p θ s ≠ linePt p θ t := fun h => hst (linePt_injective p θ h)
  have hown (r : ℝ) : linePt p θ r ∈ affineSpan ℝ ({p, linePt p θ 1} : Set (ℝ × ℝ)) := by
    have hr : linePt p θ r ∈ range (linePt p θ) := mem_range_self r
    rw [range_linePt] at hr
    exact hr
  have hother (r : ℝ) (hr : r ∈ linePt p θ ⁻¹' range (linePt q φ)) :
      linePt p θ r ∈ affineSpan ℝ ({q, linePt q φ 1} : Set (ℝ × ℝ)) := by
    change linePt p θ r ∈ range (linePt q φ) at hr
    rw [range_linePt] at hr
    exact hr
  apply hne
  rw [range_linePt, range_linePt]
  exact congrArg (fun L : AffineSubspace ℝ (ℝ × ℝ) => (L : Set (ℝ × ℝ)))
    ((affineSpan_pair_eq_of_mem_of_mem_of_ne (hown s) (hown t) hpts).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (hother s hs) (hother t ht) hpts))

/-- Every set of real numbers of cardinality below the continuum is Lebesgue null. -/
def H1 : Prop := ∀ A : Set ℝ, #A < 𝔠 → volume A = 0

/-- The unit segment along a line has length one in every parametrization of that line. -/
def H2 : Prop :=
  ∀ (p q : ℝ × ℝ) (θ φ : ℝ), range (linePt p θ) = range (linePt q φ) →
    volume (linePt p θ ⁻¹' (linePt q φ '' Icc 0 1)) = 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_261267.main := by
  classical
  intro hNull hUnit
  let lines (d : (ℝ × ℝ) × ℝ) : Set (ℝ × ℝ) := range (linePt d.1 d.2)
  let L := range lines
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  have hCard : #L ≤ #I := by
    calc
      #L ≤ #((ℝ × ℝ) × ℝ) := Cardinal.mk_range_le
      _ = #I := by simp only [I, Cardinal.mk_ord_toType, Cardinal.mk_prod,
        Cardinal.lift_uzero, Cardinal.mk_real, Cardinal.continuum_mul_self]
  obtain ⟨rank⟩ := (Cardinal.le_def L I).mp hCard
  have hRep (i : L) : ∃ d, lines d = i.val := i.property
  choose rep hRep using hRep
  let earlier (i : L) : Set (ℝ × ℝ) := ⋃ j : {j : L // rank j < rank i}, j.val.val
  let segment (i : L) : Set (ℝ × ℝ) := linePt (rep i).1 (rep i).2 '' Icc 0 1
  have hSeg (i : L) : segment i ⊆ i.val := by
    rw [← hRep i]
    exact image_subset_range _ _
  let S : Set (ℝ × ℝ) := ⋃ i : L, segment i \ earlier i
  refine ⟨S, ?_⟩
  intro p θ
  let i : L := ⟨lines (p, θ), mem_range_self (p, θ)⟩
  let J := {j : L // rank j < rank i}
  have hJ : #J < 𝔠 := by
    have hle : #J ≤ #(Set.Iio (rank i)) := Cardinal.mk_le_of_injective
      (f := fun j : J => (⟨rank j.val, j.property⟩ : Set.Iio (rank i)))
      (fun _ _ h => Subtype.ext (rank.injective (congrArg Subtype.val h)))
    have hi := Cardinal.mk_Iio_lt (rank i) (by simp [I, Ordinal.type_toType])
    exact hle.trans_lt (by simpa [I] using hi)
  have hSingle (j : J) : (linePt p θ ⁻¹' j.val.val).Subsingleton := by
    rw [← hRep j.val]
    apply params_on_other_line_subsingleton
    intro heq
    have hij : i = j.val := Subtype.ext (heq.trans (hRep j.val))
    exact j.property.ne (congrArg rank hij).symm
  let point (j : J) : ℝ := if h : (linePt p θ ⁻¹' j.val.val).Nonempty then h.some else 0
  let bad : Set ℝ := linePt p θ ⁻¹' earlier i
  have hBadSub : bad ⊆ range point := by
    intro t ht
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    have h : (linePt p θ ⁻¹' j.val.val).Nonempty := ⟨t, hj⟩
    exact ⟨j, by simpa only [point, dif_pos h] using hSingle j h.some_mem hj⟩
  have hBad : volume bad = 0 := hNull bad <|
    (Cardinal.mk_le_mk_of_subset hBadSub).trans_lt (Cardinal.mk_range_le.trans_lt hJ)
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ bad := ae_iff.mpr (by simpa using hBad)
  have hEq : (linePt p θ ⁻¹' S) =ᵐ[volume] (linePt p θ ⁻¹' segment i) := by
    filter_upwards [hae] with t ht
    apply propext
    constructor
    · intro hS
      obtain ⟨j, hj⟩ := mem_iUnion.mp hS
      rcases lt_trichotomy (rank j) (rank i) with hlt | heq | hgt
      · exact (ht (mem_iUnion.mpr ⟨⟨j, hlt⟩, hSeg j hj.1⟩)).elim
      · exact rank.injective heq ▸ hj.1
      · exact (hj.2 (mem_iUnion.mpr ⟨⟨i, hgt⟩, mem_range_self t⟩)).elim
    · intro hS
      exact mem_iUnion.mpr ⟨i, hS, ht⟩
  have hCont (q : ℝ × ℝ) (φ : ℝ) : Continuous (linePt q φ) := by
    unfold linePt
    fun_prop
  have hMeas : MeasurableSet (linePt p θ ⁻¹' segment i) :=
    ((isCompact_Icc.image (hCont _ _)).isClosed.measurableSet).preimage (hCont _ _).measurable
  exact ⟨hMeas.nullMeasurableSet.congr hEq.symm,
    hEq.measure_eq.trans (hUnit p (rep i).1 θ (rep i).2 (hRep i).symm)⟩

end OMA.R_mo_261267_R1
