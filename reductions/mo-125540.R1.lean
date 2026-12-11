import OMAStatements.S_mo_125540

-- Credit: @para1lel

namespace OMA.R_mo_125540_R1

open Set Filter Cardinal TopologicalSpace OMA.S_mo_125540
open scoped Topology Cardinal

private def principalSubbasis {α : Type} (A : Set (Set α)) : Set (Set A) :=
  range (fun a : A => Iic a) ∪ range (fun a : A => (Iic a)ᶜ)

private theorem principalHausdorff {α : Type} (A : Set (Set α)) :
    @T2Space A (generateFrom (principalSubbasis A)) := by
  letI := generateFrom (principalSubbasis A)
  refine ⟨fun a b hab => ?_⟩
  have sep (x y : A) (hyx : ¬ y ≤ x) :
      ∃ U V : Set A, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
    ⟨Iic x, (Iic x)ᶜ, GenerateOpen.basic _ (Or.inl (mem_range_self x)),
      GenerateOpen.basic _ (Or.inr (mem_range_self x)), by simp, hyx, disjoint_compl_right⟩
  by_cases hba : b ≤ a
  · have hn : ¬ a ≤ b := fun h => hab (le_antisymm h hba)
    obtain ⟨U, V, hU, hV, hb, ha, hUV⟩ := sep b a hn
    exact ⟨V, U, hV, hU, ha, hb, hUV.symm⟩
  · exact sep a b hba

private theorem principalCompact {α : Type} {A : Set (Set α)}
    (hWF : WellFounded ((· < ·) : A → A → Prop))
    (hInter : ∀ a ∈ A, ∀ b ∈ A, a ∩ b ∈ A ∨ a ∩ b = ∅) (a : A) :
    @IsCompact A (generateFrom (principalSubbasis A)) (Iic a) := by
  classical
  letI := generateFrom (principalSubbasis A)
  induction a using hWF.induction with
  | h a ih =>
    apply isCompact_of_finite_subcover
    intro ι U hU hCover
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover (show a ∈ Iic a from by simp))
    have hBasis := isTopologicalBasis_of_subbasis (s := principalSubbasis A) rfl
    obtain ⟨_, ⟨D, ⟨hDfinite, hDsub⟩, rfl⟩, haD, hDU⟩ :=
      hBasis.exists_subset_of_mem_open hi (hU i)
    have hRest (V : Set A) (hV : V ∈ D) : ∃ t : Finset ι, (Iic a \ V) ⊆ ⋃ j ∈ t, U j := by
      have haV := mem_sInter.mp haD V hV
      rcases hDsub hV with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · refine ⟨∅, fun x hx => (hx.2 ?_).elim⟩
        exact (show x ≤ a from hx.1).trans (show a ≤ b from haV)
      · have hRestEq : Iic a \ (Iic b)ᶜ = Iic a ∩ Iic b := by ext x; simp
        rw [hRestEq]
        have hInterCover : Iic a ∩ Iic b ⊆ ⋃ i, U i := inter_subset_left.trans hCover
        by_cases hm : a.1 ∩ b.1 ∈ A
        · let c : A := ⟨a.1 ∩ b.1, hm⟩
          have hca : c < a := lt_of_le_of_ne inter_subset_left fun he =>
            haV (show a ≤ b from he ▸ (show c ≤ b from inter_subset_right))
          have hEq : Iic a ∩ Iic b = Iic c := by
            ext x
            exact ⟨fun h => subset_inter h.1 h.2, fun h =>
              ⟨h.trans inter_subset_left, h.trans inter_subset_right⟩⟩
          rw [hEq] at hInterCover ⊢
          exact (ih c hca).elim_finite_subcover U hU hInterCover
        · refine ⟨∅, fun x hx => ?_⟩
          have he := (hInter a.1 a.2 b.1 b.2).resolve_left hm
          have hx0 : x.1 = ∅ := subset_empty_iff.mp (he ▸ subset_inter hx.1 hx.2)
          exact (hm (he.symm ▸ hx0 ▸ x.2)).elim
    let cover (V : D) : Finset ι := (hRest V V.2).choose
    letI : Fintype D := hDfinite.fintype
    refine ⟨insert i (Finset.univ.biUnion cover), fun x hx => ?_⟩
    by_cases hxD : x ∈ ⋂₀ D
    · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hDU hxD⟩
    · have hExists : ∃ V ∈ D, x ∉ V := by
        simpa only [mem_sInter, not_forall, exists_prop] using hxD
      obtain ⟨V, hV, hxV⟩ := hExists
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp ((hRest V hV).choose_spec ⟨hx, hxV⟩)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨⟨V, hV⟩, Finset.mem_univ _, hj⟩), hxj⟩

private theorem compactBelow {α : Type} {A : Set (Set α)} [TopologicalSpace A]
    (hOpen : ∀ a : A, IsOpen (Iic a)) {K : Set A} (hK : IsCompact K) :
    ∃ t : Finset A, K ⊆ ⋃ a ∈ t, Iic a :=
  hK.elim_finite_subcover (fun a => Iic a) hOpen fun x _ => mem_iUnion.mpr ⟨x, by simp⟩

private theorem noCountableBase {α : Type} {A : Set (Set α)} [TopologicalSpace A] [T2Space A]
    (hOpen : ∀ a : A, IsOpen (Iic a)) (hCompact : ∀ a : A, IsCompact (Iic a))
    (hSmall : ¬ OMA.S_mo_125540.Small A) : ¬ (𝓝 (OnePoint.infty : OnePoint A)).IsCountablyGenerated := by
  classical
  intro h
  letI := h
  obtain ⟨B, hB, _⟩ := (𝓝 (OnePoint.infty : OnePoint A)).exists_antitone_basis
  have hb (n : ℕ) : ∃ K : Set A, IsCompact K ∧
      ((fun a : A => (a : OnePoint A)) '' Kᶜ ∪ {OnePoint.infty}) ⊆ B n := by
    obtain ⟨K, hK, hsub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp (hB.mem_of_mem trivial)
    exact ⟨K, hK.2, hsub⟩
  choose K hK hKB using hb
  have hfin (n : ℕ) := compactBelow hOpen (hK n)
  choose t ht using hfin
  refine hSmall ⟨⋃ n, (t n : Set A), Set.countable_iUnion (fun n => (t n).finite_toSet.countable), ?_⟩
  intro a
  obtain ⟨n, _, hn⟩ := hB.mem_iff.mp
    (OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨(hCompact a).isClosed, hCompact a⟩)
  have ha : a ∈ K n := by
    by_contra hna
    have haB := hn (hKB n (Or.inl ⟨a, hna, rfl⟩))
    rcases haB with ⟨b, hb, hab⟩ | haInfinity
    · have he := OnePoint.coe_injective hab
      subst b
      exact hb (by simp)
    · exact OnePoint.coe_ne_infty a (mem_singleton_iff.mp haInfinity)
  obtain ⟨b, hb⟩ := mem_iUnion.mp (ht n ha)
  obtain ⟨hbt, hab⟩ := mem_iUnion.mp hb
  exact ⟨b, mem_iUnion.mpr ⟨n, hbt⟩, hab⟩

private theorem noRegularSequence {α : Type} {A : Set (Set α)} [TopologicalSpace A] [T2Space A]
    (hCompact : ∀ a : A, IsCompact (Iic a)) (hThick : Thick A)
    (κ : Cardinal) (hκ : ℵ₀ < κ) (hreg : κ.IsRegular) :
    ¬ ConvergesFromOutside κ (OnePoint.infty : OnePoint A) := by
  classical
  haveI : Nonempty κ.ord.ToType := Ordinal.nonempty_toType_iff.mpr (by
    simpa using (aleph0_pos.trans hκ).ne')
  intro h
  obtain ⟨f, hf, hlim⟩ := h
  have hcoe (i : κ.ord.ToType) : ∃ a : A, (a : OnePoint A) = f i := by
    by_contra! hna
    exact hf i (OnePoint.notMem_range_coe_iff.mp (fun ⟨a, ha⟩ => hna a ha))
  choose g hg using hcoe
  let E := range g
  have hIic (a : A) : ∃ i : κ.ord.ToType, ∀ j ≥ i, g j ∉ Iic a := by
    have hs := OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨(hCompact a).isClosed, hCompact a⟩
    obtain ⟨i, hi⟩ := eventually_atTop.mp (hlim.eventually_mem hs)
    refine ⟨i, fun j hj => ?_⟩
    have hmem := hi j hj
    rw [← hg j] at hmem
    rcases hmem with ⟨b, hb, hbg⟩ | hjInfinity
    · have he := OnePoint.coe_injective hbg
      subst b
      exact hb
    · exact (OnePoint.coe_ne_infty (g j) (mem_singleton_iff.mp hjInfinity)).elim
  have hE : #E = κ := by
    refine (mk_range_le.trans_eq (by simp)).antisymm ?_
    by_contra! hsmall
    let bound (a : E) : κ.ord.ToType := (hIic a.1).choose
    have hbound : IsCofinal (range bound) := by
      intro i
      let a : E := ⟨g i, mem_range_self i⟩
      refine ⟨bound a, mem_range_self a, le_of_lt (lt_of_not_ge ?_)⟩
      intro hi
      exact (hIic a.1).choose_spec i hi (by simp [a])
    have hle := (Order.cof_le hbound).trans (mk_range_le (f := bound))
    rw [Ordinal.cof_toType, hreg.cof_ord] at hle
    exact hsmall.not_ge hle
  obtain ⟨a, ha⟩ := hThick E (hE ▸ hκ) (hE ▸ hreg)
  obtain ⟨i, hi⟩ := hIic a
  have hsub : {b : A | b ∈ E ∧ b ≤ a} ⊆ g '' Iio i := by
    rintro b ⟨⟨j, rfl⟩, hj⟩
    exact ⟨j, lt_of_not_ge fun hij => hi j hij hj, rfl⟩
  have hlt := (mk_le_mk_of_subset hsub).trans_lt
    ((mk_image_le (f := g) (s := Iio i)).trans_lt (by
      simpa using Cardinal.mk_Iio_lt i (by simp [Ordinal.type_toType])))
  exact hlt.ne (ha.trans hE)

private theorem secondOfFamily {α : Type} {A : Set (Set α)} [TopologicalSpace A] [T2Space A]
    (hWF : WellFounded ((· < ·) : A → A → Prop))
    (hOpen : ∀ a : A, IsOpen (Iic a)) (hCompact : ∀ a : A, IsCompact (Iic a))
    (hThick : Thick A) (hSmall : ¬ OMA.S_mo_125540.Small A) : SecondQuestion := by
  haveI : WeaklyLocallyCompactSpace A :=
    ⟨fun a => ⟨Iic a, hCompact a, (hOpen a).mem_nhds (by exact (le_rfl : a ≤ a))⟩⟩
  refine ⟨OnePoint A, inferInstance, inferInstance, inferInstance, ?_, OnePoint.infty,
    noCountableBase hOpen hCompact hSmall, noRegularSequence hCompact hThick⟩
  intro s hs
  by_cases h : ((fun a : A => (a : OnePoint A)) ⁻¹' s).Nonempty
  · obtain ⟨a, ha, hmin⟩ := hWF.has_min _ h
    refine ⟨(a : OnePoint A), ha, (fun a : A => (a : OnePoint A)) '' Iic a,
      OnePoint.isOpen_image_coe.2 (hOpen a), ?_⟩
    ext x
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hs⟩
      have hab : a ≤ b := by
        by_contra hn
        exact hmin b hs (lt_of_le_of_ne hb (fun e => hn e.ge))
      exact mem_singleton_iff.mpr (congrArg (fun c : A => (c : OnePoint A)) (le_antisymm hb hab))
    · rintro rfl
      exact ⟨⟨a, by simp, rfl⟩, ha⟩
  · obtain ⟨y, hy⟩ := hs
    have hInfinity : ∀ x ∈ s, x = OnePoint.infty := fun x =>
      OnePoint.rec (fun _ => rfl) (fun a ha => (h ⟨a, ha⟩).elim) x
    refine ⟨OnePoint.infty, hInfinity y hy ▸ hy, univ, isOpen_univ, ?_⟩
    rw [univ_inter]
    exact Subset.antisymm (fun x hx => mem_singleton_iff.mpr (hInfinity x hx))
      (singleton_subset_iff.mpr (hInfinity y hy ▸ hy))

private abbrev deltaTopology {X : Type} (t : TopologicalSpace X) : TopologicalSpace X :=
  generateFrom {s | @IsGδ X t s}

private theorem isOpenDelta {X : Type} {t : TopologicalSpace X} {s : Set X}
    (hs : @IsGδ X t s) : @IsOpen X (deltaTopology t) s :=
  GenerateOpen.basic _ hs

private theorem deltaBasis {X : Type} (t : TopologicalSpace X) :
    @IsTopologicalBasis X (deltaTopology t) {s | @IsGδ X t s} := by
  letI := t
  have h := @isTopologicalBasis_of_subbasis_of_inter X (deltaTopology t) {s | @IsGδ X t s}
    rfl (fun _ hU _ hV => IsGδ.inter hU hV)
  have hu : (univ : Set X) ∈ {s | @IsGδ X t s} := isOpen_univ.isGδ
  rwa [insert_eq_of_mem hu] at h

private theorem countableBaseOfGdeltaSingleton {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {p : X} (h : IsGδ ({p} : Set X)) : (𝓝 p).IsCountablyGenerated := by
  classical
  obtain ⟨U, hOpen, hU⟩ := h.eq_iInter_nat
  have hV (n : ℕ) : ∃ V : Set X, IsOpen V ∧ {p} ⊆ V ∧ closure V ⊆ U n :=
    normal_exists_closure_subset isClosed_singleton (hOpen n) (hU ▸ iInter_subset U n)
  choose V hVo hpV hVU using hV
  have hBasis : (𝓝 p).HasBasis (fun _ : Finset ℕ => True) (fun k => ⋂ n ∈ k, V n) := by
    refine ⟨fun s => ⟨?_, ?_⟩⟩
    · intro hs
      obtain ⟨W, hWs, hWo, hpW⟩ := mem_nhds_iff.mp hs
      have hEmpty : Wᶜ ∩ ⋂ n, closure (V n) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => hx.1 ?_
        have hxp : x ∈ ({p} : Set X) := hU.symm ▸ mem_iInter.mpr
          (fun n => hVU n (mem_iInter.mp hx.2 n))
        exact mem_singleton_iff.mp hxp ▸ hpW
      obtain ⟨k, hk⟩ := hWo.isClosed_compl.isCompact.elim_finite_subfamily_closed
        (fun n => closure (V n)) (fun _ => isClosed_closure) hEmpty
      refine ⟨k, trivial, fun x hx => hWs ?_⟩
      by_contra hxW
      have hxEmpty : x ∈ Wᶜ ∩ ⋂ n ∈ k, closure (V n) :=
        ⟨hxW, mem_iInter.mpr fun n => mem_iInter.mpr fun hn =>
          subset_closure (mem_iInter.mp (mem_iInter.mp hx n) hn)⟩
      simpa only [hk, mem_empty_iff_false] using hxEmpty
    · rintro ⟨k, _, hk⟩
      exact mem_of_superset ((isOpen_biInter_finset fun n _ => hVo n).mem_nhds
        (mem_iInter.mpr fun n => mem_iInter.mpr fun _ => hpV n rfl)) hk
  exact hBasis.isCountablyGenerated

private theorem firstOfSecond (hL : ∀ (X : Type) (t : TopologicalSpace X),
    @T2Space X t → @CompactSpace X t → @Scattered X t → @LindelofSpace X (deltaTopology t))
    (h : SecondQuestion) : FirstQuestion := by
  classical
  obtain ⟨X, t, hT, hC, hS, p, hp, hNo⟩ := h
  letI := t
  letI := hT
  letI := hC
  let d := deltaTopology t
  have hb := deltaBasis t
  have hdle : d ≤ t := fun _ hs => isOpenDelta (t := t) (@IsOpen.isGδ X t _ hs)
  have hc : @Continuous X X d t id := @continuous_def X X d t id |>.2 (fun _ hs => hdle _ hs)
  have hdT : @T2Space X d := t2Space_antitone hdle hT
  refine ⟨X, d, hdT, hL X t hT hC hS, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx, U, hU, he⟩ := hS s hs
    exact ⟨x, hx, U, hdle U hU, he⟩
  · intro U hU
    obtain ⟨V, hV, hEq⟩ := hU.eq_iInter_nat
    refine @isOpen_iff_mem_nhds X d U |>.2 fun x hx => ?_
    have hVx (n : ℕ) : ∃ D : Set X, @IsGδ X t D ∧ x ∈ D ∧ D ⊆ V n :=
      hb.mem_nhds_iff.mp (@IsOpen.mem_nhds X d x (V n) (hV n) (mem_iInter.mp (hEq ▸ hx) n))
    choose D hD hxD hDV using hVx
    exact mem_of_superset
      (@IsOpen.mem_nhds X d x _ (isOpenDelta (@IsGδ.iInter X ℕ t _ D hD)) (mem_iInter.mpr hxD))
      (hEq ▸ iInter_mono hDV)
  · intro hRadial
    have hNotClosed : ¬ @IsClosed X d ({p}ᶜ : Set X) := by
      intro hClosed
      have hopen : @IsOpen X d ({p} : Set X) := (@isClosed_compl_iff X d {p}).mp hClosed
      obtain ⟨W, hW, hpW, hWp⟩ := hb.mem_nhds_iff.mp (@IsOpen.mem_nhds X d p _ hopen rfl)
      have hEq : W = {p} := hWp.antisymm (singleton_subset_iff.mpr hpW)
      have hgdelta : @IsGδ X t ({p} : Set X) := hEq ▸ hW
      exact hp (@countableBaseOfGdeltaSingleton X t hC hT p hgdelta)
    obtain ⟨q, hq, o, ho, f, hf⟩ := hRadial ({p}ᶜ : Set X) hNotClosed
    have hqp : q = p := by simpa using hq
    subst q
    let g (i : o.ToType) : X := f i
    have hg (i : o.ToType) : g i ≠ p := (f i).2
    by_cases hcof : o.cof ≤ ℵ₀
    · obtain ⟨S, hS, hcard⟩ := Order.exists_cof_eq (α := o.ToType)
      have hSc : S.Countable := le_aleph0_iff_set_countable.mp (hcard.trans_le (o.cof_toType ▸ hcof))
      letI : Countable S := hSc.to_subtype
      have hEq : (g '' S)ᶜ = ⋂ j : S, ({g j.1}ᶜ : Set X) := by
        ext x
        simp only [mem_compl_iff, mem_image, mem_iInter, mem_singleton_iff]
        exact ⟨fun hn j he => hn ⟨j, j.2, he.symm⟩, fun hn ⟨j, hj, he⟩ => hn ⟨j, hj⟩ he.symm⟩
      have hGdelta : @IsGδ X t ((g '' S)ᶜ) := by
        rw [hEq]
        exact @IsGδ.iInter X S t _ _ (fun j => @IsOpen.isGδ X t _
          (@isOpen_compl_singleton X t (@T2Space.t1Space X t hT) (g j.1)))
      have hopen := isOpenDelta hGdelta
      have hpOpen : p ∈ (g '' S)ᶜ := by rintro ⟨i, -, hi⟩; exact hg i hi
      obtain ⟨i, hi⟩ := eventually_atTop.mp
        (hf.eventually_mem (@IsOpen.mem_nhds X d p _ hopen hpOpen))
      obtain ⟨j, hj, hij⟩ := hS i
      exact hi j hij ⟨j, hj, rfl⟩
    · have hlt : ℵ₀ < o.cof := lt_of_not_ge hcof
      have hreg : o.cof.IsRegular := isRegular_cof (Ordinal.one_lt_cof_iff.mp
        (Cardinal.one_lt_aleph0.trans hlt))
      obtain ⟨S, hS, htype⟩ := Ordinal.exists_ord_cof_eq o.ToType
      have htype' : Ordinal.type ((· < ·) : o.cof.ord.ToType → _ → Prop) =
          Ordinal.type ((· < ·) : S → S → Prop) := by
        rw [Ordinal.type_toType, htype, Ordinal.cof_toType]
      let e := OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp htype'))
      let k (i : o.cof.ord.ToType) : o.ToType := (e i).1
      have hmono : Monotone k := fun _ _ hij => e.monotone hij
      have htail : Tendsto k atTop atTop := tendsto_atTop_atTop_of_monotone hmono fun i => by
        obtain ⟨j, hj, hij⟩ := hS i
        exact ⟨e.symm ⟨j, hj⟩, by simpa [k] using hij⟩
      have hid : Tendsto (@id X) (@nhds X d p) (@nhds X t p) :=
        @Continuous.continuousAt X X d t id p hc
      exact hNo o.cof hlt hreg ⟨g ∘ k, fun i => hg (k i), (hid.comp hf).comp htail⟩

/-- Spadaro's well-founded intersection-closed family, thick but not small. -/
def H1 : Prop :=
  ∃ (α : Type) (A : Set (Set α)), WellFounded ((· < ·) : A → A → Prop) ∧
    (∀ a ∈ A, ∀ b ∈ A, a ∩ b ∈ A ∨ a ∩ b = ∅) ∧ Thick A ∧ ¬ OMA.S_mo_125540.Small A

/-- Countable intersections of opens generate a Lindelöf topology on each
compact Hausdorff scattered space. -/
def H2 : Prop :=
  ∀ (X : Type) (t : TopologicalSpace X), @T2Space X t → @CompactSpace X t →
    @Scattered X t → @LindelofSpace X (deltaTopology t)

theorem main : H1 → H2 → type_of% @OMA.S_mo_125540.main := by
  rintro ⟨α, A, hWF, hInter, hThick, hSmall⟩ hL
  letI := generateFrom (principalSubbasis A)
  letI := principalHausdorff A
  have hOpen (a : A) : IsOpen (Iic a) := GenerateOpen.basic _ (Or.inl (mem_range_self a))
  have hSecond := secondOfFamily hWF hOpen (principalCompact hWF hInter) hThick hSmall
  exact ⟨firstOfSecond hL hSecond, hSecond, α, A, hWF, hInter, hThick, hSmall⟩

end OMA.R_mo_125540_R1
