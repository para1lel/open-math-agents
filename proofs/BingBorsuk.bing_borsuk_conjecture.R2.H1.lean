import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R2

-- Step BingBorsuk.bing_borsuk_conjecture.R2.H1: hypothesis H1 of reduction BingBorsuk.bing_borsuk_conjecture.R2
-- Credit: @para1lel
-- The pinned ANR hypothesis quantifies over all normal ambient spaces.
-- This is essential for the modified topology used below.

open Set Filter Topology TopologicalSpace UniformSpace

namespace BorsukCategory

variable {Y : Type} [TopologicalSpace Y]

/-- Keep the old neighborhoods at points of A and isolate the remaining points. -/
private abbrev modified (A : Set Y) : TopologicalSpace Y where
  IsOpen U := ∀ x ∈ A, x ∈ U → U ∈ 𝓝 x
  isOpen_univ := fun _ _ _ => univ_mem
  isOpen_inter := fun _ _ h k x hx hst => inter_mem (h x hx hst.1) (k x hx hst.2)
  isOpen_sUnion := by
    intro S h x hx hs
    obtain ⟨U, hu, hxu⟩ := Set.mem_sUnion.mp hs
    exact mem_of_superset (h U hu x hx hxu) (subset_sUnion_of_mem hu)

private lemma modified_normal [CompletelyNormalSpace Y] (A : Set Y) :
    @NormalSpace Y (modified A) := by
  refine @NormalSpace.mk _ (modified A) ?_
  intro S T hs ht hd
  have sep (P Q : Set Y) (hQ : IsClosed[modified A] Q) (d : Disjoint P Q) :
      Disjoint (P ∩ A) (closure (Q ∩ A)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hq
    have hc : Qᶜ ∈ 𝓝 x := hQ.isOpen_compl x hx.2 (Set.disjoint_left.mp d hx.1)
    obtain ⟨y, hy, hyq, -⟩ := mem_closure_iff_nhds.mp hq _ hc
    exact hy hyq
  obtain ⟨U, V, hu, hv, hsu, htv, huv⟩ := separatedNhds_iff_disjoint.mpr
    (completely_normal (sep T S hs hd.symm).symm (sep S T ht hd))
  have extend (P Q W : Set Y) (hw : IsOpen W) (hQ : IsClosed[modified A] Q)
      (hp : P ∩ A ⊆ W) (d : Disjoint P Q) :
      IsOpen[modified A] ((W \ Q) ∪ (P \ A)) ∧ P ⊆ (W \ Q) ∪ (P \ A) := by
    constructor
    · intro x hx h
      rcases h with h | h
      · exact mem_of_superset (inter_mem (hw.mem_nhds h.1) (hQ.isOpen_compl x hx h.2))
          subset_union_left
      · exact (h.2 hx).elim
    · intro x hx
      by_cases ha : x ∈ A
      · exact Or.inl ⟨hp ⟨hx, ha⟩, Set.disjoint_left.mp d hx⟩
      · exact Or.inr ⟨hx, ha⟩
  obtain ⟨ho, hp⟩ := extend S T U hu ht hsu hd
  obtain ⟨ho', hq⟩ := extend T S V hv hs htv hd.symm
  refine ⟨_, _, ho, ho', hp, hq, Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Set.disjoint_left.mp huv hx.1 hy.1
  · exact hx.2 hy.1
  · exact hy.2 hx.1
  · exact Set.disjoint_left.mp hd hx.1 hy.1

private lemma at_original {A : Set Y} {y : Y} (h : y ∈ A) :
    @ContinuousAt Y Y _ (modified A) id y := by
  refine tendsto_def.mpr ?_
  intro s hs
  obtain ⟨t, ht, ho, hx⟩ := (@_root_.mem_nhds_iff Y (modified A) y s).mp hs
  exact mem_of_superset (ho y h hx) ht

variable {X : Type} [TopologicalSpace X]

private lemma embed_modified {e : X → Y} (he : IsEmbedding e) :
    @IsClosedEmbedding X Y _ (modified (range e)) e := by
  have h : @Continuous X Y _ (modified (range e)) e := by
    refine (@continuous_iff_continuousAt X Y _ (modified (range e)) e).mpr fun x => ?_
    exact @ContinuousAt.comp X Y Y _ _ (modified (range e)) e x id
      (at_original (mem_range_self x)) he.continuous.continuousAt
  have h' : @Continuous Y Y (modified (range e)) _ id := by
    refine continuous_def.mpr fun s hs x _ hx => ?_
    exact hs.mem_nhds hx
  refine @IsClosedEmbedding.mk _ _ _ (modified (range e)) e
    (@IsEmbedding.of_comp X Y Y e id _ (modified (range e)) _ h h' he) ?_
  exact (@isOpen_compl_iff Y (range e) (modified (range e))).mp fun _ hx hnx => (hnx hx).elim

/-- Normal ambient spaces in the ANR hypothesis allow the isolated-point modification.
This gives a map on the entire ambient space continuous at each point of the image. -/
private lemma extension [CompletelyNormalSpace Y] [IsAbsoluteNeighborhoodRetract X]
    {e : X → Y} (he : IsEmbedding e) :
    ∃ r : Y → X, (∀ x, r (e x) = x) ∧ ∀ x, ContinuousAt r (e x) := by
  obtain ⟨U, r, hu, hsub, hc, hfix⟩ :=
    @IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract X _ _ Y (modified (range e))
      (modified_normal _) e (embed_modified he)
  refine ⟨r, hfix, fun x => ?_⟩
  apply @ContinuousAt.comp Y Y X _ (modified (range e)) _ id (e x) r
  · exact @ContinuousOn.continuousAt Y X (modified (range e)) _ r U (e x) hc
      (@IsOpen.mem_nhds Y (modified (range e)) _ U hu (hsub (mem_range_self x)))
  · exact at_original (mem_range_self x)

private lemma image_gdelta [IsAbsoluteNeighborhoodRetract X] {Z : Type} [MetricSpace Z]
    {e : X → Z} (he : IsEmbedding e) : IsGδ (range e) := by
  obtain ⟨r, hfix, hc⟩ := extension he
  let f : Z → ℝ := fun z => dist (e (r z)) z
  have key : range e = ⋂ n : ℕ, interior {z | f z < 1 / ((n : ℝ) + 1)} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      refine mem_iInter.mpr fun n => mem_interior_iff_mem_nhds.mpr ?_
      have h : ContinuousAt f (e x) := continuous_dist.continuousAt.comp
        ((he.continuous.continuousAt.comp (hc x)).prodMk continuousAt_id)
      refine h.eventually_lt continuousAt_const ?_
      simp only [f, hfix, dist_self]
      positivity
    · intro hz
      refine ⟨r z, ?_⟩
      by_contra h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr h)
      have hz' := interior_subset (mem_iInter.mp hz n)
      exact hn.not_ge (le_of_lt hz')
  rw [key]
  exact IsGδ.iInter fun _ => isOpen_interior.isGδ

private theorem category [MetrizableSpace X] [IsAbsoluteNeighborhoodRetract X] : BaireSpace X := by
  let _ := metrizableSpaceMetric X
  have he := (Completion.isUniformEmbedding_coe X).isEmbedding
  let _ := (image_gdelta he).baireSpace_of_dense Completion.denseRange_coe
  exact he.toHomeomorph.symm.baireSpace

end BorsukCategory

theorem OMA.solution : OMA.R_BingBorsuk_bing_borsuk_conjecture_R2.H1 := by
  intro _ X _ _ _ _ _
  exact BorsukCategory.category (X := X)

