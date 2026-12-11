import OMAStatements.S_mo_500675

/-!
A compact topological immersion has finitely many preimages of every
point. A sufficiently small target neighborhood has all its preimages
in pairwise disjoint open sheets, each mapped by an embedding. This is
the local input for finding a locally flat replacement of the immersion.
-/

namespace OMA.R_mo_500675_R1

open OMA.S_mo_500675 Set

private theorem finite_separated_sheets {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] (f : M → E5) (hf : IsTopologicalImmersion f) :
    ∀ y : E5, let A := f ⁻¹' {y}
      A.Finite ∧ ∃ (V : Set E5) (U : A → Set M),
        IsOpen V ∧ y ∈ V ∧ f ⁻¹' V = ⋃ p, U p ∧
        (∀ p, IsOpen (U p) ∧ (p : M) ∈ U p ∧ Topology.IsEmbedding ((U p).domRestrict f)) ∧
        Pairwise (fun i j => Disjoint (U i) (U j)) := by
  choose O hO hOp hEmb using hf
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    ((continuousOn_iff_continuous_domRestrict.mpr (hEmb x).continuous).continuousAt
      ((hO x).mem_nhds (hOp x)))
  intro y
  let A := f ⁻¹' {y}
  have hA : IsClosed A := isClosed_singleton.preimage hcont
  have hdiscrete : IsDiscrete A := isDiscrete_iff_forall_mem_exists_isOpen.mpr (by
    intro x hx
    refine ⟨O x, hO x, ?_⟩
    ext z
    constructor
    · rintro ⟨hzO, hzA⟩
      have heq : f z = f x := (show f z = y from hzA).trans (show f x = y from hx).symm
      exact congrArg Subtype.val ((hEmb x).injective (show f z = f x from heq) :
        (⟨z, hzO⟩ : O x) = ⟨x, hOp x⟩)
    · intro hz
      have hz' : z = x := mem_singleton_iff.mp hz
      subst z
      exact ⟨hOp x, hx⟩)
  have hfinite := hA.isCompact.finite hdiscrete
  obtain ⟨W, hW, hsep⟩ := hfinite.t2_separation
  let B (p : A) : Set M := O p.val ∩ W p.val
  have hB (p : A) : IsOpen (B p) ∧ p.val ∈ B p :=
    ⟨(hO p.val).inter (hW p.val).2, hOp p.val, (hW p.val).1⟩
  let V := (f '' (⋃ p, B p)ᶜ)ᶜ
  have hV : IsOpen V := (hcont.isClosedMap _ (isOpen_iUnion (fun p => (hB p).1)).isClosed_compl).isOpen_compl
  have hy : y ∈ V := by
    rintro ⟨p, hp, hpy⟩
    exact hp (mem_iUnion.mpr ⟨⟨p, hpy⟩, (hB ⟨p, hpy⟩).2⟩)
  let U (p : A) := B p ∩ f ⁻¹' V
  have hpre : f ⁻¹' V = ⋃ p, U p := by
    ext x
    constructor
    · intro hx
      have hxu : x ∈ ⋃ p, B p := by
        by_contra hnot
        exact hx ⟨x, hnot, rfl⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp hxu
      exact mem_iUnion.mpr ⟨p, hp, hx⟩
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact hp.2
  refine ⟨hfinite, V, U, hV, hy, hpre, ?_, ?_⟩
  · intro p
    refine ⟨(hB p).1.inter (hV.preimage hcont), ⟨(hB p).2, ?_⟩, ?_⟩
    · change f p.val ∈ V
      rwa [show f p.val = y from p.property]
    · have hsub : U p ⊆ O p.val := fun _ hx => hx.1.1
      have hinc : Topology.IsEmbedding (Set.inclusion hsub) :=
        Topology.IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
          continuous_subtype_val Topology.IsEmbedding.subtypeVal
      exact (hEmb p.val).comp hinc
  · intro i j hij
    exact (hsep i.property j.property (fun h => hij (Subtype.ext h))).mono
      (fun _ hx => hx.1.2) (fun _ hx => hx.1.2)

/-- Replace an immersion presented by separated finite sheets by one whose
local sheets admit ambient charts onto pieces of the standard hyperplane. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace E4 M] (f : M → E5),
    (∀ y : E5, let A := f ⁻¹' {y}; A.Finite ∧ ∃ (V : Set E5) (U : A → Set M),
      IsOpen V ∧ y ∈ V ∧ f ⁻¹' V = ⋃ p, U p ∧
      (∀ p, IsOpen (U p) ∧ (p : M) ∈ U p ∧ Topology.IsEmbedding ((U p).domRestrict f)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j))) →
    ∃ g : M → E5, IsTopologicalImmersion g ∧ ∀ x : M,
      ∃ U : Set M, ∃ V W : Set E5, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ IsOpen W ∧
        ∃ h : MapsTo g U V, ∃ e : V ≃ₜ W,
          range (e ∘ h.restrict) = {z : W | (z : E5) 4 = 0}

/-- Pass from locally flat codimension-one immersion data to a smooth atlas
on the compact topological four-manifold. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace E4 M] (g : M → E5),
    IsTopologicalImmersion g → (∀ x : M,
      ∃ U : Set M, ∃ V W : Set E5, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ IsOpen W ∧
        ∃ h : MapsTo g U V, ∃ e : V ≃ₜ W,
          range (e ∘ h.restrict) = {z : W | (z : E5) 4 = 0}) → Smoothable M

theorem main : H1 → H2 → type_of% @OMA.S_mo_500675.main := by
  intro hflat hsmooth M _ _ _ _ _ _ ⟨f, hf⟩
  obtain ⟨g, hg, hcharts⟩ := hflat M f (finite_separated_sheets f hf)
  exact hsmooth M g hg hcharts

end OMA.R_mo_500675_R1
