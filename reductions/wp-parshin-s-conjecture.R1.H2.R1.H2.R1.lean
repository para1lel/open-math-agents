import OMAReductions.R_wp_parshin_s_conjecture_R1_H2_R1

-- Reduction wp-parshin-s-conjecture.R1.H2.R1.H2.R1 of step wp-parshin-s-conjecture.R1.H2.R1.H2
-- Credit: @para1lel

/-!
Finite Krull Dimension Theorem, Connected-Component Decomposition, High-r Vanishing,
Smooth Artinian Field Classification, and Codimension Split for Higher-Dimensional Parshin Conjecture (dim >= 3)

Proves unconditionally:
1. Noetherianity and Projective Compactness (`isNoetherian_of_smooth_projective`):
   every smooth projective scheme `X ⟶ FieldSpec K` is locally Noetherian and compact, hence
   `IsNoetherian X`.
2. Finite Krull Dimension Theorem (`exists_nat_topologicalKrullDim_of_smooth_projective`):
   rules out `topologicalKrullDim X = ⊤` for every nonempty smooth projective scheme `X` over
   `FieldSpec K`, proving `∃ d : ℕ, topologicalKrullDim X = (d : WithBot ℕ∞)` via finite affine
   open cover and surjective `MvPolynomial` presentation from `LocallyOfFiniteType`.
3. Affine-Simplex Krull Dimension Bound and High-r Vanishing (`topologicalKrullDim_simplex_le`,
   `cycle_eq_zero_of_krullDim_lt_r`): proves `topologicalKrullDim (Simplex X m) ≤ topologicalKrullDim X + m`,
   forcing every admissible cycle with `r > d` to vanish identically for every finite dimension `d`.
4. Exact Scheme-Theoretic Clopen Connected-Component Decomposition (`exists_finite_clopen_connected_cover`,
   `closureIdealIsoOfClopen`, `faceIntersectionIsoOfClopen`, `exact_of_connected_components`):
   decomposes any smooth projective scheme `X` of dimension `≥ 3` into finitely many clopen connected
   smooth projective components `U` of pure finite dimension `d : ℕ` with exact transfer of
   `IsAdmissible` and local-length `faceMultiplicity`.
5. Smooth Artinian Local Algebra Field Theorem and Unconditional Codimension-0 Exactness in
   Dimension 0 (`isField_of_formallySmooth_artinian_local`, `exact_of_krullDim_zero_r_zero`):
   shows every connected `0`-dim component is a single-point affine field scheme and proves
   `r = 0` (`CH^0(Spec L, n + 1) = 0`) exactness unconditionally.

Splits the remaining cases orthogonally:
* `H1`: Lower-dimensional connected clopen components (`dim ≤ 2`) arising inside disconnected
  smooth projective schemes of dimension `≥ 3`: single-point affine field schemes (`dim = 0`,
  `r ≤ -1`), connected curves (`dim = 1`, `r ≤ 1`), or connected surfaces (`dim = 2`, `r ≤ 2`).
* `H2`: Connected smooth projective varieties of finite dimension `d ≥ 3` in codimension `≤ 1`
  (`(d : ℤ) - 1 ≤ r ≤ (d : ℤ)` — Bloch 1986 `CH^0` and `CH^1`).
* `H3`: Connected smooth projective varieties of finite dimension `d ≥ 3` in codimension `≥ 2`
  (`r ≤ (d : ℤ) - 2`, `0 ≤ r + (n + 1)` — genuinely open higher-dimensional Parshin core).
-/

namespace OMA.R_wp_parshin_s_conjecture_R1_H2_R1_H2_R1

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open scoped AlgebraicGeometry BigOperators

noncomputable section

open OMA.S_wp_parshin_s_conjecture

-- Part 1: Noetherianity and Projective Compactness

private lemma algebra_finiteType_mvPolynomial_over_deg0 (K : Type) [Field K] (N : ℕ) :
    letI : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
    Algebra.FiniteType (projectiveGrading K N 0) (MvPolynomial (Fin (N + 1)) K) := by
  classical
  let _ : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
  refine ⟨Finset.univ.image (MvPolynomial.X (R := K)), ?_⟩
  rw [eq_top_iff]
  have hall : ∀ p : MvPolynomial (Fin (N + 1)) K,
      p ∈ Algebra.adjoin (projectiveGrading K N 0)
        ((Finset.univ.image (MvPolynomial.X (R := K)) : Finset (MvPolynomial (Fin (N + 1)) K)) :
          Set (MvPolynomial (Fin (N + 1)) K)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hmem : MvPolynomial.C a ∈ projectiveGrading K N 0 :=
        MvPolynomial.isHomogeneous_C (Fin (N + 1)) a
      have heq : MvPolynomial.C a =
          algebraMap (projectiveGrading K N 0) (MvPolynomial (Fin (N + 1)) K)
            ⟨MvPolynomial.C a, hmem⟩ := rfl
      rw [heq]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | mul_X p j hp =>
      refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  intro p _
  exact hall p

private lemma compactSpace_of_projectiveOver {K : Type} [Field K] {X : Scheme}
    {f : X ⟶ FieldSpec K} (hproj : IsProjectiveOver f) : CompactSpace X := by
  let _ (N : ℕ) : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
  obtain ⟨N, i, hi, -⟩ := hproj
  have : IsClosedImmersion i := hi
  have : Algebra.FiniteType (projectiveGrading K N 0) (MvPolynomial (Fin (N + 1)) K) :=
    algebra_finiteType_mvPolynomial_over_deg0 K N
  have : CompactSpace (Proj (projectiveGrading K N)) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero (projectiveGrading K N))
  exact QuasiCompact.compactSpace_of_compactSpace i

private lemma isNoetherian_of_smooth_projective {K : Type} [Field K] {X : Scheme}
    {f : X ⟶ FieldSpec K} (hsm : Smooth f) (hproj : IsProjectiveOver f) : IsNoetherian X := by
  have : Smooth f := hsm
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := compactSpace_of_projectiveOver hproj
  exact {}

private lemma compactSpace_simplex (X : Scheme) [CompactSpace X] (m : ℕ) :
    CompactSpace (Simplex X m) :=
  QuasiCompact.compactSpace_of_compactSpace (Simplex X m ↘ X)

-- Part 2: Affine-Simplex Krull Dimension Bound and High-`r` Vanishing

private lemma topologicalKrullDim_le_of_open_cover {Y : Type*} [TopologicalSpace Y]
    {d : WithBot ℕ∞}
    (hcov : ∀ y : Y, ∃ W : Opens Y, y ∈ W ∧ topologicalKrullDim W ≤ d) :
    topologicalKrullDim Y ≤ d := by
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  obtain ⟨y₀, hy₀⟩ := (p 0).isIrreducible.nonempty
  obtain ⟨W, hy₀W, hWd⟩ := hcov y₀
  have hmem : ∀ i : Fin (p.length + 1), ⟨y₀, hy₀W⟩ ∈ ((↑) : W → Y) ⁻¹' (p i : Set Y) := by
    intro i
    change y₀ ∈ (p i : Set Y)
    exact p.monotone (Fin.zero_le i) hy₀
  have hpreirr : ∀ i : Fin (p.length + 1),
      IsPreirreducible (((↑) : W → Y) ⁻¹' (p i : Set Y)) := by
    intro i u v hu hv h1 h2
    have hopen := W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
    have h1' : ((p i : Set Y) ∩ (((↑) : W → Y) '' u)).Nonempty := by
      obtain ⟨x, hx1, hx2⟩ := h1
      exact ⟨x.1, hx1, x, hx2, rfl⟩
    have h2' : ((p i : Set Y) ∩ (((↑) : W → Y) '' v)).Nonempty := by
      obtain ⟨x, hx1, hx2⟩ := h2
      exact ⟨x.1, hx1, x, hx2, rfl⟩
    obtain ⟨y, hyi, ⟨x1, hx1u, rfl⟩, ⟨x2, hx2v, hx12⟩⟩ :=
      (p i).isIrreducible.isPreirreducible _ _ (hopen u hu) (hopen v hv) h1' h2'
    have hxeq : x2 = x1 := Subtype.ext hx12
    subst hxeq
    exact ⟨x2, hyi, hx1u, hx2v⟩
  let q_toFun : Fin (p.length + 1) → IrreducibleCloseds W := fun i =>
    ⟨((↑) : W → Y) ⁻¹' (p i : Set Y),
      ⟨⟨⟨y₀, hy₀W⟩, hmem i⟩, hpreirr i⟩,
      (p i).isClosed.preimage continuous_subtype_val⟩
  have hq_strict : StrictMono q_toFun := by
    intro i j hij
    have hle : q_toFun i ≤ q_toFun j := fun x hx => p.monotone hij.le hx
    refine lt_of_le_of_ne hle fun heq => ?_
    have hsub_eq : (W : Set Y) ∩ (p i : Set Y) = (W : Set Y) ∩ (p j : Set Y) := by
      ext x
      constructor
      · rintro ⟨hxW, hxi⟩
        have hx' : (⟨x, hxW⟩ : W) ∈ (q_toFun i : Set W) := hxi
        rw [heq] at hx'
        exact ⟨hxW, hx'⟩
      · rintro ⟨hxW, hxj⟩
        have hx' : (⟨x, hxW⟩ : W) ∈ (q_toFun j : Set W) := hxj
        rw [← heq] at hx'
        exact ⟨hxW, hx'⟩
    have hdense : (p j : Set Y) ⊆ closure ((W : Set Y) ∩ (p j : Set Y)) := by
      intro z hz
      rw [mem_closure_iff]
      intro U hU hzU
      have h1 : ((p j : Set Y) ∩ U).Nonempty := ⟨z, hz, hzU⟩
      have h2 : ((p j : Set Y) ∩ (W : Set Y)).Nonempty :=
        ⟨y₀, p.monotone (Fin.zero_le j) hy₀, hy₀W⟩
      obtain ⟨w, hwpj, hwU, hwW⟩ := (p j).isIrreducible.isPreirreducible U W hU W.isOpen h1 h2
      exact ⟨w, hwU, hwW, hwpj⟩
    have hpj_le : p j ≤ p i := by
      intro z hz
      have hzc : z ∈ closure ((W : Set Y) ∩ (p i : Set Y)) := by
        rw [hsub_eq]; exact hdense hz
      exact (p i).isClosed.closure_subset_iff.mpr Set.inter_subset_right hzc
    exact not_lt_of_ge hpj_le (p.strictMono hij)
  let q : LTSeries (IrreducibleCloseds W) :=
    { length := p.length
      toFun := q_toFun
      step := fun i => hq_strict (Fin.castSucc_lt_succ (i := i)) }
  exact le_trans (le_iSup (fun r : LTSeries (IrreducibleCloseds W) => (r.length : WithBot ℕ∞)) q) hWd

private lemma isHomeomorph_of_scheme_iso {X Y : Scheme} (e : X ≅ Y) :
    IsHomeomorph e.hom.base :=
  (TopCat.homeoOfIso (asIso e.hom.base)).isHomeomorph

private lemma topologicalKrullDim_eq_of_scheme_iso {X Y : Scheme} (e : X ≅ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  (isHomeomorph_of_scheme_iso e).topologicalKrullDim_eq

private lemma range_affineSpace_map_opens {X : Scheme} (U : X.Opens) (m : ℕ) :
    Set.range (AffineSpace.map (Fin m) U.ι) = ((Simplex X m ↘ X) ⁻¹ᵁ U : Set (Simplex X m)) := by
  let j : Simplex U m ⟶ Simplex X m := AffineSpace.map (Fin m) U.ι
  have hj_pb : IsPullback j (Simplex U m ↘ U) (Simplex X m ↘ X) U.ι :=
    AffineSpace.isPullback_map U.ι
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change (Simplex X m ↘ X).base (j.base y) ∈ (U : Set X)
    have hcomm : (Simplex X m ↘ X).base (j.base y) = U.ι.base ((Simplex U m ↘ U).base y) :=
      congrArg (fun φ : Simplex U m ⟶ X => φ.base y) (AffineSpace.map_over U.ι)
    rw [hcomm]
    have hmem : U.ι.base ((Simplex U m ↘ U).base y) ∈ Set.range U.ι := ⟨_, rfl⟩
    rwa [Scheme.Opens.range_ι] at hmem
  · intro hx
    have hx' : (Simplex X m ↘ X).base x ∈ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]; exact hx
    obtain ⟨u, hu⟩ := hx'
    obtain ⟨p, hp1, -⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := Simplex X m ↘ X) (g := U.ι) x u hu.symm
    refine ⟨hj_pb.isoPullback.inv.base p, ?_⟩
    have hfac : hj_pb.isoPullback.inv ≫ j = pullback.fst (Simplex X m ↘ X) U.ι :=
      hj_pb.isoPullback_inv_fst
    exact (congrArg (fun φ : pullback (Simplex X m ↘ X) U.ι ⟶ Simplex X m => φ.base p) hfac).trans hp1

private lemma topologicalKrullDim_spec_eq_ringKrullDim (R : CommRingCat) :
    topologicalKrullDim (Spec R) = ringKrullDim R :=
  PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R

private lemma topologicalKrullDim_simplex_le (X : Scheme) [IsLocallyNoetherian X] (m : ℕ) :
    topologicalKrullDim (Simplex X m) ≤ topologicalKrullDim X + (m : WithBot ℕ∞) := by
  refine topologicalKrullDim_le_of_open_cover fun z => ?_
  obtain ⟨_, ⟨U : X.Opens, hUaff, rfl⟩, hzU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ ((Simplex X m ↘ X).base z)) isOpen_univ
  let W : (Simplex X m).Opens := (Simplex X m ↘ X) ⁻¹ᵁ U
  refine ⟨W, hzU, ?_⟩
  let j : Simplex U m ⟶ Simplex X m := AffineSpace.map (Fin m) U.ι
  have hj_pb : IsPullback j (Simplex U m ↘ U) (Simplex X m ↘ X) U.ι :=
    AffineSpace.isPullback_map U.ι
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj_pb.flip inferInstance
  let e1 : Simplex U m ≅ W :=
    IsOpenImmersion.isoOfRangeEq j W.ι
      (by rw [range_affineSpace_map_opens U m, Scheme.Opens.range_ι])
  let eU : U.toScheme ≅ Spec Γ(X, U) := hUaff.isoSpec
  let e2 : Simplex U m ≅ Simplex (Spec Γ(X, U)) m :=
    { hom := AffineSpace.map (Fin m) eU.hom
      inv := AffineSpace.map (Fin m) eU.inv
      hom_inv_id := by rw [← AffineSpace.map_comp, eU.hom_inv_id, AffineSpace.map_id]
      inv_hom_id := by rw [← AffineSpace.map_comp, eU.inv_hom_id, AffineSpace.map_id] }
  let e3 : Simplex (Spec Γ(X, U)) m ≅ Spec (CommRingCat.of (MvPolynomial (Fin m) Γ(X, U))) :=
    AffineSpace.SpecIso (Fin m) Γ(X, U)
  let e : W.toScheme ≅ Spec (CommRingCat.of (MvPolynomial (Fin m) Γ(X, U))) :=
    e1.symm ≪≫ e2 ≪≫ e3
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hUaff⟩
  change topologicalKrullDim W.toScheme ≤ _
  rw [topologicalKrullDim_eq_of_scheme_iso e]
  rw [topologicalKrullDim_spec_eq_ringKrullDim]
  change ringKrullDim (MvPolynomial (Fin m) Γ(X, U)) ≤ _
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
  rw [Nat.card_fin]
  rw [← topologicalKrullDim_spec_eq_ringKrullDim]
  rw [← topologicalKrullDim_eq_of_scheme_iso eU]
  exact add_le_add (topologicalKrullDim_subspace_le X U) le_rfl

private lemma topologicalKrullDim_closureIdeal_le {Y : Scheme} (v : Y) :
    topologicalKrullDim (closureIdeal v).subscheme ≤ topologicalKrullDim Y :=
  (closureIdeal v).subschemeι.isClosedEmbedding.isInducing.topologicalKrullDim_le

private lemma cycle_eq_zero_of_krullDim_lt_r {X : Scheme} [IsLocallyNoetherian X]
    {d : ℕ} (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    {r : ℤ} {n : ℕ} (hr : (d : ℤ) < r) {a : Cycle X (n + 1)} (ha : SupportedIn r a) :
    a = 0 := by
  refine DFunLike.ext a 0 fun v => ?_
  by_contra hv
  obtain ⟨⟨k, hk_eq, hk_dim⟩, -⟩ := ha v hv
  have hle1 : (k : WithBot ℕ∞) ≤ topologicalKrullDim (Simplex X (n + 1)) := by
    rw [← hk_dim]; exact topologicalKrullDim_closureIdeal_le v
  have hle2 : topologicalKrullDim (Simplex X (n + 1)) ≤ ((d + (n + 1) : ℕ) : WithBot ℕ∞) := by
    refine le_trans (topologicalKrullDim_simplex_le X (n + 1)) ?_
    have hadd : (d : WithBot ℕ∞) + ((n + 1 : ℕ) : WithBot ℕ∞) = ((d + (n + 1) : ℕ) : WithBot ℕ∞) := by
      norm_cast
    rw [← hadd]
    exact add_le_add hdim le_rfl
  have hle3 : (k : WithBot ℕ∞) ≤ ((d + (n + 1) : ℕ) : WithBot ℕ∞) := le_trans hle1 hle2
  have hk_le : k ≤ d + (n + 1) := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hle3)
  omega

-- Part 3: Clopen Connected-Component Decomposition and Exact Bloch Complex Transfer

private lemma isClosedImmersion_opens_ι_of_isClosed {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) : IsClosedImmersion U.ι :=
  IsClosedImmersion.of_isPreimmersion U.ι (by rw [Scheme.Opens.range_ι]; exact hclosed)

private lemma isProjectiveOver_clopen {K : Type} [Field K] {X : Scheme}
    {f : X ⟶ FieldSpec K} (hproj : IsProjectiveOver f) (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) : IsProjectiveOver (U.ι ≫ f) := by
  obtain ⟨N, i, hi, hfac⟩ := hproj
  have : IsClosedImmersion U.ι := isClosedImmersion_opens_ι_of_isClosed U hclosed
  have : IsClosedImmersion i := hi
  exact ⟨N, U.ι ≫ i, inferInstance, by rw [Category.assoc, hfac]⟩

private lemma affineSpace_map_barycentric {S T : Scheme} (g : S ⟶ T) (m : ℕ) (i : Fin (m + 1)) :
    (AffineSpace.map (Fin m) g).appTop (barycentric T m i) = barycentric S m i := by
  unfold barycentric
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero, map_sub, map_one, map_sum, AffineSpace.map_appTop_coord]
  | succ j =>
    simp only [Fin.cases_succ, AffineSpace.map_appTop_coord]

private lemma simplexFace_comp_map {S T : Scheme} (g : S ⟶ T) {m n : ℕ}
    (e : Fin (m + 1) ↪ Fin (n + 1)) :
    simplexFace S e ≫ AffineSpace.map (Fin n) g = AffineSpace.map (Fin m) g ≫ simplexFace T e := by
  classical
  apply AffineSpace.hom_ext
  · rw [Category.assoc, AffineSpace.map_over, Category.assoc]
    unfold simplexFace
    rw [AffineSpace.homOfVector_over_assoc, AffineSpace.homOfVector_over, AffineSpace.map_over]
  · intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    unfold simplexFace
    rw [AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord]
    split_ifs with h
    · exact (affineSpace_map_barycentric g m (Classical.choose h)).symm
    · exact (map_zero _).symm

private lemma closureIdeal_map_of_isClosedImmersion {Y Z : Scheme} (g : Y ⟶ Z)
    [IsClosedImmersion g] (v : Y) :
    (closureIdeal v).map g = closureIdeal (g v) := by
  unfold closureIdeal
  rw [Scheme.IdealSheafData.map_vanishingIdeal]
  congr 1
  ext x
  change x ∈ closure (g '' closure {v}) ↔ x ∈ closure {g v}
  rw [g.isClosedEmbedding.closure_image_eq, closure_closure,
    ← g.isClosedEmbedding.closure_image_eq, Set.image_singleton]

private lemma comap_map_of_isOpenImmersion_isClosedImmersion {Y Z : Scheme} (g : Y ⟶ Z)
    [IsOpenImmersion g] [IsClosedImmersion g] (I : Y.IdealSheafData) :
    (I.map g).comap g = I := by
  ext U : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hpre : g ⁻¹ᵁ (g ''ᵁ U.1) = U.1 := by
    ext x
    change g x ∈ g '' (U.1 : Set Y) ↔ x ∈ (U.1 : Set Y)
    exact g.isOpenEmbedding.injective.mem_set_image
  have Haff : IsAffineOpen (g ⁻¹ᵁ (g ''ᵁ U.1)) := by
    rw [hpre]; exact U.2
  rw [Scheme.IdealSheafData.ideal_map I g ⟨g ''ᵁ U.1, U.2.image_of_isOpenImmersion g⟩ Haff]
  rw [Ideal.comap_comap]
  have hcomp : ((g.app (g ''ᵁ U.1)) ≫ Y.presheaf.map (eqToHom hpre.symm).op) =
      (g.appIso U.1).hom := by
    simpa using (Scheme.Hom.appIso_hom g U.1).symm
  have hcomp2 : (g.appIso U.1).inv ≫ g.app (g ''ᵁ U.1) = Y.presheaf.map (eqToHom hpre).op := by
    rw [Iso.inv_comp_eq]
    have h1 := congrArg (fun φ => φ ≫ Y.presheaf.map (eqToHom hpre).op) hcomp
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id, Category.comp_id] at h1
    exact h1
  have haux : ∀ (V : Y.affineOpens) (hVU : V.1 = U.1),
      (I.ideal V).comap (Y.presheaf.map (eqToHom hVU).op).hom = I.ideal U := by
    intro V hVU
    have hEq : V = U := Subtype.ext hVU
    subst hEq
    simp
  have hring : ((g.app (g ''ᵁ U.1)).hom).comp (g.appIso U.1).inv.hom =
      (Y.presheaf.map (eqToHom hpre).op).hom := congrArg CommRingCat.Hom.hom hcomp2
  rw [hring]
  exact haux ⟨g ⁻¹ᵁ (g ''ᵁ U.1), Haff⟩ hpre

private lemma subscheme_eqToIso_hom_subschemeι {Y : Scheme} {I J : Y.IdealSheafData} (h : I = J) :
    (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι = I.subschemeι := by
  subst h
  simp

private def closureIdealIsoOfClopen {Y Z : Scheme} (g : Y ⟶ Z)
    [IsOpenImmersion g] [IsClosedImmersion g] (v : Y) :
    (closureIdeal v).subscheme ≅ (closureIdeal (g v)).subscheme := by
  have hcomap : (closureIdeal (g v)).comap g = closureIdeal v := by
    rw [← closureIdeal_map_of_isClosedImmersion g v]
    exact comap_map_of_isOpenImmersion_isClosedImmersion g (closureIdeal v)
  let e1 : (closureIdeal v).subscheme ≅ ((closureIdeal (g v)).comap g).subscheme :=
    eqToIso (congrArg Scheme.IdealSheafData.subscheme hcomap.symm)
  let e2 : ((closureIdeal (g v)).comap g).subscheme ≅
      pullback g (closureIdeal (g v)).subschemeι :=
    (closureIdeal (g v)).comapIso g
  haveI : IsOpenImmersion (pullback.snd g (closureIdeal (g v)).subschemeι) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback g (closureIdeal (g v)).subschemeι)
      inferInstance
  have htop : (pullback.snd g (closureIdeal (g v)).subschemeι).opensRange = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz_mem : (closureIdeal (g v)).subschemeι z ∈ Set.range g := by
      have hz1 : (closureIdeal (g v)).subschemeι z ∈ closure {g v} := by
        have hr : Set.range (closureIdeal (g v)).subschemeι = closure {g v} := by
          rw [Scheme.IdealSheafData.range_subschemeι]; rfl
        rw [← hr]
        exact ⟨z, rfl⟩
      exact g.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨v, rfl⟩) hz1
    obtain ⟨y, hy⟩ := hz_mem
    obtain ⟨w, -, hw2⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := g) (g := (closureIdeal (g v)).subschemeι)
        y z hy
    exact ⟨w, hw2⟩
  haveI : IsIso (pullback.snd g (closureIdeal (g v)).subschemeι) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ htop
  exact e1 ≪≫ e2 ≪≫ asIso (pullback.snd g (closureIdeal (g v)).subschemeι)

private lemma closureIdealIsoOfClopen_hom_subschemeι {Y Z : Scheme} (g : Y ⟶ Z)
    [IsOpenImmersion g] [IsClosedImmersion g] (v : Y) :
    (closureIdealIsoOfClopen g v).hom ≫ (closureIdeal (g v)).subschemeι =
      (closureIdeal v).subschemeι ≫ g := by
  have hcomap : (closureIdeal (g v)).comap g = closureIdeal v := by
    rw [← closureIdeal_map_of_isClosedImmersion g v]
    exact comap_map_of_isOpenImmersion_isClosedImmersion g (closureIdeal v)
  dsimp only [closureIdealIsoOfClopen, Iso.trans_hom, asIso_hom]
  rw [Category.assoc, Category.assoc, ← pullback.condition]
  rw [Scheme.IdealSheafData.comapIso_hom_fst_assoc]
  rw [reassoc_of% (subscheme_eqToIso_hom_subschemeι hcomap.symm)]

private def faceIntersectionIsoOfClopen {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1))
    (v : Simplex U n) :
    faceIntersection e v ≅ faceIntersection e (AffineSpace.map (Fin n) U.ι v) := by
  unfold faceIntersection
  haveI : IsClosedImmersion U.ι := isClosedImmersion_opens_ι_of_isClosed U hclosed
  let jm : Simplex U m ⟶ Simplex X m := AffineSpace.map (Fin m) U.ι
  let jn : Simplex U n ⟶ Simplex X n := AffineSpace.map (Fin n) U.ι
  haveI : IsOpenImmersion jm :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin m) U.ι).flip inferInstance
  haveI : IsOpenImmersion jn :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin n) U.ι).flip inferInstance
  haveI : IsClosedImmersion jn :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin n) U.ι).flip inferInstance
  let ev : (closureIdeal v).subscheme ≅ (closureIdeal (jn v)).subscheme :=
    closureIdealIsoOfClopen jn v
  have hev : ev.hom ≫ (closureIdeal (jn v)).subschemeι = (closureIdeal v).subschemeι ≫ jn :=
    closureIdealIsoOfClopen_hom_subschemeι jn v
  have hface : simplexFace U e ≫ jn = jm ≫ simplexFace X e := simplexFace_comp_map U.ι e
  let toHom : pullback (closureIdeal v).subschemeι (simplexFace U e) ⟶
      pullback (closureIdeal (jn v)).subschemeι (simplexFace X e) :=
    pullback.lift
      (pullback.fst (closureIdeal v).subschemeι (simplexFace U e) ≫ ev.hom)
      (pullback.snd (closureIdeal v).subschemeι (simplexFace U e) ≫ jm)
      (by
        rw [Category.assoc, hev, Category.assoc, ← hface, pullback.condition_assoc])
  have hrange : Set.range (pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e)) ⊆
      Set.range jm := by
    rw [range_affineSpace_map_opens U m]
    rintro _ ⟨y, rfl⟩
    change (Simplex X m ↘ X).base
      ((pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e)).base y) ∈ (U : Set X)
    have h1 : (simplexFace X e ≫ (Simplex X n ↘ X)) = (Simplex X m ↘ X) := by
      unfold simplexFace; exact AffineSpace.homOfVector_over _ _
    have h2 : (Simplex X m ↘ X).base
        ((pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e)).base y) =
        (Simplex X n ↘ X).base
          ((closureIdeal (jn v)).subschemeι.base
            ((pullback.fst (closureIdeal (jn v)).subschemeι (simplexFace X e)).base y)) :=
      congrArg (fun φ : pullback (closureIdeal (jn v)).subschemeι (simplexFace X e) ⟶ X => φ.base y)
        (by rw [← h1, ← Category.assoc, ← pullback.condition, Category.assoc] :
          pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e) ≫ (Simplex X m ↘ X) =
          pullback.fst (closureIdeal (jn v)).subschemeι (simplexFace X e) ≫
            (closureIdeal (jn v)).subschemeι ≫ (Simplex X n ↘ X))
    rw [h2]
    let z0 := (pullback.fst (closureIdeal (jn v)).subschemeι (simplexFace X e)).base y
    have h3 : (closureIdeal (jn v)).subschemeι.base z0 ∈ Set.range jn := by
      have hz1 : (closureIdeal (jn v)).subschemeι.base z0 ∈ closure {jn v} := by
        have hr : Set.range (closureIdeal (jn v)).subschemeι = closure {jn v} := by
          rw [Scheme.IdealSheafData.range_subschemeι]; rfl
        rw [← hr]
        exact ⟨z0, rfl⟩
      exact jn.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨v, rfl⟩) hz1
    rw [range_affineSpace_map_opens U n] at h3
    exact h3
  let gLift : pullback (closureIdeal (jn v)).subschemeι (simplexFace X e) ⟶ Simplex U m :=
    IsOpenImmersion.lift jm (pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e)) hrange
  have hgLift : gLift ≫ jm = pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e) :=
    IsOpenImmersion.lift_fac jm _ hrange
  have hcomm_inv :
      (pullback.fst (closureIdeal (jn v)).subschemeι (simplexFace X e) ≫ ev.inv) ≫
        (closureIdeal v).subschemeι = gLift ≫ simplexFace U e := by
    rw [← cancel_mono jn]
    rw [Category.assoc, Category.assoc, ← hev, Iso.inv_hom_id_assoc,
      Category.assoc, hface, reassoc_of% hgLift, pullback.condition]
  let toInv : pullback (closureIdeal (jn v)).subschemeι (simplexFace X e) ⟶
      pullback (closureIdeal v).subschemeι (simplexFace U e) :=
    pullback.lift
      (pullback.fst (closureIdeal (jn v)).subschemeι (simplexFace X e) ≫ ev.inv)
      gLift hcomm_inv
  refine ⟨toHom, toInv, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      change toHom ≫ (toInv ≫ pullback.fst _ _) = _
      rw [pullback.lift_fst, ← Category.assoc toHom, pullback.lift_fst,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [← cancel_mono jm, Category.assoc, Category.assoc, Category.id_comp]
      change toHom ≫ ((toInv ≫ pullback.snd _ _) ≫ jm) = _
      rw [pullback.lift_snd, hgLift]
      exact pullback.lift_snd _ _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      change toInv ≫ (toHom ≫ pullback.fst _ _) = _
      rw [pullback.lift_fst, ← Category.assoc toInv, pullback.lift_fst,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [Category.assoc, Category.id_comp]
      change toInv ≫ (toHom ≫ pullback.snd _ _) = _
      rw [pullback.lift_snd, ← Category.assoc toInv, pullback.lift_snd, hgLift]

private lemma faceIntersectionIsoOfClopen_hom_snd {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1))
    (v : Simplex U n) :
    (faceIntersectionIsoOfClopen U hclosed e v).hom ≫
      pullback.snd (closureIdeal (AffineSpace.map (Fin n) U.ι v)).subschemeι (simplexFace X e) =
      pullback.snd (closureIdeal v).subschemeι (simplexFace U e) ≫
        AffineSpace.map (Fin m) U.ι := by
  dsimp only [faceIntersectionIsoOfClopen]
  exact pullback.lift_snd _ _ _

private lemma order_krullDim_eq_of_orderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    Order.krullDim α = Order.krullDim β :=
  le_antisymm
    (Order.krullDim_le_of_strictMono e e.strictMono)
    (Order.krullDim_le_of_strictMono e.symm e.symm.strictMono)

private lemma module_length_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Module.length R R = Module.length S S := by
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  have hid1 : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
    ext x; exact e.symm_apply_apply x
  have hid2 : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by
    ext x; exact e.apply_symm_apply x
  let φ : Ideal R ≃o Ideal S :=
    { toFun := Ideal.map e.toRingHom
      invFun := Ideal.map e.symm.toRingHom
      left_inv := fun I => by rw [Ideal.map_map, hid1, Ideal.map_id]
      right_inv := fun J => by rw [Ideal.map_map, hid2, Ideal.map_id]
      map_rel_iff' := fun {I J} => by
        constructor
        · intro h
          have h' : Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom I) ≤
              Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom J) := Ideal.map_mono h
          rwa [Ideal.map_map, Ideal.map_map, hid1, Ideal.map_id, Ideal.map_id] at h'
        · exact fun h => Ideal.map_mono h }
  exact order_krullDim_eq_of_orderIso φ

private lemma dimensionIs_iff_of_iso {Y Z : Scheme} (e : Y ≅ Z) {d : ℤ} :
    DimensionIs Y d ↔ DimensionIs Z d := by
  unfold DimensionIs
  rw [topologicalKrullDim_eq_of_scheme_iso e]

private lemma dimensionAtMost_iff_of_iso {Y Z : Scheme} (e : Y ≅ Z) {d : ℤ} :
    DimensionAtMost Y d ↔ DimensionAtMost Z d := by
  unfold DimensionAtMost
  rw [topologicalKrullDim_eq_of_scheme_iso e]
  have he : IsEmpty Y ↔ IsEmpty Z :=
    ⟨fun h => ⟨fun z => h.false (e.inv.base z)⟩, fun h => ⟨fun y => h.false (e.hom.base y)⟩⟩
  rw [he]

private lemma isAdmissible_map_iff_of_clopen {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) {r : ℤ} {n : ℕ} (v : Simplex U n) :
    IsAdmissible r (AffineSpace.map (Fin n) U.ι v) ↔ IsAdmissible r v := by
  have : IsClosedImmersion U.ι := isClosedImmersion_opens_ι_of_isClosed U hclosed
  let jn : Simplex U n ⟶ Simplex X n := AffineSpace.map (Fin n) U.ι
  have : IsOpenImmersion jn :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin n) U.ι).flip inferInstance
  have : IsClosedImmersion jn :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin n) U.ι).flip inferInstance
  unfold IsAdmissible
  rw [← dimensionIs_iff_of_iso (closureIdealIsoOfClopen jn v)]
  refine and_congr Iff.rfl (forall_congr' fun m => forall_congr' fun e => ?_)
  exact (dimensionAtMost_iff_of_iso (faceIntersectionIsoOfClopen U hclosed e v)).symm

private lemma faceMultiplicity_map_map_of_clopen {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) {m n : ℕ} (r : ℤ) (e : Fin (m + 1) ↪ Fin (n + 1))
    (v : Simplex U n) (w : Simplex U m) :
    faceMultiplicity r e (AffineSpace.map (Fin n) U.ι v) (AffineSpace.map (Fin m) U.ι w) =
      faceMultiplicity r e v w := by
  classical
  have : IsClosedImmersion U.ι := isClosedImmersion_opens_ι_of_isClosed U hclosed
  let jm : Simplex U m ⟶ Simplex X m := AffineSpace.map (Fin m) U.ι
  let jn : Simplex U n ⟶ Simplex X n := AffineSpace.map (Fin n) U.ι
  have : IsOpenImmersion jm :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin m) U.ι).flip inferInstance
  have : IsClosedImmersion jm :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin m) U.ι).flip inferInstance
  have : IsOpenImmersion jn :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin n) U.ι).flip inferInstance
  have : IsClosedImmersion jn :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin n) U.ι).flip inferInstance
  let φ : faceIntersection e v ≅ faceIntersection e (jn v) :=
    faceIntersectionIsoOfClopen U hclosed e v
  have hφ_snd : φ.hom ≫ pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e) =
      pullback.snd (closureIdeal v).subschemeι (simplexFace U e) ≫ jm :=
    faceIntersectionIsoOfClopen_hom_snd U hclosed e v
  have hdim_iff : DimensionIs (closureIdeal (jm w)).subscheme (r + m) ↔
      DimensionIs (closureIdeal w).subscheme (r + m) :=
    (dimensionIs_iff_of_iso (closureIdealIsoOfClopen jm w)).symm
  have hex_iff : (∃ y : faceIntersection e (jn v),
      (pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e)) y = jm w) ↔
      (∃ y : faceIntersection e v,
        (pullback.snd (closureIdeal v).subschemeι (simplexFace U e)) y = w) := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨φ.inv.base y, ?_⟩
      apply jm.isOpenEmbedding.injective
      have h1 : (pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e)).base
          (φ.hom.base (φ.inv.base y)) =
          jm.base ((pullback.snd (closureIdeal v).subschemeι (simplexFace U e)).base (φ.inv.base y)) :=
        congrArg (fun ψ : faceIntersection e v ⟶ Simplex X m => ψ.base (φ.inv.base y)) hφ_snd
      have h2 : φ.hom.base (φ.inv.base y) = y :=
        congrArg (fun ψ : faceIntersection e (jn v) ⟶ faceIntersection e (jn v) => ψ.base y)
          φ.inv_hom_id
      rw [h2, hy] at h1
      exact h1.symm
    · rintro ⟨y, hy⟩
      refine ⟨φ.hom.base y, ?_⟩
      have h1 := congrArg (fun ψ : faceIntersection e v ⟶ Simplex X m => ψ.base y) hφ_snd
      exact h1.trans (congrArg jm.base hy)
  unfold faceMultiplicity
  dsimp only
  split_ifs with hX hU hU
  · let yU := Classical.choose hU.2
    let yX := Classical.choose hX.2
    have hyU : (pullback.snd (closureIdeal v).subschemeι (simplexFace U e)).base yU = w :=
      Classical.choose_spec hU.2
    have hyX : (pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e)).base yX = jm w :=
      Classical.choose_spec hX.2
    have : IsClosedImmersion (pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e)) :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (closureIdeal (jn v)).subschemeι (simplexFace X e)) inferInstance
    have hy_eq : φ.hom.base yU = yX := by
      apply (pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e)).isClosedEmbedding.injective
      have h1 := congrArg (fun ψ : faceIntersection e v ⟶ Simplex X m => ψ.base yU) hφ_snd
      exact h1.trans ((congrArg jm.base hyU).trans hyX.symm)
    have hstalk_iso : (faceIntersection e (jn v)).presheaf.stalk yX ≅
        (faceIntersection e v).presheaf.stalk yU :=
      eqToIso (congrArg (faceIntersection e (jn v)).presheaf.stalk hy_eq.symm) ≪≫
        asIso (φ.hom.stalkMap yU)
    have hlen := module_length_eq_of_ringEquiv hstalk_iso.commRingCatIsoToRingEquiv
    exact congrArg ENat.toNat hlen
  · exfalso; exact hU ⟨hdim_iff.mp hX.1, hex_iff.mp hX.2⟩
  · exfalso; exact hX ⟨hdim_iff.mpr hU.1, hex_iff.mpr hU.2⟩
  · rfl

private lemma faceMultiplicity_map_of_not_mem {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) {m n : ℕ} (r : ℤ) (e : Fin (m + 1) ↪ Fin (n + 1))
    (v : Simplex U n) (w : Simplex X m)
    (hw : w ∉ Set.range (AffineSpace.map (Fin m) U.ι)) :
    faceMultiplicity r e (AffineSpace.map (Fin n) U.ι v) w = 0 := by
  classical
  have : IsClosedImmersion U.ι := isClosedImmersion_opens_ι_of_isClosed U hclosed
  let jn : Simplex U n ⟶ Simplex X n := AffineSpace.map (Fin n) U.ι
  have : IsClosedImmersion jn :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin n) U.ι).flip inferInstance
  unfold faceMultiplicity
  dsimp only
  split_ifs with h
  · exfalso
    obtain ⟨y, hy⟩ := h.2
    apply hw
    rw [range_affineSpace_map_opens U m]
    change (Simplex X m ↘ X).base w ∈ (U : Set X)
    rw [← hy]
    have h1 : simplexFace X e ≫ (Simplex X n ↘ X) = (Simplex X m ↘ X) := by
      unfold simplexFace; exact AffineSpace.homOfVector_over _ _
    let y' : ↥(pullback (closureIdeal (jn v)).subschemeι (simplexFace X e)) := y
    have h2 : (Simplex X m ↘ X).base
        ((pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e)).base y') =
        (Simplex X n ↘ X).base
          ((closureIdeal (jn v)).subschemeι.base
            ((pullback.fst (closureIdeal (jn v)).subschemeι (simplexFace X e)).base y')) :=
      congrArg (fun φ : pullback (closureIdeal (jn v)).subschemeι (simplexFace X e) ⟶ X => φ.base y')
        (by rw [← h1, ← Category.assoc, ← pullback.condition, Category.assoc] :
          pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e) ≫ (Simplex X m ↘ X) =
          pullback.fst (closureIdeal (jn v)).subschemeι (simplexFace X e) ≫
            (closureIdeal (jn v)).subschemeι ≫ (Simplex X n ↘ X))
    change (Simplex X m ↘ X).base
      ((pullback.snd (closureIdeal (jn v)).subschemeι (simplexFace X e)).base y') ∈ (U : Set X)
    rw [h2]
    let z0 := (pullback.fst (closureIdeal (jn v)).subschemeι (simplexFace X e)).base y'
    have h3 : (closureIdeal (jn v)).subschemeι.base z0 ∈ Set.range jn := by
      have hz1 : (closureIdeal (jn v)).subschemeι.base z0 ∈ closure {jn v} := by
        have hr : Set.range (closureIdeal (jn v)).subschemeι = closure {jn v} := by
          rw [Scheme.IdealSheafData.range_subschemeι]; rfl
        rw [← hr]
        exact ⟨z0, rfl⟩
      exact jn.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨v, rfl⟩) hz1
    rw [range_affineSpace_map_opens U n] at h3
    exact h3
  · rfl

-- Part 3b: Cycle Linearity, Clopen Pushforward/Pullback, and Connected-Component Cover

private lemma finite_support_of_compactSpace {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (a : Function.locallyFinsupp Y ℚ) : (Function.support a).Finite := by
  have hopen : ∀ z : Y, ∃ U : Set Y, IsOpen U ∧ z ∈ U ∧ (U ∩ Function.support a).Finite := by
    intro z
    obtain ⟨t, ht, hfin⟩ := a.supportLocallyFiniteWithinDomain' z (Set.mem_univ z)
    obtain ⟨U, hUt, hUopen, hzU⟩ := mem_nhds_iff.mp ht
    exact ⟨U, hUopen, hzU, hfin.subset (Set.inter_subset_inter_left _ hUt)⟩
  choose U hUopen hzU hUfin using hopen
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen fun z _ =>
    Set.mem_iUnion.mpr ⟨z, hzU z⟩
  have hsub : Function.support a ⊆ ⋃ z ∈ s, (U z ∩ Function.support a) := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Set.mem_iUnion₂.mpr ⟨z, hz, hxz, hx⟩
  exact (s.finite_toSet.biUnion fun z _ => hUfin z).subset hsub

private lemma supportedIn_zero' {X : Scheme} {m : ℕ} (r : ℤ) :
    SupportedIn r (0 : Cycle X m) := fun _ hv => absurd rfl hv

private lemma supportedIn_add {X : Scheme} {m : ℕ} {r : ℤ} {a b : Cycle X m}
    (ha : SupportedIn r a) (hb : SupportedIn r b) : SupportedIn r (a + b) := by
  intro v hv
  by_cases hav : a v = 0
  · apply hb v
    intro hbv
    apply hv
    change a v + b v = 0
    rw [hav, hbv, add_zero]
  · exact ha v hav

private lemma supportedIn_finset_sum {X : Scheme} {m : ℕ} {r : ℤ} {ι : Type*}
    (s : Finset ι) (f : ι → Cycle X m) (hf : ∀ i ∈ s, SupportedIn r (f i)) :
    SupportedIn r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportedIn_zero' r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact supportedIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma cycle_finset_sum_apply {X : Scheme} {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Cycle X m) (x : Simplex X m) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Function.locallyFinsuppWithin.coe_add,
      Pi.add_apply, ih]

private lemma boundaryCoeff_zero' {X : Scheme} {n : ℕ} (r : ℤ) (w : Simplex X n) :
    boundaryCoeff r (0 : Cycle X (n + 1)) w = 0 := by
  unfold boundaryCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : (fun v : Simplex X (n + 1) =>
      (0 : Cycle X (n + 1)) v * (faceMultiplicity r i.succAboveEmb v w : ℚ)) = fun _ => 0 :=
    funext fun _ => zero_mul _
  rw [hz, finsum_zero, mul_zero]

private lemma boundaryCoeff_add {X : Scheme} [CompactSpace X] {n : ℕ} (r : ℤ)
    (a b : Cycle X (n + 1)) (w : Simplex X n) :
    boundaryCoeff r (a + b) w = boundaryCoeff r a w + boundaryCoeff r b w := by
  have : CompactSpace (Simplex X (n + 1)) := compactSpace_simplex X (n + 1)
  unfold boundaryCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add]
  congr 1
  have hfa : (Function.support fun v => a v * (faceMultiplicity r i.succAboveEmb v w : ℚ)).Finite :=
    (finite_support_of_compactSpace a).subset fun v hv => fun hav => hv (by simp [hav])
  have hfb : (Function.support fun v => b v * (faceMultiplicity r i.succAboveEmb v w : ℚ)).Finite :=
    (finite_support_of_compactSpace b).subset fun v hv => fun hbv => hv (by simp [hbv])
  have hfun : (fun v => (a + b) v * (faceMultiplicity r i.succAboveEmb v w : ℚ)) =
      fun v => a v * (faceMultiplicity r i.succAboveEmb v w : ℚ) +
        b v * (faceMultiplicity r i.succAboveEmb v w : ℚ) := by
    ext v
    change (a v + b v) * _ = _
    ring
  rw [hfun, finsum_add_distrib hfa hfb]

private lemma boundaryCoeff_finset_sum {X : Scheme} [CompactSpace X] {n : ℕ} (r : ℤ) {ι : Type*}
    (s : Finset ι) (f : ι → Cycle X (n + 1)) (w : Simplex X n) :
    boundaryCoeff r (∑ i ∈ s, f i) w = ∑ i ∈ s, boundaryCoeff r (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundaryCoeff_zero' r w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, boundaryCoeff_add, ih]

private def restrictCycle {X : Scheme} (U : X.Opens) {m : ℕ} (a : Cycle X m) : Cycle U m :=
  let j : Simplex U m ⟶ Simplex X m := AffineSpace.map (Fin m) U.ι
  haveI : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin m) U.ι).flip inferInstance
  { toFun := fun v => a (j v)
    supportWithinDomain' := Set.subset_univ _
    supportLocallyFiniteWithinDomain' := fun v _ => by
      obtain ⟨t, ht, hfin⟩ := a.supportLocallyFiniteWithinDomain' (j v) (Set.mem_univ _)
      refine ⟨j.base ⁻¹' t, j.continuous.continuousAt ht, ?_⟩
      have hsub : j.base ⁻¹' t ∩ Function.support (fun u => a (j u)) ⊆
          j.base ⁻¹' (t ∩ Function.support a) := by
        rintro u ⟨hu1, hu2⟩
        exact ⟨hu1, hu2⟩
      exact (hfin.preimage j.isOpenEmbedding.injective.injOn).subset hsub }

private lemma restrictCycle_apply {X : Scheme} (U : X.Opens) {m : ℕ} (a : Cycle X m)
    (v : Simplex U m) :
    restrictCycle U a v = a (AffineSpace.map (Fin m) U.ι v) := rfl

private def pushforwardCycle {X : Scheme} (U : X.Opens) (hclosed : IsClosed (U : Set X))
    {m : ℕ} (b : Cycle U m) : Cycle X m := by
  classical
  haveI : IsClosedImmersion U.ι := isClosedImmersion_opens_ι_of_isClosed U hclosed
  let j : Simplex U m ⟶ Simplex X m := AffineSpace.map (Fin m) U.ι
  haveI hj_open : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin m) U.ι).flip inferInstance
  haveI hj_closed : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin m) U.ι).flip inferInstance
  let f : Simplex X m → ℚ := fun x =>
    if h : ∃ v : Simplex U m, j v = x then b (Classical.choose h) else 0
  refine
    { toFun := f
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' := fun x _ => ?_ }
  by_cases hx : ∃ v : Simplex U m, j v = x
  · obtain ⟨v, rfl⟩ := hx
    obtain ⟨t, ht, hfin⟩ := b.supportLocallyFiniteWithinDomain' v (Set.mem_univ _)
    refine ⟨j.base '' t, j.isOpenEmbedding.isOpenMap.image_mem_nhds ht, ?_⟩
    have hsub : j.base '' t ∩ Function.support f ⊆ j.base '' (t ∩ Function.support b) := by
      rintro _ ⟨⟨u, hut, rfl⟩, hfu⟩
      refine ⟨u, ⟨hut, ?_⟩, rfl⟩
      change b u ≠ 0
      intro hbu
      apply hfu
      dsimp only [f]
      rw [dif_pos ⟨u, rfl⟩]
      have hch : Classical.choose (⟨u, rfl⟩ : ∃ w, j w = j u) = u :=
        j.isOpenEmbedding.injective (Classical.choose_spec (⟨u, rfl⟩ : ∃ w, j w = j u))
      rw [hch]
      exact hbu
    exact (hfin.image j.base).subset hsub
  · refine ⟨(Set.range j.base)ᶜ, j.isClosedEmbedding.isClosed_range.isOpen_compl.mem_nhds hx, ?_⟩
    have hempty : (Set.range j.base)ᶜ ∩ Function.support f = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_range, Function.mem_support,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hnot hfy
      apply hfy
      dsimp only [f]
      exact dif_neg hnot
    rw [hempty]
    exact Set.finite_empty

private lemma pushforwardCycle_apply_map {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) {m : ℕ} (b : Cycle U m) (v : Simplex U m) :
    pushforwardCycle U hclosed b (AffineSpace.map (Fin m) U.ι v) = b v := by
  classical
  let j : Simplex U m ⟶ Simplex X m := AffineSpace.map (Fin m) U.ι
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin m) U.ι).flip inferInstance
  change (if h : ∃ u : Simplex U m, j u = j v then b (Classical.choose h) else 0) = b v
  rw [dif_pos ⟨v, rfl⟩]
  congr 1
  exact j.isOpenEmbedding.injective (Classical.choose_spec (⟨v, rfl⟩ : ∃ u, j u = j v))

private lemma pushforwardCycle_apply_of_not_mem {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) {m : ℕ} (b : Cycle U m) (x : Simplex X m)
    (hx : x ∉ Set.range (AffineSpace.map (Fin m) U.ι)) :
    pushforwardCycle U hclosed b x = 0 := by
  classical
  change (if h : ∃ u : Simplex U m, AffineSpace.map (Fin m) U.ι u = x then
    b (Classical.choose h) else 0) = 0
  exact dif_neg hx

private lemma supportedIn_restrictCycle {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) {r : ℤ} {m : ℕ} {a : Cycle X m}
    (ha : SupportedIn r a) : SupportedIn r (restrictCycle U a) := by
  intro v hv
  rw [← isAdmissible_map_iff_of_clopen U hclosed]
  exact ha (AffineSpace.map (Fin m) U.ι v) (by simpa [restrictCycle_apply] using hv)

private lemma supportedIn_pushforwardCycle {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) {r : ℤ} {m : ℕ} {b : Cycle U m}
    (hb : SupportedIn r b) : SupportedIn r (pushforwardCycle U hclosed b) := by
  intro x hx
  by_cases hmem : x ∈ Set.range (AffineSpace.map (Fin m) U.ι)
  · obtain ⟨v, rfl⟩ := hmem
    rw [isAdmissible_map_iff_of_clopen U hclosed]
    apply hb v
    rwa [pushforwardCycle_apply_map] at hx
  · exact absurd (pushforwardCycle_apply_of_not_mem U hclosed b x hmem) hx

private lemma finsum_comp_of_support_subset_range {α β : Type*} {j : α → β}
    (hj : Function.Injective j) {f : β → ℚ} (hsupp : Function.support f ⊆ Set.range j) :
    (∑ᶠ b, f b) = ∑ᶠ a, f (j a) := by
  classical
  by_cases hfin : (Function.support f).Finite
  · have hfin' : (Function.support (fun a => f (j a))).Finite := by
      have heq : Function.support (fun a => f (j a)) = j ⁻¹' Function.support f := rfl
      rw [heq]
      exact hfin.preimage hj.injOn
    rw [finsum_eq_sum _ hfin, finsum_eq_sum _ hfin']
    have himg : hfin'.toFinset.image j = hfin.toFinset := by
      ext b
      simp only [Finset.mem_image, Set.Finite.mem_toFinset, Function.mem_support]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hb
        obtain ⟨a, rfl⟩ := hsupp hb
        exact ⟨a, hb, rfl⟩
    rw [← himg, Finset.sum_image (fun a1 _ a2 _ h => hj h)]
  · have hfin' : ¬ (Function.support (fun a => f (j a))).Finite := by
      intro hf'
      apply hfin
      have hsub : Function.support f ⊆ j '' Function.support (fun a => f (j a)) := by
        intro b hb
        obtain ⟨a, rfl⟩ := hsupp hb
        exact ⟨a, hb, rfl⟩
      exact (hf'.image j).subset hsub
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support hfin']

private lemma boundaryCoeff_pushforwardCycle_map {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) {r : ℤ} {n : ℕ} (b : Cycle U (n + 1))
    (w : Simplex U n) :
    boundaryCoeff r (pushforwardCycle U hclosed b) (AffineSpace.map (Fin n) U.ι w) =
      boundaryCoeff r b w := by
  let j := AffineSpace.map (Fin (n + 1)) U.ι
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := Fin (n + 1)) U.ι).flip
      inferInstance
  unfold boundaryCoeff
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hsupp : Function.support (fun x => pushforwardCycle U hclosed b x *
      (faceMultiplicity r i.succAboveEmb x (AffineSpace.map (Fin n) U.ι w) : ℚ)) ⊆ Set.range j := by
    intro x hx
    by_contra hnot
    apply hx
    dsimp only
    rw [pushforwardCycle_apply_of_not_mem U hclosed b x hnot, zero_mul]
  rw [finsum_comp_of_support_subset_range j.isOpenEmbedding.injective hsupp]
  refine finsum_congr fun v => ?_
  rw [pushforwardCycle_apply_map U hclosed, faceMultiplicity_map_map_of_clopen U hclosed]

private lemma boundaryCoeff_pushforwardCycle_of_not_mem {X : Scheme} (U : X.Opens)
    (hclosed : IsClosed (U : Set X)) {r : ℤ} {n : ℕ} (b : Cycle U (n + 1))
    (w : Simplex X n) (hw : w ∉ Set.range (AffineSpace.map (Fin n) U.ι)) :
    boundaryCoeff r (pushforwardCycle U hclosed b) w = 0 := by
  let j := AffineSpace.map (Fin (n + 1)) U.ι
  unfold boundaryCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : ∀ x, pushforwardCycle U hclosed b x * (faceMultiplicity r i.succAboveEmb x w : ℚ) = 0 := by
    intro x
    by_cases hx : x ∈ Set.range j
    · obtain ⟨v, rfl⟩ := hx
      rw [faceMultiplicity_map_of_not_mem U hclosed r i.succAboveEmb v w hw, Nat.cast_zero, mul_zero]
    · rw [pushforwardCycle_apply_of_not_mem U hclosed b x hx, zero_mul]
  simp only [hz, finsum_zero, mul_zero]

private lemma exists_finite_clopen_connected_cover (X : Scheme) [NoetherianSpace X] :
    ∃ ℱ : Finset X.Opens,
      (∀ U ∈ ℱ, IsClosed (U : Set X) ∧ Nonempty U ∧ ConnectedSpace U) ∧
      (∀ U ∈ ℱ, ∀ V ∈ ℱ, U ≠ V → Disjoint (U : Set X) (V : Set X)) ∧
      (∀ x : X, ∃ U ∈ ℱ, x ∈ U) := by
  classical
  have hfin_irr : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hcc_eq : ∀ x : X,
      connectedComponent x = ⋃ Z ∈ {Z ∈ irreducibleComponents X | Z ⊆ connectedComponent x}, Z := by
    intro x
    ext y
    constructor
    · intro hy
      refine Set.mem_biUnion ?_ mem_irreducibleComponent
      refine ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩
      have hconn : _root_.IsConnected (irreducibleComponent y) :=
        isIrreducible_irreducibleComponent.isConnected
      have hsub : irreducibleComponent y ⊆ connectedComponent y :=
        hconn.subset_connectedComponent mem_irreducibleComponent
      rwa [← connectedComponent_eq hy] at hsub
    · intro hy
      obtain ⟨Z, ⟨-, hZsub⟩, hyZ⟩ := Set.mem_iUnion₂.mp hy
      exact hZsub hyZ
  have hcc_closed : ∀ x : X, IsClosed (connectedComponent x) := by
    intro x
    rw [hcc_eq x]
    refine (hfin_irr.subset fun Z hZ => hZ.1).isClosed_biUnion fun Z hZ => ?_
    exact isClosed_of_mem_irreducibleComponents Z hZ.1
  have hfin_cc : (Set.range (connectedComponent (α := X))).Finite := by
    have hsub : Set.range (connectedComponent (α := X)) ⊆
        (fun s : Set (Set X) => ⋃ Z ∈ s, Z) '' (Set.powerset (irreducibleComponents X)) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨{Z ∈ irreducibleComponents X | Z ⊆ connectedComponent x}, ?_, (hcc_eq x).symm⟩
      intro Z hZ; exact hZ.1
    exact (hfin_irr.powerset.image _).subset hsub
  have hcc_open : ∀ x : X, IsOpen (connectedComponent x) := by
    intro x
    rw [← isClosed_compl_iff]
    have hcompl : (connectedComponent x)ᶜ =
        ⋃ C ∈ {C ∈ Set.range (connectedComponent (α := X)) | C ≠ connectedComponent x}, C := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hy
        refine ⟨connectedComponent y, ⟨⟨y, rfl⟩, fun heq => hy ?_⟩, mem_connectedComponent⟩
        rw [← heq]; exact mem_connectedComponent
      · rintro ⟨C, ⟨⟨z, rfl⟩, hne⟩, hyC⟩ hyx
        apply hne
        exact (connectedComponent_eq hyC).trans (connectedComponent_eq hyx).symm
    rw [hcompl]
    refine (hfin_cc.subset fun C hC => hC.1).isClosed_biUnion fun C hC => ?_
    obtain ⟨z, rfl⟩ := hC.1
    exact hcc_closed z
  let toOpen : Set X → X.Opens := fun C =>
    if h : IsOpen C then ⟨C, h⟩ else ⊥
  let ℱ : Finset X.Opens := hfin_cc.toFinset.image toOpen
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨C, hCmem, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨x, rfl⟩ := hfin_cc.mem_toFinset.mp hCmem
    have hopen : IsOpen (connectedComponent x) := hcc_open x
    have hUeq : toOpen (connectedComponent x) = ⟨connectedComponent x, hopen⟩ := dif_pos hopen
    rw [hUeq]
    refine ⟨hcc_closed x, ⟨⟨x, mem_connectedComponent⟩⟩, ?_⟩
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  · intro U hU V hV hne
    obtain ⟨C1, hC1, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨C2, hC2, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨x1, rfl⟩ := hfin_cc.mem_toFinset.mp hC1
    obtain ⟨x2, rfl⟩ := hfin_cc.mem_toFinset.mp hC2
    have h1 : toOpen (connectedComponent x1) = ⟨connectedComponent x1, hcc_open x1⟩ :=
      dif_pos (hcc_open x1)
    have h2 : toOpen (connectedComponent x2) = ⟨connectedComponent x2, hcc_open x2⟩ :=
      dif_pos (hcc_open x2)
    rw [h1, h2]
    change Disjoint (connectedComponent x1) (connectedComponent x2)
    rw [Set.disjoint_left]
    intro y hy1 hy2
    apply hne
    rw [h1, h2]
    congr 1
    exact (connectedComponent_eq hy1).trans (connectedComponent_eq hy2).symm
  · intro x
    refine ⟨toOpen (connectedComponent x), ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ (hfin_cc.mem_toFinset.mpr ⟨x, rfl⟩)
    · have h1 : toOpen (connectedComponent x) = ⟨connectedComponent x, hcc_open x⟩ :=
        dif_pos (hcc_open x)
      rw [h1]
      exact mem_connectedComponent

private lemma exact_of_connected_components {X : Scheme} [NoetherianSpace X] [CompactSpace X]
    {r : ℤ} {n : ℕ} (a : Cycle X (n + 1)) (ha : SupportedIn r a)
    (hbdry : ∀ w, boundaryCoeff r a w = 0)
    (hcomp : ∀ (U : X.Opens), IsClosed (U : Set X) → Nonempty U → ConnectedSpace U →
      ∀ (aU : Cycle U (n + 1)), aU ≠ 0 → SupportedIn r aU →
        (∀ w, boundaryCoeff r aU w = 0) →
        ∃ bU : Cycle U (n + 2), SupportedIn r bU ∧ ∀ w, boundaryCoeff r bU w = aU w) :
    ∃ b : Cycle X (n + 2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w := by
  classical
  obtain ⟨ℱ, hℱ_prop, hℱ_disj, hℱ_cov⟩ := exists_finite_clopen_connected_cover X
  have hdecomp : ∀ (m : ℕ) (c : Cycle X m),
      c = ∑ U ∈ ℱ.attach, pushforwardCycle U.1 (hℱ_prop U.1 U.2).1 (restrictCycle U.1 c) := by
    intro m c
    refine DFunLike.ext c _ fun x => ?_
    obtain ⟨U0, hU0mem, hU0x⟩ := hℱ_cov ((Simplex X m ↘ X).base x)
    have hU0range : x ∈ Set.range (AffineSpace.map (Fin m) U0.ι) := by
      rw [range_affineSpace_map_opens U0 m]; exact hU0x
    obtain ⟨v0, hv0⟩ := hU0range
    rw [cycle_finset_sum_apply]
    rw [Finset.sum_eq_single ⟨U0, hU0mem⟩]
    · rw [← hv0, pushforwardCycle_apply_map, restrictCycle_apply]
    · intro U _ hUne
      have hUne' : U.1 ≠ U0 := fun h => hUne (Subtype.ext h)
      have hnot : x ∉ Set.range (AffineSpace.map (Fin m) U.1.ι) := by
        rw [range_affineSpace_map_opens U.1 m]
        intro hxU
        exact Set.disjoint_left.mp (hℱ_disj U.1 U.2 U0 hU0mem hUne') hxU hU0x
      exact pushforwardCycle_apply_of_not_mem U.1 (hℱ_prop U.1 U.2).1 (restrictCycle U.1 c) x hnot
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  have hbdry_U : ∀ U ∈ ℱ, ∀ w : Simplex U n, boundaryCoeff r (restrictCycle U a) w = 0 := by
    intro U hUmem w
    have hcl := (hℱ_prop U hUmem).1
    have h0 := hbdry (AffineSpace.map (Fin n) U.ι w)
    rw [hdecomp (n + 1) a, boundaryCoeff_finset_sum] at h0
    rw [Finset.sum_eq_single ⟨U, hUmem⟩] at h0
    · rwa [boundaryCoeff_pushforwardCycle_map U hcl] at h0
    · intro V _ hVne
      have hVne' : V.1 ≠ U := fun h => hVne (Subtype.ext h)
      have hnot : AffineSpace.map (Fin n) U.ι w ∉ Set.range (AffineSpace.map (Fin n) V.1.ι) := by
        rw [range_affineSpace_map_opens V.1 n]
        have hmemU : (Simplex X n ↘ X).base (AffineSpace.map (Fin n) U.ι w) ∈ (U : Set X) := by
          have : AffineSpace.map (Fin n) U.ι w ∈ Set.range (AffineSpace.map (Fin n) U.ι) := ⟨w, rfl⟩
          rwa [range_affineSpace_map_opens U n] at this
        intro hmemV
        exact Set.disjoint_left.mp (hℱ_disj V.1 V.2 U hUmem hVne') hmemV hmemU
      exact boundaryCoeff_pushforwardCycle_of_not_mem V.1 (hℱ_prop V.1 V.2).1 _ _ hnot
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  have hex_U : ∀ U ∈ ℱ,
      ∃ bU : Cycle U (n + 2), SupportedIn r bU ∧
        ∀ w, boundaryCoeff r bU w = restrictCycle U a w := by
    intro U hUmem
    by_cases haU : restrictCycle U a = 0
    · refine ⟨0, supportedIn_zero' r, fun w => ?_⟩
      rw [boundaryCoeff_zero', haU]; rfl
    · obtain ⟨hcl, hne, hconn⟩ := hℱ_prop U hUmem
      exact hcomp U hcl hne hconn (restrictCycle U a) haU
        (supportedIn_restrictCycle U hcl ha) (hbdry_U U hUmem)
  choose bU hbU_supp hbU_eq using hex_U
  let b : Cycle X (n + 2) :=
    ∑ U ∈ ℱ.attach, pushforwardCycle U.1 (hℱ_prop U.1 U.2).1 (bU U.1 U.2)
  refine ⟨b, ?_, ?_⟩
  · refine supportedIn_finset_sum _ _ fun U _ => ?_
    exact supportedIn_pushforwardCycle U.1 (hℱ_prop U.1 U.2).1 (hbU_supp U.1 U.2)
  · intro w
    obtain ⟨U0, hU0mem, hU0w⟩ := hℱ_cov ((Simplex X (n + 1) ↘ X).base w)
    have hU0range : w ∈ Set.range (AffineSpace.map (Fin (n + 1)) U0.ι) := by
      rw [range_affineSpace_map_opens U0 (n + 1)]; exact hU0w
    obtain ⟨w0, rfl⟩ := hU0range
    dsimp only [b]
    rw [boundaryCoeff_finset_sum]
    rw [Finset.sum_eq_single ⟨U0, hU0mem⟩]
    · rw [boundaryCoeff_pushforwardCycle_map U0 (hℱ_prop U0 hU0mem).1, hbU_eq U0 hU0mem w0,
        restrictCycle_apply]
    · intro V _ hVne
      have hVne' : V.1 ≠ U0 := fun h => hVne (Subtype.ext h)
      have hnot : AffineSpace.map (Fin (n + 1)) U0.ι w0 ∉
          Set.range (AffineSpace.map (Fin (n + 1)) V.1.ι) := by
        rw [range_affineSpace_map_opens V.1 (n + 1)]
        intro hmemV
        exact Set.disjoint_left.mp (hℱ_disj V.1 V.2 U0 hU0mem hVne') hmemV hU0w
      exact boundaryCoeff_pushforwardCycle_of_not_mem V.1 (hℱ_prop V.1 V.2).1 _ _ hnot
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot

-- Part 4a: Smooth Artinian Local Algebra Field Theorem and 0-Dim Component Structure

private lemma subsingleton_of_krullDim_zero_connected (X : Scheme) [IsNoetherian X]
    [Nonempty X] [ConnectedSpace X] (hdim0 : topologicalKrullDim X = 0) : Subsingleton X := by
  have : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim0.le
  have : DiscreteTopology X := IsLocallyArtinian.discreteTopology
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hclopen : IsClopen ({x₀} : Set X) := ⟨isClosed_discrete _, isOpen_discrete _⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact absurd (Set.singleton_ne_empty x₀) (by rw [hemp]; exact fun h => h rfl)
  · refine ⟨fun a b => ?_⟩
    have ha : a ∈ ({x₀} : Set X) := by rw [huniv]; trivial
    have hb : b ∈ ({x₀} : Set X) := by rw [huniv]; trivial
    exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm

private lemma isAffine_of_subsingleton_nonempty (X : Scheme) [Nonempty X] [Subsingleton X] :
    IsAffine X := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨_, ⟨U : X.Opens, hUaff, rfl⟩, hx₀U, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
  have htop : U.ι.opensRange = ⊤ := by
    rw [eq_top_iff]
    intro y _
    change y ∈ Set.range U.ι
    rw [Scheme.Opens.range_ι, Subsingleton.elim y x₀]
    exact hx₀U
  have : IsIso U.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top U.ι htop
  have : IsAffine U := hUaff
  exact IsAffine.of_isIso (asIso U.ι).inv

private lemma isLocalRing_of_isAffine_subsingleton_nonempty (X : Scheme) [IsAffine X]
    [Nonempty X] [Subsingleton X] : IsLocalRing Γ(X, ⊤) := by
  let hhomeo : X ≃ₜ PrimeSpectrum Γ(X, ⊤) := TopCat.homeoOfIso (asIso X.isoSpec.hom.base)
  have hne : Nonempty (PrimeSpectrum Γ(X, ⊤)) := ⟨hhomeo (Classical.arbitrary X)⟩
  have hsub : Subsingleton (PrimeSpectrum Γ(X, ⊤)) := hhomeo.symm.injective.subsingleton
  have hnontriv : Nontrivial Γ(X, ⊤) := by
    obtain ⟨p⟩ := hne
    exact ⟨⟨0, 1, fun h => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by rw [← h]; exact p.asIdeal.zero_mem) isUnit_one)⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(X, ⊤)
  refine IsLocalRing.of_unique_max_ideal ⟨m, hm, fun I hI => ?_⟩
  have heq : (⟨I, hI.isPrime⟩ : PrimeSpectrum Γ(X, ⊤)) = ⟨m, hm.isPrime⟩ := Subsingleton.elim _ _
  exact congrArg PrimeSpectrum.asIdeal heq

private lemma isField_of_formallySmooth_artinian_local
    {K A : Type*} [Field K] [PerfectField K] [CommRing A] [Algebra K A]
    [IsLocalRing A] [IsArtinianRing A] [Algebra.FiniteType K A] [Algebra.FormallySmooth K A] :
    IsField A := by
  classical
  let 𝔪 : Ideal A := IsLocalRing.maximalIdeal A
  suffices h𝔪 : 𝔪 = ⊥ by
    refine ⟨exists_pair_ne A, mul_comm, fun {x} hx => ?_⟩
    have hnot : x ∉ 𝔪 := by rw [h𝔪, Ideal.mem_bot]; exact hx
    exact (IsLocalRing.notMem_maximalIdeal.mp hnot).exists_right_inv
  by_contra h𝔪_ne
  have hnil : IsNilpotent 𝔪 := by
    have hjac : Ideal.jacobson (⊥ : Ideal A) = 𝔪 :=
      IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top
    rw [← hjac]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨d, hd⟩ := hnil
  have hd_pos : 1 ≤ d := by
    rcases d with _ | d'
    · exfalso
      rw [pow_zero, Ideal.one_eq_top] at hd
      exact bot_ne_top hd.symm
    · omega
  let L := IsLocalRing.ResidueField A
  let resA : A →ₐ[K] L := Ideal.Quotient.mkₐ K 𝔪
  have hresA_surj : Function.Surjective resA := Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType K L := Algebra.FiniteType.of_surjective resA hresA_surj
  have : Algebra.FormallySmooth K L := Algebra.FormallySmooth.of_perfectField
  have hker_res : RingHom.ker (resA : A →+* L) = 𝔪 := by
    ext x
    change Ideal.Quotient.mk 𝔪 x = 0 ↔ x ∈ 𝔪
    exact Ideal.Quotient.eq_zero_iff_mem
  have hker_nil : IsNilpotent (RingHom.ker (resA : A →+* L)) := by
    rw [hker_res]; exact ⟨d, hd⟩
  let s : L →ₐ[K] A := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K L) resA hresA_surj hker_nil
  have hs_sec : ∀ c : L, resA (s c) = c := fun c =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K L) resA hresA_surj hker_nil c
  have hm2_lt : 𝔪 ^ 2 < 𝔪 := by
    refine lt_of_le_of_ne (by rw [sq]; exact Ideal.mul_le_right) fun heq => h𝔪_ne ?_
    have hfg : 𝔪.FG := IsNoetherian.noetherian 𝔪
    have hle : 𝔪 ≤ 𝔪 • 𝔪 := by
      change 𝔪 ≤ 𝔪 * 𝔪
      rw [← sq, heq]
    exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot 𝔪 𝔪 hfg hle
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  obtain ⟨m, hm_mem, hm_not⟩ := SetLike.exists_of_lt hm2_lt
  let _ : Algebra L A := s.toRingHom.toAlgebra
  have hsmul_def : ∀ (c : L) (a : A), c • a = s c * a := fun _ _ => rfl
  let V := A ⧸ (𝔪 ^ 2)
  let _ : Module L V := Module.compHom V s.toRingHom
  let πV : A →ₗ[L] V :=
    { toFun := Ideal.Quotient.mk (𝔪 ^ 2)
      map_add' := map_add _
      map_smul' := fun c a => by
        change Ideal.Quotient.mk (𝔪 ^ 2) (s c * a) = Ideal.Quotient.mk (𝔪 ^ 2) (s c) * Ideal.Quotient.mk (𝔪 ^ 2) a
        exact map_mul _ _ _ }
  let q_m : V := πV m
  have hqm_ne : q_m ≠ 0 := by
    intro h0
    exact hm_not (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  let W : Submodule L V := Submodule.span L {πV 1}
  have hqm_not_W : q_m ∉ W := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc' : Ideal.Quotient.mk (𝔪 ^ 2) (s c) = Ideal.Quotient.mk (𝔪 ^ 2) m := by
      have h1 : c • πV 1 = Ideal.Quotient.mk (𝔪 ^ 2) (s c) := by
        change Ideal.Quotient.mk (𝔪 ^ 2) (s c) * Ideal.Quotient.mk (𝔪 ^ 2) 1 = _
        rw [map_one, mul_one]
      exact h1.symm.trans hc
    have hdiff : s c - m ∈ 𝔪 ^ 2 := Ideal.Quotient.eq.mp hc'
    have hdiff_m : s c - m ∈ 𝔪 := (by rw [sq]; exact Ideal.mul_le_right : 𝔪 ^ 2 ≤ 𝔪) hdiff
    have hsc_m : s c ∈ 𝔪 := by
      have : s c = (s c - m) + m := by ring
      rw [this]; exact 𝔪.add_mem hdiff_m hm_mem
    have hc0 : c = 0 := by
      rw [← hs_sec c]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hsc_m
    rw [hc0, zero_smul] at hc
    exact hqm_ne hc.symm
  let V' := V ⧸ W
  let qV' : V →ₗ[L] V' := W.mkQ
  have hqm'_ne : qV' q_m ≠ 0 := fun h => hqm_not_W ((Submodule.Quotient.mk_eq_zero W).mp h)
  let B' := Module.Basis.ofVectorSpace L V'
  have hrepr_ne : B'.repr (qV' q_m) ≠ 0 := fun h => hqm'_ne (B'.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ : ∃ i, B'.repr (qV' q_m) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr_ne (Finsupp.ext hall)
  let φ' : V' →ₗ[L] L := (B'.repr (qV' q_m) i₀)⁻¹ • B'.coord i₀
  have hφ' : φ' (qV' q_m) = 1 := by
    change (B'.repr (qV' q_m) i₀)⁻¹ * B'.repr (qV' q_m) i₀ = 1
    exact inv_mul_cancel₀ hi₀
  let ψ : A →ₗ[L] L := φ'.comp (qV'.comp πV)
  have hψ_m : ψ m = 1 := hφ'
  have hψ_s : ∀ c : L, ψ (s c) = 0 := by
    intro c
    have h1 : s c = c • (1 : A) := by rw [hsmul_def, mul_one]
    rw [h1, LinearMap.map_smul]
    have h2 : qV' (πV 1) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span rfl)
    change c • φ' (qV' (πV 1)) = 0
    rw [h2, map_zero, smul_zero]
  have hψ_m2 : ∀ x ∈ 𝔪 ^ 2, ψ x = 0 := by
    intro x hx
    have h1 : πV x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    change φ' (qV' (πV x)) = 0
    rw [h1, map_zero, map_zero]
  have hψ_mul : ∀ a b : A, ψ (a * b) = resA a * ψ b + resA b * ψ a := by
    intro a b
    let xa : A := a - s (resA a)
    let xb : A := b - s (resA b)
    have hxa : xa ∈ 𝔪 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change resA (a - s (resA a)) = 0
      rw [map_sub, hs_sec, sub_self]
    have hxb : xb ∈ 𝔪 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change resA (b - s (resA b)) = 0
      rw [map_sub, hs_sec, sub_self]
    have hdecomp : a * b = s (resA a * resA b) + s (resA a) * xb + s (resA b) * xa + xa * xb := by
      dsimp only [xa, xb]
      rw [map_mul]
      ring
    rw [hdecomp, map_add, map_add, map_add, hψ_s, zero_add]
    have h1 : ψ (s (resA a) * xb) = resA a * ψ xb := by
      change ψ (resA a • xb) = resA a * ψ xb
      rw [LinearMap.map_smul, smul_eq_mul]
    have h2 : ψ (s (resA b) * xa) = resA b * ψ xa := by
      change ψ (resA b • xa) = resA b * ψ xa
      rw [LinearMap.map_smul, smul_eq_mul]
    have h3 : ψ (xa * xb) = 0 := hψ_m2 _ (by rw [sq]; exact Ideal.mul_mem_mul hxa hxb)
    have hψxa : ψ xa = ψ a := by dsimp only [xa]; rw [map_sub, hψ_s, sub_zero]
    have hψxb : ψ xb = ψ b := by dsimp only [xb]; rw [map_sub, hψ_s, sub_zero]
    rw [h1, h2, h3, add_zero, hψxa, hψxb]
  let I2 : Ideal (Polynomial L) := Ideal.span {Polynomial.X ^ 2}
  let Id1 : Ideal (Polynomial L) := Ideal.span {Polynomial.X ^ (d + 1)}
  let B := Polynomial L ⧸ I2
  let C := Polynomial L ⧸ Id1
  let hleI : Id1 ≤ I2 := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow Polynomial.X (by omega)
  have hX2_B : (Ideal.Quotient.mk I2 Polynomial.X) ^ 2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let g2 : A →ₐ[K] B :=
    { toFun := fun a => Ideal.Quotient.mk I2 (Polynomial.C (resA a) + Polynomial.C (ψ a) * Polynomial.X)
      map_one' := by
        have hψ1 : ψ 1 = 0 := by
          have : (1 : A) = s 1 := (map_one s).symm
          rw [this, hψ_s]
        rw [map_one, hψ1, map_zero, zero_mul, add_zero, map_one, map_one]
      map_mul' := fun a b => by
        rw [map_mul, hψ_mul, map_mul, map_add, map_mul, map_mul, ← map_mul]
        simp only [map_add, map_mul]
        have hsq : Ideal.Quotient.mk I2 Polynomial.X * Ideal.Quotient.mk I2 Polynomial.X = 0 := by
          rw [← sq]; exact hX2_B
        calc
          Ideal.Quotient.mk I2 (Polynomial.C (resA a)) * Ideal.Quotient.mk I2 (Polynomial.C (resA b)) +
              (Ideal.Quotient.mk I2 (Polynomial.C (resA a)) * Ideal.Quotient.mk I2 (Polynomial.C (ψ b)) +
                Ideal.Quotient.mk I2 (Polynomial.C (resA b)) * Ideal.Quotient.mk I2 (Polynomial.C (ψ a))) *
                Ideal.Quotient.mk I2 Polynomial.X
            = (Ideal.Quotient.mk I2 (Polynomial.C (resA a)) +
                  Ideal.Quotient.mk I2 (Polynomial.C (ψ a)) * Ideal.Quotient.mk I2 Polynomial.X) *
                (Ideal.Quotient.mk I2 (Polynomial.C (resA b)) +
                  Ideal.Quotient.mk I2 (Polynomial.C (ψ b)) * Ideal.Quotient.mk I2 Polynomial.X) -
                Ideal.Quotient.mk I2 (Polynomial.C (ψ a)) * Ideal.Quotient.mk I2 (Polynomial.C (ψ b)) *
                  (Ideal.Quotient.mk I2 Polynomial.X * Ideal.Quotient.mk I2 Polynomial.X) := by ring
          _ = (Ideal.Quotient.mk I2 (Polynomial.C (resA a)) +
                  Ideal.Quotient.mk I2 (Polynomial.C (ψ a)) * Ideal.Quotient.mk I2 Polynomial.X) *
                (Ideal.Quotient.mk I2 (Polynomial.C (resA b)) +
                  Ideal.Quotient.mk I2 (Polynomial.C (ψ b)) * Ideal.Quotient.mk I2 Polynomial.X) := by
              rw [hsq, mul_zero, sub_zero]
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [map_add, add_mul]
        ring
      commutes' := fun k => by
        have hψk : ψ (algebraMap K A k) = 0 := by
          have : algebraMap K A k = s (algebraMap K L k) := (AlgHom.commutes s k).symm
          rw [this, hψ_s]
        rw [hψk, map_zero, zero_mul, add_zero]
        have hresk : resA (algebraMap K A k) = algebraMap K L k := AlgHom.commutes resA k
        rw [hresk]
        rfl }
  let qCB : C →ₐ[K] B := Ideal.Quotient.factorₐ K hleI
  have hqCB_surj : Function.Surjective qCB := Ideal.Quotient.factor_surjective hleI
  have hqCB_ker : RingHom.ker (qCB : C →+* B) =
      Ideal.span {Ideal.Quotient.mk Id1 (Polynomial.X ^ 2)} := by
    ext x
    obtain ⟨px, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change Ideal.Quotient.mk I2 px = 0 ↔ ∃ c : C, Ideal.Quotient.mk Id1 px =
      Ideal.Quotient.mk Id1 (Polynomial.X ^ 2) * c
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨Ideal.Quotient.mk Id1 q, by rw [map_mul]⟩
    · rintro ⟨c, hc⟩
      obtain ⟨qc, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← map_mul] at hc
      have hdiff : px - Polynomial.X ^ 2 * qc ∈ Id1 := Ideal.Quotient.eq.mp hc
      have hdiff' : px - Polynomial.X ^ 2 * qc ∈ I2 := hleI hdiff
      rw [Ideal.mem_span_singleton] at hdiff'
      obtain ⟨r', hr'⟩ := hdiff'
      refine ⟨qc + r', ?_⟩
      have : px = Polynomial.X ^ 2 * qc + Polynomial.X ^ 2 * r' := eq_add_of_sub_eq' hr'
      rw [this]; ring
  have hqCB_nil : IsNilpotent (RingHom.ker (qCB : C →+* B)) := by
    refine ⟨d + 1, ?_⟩
    rw [hqCB_ker, Ideal.span_singleton_pow, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [Ideal.mem_span_singleton, ← pow_mul]
    exact pow_dvd_pow Polynomial.X (by omega)
  let g : A →ₐ[K] C := Algebra.FormallySmooth.liftOfSurjective g2 qCB hqCB_surj hqCB_nil
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (g m)
  have hqm : qCB (g m) = g2 m :=
    Algebra.FormallySmooth.liftOfSurjective_apply g2 qCB hqCB_surj hqCB_nil m
  rw [← hp] at hqm
  have hresm : resA m = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm_mem
  have hg2m : g2 m = Ideal.Quotient.mk I2 Polynomial.X := by
    change Ideal.Quotient.mk I2 (Polynomial.C (resA m) + Polynomial.C (ψ m) * Polynomial.X) = _
    rw [hresm, hψ_m, map_zero, map_one, zero_add, one_mul]
  have hp_sub : p - Polynomial.X ∈ I2 := by
    apply Ideal.Quotient.eq.mp
    exact hqm.trans hg2m
  rw [Ideal.mem_span_singleton] at hp_sub
  obtain ⟨r, hr⟩ := hp_sub
  have hp_eq : p = Polynomial.X * (1 + Polynomial.X * r) := by
    have : p = Polynomial.X + Polynomial.X ^ 2 * r := eq_add_of_sub_eq' hr
    rw [this]; ring
  have hmd0 : m ^ d = 0 := by
    have hmem : m ^ d ∈ 𝔪 ^ d := Ideal.pow_mem_pow hm_mem d
    rw [hd, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
    exact hmem
  have hpd_Id1 : p ^ d ∈ Id1 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, hp, ← map_pow, hmd0, map_zero]
  rw [Ideal.mem_span_singleton] at hpd_Id1
  rw [hp_eq, mul_pow] at hpd_Id1
  have hXd_dvd : (Polynomial.X : Polynomial L) ^ (d + 1) = Polynomial.X ^ d * Polynomial.X := by
    rw [pow_succ]
  rw [hXd_dvd] at hpd_Id1
  have hX_ne : (Polynomial.X : Polynomial L) ^ d ≠ 0 := pow_ne_zero d Polynomial.X_ne_zero
  have hX_dvd : (Polynomial.X : Polynomial L) ∣ (1 + Polynomial.X * r) ^ d :=
    (mul_dvd_mul_iff_left hX_ne).mp hpd_Id1
  obtain ⟨u, hu⟩ := hX_dvd
  have heval := congrArg (Polynomial.eval 0) hu
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_X, zero_mul, add_zero, one_pow] at heval
  exact one_ne_zero heval

private lemma isField_globalSections_of_smooth_krullDim_zero
    {K : Type} [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K)
    [IsNoetherian X] [Nonempty X] [ConnectedSpace X]
    (hdim0 : topologicalKrullDim X = 0) (hsm : Smooth f) :
    IsAffine X ∧ Subsingleton X ∧ IsField Γ(X, ⊤) := by
  have hsub : Subsingleton X := subsingleton_of_krullDim_zero_connected X hdim0
  have haff : IsAffine X := isAffine_of_subsingleton_nonempty X
  have hloc : IsLocalRing Γ(X, ⊤) := isLocalRing_of_isAffine_subsingleton_nonempty X
  have hlocArt : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim0.le
  have hartRing : IsArtinianRing Γ(X, ⊤) := IsLocallyArtinian.isArtinianRing_of_isAffine
  have : Smooth f := hsm
  have hsm_spec : Smooth (X.isoSpec.inv ≫ f) := inferInstance
  let φ : CommRingCat.of K ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop
  have hspec_eq : Spec.map φ = X.isoSpec.inv ≫ f := by
    rw [Iso.eq_inv_comp]
    have h1 := Scheme.toSpecΓ_naturality f
    dsimp only [φ]
    rw [Spec.map_comp, ← Category.assoc]
    have h2 : X.isoSpec.hom = X.toSpecΓ := rfl
    rw [h2, ← h1]
    have h3 : (FieldSpec K).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of K)).inv = 𝟙 (FieldSpec K) :=
      toSpecΓ_SpecMap_ΓSpecIso_inv (.of K)
    rw [Category.assoc, h3, Category.comp_id]
  have hsm_φ : RingHom.Smooth φ.hom := by
    rw [← HasRingHomProperty.Spec_iff (P := @Smooth)]
    rw [hspec_eq]
    exact hsm_spec
  let _ : Algebra K Γ(X, ⊤) := φ.hom.toAlgebra
  have hAlgSm : Algebra.Smooth K Γ(X, ⊤) := hsm_φ
  have : Algebra.FormallySmooth K Γ(X, ⊤) := hAlgSm.formallySmooth
  have : Algebra.FinitePresentation K Γ(X, ⊤) := hAlgSm.finitePresentation
  have : Algebra.FiniteType K Γ(X, ⊤) := inferInstance
  exact ⟨haff, hsub, isField_of_formallySmooth_artinian_local (K := K) (A := Γ(X, ⊤))⟩

-- Part 4b: Unconditional Codimension-0 Exactness (`r = 0`) on 0-Dim Field Schemes

private def simplexFieldIso (X : Scheme) [IsAffine X] (m : ℕ) :
    Simplex X m ≅ Spec (CommRingCat.of (MvPolynomial (Fin m) Γ(X, ⊤))) :=
  let e1 : Simplex X m ≅ Simplex (Spec Γ(X, ⊤)) m :=
    { hom := AffineSpace.map (Fin m) X.isoSpec.hom
      inv := AffineSpace.map (Fin m) X.isoSpec.inv
      hom_inv_id := by rw [← AffineSpace.map_comp, X.isoSpec.hom_inv_id, AffineSpace.map_id]
      inv_hom_id := by rw [← AffineSpace.map_comp, X.isoSpec.inv_hom_id, AffineSpace.map_id] }
  e1 ≪≫ AffineSpace.SpecIso (Fin m) Γ(X, ⊤)

private lemma simplex_field_properties (X : Scheme) [IsAffine X] (hfield : IsField Γ(X, ⊤)) (m : ℕ) :
    IsReduced (Simplex X m) ∧ IrreducibleSpace (Simplex X m) ∧
      topologicalKrullDim (Simplex X m) = (m : WithBot ℕ∞) := by
  let _ : Field Γ(X, ⊤) := hfield.toField
  let e := simplexFieldIso X m
  have : IsDomain (MvPolynomial (Fin m) Γ(X, ⊤)) := inferInstance
  have : IsIntegral (Spec (CommRingCat.of (MvPolynomial (Fin m) Γ(X, ⊤)))) := inferInstance
  have hred : IsReduced (Simplex X m) := isReduced_of_isOpenImmersion e.hom
  have hirr : IrreducibleSpace (Simplex X m) := by
    have hsurj : Function.Surjective e.inv.base := (isHomeomorph_of_scheme_iso e.symm).surjective
    have himg : IsIrreducible (e.inv.base '' Set.univ) :=
      (IrreducibleSpace.isIrreducible_univ _).image e.inv.base e.inv.continuous.continuousOn
    rw [Set.image_univ, hsurj.range_eq] at himg
    exact { toPreirreducibleSpace := ⟨himg.isPreirreducible⟩,
            toNonempty := ⟨himg.nonempty.some⟩ }
  have hdim : topologicalKrullDim (Simplex X m) = (m : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_of_scheme_iso e, topologicalKrullDim_spec_eq_ringKrullDim]
    change ringKrullDim (MvPolynomial (Fin m) Γ(X, ⊤)) = (m : WithBot ℕ∞)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, Nat.card_fin, ringKrullDim_eq_zero_of_field,
      zero_add]
  exact ⟨hred, hirr, hdim⟩

private lemma closureIdeal_genericPoint_eq_bot {Y : Scheme} [IsReduced Y] [IrreducibleSpace Y] :
    closureIdeal (genericPoint Y) = ⊥ := by
  unfold closureIdeal
  have hcl : (⟨closure {genericPoint Y}, isClosed_closure⟩ : Closeds Y) = ⊤ := by
    ext x
    have hspec : closure ({genericPoint Y} : Set Y) = Set.univ := genericPoint_spec Y
    simp [hspec]
  rw [hcl, Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]

private lemma eq_genericPoint_of_dimensionIs_top {Y : Scheme} [IrreducibleSpace Y]
    {m : ℕ} (hdimY : topologicalKrullDim Y = (m : WithBot ℕ∞)) {v : Y}
    (hv : DimensionIs (closureIdeal v).subscheme m) : v = genericPoint Y := by
  by_contra hne
  have hcl_ne : closure ({v} : Set Y) ≠ Set.univ := by
    intro huniv
    have hgen : IsGenericPoint v Set.univ := huniv
    exact hne (hgen.eq (genericPoint_spec Y))
  let Z : IrreducibleCloseds Y := ⟨closure {v}, isIrreducible_singleton.closure, isClosed_closure⟩
  let Utop : IrreducibleCloseds Y := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩
  have hZ_lt : Z < Utop := lt_of_le_of_ne (fun _ _ => Set.mem_univ _) fun heq =>
    hcl_ne (congrArg SetLike.coe heq)
  obtain ⟨k, hk_eq, hk_dim⟩ := hv
  have hk_m : k = m := Int.ofNat.inj hk_eq
  rw [hk_m] at hk_dim
  have hbound : ∀ p : LTSeries (IrreducibleCloseds (closureIdeal v).subscheme),
      (p.length : WithBot ℕ∞) + 1 ≤ (m : WithBot ℕ∞) := by
    intro p
    let ι := (closureIdeal v).subschemeι
    have hcl_emb : Topology.IsClosedEmbedding ι.base := ι.isClosedEmbedding
    let q_toFun : Fin (p.length + 1) → IrreducibleCloseds Y := fun i =>
      ⟨ι.base '' (p i : Set (closureIdeal v).subscheme),
        (p i).isIrreducible.image ι.base ι.continuous.continuousOn,
        hcl_emb.isClosedMap _ (p i).isClosed⟩
    have hq_strict : StrictMono q_toFun := by
      intro i j hij
      refine lt_of_le_of_ne (Set.image_mono (p.monotone hij.le)) fun heq => ?_
      have hpeq : (p i : Set (closureIdeal v).subscheme) = (p j : Set (closureIdeal v).subscheme) := by
        ext x
        have h1 : ι.base x ∈ (q_toFun i : Set Y) ↔ ι.base x ∈ (q_toFun j : Set Y) := by rw [heq]
        change ι.base x ∈ ι.base '' (p i : Set (closureIdeal v).subscheme) ↔
          ι.base x ∈ ι.base '' (p j : Set (closureIdeal v).subscheme) at h1
        rwa [hcl_emb.injective.mem_set_image, hcl_emb.injective.mem_set_image] at h1
      exact ne_of_lt (p.strictMono hij) (SetLike.ext' hpeq)
    have hq_le_Z : ∀ i, q_toFun i ≤ Z := by
      intro i y hy
      obtain ⟨x, -, rfl⟩ := hy
      change ι.base x ∈ closure {v}
      have hr : Set.range ι = closure {v} := by
        rw [Scheme.IdealSheafData.range_subschemeι]; rfl
      rw [← hr]
      exact ⟨x, rfl⟩
    let q : LTSeries (IrreducibleCloseds Y) :=
      { length := p.length
        toFun := q_toFun
        step := fun i => hq_strict (Fin.castSucc_lt_succ (i := i)) }
    let q' : LTSeries (IrreducibleCloseds Y) := q.snoc Utop (lt_of_le_of_lt (hq_le_Z _) hZ_lt)
    have hlen : (q'.length : WithBot ℕ∞) ≤ topologicalKrullDim Y :=
      le_iSup (fun r : LTSeries (IrreducibleCloseds Y) => (r.length : WithBot ℕ∞)) q'
    rw [hdimY] at hlen
    have hq'_len : q'.length = p.length + 1 := RelSeries.snoc_length q Utop _
    rw [hq'_len] at hlen
    exact_mod_cast hlen
  rcases m with _ | m'
  · have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (closureIdeal v).subscheme := by
      rw [hk_dim]; exact le_rfl
    obtain ⟨p⟩ : Nonempty (LTSeries (IrreducibleCloseds (closureIdeal v).subscheme)) := by
      have hne_sub : Nonempty (closureIdeal v).subscheme := by
        have hr : Set.range (closureIdeal v).subschemeι = closure {v} := by
          rw [Scheme.IdealSheafData.range_subschemeι]; rfl
        have hvmem : v ∈ Set.range (closureIdeal v).subschemeι := by
          rw [hr]; exact subset_closure rfl
        obtain ⟨x, -⟩ := hvmem
        exact ⟨x⟩
      obtain ⟨x⟩ := hne_sub
      exact ⟨RelSeries.singleton _ ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    have hb := hbound p
    have h1 : (p.length + 1 : ℕ) ≤ 0 := by
      have : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) := by exact_mod_cast hb
      exact WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp this)
    omega
  · have hle_m' : topologicalKrullDim (closureIdeal v).subscheme ≤ (m' : WithBot ℕ∞) := by
      unfold topologicalKrullDim Order.krullDim
      refine iSup_le fun p => ?_
      have hb := hbound p
      have h1 : p.length + 1 ≤ m' + 1 := by
        have : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((m' + 1 : ℕ) : WithBot ℕ∞) := by
          exact_mod_cast hb
        exact WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp this)
      have h2 : p.length ≤ m' := by omega
      exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr h2)
    rw [hk_dim] at hle_m'
    have hcontra : m' + 1 ≤ m' := WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hle_m')
    omega

private lemma alternating_sum_fin (k : ℕ) :
    (∑ i : Fin (k + 1), (-1 : ℚ) ^ i.val) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hk : Even k
    · have hnot : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
      rw [if_pos hk, if_neg hnot, pow_succ, hk.neg_one_pow]
      ring
    · have hev : Even (k + 1) := by rwa [Nat.even_add_one]
      rw [if_neg hk, if_pos hev]
      have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      rw [pow_succ, hodd.neg_one_pow]
      ring

private lemma isAdmissible_zero_genericPoint (X : Scheme) [IsAffine X]
    (hfield : IsField Γ(X, ⊤)) (n : ℕ) [IrreducibleSpace (Simplex X n)] :
    IsAdmissible 0 (genericPoint (Simplex X n)) := by
  obtain ⟨hred_n, -, hdim_n⟩ := simplex_field_properties X hfield n
  have hbot : closureIdeal (genericPoint (Simplex X n)) = ⊥ := closureIdeal_genericPoint_eq_bot
  have hiso : IsIso (closureIdeal (genericPoint (Simplex X n))).subschemeι :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).mpr hbot
  refine ⟨?_, ?_⟩
  · refine ⟨n, by omega, ?_⟩
    rw [topologicalKrullDim_eq_of_scheme_iso (asIso (closureIdeal (genericPoint (Simplex X n))).subschemeι),
      hdim_n]
  · intro m e
    obtain ⟨-, -, hdim_m⟩ := simplex_field_properties X hfield m
    have hiso_snd : IsIso (pullback.snd (closureIdeal (genericPoint (Simplex X n))).subschemeι
        (simplexFace X e)) := inferInstance
    right
    refine ⟨m, by omega, ?_⟩
    unfold faceIntersection
    rw [topologicalKrullDim_eq_of_scheme_iso (asIso (pullback.snd _ _)), hdim_m]

private lemma faceMultiplicity_zero_genericPoint_self (X : Scheme) [IsAffine X]
    (hfield : IsField Γ(X, ⊤)) {m : ℕ} (e : Fin (m + 1) ↪ Fin (m + 2))
    [IrreducibleSpace (Simplex X (m + 1))] [IrreducibleSpace (Simplex X m)] :
    faceMultiplicity 0 e (genericPoint (Simplex X (m + 1))) (genericPoint (Simplex X m)) = 1 := by
  classical
  obtain ⟨hred_m1, -, hdim_m1⟩ := simplex_field_properties X hfield (m + 1)
  obtain ⟨hred_m, -, hdim_m⟩ := simplex_field_properties X hfield m
  have hbot_m1 : closureIdeal (genericPoint (Simplex X (m + 1))) = ⊥ :=
    closureIdeal_genericPoint_eq_bot
  have hiso_m1 : IsIso (closureIdeal (genericPoint (Simplex X (m + 1)))).subschemeι :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).mpr hbot_m1
  have hiso_snd : IsIso (pullback.snd (closureIdeal (genericPoint (Simplex X (m + 1)))).subschemeι
      (simplexFace X e)) := inferInstance
  unfold faceMultiplicity
  dsimp only
  have hbot_m : closureIdeal (genericPoint (Simplex X m)) = ⊥ := closureIdeal_genericPoint_eq_bot
  have hiso_m : IsIso (closureIdeal (genericPoint (Simplex X m))).subschemeι :=
    (Scheme.isIso_subschemeι_iff_eq_bot _).mpr hbot_m
  have hdim_w : DimensionIs (closureIdeal (genericPoint (Simplex X m))).subscheme (0 + m) := by
    refine ⟨m, by omega, ?_⟩
    rw [topologicalKrullDim_eq_of_scheme_iso
      (asIso (closureIdeal (genericPoint (Simplex X m))).subschemeι), hdim_m]
  let πIso : faceIntersection e (genericPoint (Simplex X (m + 1))) ≅ Simplex X m :=
    @asIso Scheme _ _ _
      (pullback.snd (closureIdeal (genericPoint (Simplex X (m + 1)))).subschemeι (simplexFace X e))
      hiso_snd
  have hex : ∃ y : faceIntersection e (genericPoint (Simplex X (m + 1))),
      (pullback.snd (closureIdeal (genericPoint (Simplex X (m + 1)))).subschemeι (simplexFace X e)) y =
        genericPoint (Simplex X m) := by
    refine ⟨πIso.inv.base (genericPoint (Simplex X m)), ?_⟩
    change (πIso.inv ≫ πIso.hom).base (genericPoint (Simplex X m)) = genericPoint (Simplex X m)
    rw [πIso.inv_hom_id]
    rfl
  rw [dif_pos ⟨hdim_w, hex⟩]
  let y0 := Classical.choose hex
  have hy0 : πIso.hom.base y0 = genericPoint (Simplex X m) := by
    change (pullback.snd (closureIdeal (genericPoint (Simplex X (m + 1)))).subschemeι (simplexFace X e)) y0 = _
    exact Classical.choose_spec hex
  have hstalk_iso : (Simplex X m).presheaf.stalk (genericPoint (Simplex X m)) ≅
      (faceIntersection e (genericPoint (Simplex X (m + 1)))).presheaf.stalk y0 :=
    eqToIso (congrArg (Simplex X m).presheaf.stalk hy0.symm) ≪≫ asIso (πIso.hom.stalkMap y0)
  have hcl_irr : closure {genericPoint (Simplex X m)} ∈ irreducibleComponents (Simplex X m) := by
    have hspec : closure ({genericPoint (Simplex X m)} : Set (Simplex X m)) = Set.univ :=
      genericPoint_spec (Simplex X m)
    rw [hspec, irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  have hfield_m : IsField ((Simplex X m).presheaf.stalk (genericPoint (Simplex X m))) :=
    isField_stalk_of_closure_mem_irreducibleComponents (Simplex X m)
      (genericPoint (Simplex X m)) hcl_irr
  have hfield_y0 : IsField ((faceIntersection e (genericPoint (Simplex X (m + 1)))).presheaf.stalk y0) :=
    hstalk_iso.symm.commRingCatIsoToRingEquiv.isField hfield_m
  let _ : Field ((faceIntersection e (genericPoint (Simplex X (m + 1)))).presheaf.stalk y0) :=
    hfield_y0.toField
  rw [Module.length_eq_one]
  rfl

private lemma faceMultiplicity_zero_genericPoint_ne (X : Scheme) [IsAffine X]
    (hfield : IsField Γ(X, ⊤)) {m : ℕ} (e : Fin (m + 1) ↪ Fin (m + 2))
    [IrreducibleSpace (Simplex X (m + 1))] [IrreducibleSpace (Simplex X m)]
    {w : Simplex X m} (hw : w ≠ genericPoint (Simplex X m)) :
    faceMultiplicity 0 e (genericPoint (Simplex X (m + 1))) w = 0 := by
  classical
  obtain ⟨-, -, hdim_m⟩ := simplex_field_properties X hfield m
  unfold faceMultiplicity
  dsimp only
  rw [dif_neg]
  intro h
  have h0 : DimensionIs (closureIdeal w).subscheme m := by simpa using h.1
  exact hw (eq_genericPoint_of_dimensionIs_top hdim_m h0)

private def singleCycle {X : Scheme} {m : ℕ} (v₀ : Simplex X m) (c : ℚ) : Cycle X m := by
  classical
  refine
    { toFun := fun v => if v = v₀ then c else 0
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' := fun _ _ => ?_ }
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  refine (Set.finite_singleton v₀).subset ?_
  intro v hv
  simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Function.mem_support] at hv
  by_contra hne
  exact hv (if_neg hne)

private lemma exact_of_krullDim_zero_r_zero (X : Scheme) [IsAffine X]
    (hfield : IsField Γ(X, ⊤)) {n : ℕ} (a : Cycle X (n + 1)) (ha : SupportedIn 0 a)
    (hbdry : ∀ w, boundaryCoeff 0 a w = 0) :
    ∃ b : Cycle X (n + 2), SupportedIn 0 b ∧ ∀ w, boundaryCoeff 0 b w = a w := by
  classical
  have : ∀ k : ℕ, IrreducibleSpace (Simplex X k) := fun k =>
    (simplex_field_properties X hfield k).2.1
  obtain ⟨-, -, hdim_n1⟩ := simplex_field_properties X hfield (n + 1)
  let η1 := genericPoint (Simplex X (n + 1))
  let η0 := genericPoint (Simplex X n)
  let η2 := genericPoint (Simplex X (n + 2))
  have ha_only : ∀ v : Simplex X (n + 1), v ≠ η1 → a v = 0 := by
    intro v hne
    by_contra hav
    have h0 : DimensionIs (closureIdeal v).subscheme (n + 1) := by simpa using (ha v hav).1
    exact hne (eq_genericPoint_of_dimensionIs_top hdim_n1 h0)
  have hbdry_eval : ∀ (m : ℕ) (c : Cycle X (m + 1)),
      (∀ v, v ≠ genericPoint (Simplex X (m + 1)) → c v = 0) →
      ∀ w : Simplex X m,
        boundaryCoeff 0 c w =
          if w = genericPoint (Simplex X m) then
            (if Even (m + 1) then 1 else 0) * c (genericPoint (Simplex X (m + 1)))
          else 0 := by
    intro m c hc w
    unfold boundaryCoeff
    have hterm : ∀ i : Fin (m + 2),
        (∑ᶠ v, c v * (faceMultiplicity 0 i.succAboveEmb v w : ℚ)) =
          c (genericPoint (Simplex X (m + 1))) *
            (if w = genericPoint (Simplex X m) then (1 : ℚ) else 0) := by
      intro i
      rw [finsum_eq_single (fun v => c v * (faceMultiplicity 0 i.succAboveEmb v w : ℚ))
        (genericPoint (Simplex X (m + 1))) (fun v hv => by rw [hc v hv, zero_mul])]
      by_cases hw : w = genericPoint (Simplex X m)
      · subst hw
        rw [faceMultiplicity_zero_genericPoint_self X hfield i.succAboveEmb, if_pos rfl]
        simp
      · rw [faceMultiplicity_zero_genericPoint_ne X hfield i.succAboveEmb hw, if_neg hw]
        simp
    simp_rw [hterm]
    rw [← Finset.sum_mul, alternating_sum_fin (m + 1)]
    split_ifs <;> ring
  by_cases hn : Even n
  · let b : Cycle X (n + 2) := singleCycle η2 (a η1)
    have hb_only : ∀ v : Simplex X (n + 2), v ≠ η2 → b v = 0 := fun v hv => if_neg hv
    have hb_η2 : b η2 = a η1 := if_pos rfl
    refine ⟨b, ?_, ?_⟩
    · intro v hv
      have hv_eq : v = η2 := by
        by_contra hne
        exact hv (hb_only v hne)
      rw [hv_eq]
      exact isAdmissible_zero_genericPoint X hfield (n + 2)
    · intro w
      rw [hbdry_eval (n + 1) b hb_only w]
      have hev : Even (n + 1 + 1) := by
        obtain ⟨k, rfl⟩ := hn
        exact ⟨k + 1, by omega⟩
      rw [if_pos hev, one_mul, hb_η2]
      by_cases hw : w = η1
      · rw [if_pos hw, hw]
      · rw [if_neg hw, ha_only w hw]
  · have hodd : Even (n + 1) := by rwa [Nat.even_add_one]
    have h0 := hbdry η0
    rw [hbdry_eval n a ha_only η0, if_pos rfl, if_pos hodd, one_mul] at h0
    have ha0 : a = 0 := by
      refine DFunLike.ext a 0 fun v => ?_
      by_cases hv : v = η1
      · rw [hv, h0]; rfl
      · exact ha_only v hv
    refine ⟨0, supportedIn_zero' 0, fun w => ?_⟩
    rw [boundaryCoeff_zero', ha0]; rfl

private lemma topologicalKrullDim_affineOpen_finite_of_locallyOfFiniteType
    {K : Type} [Field K] {X : Scheme} (f : X ⟶ FieldSpec K) [LocallyOfFiniteType f]
    (U : X.Opens) (hUaff : IsAffineOpen U) :
    ∃ N : ℕ, topologicalKrullDim U.toScheme ≤ (N : WithBot ℕ∞) := by
  have : IsAffine U.toScheme := hUaff
  let g : U.toScheme ⟶ FieldSpec K := U.ι ≫ f
  have : LocallyOfFiniteType g := inferInstance
  have hspec_lft : LocallyOfFiniteType (U.toScheme.isoSpec.inv ≫ g) := inferInstance
  let φ : CommRingCat.of K ⟶ Γ(U.toScheme, ⊤) := (Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop
  have hspec_eq : Spec.map φ = U.toScheme.isoSpec.inv ≫ g := by
    rw [Iso.eq_inv_comp]
    have h1 := Scheme.toSpecΓ_naturality g
    dsimp only [φ]
    rw [Spec.map_comp, ← Category.assoc]
    have h2 : U.toScheme.isoSpec.hom = U.toScheme.toSpecΓ := rfl
    rw [h2, ← h1]
    have h3 : (FieldSpec K).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of K)).inv = 𝟙 (FieldSpec K) :=
      toSpecΓ_SpecMap_ΓSpecIso_inv (.of K)
    rw [Category.assoc, h3, Category.comp_id]
  have hft_φ : RingHom.FiniteType φ.hom := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    rw [hspec_eq]
    exact hspec_lft
  let _ : Algebra K Γ(U.toScheme, ⊤) := φ.hom.toAlgebra
  have hAlgFT : Algebra.FiniteType K Γ(U.toScheme, ⊤) := hft_φ
  obtain ⟨s, hs⟩ := hAlgFT
  let evalHom : MvPolynomial s K →+* Γ(U.toScheme, ⊤) :=
    (MvPolynomial.aeval (R := K) (Subtype.val : s → Γ(U.toScheme, ⊤))).toRingHom
  have hsurj : Function.Surjective evalHom := by
    intro y
    have hy : y ∈ Algebra.adjoin K (s : Set Γ(U.toScheme, ⊤)) := by rw [hs]; trivial
    have hrange : Set.range (Subtype.val : s → Γ(U.toScheme, ⊤)) = (s : Set Γ(U.toScheme, ⊤)) :=
      Subtype.range_coe
    rw [← hrange, Algebra.adjoin_range_eq_range_aeval] at hy
    exact hy
  refine ⟨s.card, ?_⟩
  rw [topologicalKrullDim_eq_of_scheme_iso U.toScheme.isoSpec,
    topologicalKrullDim_spec_eq_ringKrullDim]
  refine le_trans (ringKrullDim_le_of_surjective evalHom hsurj) ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma exists_nat_topologicalKrullDim_of_smooth_projective
    {K : Type} [Field K] {X : Scheme} (f : X ⟶ FieldSpec K)
    [Nonempty X] (hsm : Smooth f) (hproj : IsProjectiveOver f) :
    ∃ d : ℕ, topologicalKrullDim X = (d : WithBot ℕ∞) := by
  classical
  have : Smooth f := hsm
  have : LocallyOfFiniteType f := inferInstance
  have : CompactSpace X := compactSpace_of_projectiveOver hproj
  have hpt : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ N : ℕ, topologicalKrullDim U.toScheme ≤ (N : WithBot ℕ∞) := by
    intro x
    obtain ⟨_, ⟨U : X.Opens, hUaff, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hxU, topologicalKrullDim_affineOpen_finite_of_locallyOfFiniteType f U hUaff⟩
  choose U hxU hN using hpt
  choose N hNle using hN
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let M : ℕ := s.sup N
  have hleM : topologicalKrullDim X ≤ (M : WithBot ℕ∞) := by
    refine topologicalKrullDim_le_of_open_cover fun y => ?_
    obtain ⟨x, hx, hyU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    refine ⟨U x, hyU, le_trans (hNle x) ?_⟩
    exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (Finset.le_sup hx))
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    let Z₀ : IrreducibleCloseds X := ⟨closure {x₀}, isIrreducible_singleton.closure, isClosed_closure⟩
    let p₀ : LTSeries (IrreducibleCloseds X) := RelSeries.singleton _ Z₀
    exact le_iSup (fun p : LTSeries (IrreducibleCloseds X) => (p.length : WithBot ℕ∞)) p₀
  rcases h : topologicalKrullDim X with _ | m
  · rw [h] at h0; exact absurd h0 (not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)))
  · rcases m with _ | d
    · rw [h] at hleM
      have : (⊤ : ℕ∞) ≤ (M : ℕ∞) := WithBot.coe_le_coe.mp hleM
      exact absurd this (by simp)
    · exact ⟨d, rfl⟩

-- Part 5: Hypotheses and Main Reduction Theorem

/-- Lower-dimensional connected clopen components (`dim ≤ 2`) arising inside disconnected smooth
projective schemes of Krull dimension `≥ 3`: single-point smooth affine field schemes (`dim = 0`,
`r ≤ -1`), connected curves (`dim = 1`, `r ≤ 1`), or connected surfaces (`dim = 2`, `r ≤ 2`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K),
    Nonempty X → ConnectedSpace X → IsNoetherian X →
    Smooth f → IsProjectiveOver f → ∀ (r : ℤ) (n : ℕ) (a : Cycle X (n + 1)),
      ((Subsingleton X ∧ IsAffine X ∧ IsField Γ(X, ⊤) ∧ topologicalKrullDim X = 0 ∧ r ≤ -1) ∨
        (topologicalKrullDim X = 1 ∧ r ≤ 1) ∨
        (topologicalKrullDim X = (2 : WithBot ℕ∞) ∧ r ≤ 2)) →
      0 ≤ r + (n + 1 : ℤ) → a ≠ 0 →
      SupportedIn r a →
      (∀ w, boundaryCoeff r a w = 0) →
      ∃ b : Cycle X (n + 2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w

/-- Bloch (1986) codimension `≤ 1` rational higher Chow exactness (`(d : ℤ) - 1 ≤ r ≤ (d : ℤ)`,
i.e. `CH^0` and `CH^1`) for connected smooth projective varieties of finite Krull dimension `d ≥ 3`
over finite fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K),
    Nonempty X → ConnectedSpace X → IsNoetherian X →
    ∀ (d : ℕ), 3 ≤ d → topologicalKrullDim X = (d : WithBot ℕ∞) →
    Smooth f → IsProjectiveOver f → ∀ (r : ℤ) (n : ℕ) (a : Cycle X (n + 1)),
      0 ≤ r + (n + 1 : ℤ) → (d : ℤ) - 1 ≤ r → r ≤ (d : ℤ) → a ≠ 0 →
      SupportedIn r a →
      (∀ w, boundaryCoeff r a w = 0) →
      ∃ b : Cycle X (n + 2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w

/-- Open higher-dimensional Parshin Conjecture for connected smooth projective varieties of finite
Krull dimension `d ≥ 3` in codimension `≥ 2` (`r ≤ (d : ℤ) - 2`, `0 ≤ r + (n + 1)`). -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K),
    Nonempty X → ConnectedSpace X → IsNoetherian X →
    ∀ (d : ℕ), 3 ≤ d → topologicalKrullDim X = (d : WithBot ℕ∞) →
    Smooth f → IsProjectiveOver f → ∀ (r : ℤ) (n : ℕ) (a : Cycle X (n + 1)),
      0 ≤ r + (n + 1 : ℤ) → r ≤ (d : ℤ) - 2 → a ≠ 0 →
      SupportedIn r a →
      (∀ w, boundaryCoeff r a w = 0) →
      ∃ b : Cycle X (n + 2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w

theorem main : H1 → H2 → H3 → OMA.R_wp_parshin_s_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ X f hneX hdim3 hsm hproj r n a hdim_nn ha0 hsupp hbdry
  have : IsNoetherian X := isNoetherian_of_smooth_projective hsm hproj
  refine exact_of_connected_components a hsupp hbdry ?_
  intro U hUclosed hUne hUconn aU haU0 haUsupp haUbdry
  have hUsm : Smooth (U.ι ≫ f) := by
    have : Smooth f := hsm
    exact inferInstance
  have hUproj : IsProjectiveOver (U.ι ≫ f) := isProjectiveOver_clopen hproj U hUclosed
  have hUnoeth : IsNoetherian U := isNoetherian_of_smooth_projective hUsm hUproj
  obtain ⟨d, hd⟩ := exists_nat_topologicalKrullDim_of_smooth_projective (U.ι ≫ f) hUsm hUproj
  by_cases hr_gt : (d : ℤ) < r
  · exact absurd (cycle_eq_zero_of_krullDim_lt_r (d := d) hd.le hr_gt haUsupp) haU0
  · have hr_led : r ≤ (d : ℤ) := by omega
    by_cases hd0 : d = 0
    · subst hd0
      have hUdim0 : topologicalKrullDim U = 0 := by simpa using hd
      obtain ⟨hUaff, hUsub, hUfield⟩ :=
        isField_globalSections_of_smooth_krullDim_zero U (U.ι ≫ f) hUdim0 hUsm
      by_cases hr_zero : r = 0
      · subst hr_zero
        exact exact_of_krullDim_zero_r_zero U hUfield aU haUsupp haUbdry
      · have hr_neg : r ≤ -1 := by omega
        exact h1 K U (U.ι ≫ f) hUne hUconn hUnoeth hUsm hUproj r n aU
          (Or.inl ⟨hUsub, hUaff, hUfield, hUdim0, hr_neg⟩) hdim_nn haU0 haUsupp haUbdry
    · by_cases hd1 : d = 1
      · subst hd1
        have hUdim1 : topologicalKrullDim U = 1 := by simpa using hd
        exact h1 K U (U.ι ≫ f) hUne hUconn hUnoeth hUsm hUproj r n aU
          (Or.inr (Or.inl ⟨hUdim1, by omega⟩)) hdim_nn haU0 haUsupp haUbdry
      · by_cases hd2 : d = 2
        · subst hd2
          have hUdim2 : topologicalKrullDim U = (2 : WithBot ℕ∞) := by simpa using hd
          exact h1 K U (U.ι ≫ f) hUne hUconn hUnoeth hUsm hUproj r n aU
            (Or.inr (Or.inr ⟨hUdim2, by omega⟩)) hdim_nn haU0 haUsupp haUbdry
        · have hd_ge3 : 3 ≤ d := by omega
          by_cases hr_cod1 : (d : ℤ) - 1 ≤ r
          · exact h2 K U (U.ι ≫ f) hUne hUconn hUnoeth d hd_ge3 hd hUsm hUproj r n aU
              hdim_nn hr_cod1 hr_led haU0 haUsupp haUbdry
          · have hr_cod2 : r ≤ (d : ℤ) - 2 := by omega
            exact h3 K U (U.ι ≫ f) hUne hUconn hUnoeth d hd_ge3 hd hUsm hUproj r n aU
              hdim_nn hr_cod2 haU0 haUsupp haUbdry

end

end OMA.R_wp_parshin_s_conjecture_R1_H2_R1_H2_R1
