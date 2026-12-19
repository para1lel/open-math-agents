import OMAReductions.R_arxiv_2002_03617_R1
import Mathlib

-- Reduction arxiv-2002.03617.R1.H1.R1 of step arxiv-2002.03617.R1.H1
-- Credit: @para1lel

/-
# Reduction `arxiv-2002.03617.R1.H1.R1`

Reduction of the compact-open density half (`OMA.R_arxiv_2002_03617_R1.H1`) of O. Yu. Aristov's
Conjecture 1.5 (arXiv:2002.03617) to two mutually orthogonal, strictly necessary hypotheses
mirroring the exact boundary in Aristov's paper:
- `H1`: compact-open density for connected non-compact Stein complex Lie groups (`1 ≤ n`,
  `ConnectedSpace G`, corresponding to Aristov's connected/finite-component theorem).
- `H2`: single-component compact-open approximation on `G₀`-supported holomorphic functions for
  infinite-component Stein complex Lie groups with `1 ≤ n` and non-compact identity component `G₀`
  (the open infinite-component core of Conjecture 1.5).

Unconditional results proved in this file:
1. Local connectedness of complex Lie groups (`ChartedSpace.locallyConnectedSpace`), yielding
   open-closed normal identity component `G₀ = Subgroup.connectedComponentOfOne G` and discrete
   coset quotient `G ⧸ G₀`, together with `n = 0 → IsCompact (G₀ : Set G)` (`G₀ = {1}`).
2. Complete unconditional discharge of `compactOpenDense` for every Stein complex Lie group
   whose identity component `G₀` is compact (covering all `n = 0` discrete groups as well as all
   compact-`G₀` extensions), via finite clopen-coset compact indicator cutoff.
3. Full finite-component reduction (`Finite (G ⧸ G₀)` with non-compact `G₀`, `1 ≤ n`):
   - `G₀` inherits `LieGroup 𝓘(ℂ, V n) ω`, `T2Space`, `SecondCountableTopology`, `ConnectedSpace`,
     `¬ CompactSpace`, compact generation (via a compact `closedBall` chart neighborhood of `1`),
     `stein n G₀` (both holomorphic convexity via closedness of `holHull` and point separation),
     and `expType` pairwise point separation.
   - Exact 2-cocycle conjugation-product weight extension: for any `w₀ : Weight G₀`, choosing
     coset representatives `s : G ⧸ G₀ → G` with `s 1 = 1` and cocycle
     `c(q₁, q₂) = s(q₁ * q₂)⁻¹ * s(q₁) * s(q₂) ∈ G₀`, the weight
     `W(x) = (C_coc * C_conj) * ∏ q, w₀(s(q)⁻¹ * (s(π x)⁻¹ * x) * s(q))`
     is a genuine locally bounded submultiplicative `Weight G` dominating `w₀` on every coset.
   - Extending `expType` approximations from `G₀` to each coset `s(q) • G₀` by zero and summing
     over the finitely many cosets discharges `compactOpenDense G` directly from `H1` on `G₀`.
4. Unconditional single-coset localization for infinite-component groups (`Infinite (G ⧸ G₀)`):
   covering any compact `K ⊆ G` by finitely many disjoint clopen cosets, shifting each piece
   into `G₀` with `G₀`-supported cutoff, applying `H2`, and summing the translated clopen-indicator
   approximants recovers full `compactOpenDense G`.
-/

namespace OMA.R_arxiv_2002_03617_R1_H1_R1

open Set OMA.S_arxiv_2002_03617
open scoped Manifold ContDiff BigOperators Topology

/-- Compact-open density for connected non-compact Stein complex Lie groups of positive dimension
(`1 ≤ n`, `ConnectedSpace G`) whose exponential-type functions separate all pairs of points. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : Type) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [ChartedSpace (V n) G]
    [LieGroup 𝓘(ℂ, V n) ω G],
    1 ≤ n → ConnectedSpace G → ¬ CompactSpace G → stein n G →
    (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) →
    (∀ x y : G, x ≠ y → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f y) →
    compactOpenDense (G := G) (n := n)

/-- Single-component compact-open approximation on the identity component `G₀` for
infinite-component Stein complex Lie groups (`1 ≤ n`, `Infinite (G ⧸ G₀)`, `¬ IsCompact G₀`)
whose exponential-type functions separate all pairs of points. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Type) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [ChartedSpace (V n) G]
    [LieGroup 𝓘(ℂ, V n) ω G],
    1 ≤ n →
    Infinite (G ⧸ Subgroup.connectedComponentOfOne G) →
    ¬ IsCompact (Subgroup.connectedComponentOfOne G : Set G) →
    stein n G →
    (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) →
    (∀ x y : G, x ≠ y → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f y) →
    ∀ f : G → ℂ, MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f →
      (∀ x : G, x ∉ Subgroup.connectedComponentOfOne G → f x = 0) →
      ∀ K : Set G, IsCompact K → K ⊆ (Subgroup.connectedComponentOfOne G : Set G) →
        ∀ ε : ℝ, 0 < ε →
          ∃ h : G → ℂ, expType (n := n) h ∧ ∀ x ∈ K, ‖f x - h x‖ < ε

section

/- Weight algebra and expType closure helpers -/

private def constWeight {G : Type*} [TopologicalSpace G] [Group G] (c : ℝ) (hc : 1 ≤ c) :
    Weight G where
  val _ := c
  one_le _ := hc
  mul_le _ _ := by nlinarith
  locBound _ := ⟨Set.univ, isOpen_univ, trivial, c, fun _ _ => le_rfl⟩

private def addWeight {G : Type*} [TopologicalSpace G] [Group G] (w₁ w₂ : Weight G) :
    Weight G where
  val x := w₁.val x + w₂.val x
  one_le x := by linarith [w₁.one_le x, w₂.one_le x]
  mul_le x y := by
    have h1 := w₁.mul_le x y
    have h2 := w₂.mul_le x y
    have h1x : 0 ≤ w₁.val x := by linarith [w₁.one_le x]
    have h1y : 0 ≤ w₁.val y := by linarith [w₁.one_le y]
    have h2x : 0 ≤ w₂.val x := by linarith [w₂.one_le x]
    have h2y : 0 ≤ w₂.val y := by linarith [w₂.one_le y]
    nlinarith
  locBound x := by
    obtain ⟨U₁, hU₁, hxU₁, C₁, hC₁⟩ := w₁.locBound x
    obtain ⟨U₂, hU₂, hxU₂, C₂, hC₂⟩ := w₂.locBound x
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hxU₁, hxU₂⟩, C₁ + C₂,
      fun y hy => add_le_add (hC₁ y hy.1) (hC₂ y hy.2)⟩

private def scaleWeight {G : Type*} [TopologicalSpace G] [Group G] (c : ℝ) (hc : 1 ≤ c)
    (w : Weight G) : Weight G where
  val x := c * w.val x
  one_le x := by nlinarith [w.one_le x]
  mul_le x y := by
    have hmul := w.mul_le x y
    have hwx : 0 ≤ w.val x := by linarith [w.one_le x]
    have hwy : 0 ≤ w.val y := by linarith [w.one_le y]
    have hc2 : c ≤ c * c := by nlinarith
    have h1 : c * w.val (x * y) ≤ c * (w.val x * w.val y) :=
      mul_le_mul_of_nonneg_left hmul (by linarith)
    have h2 : c * (w.val x * w.val y) ≤ (c * c) * (w.val x * w.val y) :=
      mul_le_mul_of_nonneg_right hc2 (mul_nonneg hwx hwy)
    linarith
  locBound x := by
    obtain ⟨U, hU, hxU, C, hC⟩ := w.locBound x
    exact ⟨U, hU, hxU, c * C, fun y hy => mul_le_mul_of_nonneg_left (hC y hy) (by linarith)⟩

private lemma expType_zero {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] : expType (G := G) (n := n) (fun _ => (0 : ℂ)) :=
  ⟨mdifferentiable_const, constWeight 1 le_rfl, fun _ => by simp [constWeight]⟩

private lemma expType_add {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {f g : G → ℂ}
    (hf : expType (G := G) (n := n) f) (hg : expType (G := G) (n := n) g) :
    expType (G := G) (n := n) (fun x => f x + g x) := by
  rcases hf with ⟨hfd, w₁, hw₁⟩
  rcases hg with ⟨hgd, w₂, hw₂⟩
  refine ⟨hfd.add hgd, addWeight w₁ w₂, fun x => ?_⟩
  exact (norm_add_le (f x) (g x)).trans (add_le_add (hw₁ x) (hw₂ x))

private lemma expType_finset_sum {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {ι : Type*} (S : Finset ι) (F : ι → G → ℂ)
    (hF : ∀ i ∈ S, expType (G := G) (n := n) (F i)) :
    expType (G := G) (n := n) (fun x => ∑ i ∈ S, F i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using expType_zero (G := G) (n := n)
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hsum := expType_add h1 h2
    have heq : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      funext x
      exact Finset.sum_insert ha
    rwa [heq]

private lemma mdifferentiable_left_mul {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] [LieGroup 𝓘(ℂ, V n) ω G] (g : G) :
    MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ, V n) (fun x : G => g * x) :=
  ((contMDiff_mul (I := 𝓘(ℂ, V n)) (n := ω) (G := G)).comp
    (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)

private lemma mdifferentiable_indicator_of_isClopen {n : ℕ} {G : Type*} [TopologicalSpace G]
    [ChartedSpace (V n) G] {U : Set G} (hU : IsClopen U) {f : G → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) (U.indicator f) := by
  intro x
  by_cases hx : x ∈ U
  · refine (hf x).congr_of_eventuallyEq ?_
    filter_upwards [hU.2.mem_nhds hx] with y hy
    exact Set.indicator_of_mem hy f
  · refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hU.1.isOpen_compl.mem_nhds hx] with y hy
    exact Set.indicator_of_notMem hy f

private lemma expType_left_translate {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] [LieGroup 𝓘(ℂ, V n) ω G] (g : G) {f : G → ℂ}
    (hf : expType (G := G) (n := n) f) :
    expType (G := G) (n := n) (fun x => f (g * x)) := by
  rcases hf with ⟨hfd, w, hw⟩
  refine ⟨hfd.comp (mdifferentiable_left_mul g), scaleWeight (w.val g) (w.one_le g) w, fun x => ?_⟩
  exact (hw (g * x)).trans (w.mul_le g x)

private lemma expType_indicator_of_isClopen {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {U : Set G} (hU : IsClopen U) {f : G → ℂ}
    (hf : expType (G := G) (n := n) f) :
    expType (G := G) (n := n) (U.indicator f) := by
  rcases hf with ⟨hfd, w, hw⟩
  refine ⟨mdifferentiable_indicator_of_isClopen hU hfd, w, fun x => ?_⟩
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
    exact hw x
  · rw [Set.indicator_of_notMem hx, norm_zero]
    linarith [w.one_le x]

/- Identity component G0: local connectedness, clopenness, normality, discrete quotient -/

private lemma connectedComponentOfOne_isClopen {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ChartedSpace (V n) G] :
    IsClopen (Subgroup.connectedComponentOfOne G : Set G) := by
  have : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace (V n) G
  exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩

private lemma connectedComponentOfOne_normal {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : (Subgroup.connectedComponentOfOne G).Normal where
  conj_mem x hx g := by
    have hcont : Continuous (fun y : G => g * y * g⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hsub : (fun y : G => g * y * g⁻¹) '' connectedComponent (1 : G) ⊆
        connectedComponent (g * 1 * g⁻¹) :=
      hcont.image_connectedComponent_subset 1
    have h1 : g * (1 : G) * g⁻¹ = 1 := by simp
    rw [h1] at hsub
    exact hsub ⟨x, hx, rfl⟩

private lemma coset_preimage_eq {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' {(QuotientGroup.mk g : G ⧸ H)}) =
      (fun x : G => g⁻¹ * x) ⁻¹' (H : Set G) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
  rw [QuotientGroup.eq]
  constructor
  · intro h
    simpa [mul_assoc] using H.inv_mem h
  · intro h
    simpa [mul_assoc] using H.inv_mem h

private lemma coset_isClopen {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ChartedSpace (V n) G] (q : G ⧸ Subgroup.connectedComponentOfOne G) :
    IsClopen ((QuotientGroup.mk : G → G ⧸ Subgroup.connectedComponentOfOne G) ⁻¹' {q}) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [coset_preimage_eq]
    have hcl := connectedComponentOfOne_isClopen (n := n) (G := G)
    have hcont : Continuous (fun x : G => g⁻¹ * x) := continuous_const.mul continuous_id
    exact ⟨hcl.1.preimage hcont, hcl.2.preimage hcont⟩

private lemma coset_eq_image {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' {(QuotientGroup.mk g : G ⧸ H)}) =
      (fun y : G => g * y) '' (H : Set G) := by
  rw [coset_preimage_eq]
  ext x
  simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hx
    exact ⟨g⁻¹ * x, hx, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

private lemma discrete_quotient_of_connectedComponent {n : ℕ} {G : Type*} [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] [ChartedSpace (V n) G] :
    DiscreteTopology (G ⧸ Subgroup.connectedComponentOfOne G) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro q
  have hopen_pre : IsOpen ((QuotientGroup.mk : G → G ⧸ Subgroup.connectedComponentOfOne G) ⁻¹' {q}) :=
    (coset_isClopen (n := n) q).2
  exact QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.mp hopen_pre

private lemma compact_connectedComponent_of_dim_zero {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [ChartedSpace (V 0) G] :
    IsCompact (Subgroup.connectedComponentOfOne G : Set G) := by
  let φ := chartAt (V 0) (1 : G)
  have h1_mem : (1 : G) ∈ φ.source := mem_chart_source (V 0) (1 : G)
  have hsrc_eq : φ.source = {(1 : G)} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      have heq : φ x = φ 1 := Subsingleton.elim _ _
      exact φ.injOn hx h1_mem heq
    · rintro rfl
      exact h1_mem
  have h1_open : IsOpen ({(1 : G)} : Set G) := by
    rw [← hsrc_eq]
    exact φ.open_source
  have h1_clopen : IsClopen ({(1 : G)} : Set G) := ⟨isClosed_singleton, h1_open⟩
  have hsub : (Subgroup.connectedComponentOfOne G : Set G) ⊆ {(1 : G)} := by
    change connectedComponent (1 : G) ⊆ {(1 : G)}
    exact h1_clopen.connectedComponent_subset (Set.mem_singleton 1)
  have hcomp_eq : (Subgroup.connectedComponentOfOne G : Set G) = {(1 : G)} := by
    refine Set.Subset.antisymm hsub ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact (Subgroup.connectedComponentOfOne G).one_mem
  rw [hcomp_eq]
  exact isCompact_singleton

/- Case 1: Unconditional compactOpenDense whenever G0 is compact (includes all n = 0) -/

private lemma compactOpenDense_of_compact_G0 {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ChartedSpace (V n) G]
    (hcomp0 : IsCompact (Subgroup.connectedComponentOfOne G : Set G)) :
    compactOpenDense (G := G) (n := n) := by
  classical
  have : DiscreteTopology (G ⧸ Subgroup.connectedComponentOfOne G) :=
    discrete_quotient_of_connectedComponent (n := n)
  intro f hf K hK ε hε
  let π : G → G ⧸ Subgroup.connectedComponentOfOne G := QuotientGroup.mk
  have hcontπ : Continuous π := continuous_quot_mk
  have himg_fin : (π '' K).Finite := (hK.image hcontπ).finite_of_discrete
  let S : Finset (G ⧸ Subgroup.connectedComponentOfOne G) := himg_fin.toFinset
  let U : Set G := ⋃ q ∈ S, π ⁻¹' {q}
  have hU_clopen : IsClopen U := by
    have hclosed : IsClosed U :=
      S.finite_toSet.isClosed_biUnion fun q _ => (coset_isClopen (n := n) q).1
    have hopen : IsOpen U :=
      isOpen_biUnion fun q _ => (coset_isClopen (n := n) q).2
    exact ⟨hclosed, hopen⟩
  have hU_compact : IsCompact U := by
    refine S.isCompact_biUnion fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [coset_eq_image]
      exact hcomp0.image (continuous_const.mul continuous_id)
  have hKU : K ⊆ U := by
    intro x hx
    refine Set.mem_biUnion ?_ (Set.mem_singleton (π x))
    exact himg_fin.mem_toFinset.mpr ⟨x, hx, rfl⟩
  let h : G → ℂ := U.indicator f
  have hmdiff : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) h :=
    mdifferentiable_indicator_of_isClopen hU_clopen hf
  have hbdd : ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ U, ‖f x‖ ≤ C := by
    obtain ⟨M, hM⟩ := hU_compact.bddAbove_image hf.continuous.norm.continuousOn
    refine ⟨max M 1, le_max_right M 1, fun x hx => ?_⟩
    exact (hM ⟨x, hx, rfl⟩).trans (le_max_left M 1)
  obtain ⟨C, hC1, hC⟩ := hbdd
  have hexp : expType (G := G) (n := n) h := by
    refine ⟨hmdiff, constWeight C hC1, fun x => ?_⟩
    by_cases hx : x ∈ U
    · rw [show h x = f x from Set.indicator_of_mem hx f]
      exact hC x hx
    · rw [show h x = 0 from Set.indicator_of_notMem hx f, norm_zero]
      dsimp [constWeight]
      linarith
  refine ⟨h, hexp, fun x hxK => ?_⟩
  have hxU : x ∈ U := hKU hxK
  rw [show h x = f x from Set.indicator_of_mem hxU f, sub_self, norm_zero]
  exact hε

/- Case 2: Finite-component reduction to connected G0 -/

private lemma contMDiffAt_opens_mk {n : ℕ} {M G : Type*} [TopologicalSpace M]
    [ChartedSpace (V n) M] [TopologicalSpace G] [ChartedSpace (V n) G]
    (U : TopologicalSpace.Opens G) {f : M → ↥U} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ, V n) 𝓘(ℂ, V n) ω (fun y => (f y).val) x) :
    ContMDiffAt 𝓘(ℂ, V n) 𝓘(ℂ, V n) ω f x := by
  rw [contMDiffAt_iff] at hf ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hf.1, hf.2⟩

private lemma contMDiffAt_opens_prod_mk {n : ℕ} {M₁ M₂ G : Type*} [TopologicalSpace M₁]
    [ChartedSpace (V n) M₁] [TopologicalSpace M₂] [ChartedSpace (V n) M₂]
    [TopologicalSpace G] [ChartedSpace (V n) G]
    (U : TopologicalSpace.Opens G) {f : M₁ × M₂ → ↥U} {x : M₁ × M₂}
    (hf : ContMDiffAt (𝓘(ℂ, V n).prod 𝓘(ℂ, V n)) 𝓘(ℂ, V n) ω (fun y => (f y).val) x) :
    ContMDiffAt (𝓘(ℂ, V n).prod 𝓘(ℂ, V n)) 𝓘(ℂ, V n) ω f x := by
  rw [contMDiffAt_iff] at hf ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hf.1, hf.2⟩

private lemma mdifferentiable_comp_opens_val {n : ℕ} {G : Type*} [TopologicalSpace G]
    [ChartedSpace (V n) G] (U : TopologicalSpace.Opens G) {f : G → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) (fun x : ↥U => f x.val) :=
  hf.comp ((contMDiff_subtype_val (I := 𝓘(ℂ, V n)) (n := ω) (U := U)).mdifferentiable (by simp))

open Classical in
private lemma mdifferentiable_extend_zero_of_isClopen_opens {n : ℕ} {G : Type*}
    [TopologicalSpace G] [ChartedSpace (V n) G] (U : TopologicalSpace.Opens G)
    (hclosed : IsClosed (U : Set G)) {h : ↥U → ℂ}
    (hh : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) h) :
    MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ)
      (fun x : G => if hx : x ∈ (U : Set G) then h ⟨x, hx⟩ else 0) := by
  let F : G → ℂ := fun x => if hx : x ∈ (U : Set G) then h ⟨x, hx⟩ else 0
  intro x
  by_cases hx : x ∈ (U : Set G)
  · have hcont : ContinuousAt F x := by
      rw [ContinuousAt, ← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩,
        Filter.tendsto_map'_iff]
      have hFx : F x = h ⟨x, hx⟩ := dif_pos hx
      rw [hFx]
      have h1 : Filter.Tendsto (fun y : ↥(U : Set G) => h y) (𝓝 ⟨x, hx⟩) (𝓝 (h ⟨x, hx⟩)) :=
        (hh ⟨x, hx⟩).continuousAt
      exact h1.congr (fun y => (dif_pos y.2).symm)
    have hhh := hh ⟨x, hx⟩
    rw [mdifferentiableAt_iff] at hhh ⊢
    refine ⟨hcont, ?_⟩
    have hev : (chartAt (V n) x).symm =ᶠ[𝓝 (chartAt (V n) x x)]
        Subtype.val ∘ (chartAt (V n) (⟨x, hx⟩ : ↥U)).symm :=
      U.chartAt_subtype_val_symm_eventuallyEq (x := (⟨x, hx⟩ : ↥U))
    refine hhh.2.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hev] with z hz
      change F ((chartAt (V n) x).symm z) = h ((chartAt (V n) (⟨x, hx⟩ : ↥U)).symm z)
      rw [hz]
      exact dif_pos ((chartAt (V n) (⟨x, hx⟩ : ↥U)).symm z).2
    · change F ((chartAt (V n) x).symm (chartAt (V n) x x)) =
        h ((chartAt (V n) (⟨x, hx⟩ : ↥U)).symm (chartAt (V n) x x))
      have h1 : (chartAt (V n) x).symm (chartAt (V n) x x) = x :=
        (chartAt (V n) x).left_inv (mem_chart_source (V n) x)
      have h2 : (chartAt (V n) (⟨x, hx⟩ : ↥U)).symm (chartAt (V n) x x) = ⟨x, hx⟩ :=
        (chartAt (V n) (⟨x, hx⟩ : ↥U)).left_inv (mem_chart_source (V n) (⟨x, hx⟩ : ↥U))
      rw [h1, h2]
      exact dif_pos hx
  · refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
    exact dif_neg hy

private lemma isClosed_holHull {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (V n) M]
    (K : Set M) (hK : IsCompact K) : IsClosed (holHull (n := n) K) := by
  by_cases hne : K.Nonempty
  · have heq : holHull (n := n) K =
        ⋂ (f : {f : M → ℂ // MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f}),
          {x : M | ∃ y ∈ K, ‖f.1 x‖ ≤ ‖f.1 y‖} := by
      ext x
      simp [holHull]
    rw [heq]
    refine isClosed_iInter fun f => ?_
    obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hne f.2.continuous.norm.continuousOn
    have hset : {x : M | ∃ y ∈ K, ‖f.1 x‖ ≤ ‖f.1 y‖} = {x : M | ‖f.1 x‖ ≤ ‖f.1 y₀‖} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, hle⟩
        exact hle.trans (hmax hy)
      · intro hle
        exact ⟨y₀, hy₀, hle⟩
    rw [hset]
    exact isClosed_le f.2.continuous.norm continuous_const
  · have hK0 : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hH0 : holHull (n := n) K = ∅ := by
      ext x
      simp only [holHull, hK0, Set.mem_empty_iff_false, false_and, exists_false,
        Set.mem_ofPred_eq, iff_false, not_forall]
      exact ⟨fun _ => 0, mdifferentiable_const, id⟩
    rw [hH0]
    exact isClosed_empty

private lemma compactly_generated_of_connected_manifold {n : ℕ} {G : Type*} [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] [ChartedSpace (V n) G] [ConnectedSpace G] :
    ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤ := by
  let φ := chartAt (V n) (1 : G)
  have h1_mem : (1 : G) ∈ φ.source := mem_chart_source (V n) (1 : G)
  have htar_mem : φ 1 ∈ φ.target := φ.map_source h1_mem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp φ.open_target (φ 1) htar_mem
  let r' := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hcb_sub : Metric.closedBall (φ 1) r' ⊆ φ.target :=
    (Metric.closedBall_subset_ball (by dsimp [r']; linarith : r' < r)).trans hr_sub
  let K : Set G := φ.symm '' Metric.closedBall (φ 1) r'
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (φ 1) r').image_of_continuousOn (φ.continuousOn_symm.mono hcb_sub)
  let U : Set G := φ.symm '' Metric.ball (φ 1) r'
  have hb_sub : Metric.ball (φ 1) r' ⊆ φ.target :=
    Metric.ball_subset_closedBall.trans hcb_sub
  have hU_open : IsOpen U := by
    have hpre : φ.symm '' Metric.ball (φ 1) r' = φ ⁻¹' Metric.ball (φ 1) r' ∩ φ.source := by
      ext x
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨?_, φ.map_target (hb_sub hz)⟩
        rwa [φ.right_inv (hb_sub hz)]
      · rintro ⟨hx, hxs⟩
        exact ⟨φ x, hx, φ.left_inv hxs⟩
    rw [show U = φ.symm '' Metric.ball (φ 1) r' from rfl, hpre]
    have h1 : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ 1) r') :=
      φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
    simpa [Set.inter_comm] using h1
  have h1U : (1 : G) ∈ U := ⟨φ 1, Metric.mem_ball_self hr'_pos, φ.left_inv h1_mem⟩
  have hUK : U ⊆ K := Set.image_mono Metric.ball_subset_closedBall
  have hH_open : IsOpen (Subgroup.closure K : Set G) :=
    Subgroup.isOpen_of_mem_nhds (Subgroup.closure K) (Filter.mem_of_superset (hU_open.mem_nhds h1U)
      (hUK.trans Subgroup.subset_closure))
  have hH_closed : IsClosed (Subgroup.closure K : Set G) :=
    Subgroup.isClosed_of_isOpen (Subgroup.closure K) hH_open
  have hH_univ : (Subgroup.closure K : Set G) = Set.univ :=
    IsClopen.eq_univ ⟨hH_closed, hH_open⟩ ⟨1, (Subgroup.closure K).one_mem⟩
  refine ⟨K, hK_comp, ?_⟩
  rw [eq_top_iff]
  intro x _
  have : x ∈ (Subgroup.closure K : Set G) := by rw [hH_univ]; trivial
  exact this

private lemma single_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f ha]
  have h1 : 1 ≤ f a := hf a ha
  have h2 : 1 ≤ ∏ i ∈ s.erase a, f i :=
    Finset.one_le_prod fun i hi => hf i (Finset.mem_of_mem_erase hi)
  nlinarith

private lemma real_mul_reassoc (c a b : ℝ) : c * (c * a * b) = (c * a) * (c * b) := by ring

/- 2-cocycle conjugation-product weight extension for Finite (G / G0) -/

private lemma exists_extendWeightOfFiniteQuotient {n : ℕ} {G : Type}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [ChartedSpace (V n) G]
    [Fintype (G ⧸ Subgroup.connectedComponentOfOne G)]
    [DecidableEq (G ⧸ Subgroup.connectedComponentOfOne G)]
    (w₀ : Weight (Subgroup.connectedComponentOfOne G)) :
    ∃ W : Weight G, ∀ (q : G ⧸ Subgroup.connectedComponentOfOne G) (g : G),
      (QuotientGroup.mk g : G ⧸ Subgroup.connectedComponentOfOne G) = q →
      ∃ c : ℝ, 1 ≤ c ∧ ∀ y : Subgroup.connectedComponentOfOne G,
        w₀.val y ≤ c * W.val (g * y.val) := by
  let G₀ := Subgroup.connectedComponentOfOne G
  have : G₀.Normal := connectedComponentOfOne_normal
  let π : G →* G ⧸ G₀ := QuotientGroup.mk' G₀
  obtain ⟨s, hs_spec, hs1⟩ : ∃ s : G ⧸ G₀ → G, (∀ q, π (s q) = q) ∧ s 1 = 1 := by
    let s₀ : G ⧸ G₀ → G := fun q =>
      if q = 1 then 1 else Classical.choose (QuotientGroup.mk_surjective (s := G₀) q)
    refine ⟨s₀, fun q => ?_, by dsimp [s₀]; rw [if_pos rfl]⟩
    dsimp [s₀]
    split_ifs with hq
    · subst hq; exact map_one π
    · exact Classical.choose_spec (QuotientGroup.mk_surjective (s := G₀) q)
  have hmem_G0 : ∀ x : G, (s (π x))⁻¹ * x ∈ G₀ := by
    intro x
    have hq : π ((s (π x))⁻¹ * x) = 1 := by
      rw [map_mul, map_inv, hs_spec, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp hq
  let proj : G → G₀ := fun x => ⟨(s (π x))⁻¹ * x, hmem_G0 x⟩
  let conj : G → G₀ → G₀ := fun g y =>
    ⟨g⁻¹ * y.val * g, by
      have := (connectedComponentOfOne_normal (G := G)).conj_mem y.val y.2 g⁻¹
      simpa [mul_assoc] using this⟩
  have hconj_mul : ∀ g (y₁ y₂ : G₀), conj g (y₁ * y₂) = conj g y₁ * conj g y₂ := by
    intro g y₁ y₂
    apply Subtype.ext
    change g⁻¹ * (y₁.val * y₂.val) * g = (g⁻¹ * y₁.val * g) * (g⁻¹ * y₂.val * g)
    simp [mul_assoc]
  let W₀ : G₀ → ℝ := fun y => ∏ q : G ⧸ G₀, w₀.val (conj (s q) y)
  have hW₀_ge1 : ∀ y : G₀, 1 ≤ W₀ y := fun y =>
    Finset.one_le_prod fun q _ => w₀.one_le _
  have hW₀_nonneg : ∀ y : G₀, 0 ≤ W₀ y := fun y => le_trans zero_le_one (hW₀_ge1 y)
  have hW₀_dom : ∀ y : G₀, w₀.val y ≤ W₀ y := by
    intro y
    have h1 : w₀.val (conj (s 1) y) ≤ ∏ q : G ⧸ G₀, w₀.val (conj (s q) y) :=
      single_le_prod_real Finset.univ (fun q => w₀.val (conj (s q) y))
        (fun q _ => w₀.one_le _) (Finset.mem_univ (1 : G ⧸ G₀))
    have hc1 : conj (s 1) y = y := by
      apply Subtype.ext
      change (s 1)⁻¹ * y.val * s 1 = y.val
      rw [hs1]; simp
    rwa [hc1] at h1
  have hW₀_mul : ∀ y₁ y₂ : G₀, W₀ (y₁ * y₂) ≤ W₀ y₁ * W₀ y₂ := by
    intro y₁ y₂
    dsimp [W₀]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun q _ => le_trans zero_le_one (w₀.one_le _)) ?_
    intro q _
    rw [hconj_mul]
    exact w₀.mul_le _ _
  have hcoc_mem : ∀ q₁ q₂ : G ⧸ G₀, (s (q₁ * q₂))⁻¹ * (s q₁ * s q₂) ∈ G₀ := by
    intro q₁ q₂
    have hq : π ((s (q₁ * q₂))⁻¹ * (s q₁ * s q₂)) = 1 := by
      rw [map_mul, map_inv, map_mul, hs_spec, hs_spec, hs_spec, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp hq
  let coc : G ⧸ G₀ → G ⧸ G₀ → G₀ := fun q₁ q₂ => ⟨(s (q₁ * q₂))⁻¹ * (s q₁ * s q₂), hcoc_mem q₁ q₂⟩
  have hW₀_conj : ∀ (q₂ : G ⧸ G₀) (y : G₀),
      W₀ (conj (s q₂) y) ≤
        (∏ q : G ⧸ G₀, w₀.val (coc q₂ q)⁻¹ * w₀.val (coc q₂ q)) * W₀ y := by
    intro q₂ y
    dsimp [W₀]
    have hperm : ∏ q : G ⧸ G₀, w₀.val (conj (s (q₂ * q)) y) =
        ∏ q : G ⧸ G₀, w₀.val (conj (s q) y) :=
      Fintype.prod_equiv (Equiv.mulLeft q₂) _ _ (fun _ => rfl)
    rw [← hperm, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod
      (fun q _ => le_trans zero_le_one (w₀.one_le _)) fun q _ => ?_
    have hrel : conj (s q) (conj (s q₂) y) =
        (coc q₂ q)⁻¹ * conj (s (q₂ * q)) y * coc q₂ q := by
      apply Subtype.ext
      change (s q)⁻¹ * ((s q₂)⁻¹ * y.val * s q₂) * s q =
        ((s (q₂ * q))⁻¹ * (s q₂ * s q))⁻¹ * ((s (q₂ * q))⁻¹ * y.val * s (q₂ * q)) *
          ((s (q₂ * q))⁻¹ * (s q₂ * s q))
      simp [mul_assoc]
    rw [hrel]
    have h1 := w₀.mul_le ((coc q₂ q)⁻¹ * conj (s (q₂ * q)) y) (coc q₂ q)
    have h2 := w₀.mul_le (coc q₂ q)⁻¹ (conj (s (q₂ * q)) y)
    have hpos : 0 ≤ w₀.val (coc q₂ q) := le_trans zero_le_one (w₀.one_le _)
    have h3 := mul_le_mul_of_nonneg_right h2 hpos
    exact (h1.trans h3).trans_eq (by rw [mul_right_comm])
  let C_coc : ℝ := ∏ p : (G ⧸ G₀) × (G ⧸ G₀), W₀ (coc p.1 p.2)
  have hC_coc_ge1 : 1 ≤ C_coc := Finset.one_le_prod fun p _ => hW₀_ge1 _
  have hC_coc_dom : ∀ q₁ q₂, W₀ (coc q₁ q₂) ≤ C_coc := fun q₁ q₂ =>
    single_le_prod_real Finset.univ (fun p : (G ⧸ G₀) × (G ⧸ G₀) => W₀ (coc p.1 p.2))
      (fun p _ => hW₀_ge1 _) (Finset.mem_univ (q₁, q₂))
  let C_conj : ℝ := ∏ q₂ : G ⧸ G₀, ∏ q : G ⧸ G₀, (w₀.val (coc q₂ q)⁻¹ * w₀.val (coc q₂ q))
  have hC_conj_ge1 : 1 ≤ C_conj :=
    Finset.one_le_prod fun q₂ _ => Finset.one_le_prod fun q _ =>
      one_le_mul_of_one_le_of_one_le (w₀.one_le _) (w₀.one_le _)
  have hC_conj_dom : ∀ q₂, (∏ q : G ⧸ G₀, w₀.val (coc q₂ q)⁻¹ * w₀.val (coc q₂ q)) ≤ C_conj :=
    fun q₂ => single_le_prod_real Finset.univ
      (fun r => ∏ q : G ⧸ G₀, w₀.val (coc r q)⁻¹ * w₀.val (coc r q))
      (fun r _ => Finset.one_le_prod fun q _ =>
        one_le_mul_of_one_le_of_one_le (w₀.one_le _) (w₀.one_le _))
      (Finset.mem_univ q₂)
  let C : ℝ := C_coc * C_conj
  have hC_ge1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le hC_coc_ge1 hC_conj_ge1
  have hC_nonneg : 0 ≤ C := le_trans zero_le_one hC_ge1
  let W : Weight G :=
    { val := fun x => C * W₀ (proj x)
      one_le := fun x => one_le_mul_of_one_le_of_one_le hC_ge1 (hW₀_ge1 _)
      mul_le := fun x₁ x₂ => by
        have hproj_mul : proj (x₁ * x₂) =
            coc (π x₁) (π x₂) * conj (s (π x₂)) (proj x₁) * proj x₂ := by
          apply Subtype.ext
          change (s (π (x₁ * x₂)))⁻¹ * (x₁ * x₂) =
            ((s (π x₁ * π x₂))⁻¹ * (s (π x₁) * s (π x₂))) *
              ((s (π x₂))⁻¹ * ((s (π x₁))⁻¹ * x₁) * s (π x₂)) *
              ((s (π x₂))⁻¹ * x₂)
          rw [map_mul]
          simp [mul_assoc]
        rw [hproj_mul]
        have h1 := hW₀_mul (coc (π x₁) (π x₂) * conj (s (π x₂)) (proj x₁)) (proj x₂)
        have h2 := hW₀_mul (coc (π x₁) (π x₂)) (conj (s (π x₂)) (proj x₁))
        have h3 := hW₀_conj (π x₂) (proj x₁)
        have h4 : W₀ (conj (s (π x₂)) (proj x₁)) ≤ C_conj * W₀ (proj x₁) :=
          h3.trans (mul_le_mul_of_nonneg_right (hC_conj_dom (π x₂)) (hW₀_nonneg _))
        have h5 : W₀ (coc (π x₁) (π x₂)) * W₀ (conj (s (π x₂)) (proj x₁)) ≤
            C_coc * (C_conj * W₀ (proj x₁)) :=
          mul_le_mul (hC_coc_dom (π x₁) (π x₂)) h4 (hW₀_nonneg _) (le_trans zero_le_one hC_coc_ge1)
        have h6 : W₀ (coc (π x₁) (π x₂) * conj (s (π x₂)) (proj x₁) * proj x₂) ≤
            C * W₀ (proj x₁) * W₀ (proj x₂) := by
          have h7 := mul_le_mul_of_nonneg_right (h2.trans h5) (hW₀_nonneg (proj x₂))
          exact (h1.trans h7).trans_eq (by rw [← mul_assoc C_coc C_conj])
        have h8 := mul_le_mul_of_nonneg_left h6 hC_nonneg
        exact h8.trans_eq (real_mul_reassoc C (W₀ (proj x₁)) (W₀ (proj x₂)))
      locBound := fun x => by
        let U_coset : Set G := (QuotientGroup.mk : G → G ⧸ G₀) ⁻¹' {π x}
        have hU_open : IsOpen U_coset := (coset_isClopen (n := n) (π x)).2
        have hxU : x ∈ U_coset := Set.mem_singleton (π x)
        have h_each : ∀ q : G ⧸ G₀, ∃ Vq : Set G, IsOpen Vq ∧ x ∈ Vq ∧
            ∃ Bq : ℝ, 1 ≤ Bq ∧ ∀ y ∈ Vq ∩ U_coset, w₀.val (conj (s q) (proj y)) ≤ Bq := by
          intro q
          obtain ⟨O, hO_open, hxO, B, hB⟩ := w₀.locBound (conj (s q) (proj x))
          let φq : G → G := fun y => (s q)⁻¹ * ((s (π x))⁻¹ * y) * s q
          have hφq_cont : Continuous φq :=
            ((continuous_const.mul (continuous_const.mul continuous_id)).mul continuous_const)
          let Vq : Set G := (fun y => (s (π x))⁻¹ * y) ⁻¹' (G₀ : Set G) ∩
            φq ⁻¹' (Subtype.val '' O)
          have hO_val_open : IsOpen (Subtype.val '' O : Set G) :=
            (connectedComponentOfOne_isClopen (n := n) (G := G)).2.isOpenEmbedding_subtypeVal.isOpenMap O hO_open
          have hG0_open : IsOpen (G₀ : Set G) :=
            (connectedComponentOfOne_isClopen (n := n) (G := G)).2
          have hVq_open : IsOpen Vq :=
            (hG0_open.preimage (continuous_const.mul continuous_id)).inter (hO_val_open.preimage hφq_cont)
          have hxVq : x ∈ Vq := ⟨hmem_G0 x, ⟨conj (s q) (proj x), hxO, rfl⟩⟩
          refine ⟨Vq, hVq_open, hxVq, max B 1, le_max_right B 1, fun y hy => ?_⟩
          have hyπ : π y = π x := hy.2
          have hφy : φq y ∈ Subtype.val '' O := hy.1.2
          rcases hφy with ⟨z, hzO, hz_eq⟩
          have hzeq : conj (s q) (proj y) = z := by
            apply Subtype.ext
            rw [hz_eq]
            change (s q)⁻¹ * ((s (π y))⁻¹ * y) * s q = (s q)⁻¹ * ((s (π x))⁻¹ * y) * s q
            rw [hyπ]
          rw [hzeq]
          exact (hB z hzO).trans (le_max_left B 1)
        choose Vq hVq_open hxVq Bq hBq1 hBq using h_each
        let V_all : Set G := U_coset ∩ ⋂ q : G ⧸ G₀, Vq q
        have hV_open : IsOpen V_all :=
          hU_open.inter (isOpen_iInter_of_finite fun q => hVq_open q)
        have hxV : x ∈ V_all := ⟨hxU, Set.mem_iInter.mpr hxVq⟩
        refine ⟨V_all, hV_open, hxV, C * ∏ q : G ⧸ G₀, Bq q, fun y hy => ?_⟩
        refine mul_le_mul_of_nonneg_left ?_ hC_nonneg
        refine Finset.prod_le_prod (fun q _ => le_trans zero_le_one (w₀.one_le _)) fun q _ => ?_
        exact hBq q y ⟨Set.mem_iInter.mp hy.2 q, hy.1⟩ }
  refine ⟨W, fun q g hg => ?_⟩
  have hqg : π g = q := hg
  have hgs_mem : (s q)⁻¹ * g ∈ G₀ := by
    have : π ((s q)⁻¹ * g) = 1 := by rw [map_mul, map_inv, hs_spec, hqg, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp this
  let u₀ : G₀ := ⟨(s q)⁻¹ * g, hgs_mem⟩
  refine ⟨w₀.val u₀⁻¹, w₀.one_le _, fun y => ?_⟩
  have hproj_gy : proj (g * y.val) = u₀ * y := by
    apply Subtype.ext
    have hy1 : π y.val = 1 := (QuotientGroup.eq_one_iff y.val).mpr y.2
    have hπgy : π (g * y.val) = q := by
      rw [map_mul, hqg, hy1, mul_one]
    change (s (π (g * y.val)))⁻¹ * (g * y.val) = ((s q)⁻¹ * g) * y.val
    rw [hπgy, mul_assoc]
  have h1 : w₀.val y ≤ w₀.val u₀⁻¹ * w₀.val (u₀ * y) := by
    have := w₀.mul_le u₀⁻¹ (u₀ * y)
    simpa [mul_assoc] using this
  have h2 : w₀.val (u₀ * y) ≤ W.val (g * y.val) := by
    change w₀.val (u₀ * y) ≤ C * W₀ (proj (g * y.val))
    rw [hproj_gy]
    exact (hW₀_dom (u₀ * y)).trans (le_mul_of_one_le_left (hW₀_nonneg _) hC_ge1)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (w₀.one_le _)))

private lemma compactOpenDense_of_finite_quotient {n : ℕ} {G : Type}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace (V n) G] [LieGroup 𝓘(ℂ, V n) ω G]
    (hn : 1 ≤ n) (hcomp0 : ¬ IsCompact (Subgroup.connectedComponentOfOne G : Set G))
    (hfin : Finite (G ⧸ Subgroup.connectedComponentOfOne G))
    (hstein : stein n G)
    (hsepAll : ∀ x y : G, x ≠ y → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f y)
    (h1 : H1) : compactOpenDense (G := G) (n := n) := by
  classical
  let G₀ := Subgroup.connectedComponentOfOne G
  have hcl0 : IsClopen (G₀ : Set G) := connectedComponentOfOne_isClopen (n := n)
  let U₀ : TopologicalSpace.Opens G := ⟨(G₀ : Set G), hcl0.2⟩
  let : ChartedSpace (V n) ↥G₀ := TopologicalSpace.Opens.instChartedSpace U₀
  have : HasGroupoid ↥G₀ (contDiffGroupoid ω 𝓘(ℂ, V n)) :=
    TopologicalSpace.Opens.instHasGroupoid (contDiffGroupoid ω 𝓘(ℂ, V n)) U₀
  have hval_smooth : ContMDiff 𝓘(ℂ, V n) 𝓘(ℂ, V n) ω (Subtype.val : ↥G₀ → G) :=
    contMDiff_subtype_val (U := U₀)
  have : LieGroup 𝓘(ℂ, V n) ω ↥G₀ :=
    { compatible := HasGroupoid.compatible
      contMDiff_mul := by
        intro p
        refine contMDiffAt_opens_prod_mk U₀ ?_
        have hcomp : ContMDiff (𝓘(ℂ, V n).prod 𝓘(ℂ, V n)) 𝓘(ℂ, V n) ω
            (fun q : ↥G₀ × ↥G₀ => q.1.val * q.2.val) :=
          (contMDiff_mul (I := 𝓘(ℂ, V n)) (n := ω) (G := G)).comp
            ((hval_smooth.comp contMDiff_fst).prodMk (hval_smooth.comp contMDiff_snd))
        exact hcomp p
      contMDiff_inv := by
        intro x
        refine contMDiffAt_opens_mk U₀ ?_
        have hcomp : ContMDiff 𝓘(ℂ, V n) 𝓘(ℂ, V n) ω (fun y : ↥G₀ => y.val⁻¹) :=
          (contMDiff_inv (I := 𝓘(ℂ, V n)) (n := ω) (G := G)).comp hval_smooth
        exact hcomp x }
  have : ConnectedSpace ↥G₀ :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have : SecondCountableTopology ↥G₀ :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have hnotcomp0 : ¬ CompactSpace ↥G₀ := by
    intro hc
    exact hcomp0 (isCompact_iff_compactSpace.mpr hc)
  have hstein0 : stein n ↥G₀ := by
    constructor
    · intro K₀ hK₀
      have hK_img : IsCompact ((Subtype.val : ↥G₀ → G) '' K₀) :=
        hK₀.image continuous_subtype_val
      have hH_comp : IsCompact (holHull (n := n) ((Subtype.val : ↥G₀ → G) '' K₀)) :=
        hstein.1 _ hK_img
      have hH0_closed : IsClosed (holHull (n := n) K₀) := isClosed_holHull K₀ hK₀
      have hH0_img_closed : IsClosed ((Subtype.val : ↥G₀ → G) '' holHull (n := n) K₀) :=
        hcl0.1.isClosedEmbedding_subtypeVal.isClosedMap _ hH0_closed
      have hH0_sub : (Subtype.val : ↥G₀ → G) '' holHull (n := n) K₀ ⊆
          holHull (n := n) ((Subtype.val : ↥G₀ → G) '' K₀) := by
        rintro _ ⟨x, hx, rfl⟩ f hf
        obtain ⟨y, hyK₀, hle⟩ := hx (fun z : ↥G₀ => f z.val) (mdifferentiable_comp_opens_val U₀ hf)
        exact ⟨y.val, ⟨y, hyK₀, rfl⟩, hle⟩
      have hH0_img_comp : IsCompact ((Subtype.val : ↥G₀ → G) '' holHull (n := n) K₀) :=
        hH_comp.of_isClosed_subset hH0_img_closed hH0_sub
      exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr hH0_img_comp
    · intro x y hxy
      have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      obtain ⟨f, hf, hfx⟩ := hstein.2 x.val y.val hne
      exact ⟨fun z => f z.val, mdifferentiable_comp_opens_val U₀ hf, hfx⟩
  have hcg0 : ∃ K₀ : Set ↥G₀, IsCompact K₀ ∧ Subgroup.closure K₀ = ⊤ :=
    compactly_generated_of_connected_manifold (n := n)
  have hsep0 : ∀ x y : ↥G₀, x ≠ y → ∃ f : ↥G₀ → ℂ, expType (n := n) f ∧ f x ≠ f y := by
    intro x y hxy
    have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    obtain ⟨f, ⟨hfd, w, hw⟩, hfx⟩ := hsepAll x.val y.val hne
    let w₀ : Weight ↥G₀ :=
      { val := fun z => w.val z.val
        one_le := fun z => w.one_le z.val
        mul_le := fun z₁ z₂ => w.mul_le z₁.val z₂.val
        locBound := fun z => by
          obtain ⟨O, hO, hzO, C, hC⟩ := w.locBound z.val
          exact ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val, hzO, C,
            fun u hu => hC u.val hu⟩ }
    exact ⟨fun z => f z.val, ⟨mdifferentiable_comp_opens_val U₀ hfd, w₀, fun z => hw z.val⟩, hfx⟩
  have hdense0 : compactOpenDense (G := ↥G₀) (n := n) :=
    h1 n ↥G₀ hn inferInstance hnotcomp0 hstein0 hcg0 hsep0
  -- Now prove compactOpenDense G by summing finite coset extensions from G0
  obtain ⟨_⟩ := nonempty_fintype (G ⧸ G₀)
  intro f hf K hK ε hε
  let π : G → G ⧸ G₀ := QuotientGroup.mk
  have hsurj : ∀ q : G ⧸ G₀, ∃ g : G, π g = q := QuotientGroup.mk_surjective
  let rep : G ⧸ G₀ → G := fun q => Classical.choose (hsurj q)
  have hrep : ∀ q : G ⧸ G₀, π (rep q) = q := fun q => Classical.choose_spec (hsurj q)
  have h_coset : ∀ q : G ⧸ G₀, ∃ Hq : G → ℂ,
      expType (G := G) (n := n) Hq ∧
      (∀ x, x ∉ π ⁻¹' {q} → Hq x = 0) ∧
      (∀ x ∈ K, x ∈ π ⁻¹' {q} → ‖f x - Hq x‖ < ε) := by
    intro q
    let g := rep q
    have hgq : (QuotientGroup.mk g : G ⧸ G₀) = q := hrep q
    let Kq_G : Set G := (fun x => g⁻¹ * x) '' (K ∩ π ⁻¹' {q})
    have hKq_sub : Kq_G ⊆ (G₀ : Set G) := by
      rintro _ ⟨x, ⟨_, hxq⟩, rfl⟩
      have hmem : x ∈ (fun y => g⁻¹ * y) ⁻¹' (G₀ : Set G) := by
        rw [← coset_preimage_eq G₀ g, hgq]
        exact hxq
      exact hmem
    have hKq_comp_G : IsCompact Kq_G :=
      (hK.inter_right (coset_isClopen (n := n) q).1).image (continuous_const.mul continuous_id)
    let Kq : Set ↥G₀ := Subtype.val ⁻¹' Kq_G
    have hKq_comp : IsCompact Kq := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' (Subtype.val ⁻¹' Kq_G : Set ↥G₀) = Kq_G :=
        Set.image_preimage_eq_iff.mpr (by simpa using hKq_sub)
      change IsCompact (Subtype.val '' (Subtype.val ⁻¹' Kq_G : Set ↥G₀))
      rwa [himg]
    let fq : ↥G₀ → ℂ := fun y => f (g * y.val)
    have hfq : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) fq :=
      mdifferentiable_comp_opens_val U₀ (hf.comp (mdifferentiable_left_mul g))
    obtain ⟨hq, ⟨hhq_mdiff, w₀, hw₀⟩, happrox⟩ := hdense0 fq hfq Kq hKq_comp ε hε
    obtain ⟨W, hW⟩ := exists_extendWeightOfFiniteQuotient (n := n) w₀
    obtain ⟨c, hc1, hdom⟩ := hW q g hgq
    let ext0 : G → ℂ := fun x => if hx : x ∈ (U₀ : Set G) then hq ⟨x, hx⟩ else 0
    have hext0_mdiff : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) ext0 :=
      mdifferentiable_extend_zero_of_isClopen_opens U₀ hcl0.1 hhq_mdiff
    let Hq : G → ℂ := fun x => ext0 (g⁻¹ * x)
    have hHq_mdiff : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) Hq :=
      hext0_mdiff.comp (mdifferentiable_left_mul g⁻¹)
    have hHq_exp : expType (G := G) (n := n) Hq := by
      refine ⟨hHq_mdiff, scaleWeight c hc1 W, fun x => ?_⟩
      dsimp [Hq, ext0, scaleWeight]
      split_ifs with hx
      · have h1' := hw₀ ⟨g⁻¹ * x, hx⟩
        have h2' := hdom ⟨g⁻¹ * x, hx⟩
        have hgx : g * (g⁻¹ * x) = x := by simp
        rw [hgx] at h2'
        exact h1'.trans h2'
      · rw [norm_zero]
        have hWpos : 0 ≤ W.val x := by linarith [W.one_le x]
        nlinarith
    refine ⟨Hq, hHq_exp, ?_, ?_⟩
    · intro x hx
      have hnot : g⁻¹ * x ∉ (U₀ : Set G) := by
        intro hmem
        apply hx
        have hpre := coset_preimage_eq G₀ g
        rw [hgq] at hpre
        rw [hpre]
        exact hmem
      change (if hx' : g⁻¹ * x ∈ (U₀ : Set G) then hq ⟨g⁻¹ * x, hx'⟩ else 0) = 0
      exact dif_neg hnot
    · intro x hxK hxq
      have hxG0 : g⁻¹ * x ∈ (U₀ : Set G) := by
        have hpre := coset_preimage_eq G₀ g
        rw [hgq] at hpre
        rw [hpre] at hxq
        exact hxq
      have hyKq : (⟨g⁻¹ * x, hxG0⟩ : ↥G₀) ∈ Kq := ⟨x, ⟨hxK, hxq⟩, rfl⟩
      have hval := happrox ⟨g⁻¹ * x, hxG0⟩ hyKq
      have hHq_eq : Hq x = hq ⟨g⁻¹ * x, hxG0⟩ := dif_pos hxG0
      have hfq_eq : fq ⟨g⁻¹ * x, hxG0⟩ = f x := by dsimp [fq]; simp
      rw [hHq_eq, ← hfq_eq]
      exact hval
  choose Hq hHq_exp hHq_zero hHq_approx using h_coset
  refine ⟨fun x => ∑ q : G ⧸ G₀, Hq q x, expType_finset_sum Finset.univ Hq (fun q _ => hHq_exp q), ?_⟩
  intro x hxK
  dsimp only
  have hsum_eq : (∑ q : G ⧸ G₀, Hq q x) = Hq (π x) x := by
    rw [Finset.sum_eq_single (π x)]
    · intro q _ hqne
      apply hHq_zero q x
      intro hmem
      exact hqne (Set.mem_singleton_iff.mp hmem).symm
    · intro hnot
      exact absurd (Finset.mem_univ (π x)) hnot
  rw [hsum_eq]
  exact hHq_approx (π x) x hxK (Set.mem_singleton (π x))

/- Case 3: Infinite-component single-coset localization to H2 -/

private lemma compactOpenDense_of_infinite_quotient {n : ℕ} {G : Type}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace (V n) G] [LieGroup 𝓘(ℂ, V n) ω G]
    (hn : 1 ≤ n)
    (hinf : Infinite (G ⧸ Subgroup.connectedComponentOfOne G))
    (hcomp0 : ¬ IsCompact (Subgroup.connectedComponentOfOne G : Set G))
    (hstein : stein n G)
    (hcg : ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤)
    (hsepAll : ∀ x y : G, x ≠ y → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f y)
    (h2 : H2) : compactOpenDense (G := G) (n := n) := by
  classical
  let G₀ := Subgroup.connectedComponentOfOne G
  have hcl0 : IsClopen (G₀ : Set G) := connectedComponentOfOne_isClopen (n := n)
  have : DiscreteTopology (G ⧸ G₀) := discrete_quotient_of_connectedComponent (n := n)
  intro f hf K hK ε hε
  let π : G → G ⧸ G₀ := QuotientGroup.mk
  have hcontπ : Continuous π := continuous_quot_mk
  have himg_fin : (π '' K).Finite := (hK.image hcontπ).finite_of_discrete
  let S : Finset (G ⧸ G₀) := himg_fin.toFinset
  have hsurj : ∀ q : G ⧸ G₀, ∃ g : G, π g = q := QuotientGroup.mk_surjective
  let rep : G ⧸ G₀ → G := fun q => Classical.choose (hsurj q)
  have hrep : ∀ q : G ⧸ G₀, π (rep q) = q := fun q => Classical.choose_spec (hsurj q)
  have h_coset : ∀ q ∈ S, ∃ Hq : G → ℂ,
      expType (G := G) (n := n) Hq ∧
      (∀ x, x ∉ π ⁻¹' {q} → Hq x = 0) ∧
      (∀ x ∈ K, x ∈ π ⁻¹' {q} → ‖f x - Hq x‖ < ε) := by
    intro q _
    let g := rep q
    have hgq : (QuotientGroup.mk g : G ⧸ G₀) = q := hrep q
    let Kq : Set G := (fun x => g⁻¹ * x) '' (K ∩ π ⁻¹' {q})
    have hKq_comp : IsCompact Kq :=
      (hK.inter_right (coset_isClopen (n := n) q).1).image (continuous_const.mul continuous_id)
    have hKq_sub : Kq ⊆ (G₀ : Set G) := by
      rintro _ ⟨x, ⟨_, hxq⟩, rfl⟩
      have hpre := coset_preimage_eq G₀ g
      rw [hgq] at hpre
      rw [hpre] at hxq
      exact hxq
    let fq : G → ℂ := (G₀ : Set G).indicator (fun x => f (g * x))
    have hfq_mdiff : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) fq :=
      mdifferentiable_indicator_of_isClopen hcl0 (hf.comp (mdifferentiable_left_mul g))
    have hfq_zero : ∀ x : G, x ∉ G₀ → fq x = 0 := fun x hx => Set.indicator_of_notMem hx _
    obtain ⟨hq, hhq_exp, happrox⟩ :=
      h2 n G hn hinf hcomp0 hstein hcg hsepAll fq hfq_mdiff hfq_zero Kq hKq_comp hKq_sub ε hε
    let Hq : G → ℂ := (π ⁻¹' {q}).indicator (fun x => hq (g⁻¹ * x))
    have hHq_exp : expType (G := G) (n := n) Hq :=
      expType_indicator_of_isClopen (coset_isClopen (n := n) q) (expType_left_translate g⁻¹ hhq_exp)
    refine ⟨Hq, hHq_exp, fun x hx => Set.indicator_of_notMem hx _, fun x hxK hxq => ?_⟩
    have hyKq : g⁻¹ * x ∈ Kq := ⟨x, ⟨hxK, hxq⟩, rfl⟩
    have hyG0 : g⁻¹ * x ∈ (G₀ : Set G) := hKq_sub hyKq
    have hval := happrox (g⁻¹ * x) hyKq
    have hfq_val : fq (g⁻¹ * x) = f x := by
      dsimp [fq]
      rw [Set.indicator_of_mem hyG0]
      simp
    have hHq_val : Hq x = hq (g⁻¹ * x) := Set.indicator_of_mem hxq _
    rw [hHq_val, ← hfq_val]
    exact hval
  choose Hq hHq_exp hHq_zero hHq_approx using fun q : {q // q ∈ S} => h_coset q.1 q.2
  let H : G → ℂ := fun x => ∑ q ∈ S.attach, Hq q x
  have hH_exp : expType (G := G) (n := n) H :=
    expType_finset_sum S.attach Hq (fun q _ => hHq_exp q)
  refine ⟨H, hH_exp, fun x hxK => ?_⟩
  have hπxS : π x ∈ S := himg_fin.mem_toFinset.mpr ⟨x, hxK, rfl⟩
  let q₀ : {q // q ∈ S} := ⟨π x, hπxS⟩
  have hsum_eq : H x = Hq q₀ x := by
    dsimp [H]
    rw [Finset.sum_eq_single q₀]
    · intro q _ hqne
      apply hHq_zero q x
      intro hmem
      apply hqne
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp hmem).symm
    · intro hnot
      exact absurd (Finset.mem_attach S q₀) hnot
  rw [hsum_eq]
  exact hHq_approx q₀ x hxK (Set.mem_singleton (π x))

end

/-- Main reduction: `H1` (connected non-compact Stein complex Lie groups) and `H2`
(infinite-component Stein complex Lie groups restricted to `G₀`-supported functions on `K ⊆ G₀`)
imply `OMA.R_arxiv_2002_03617_R1.H1`. -/
theorem main : H1 → H2 → OMA.R_arxiv_2002_03617_R1.H1 := by
  intro h1 h2 n G _ _ _ _ _ _ _ hnotcomp hstein hcg hsepAll
  by_cases hcomp0 : IsCompact (Subgroup.connectedComponentOfOne G : Set G)
  · exact compactOpenDense_of_compact_G0 (n := n) hcomp0
  · have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact hcomp0 compact_connectedComponent_of_dim_zero
    by_cases hfin : Finite (G ⧸ Subgroup.connectedComponentOfOne G)
    · exact compactOpenDense_of_finite_quotient hn1 hcomp0 hfin hstein hsepAll h1
    · have hinf : Infinite (G ⧸ Subgroup.connectedComponentOfOne G) :=
        not_finite_iff_infinite.mp hfin
      exact compactOpenDense_of_infinite_quotient hn1 hinf hcomp0 hstein hcg hsepAll h2

end OMA.R_arxiv_2002_03617_R1_H1_R1
