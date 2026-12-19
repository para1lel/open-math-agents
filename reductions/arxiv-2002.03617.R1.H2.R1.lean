import OMAReductions.R_arxiv_2002_03617_R1
import Mathlib

-- Reduction 1 of arxiv-2002.03617.R1.H2 (Aristov Conjecture 1.5, Arens-Michael envelope seminorms)
--
-- Proves unconditionally:
-- 1. Every complex Lie group G modelled on V n = Fin n -> C has an open-and-closed normal
--    identity component G0 = Subgroup.connectedComponentOfOne G, discrete quotient G / G0,
--    and when n = 0 has G0 = {1} (hence compact G0).
-- 2. Finite-Component Localization Theorem: for any compactly generated complex Lie group G
--    (even with infinitely many components), constructing the word-length weight w_L(x) = 2^{L(pi x)}
--    and proper function f_L(x) = L(pi x) + 1 in expAlgebra G shows that every submultiplicative
--    weight-bounded seminorm p on expAlgebra G vanishes on 1_{G \ U_r} for a finite union U_r
--    of cosets of G0, decomposing p into finitely many right-translated G0-supported seminorms.
-- 3. Complete unconditional discharge of all groups with compact identity component G0
--    (including all 0-dimensional finitely generated discrete groups n = 0).
-- 4. Finite-Index Weight-Extension Theorem: when Finite (G / G0), a conjugation-product weight
--    W(y) = prod_q w0(s(q)^(-1) y s(q)) extends every Weight G0 to a Weight G, and G0 inherits
--    LieGroup, stein, ConnectedSpace, and expType point separation, discharging all
--    finitely-many-component Stein Lie groups directly from the connected case H1.
--
-- Splits arxiv-2002.03617.R1.H2 orthogonally with zero over-strengthening into:
-- - H1: connected non-compact Stein complex Lie groups of dimension n >= 1 (Aristov 2021).
-- - H2: infinite-component Stein complex Lie groups with n >= 1 and non-compact G0,
--       restricted to G0-supported submultiplicative weight-bounded seminorms.

namespace OMA.R_arxiv_2002_03617_R1_H2_R1

open Set OMA.S_arxiv_2002_03617 OMA.R_arxiv_2002_03617_R1
open scoped Manifold ContDiff Topology

/-- Connected non-compact Stein complex Lie groups of dimension `n >= 1`:
Arens-Michael envelope seminorm domination (Aristov 2021). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : Type) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [ChartedSpace (V n) G]
    [LieGroup 𝓘(ℂ, V n) ω G],
    1 ≤ n → ConnectedSpace G → ¬ CompactSpace G → stein n G →
    (∀ x y : G, x ≠ y → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f y) →
    envelopeSeminorms (G := G) (n := n)

/-- Infinite-component compactly generated Stein complex Lie groups with `n >= 1` and non-compact
identity component `G0`: compact domination for `G0`-supported submultiplicative weight-bounded
seminorms on `expAlgebra G` (open core of Aristov Conjecture 1.5). -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Type) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [ChartedSpace (V n) G]
    [LieGroup 𝓘(ℂ, V n) ω G],
    1 ≤ n → ¬ IsCompact (connectedComponent (1 : G)) →
    Infinite (G ⧸ Subgroup.connectedComponentOfOne G) →
    stein n G →
    (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) →
    (∀ x y : G, x ≠ y → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f y) →
    ∀ p : Seminorm ℂ (expAlgebra (G := G) (n := n)),
      (∀ f g, p (f * g) ≤ p f * p g) →
      (∀ w : Weight G, ∃ C : ℝ, 0 < C ∧ ∀ f : expAlgebra (G := G) (n := n),
        (∀ x, ‖(f : G → ℂ) x‖ ≤ w.val x) → p f ≤ C) →
      (∀ f : expAlgebra (G := G) (n := n),
        (∀ x ∈ connectedComponent (1 : G), (f : G → ℂ) x = 0) → p f = 0) →
      ∃ K : Set G, IsCompact K ∧ K.Nonempty ∧ ∃ C : ℝ, 0 < C ∧
        ∀ f : expAlgebra (G := G) (n := n), ∃ x ∈ K, p f ≤ C * ‖(f : G → ℂ) x‖

section

-- ## Section 1: Weights, expAlgebra closure, and clopen holomorphic cutoffs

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
    obtain ⟨U₁, hU₁, hx₁, C₁, hC₁⟩ := w₁.locBound x
    obtain ⟨U₂, hU₂, hx₂, C₂, hC₂⟩ := w₂.locBound x
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, C₁ + C₂, fun y hy => ?_⟩
    linarith [hC₁ y hy.1, hC₂ y hy.2]

private def mulWeight {G : Type*} [TopologicalSpace G] [Group G] (w₁ w₂ : Weight G) :
    Weight G where
  val x := w₁.val x * w₂.val x
  one_le x := one_le_mul_of_one_le_of_one_le (w₁.one_le x) (w₂.one_le x)
  mul_le x y := by
    have h1 := w₁.mul_le x y
    have h2 := w₂.mul_le x y
    have h2xy : 0 ≤ w₂.val (x * y) := by linarith [w₂.one_le (x * y)]
    have h1x : 0 ≤ w₁.val x := by linarith [w₁.one_le x]
    have h1y : 0 ≤ w₁.val y := by linarith [w₁.one_le y]
    calc
      w₁.val (x * y) * w₂.val (x * y)
          ≤ (w₁.val x * w₁.val y) * (w₂.val x * w₂.val y) :=
            mul_le_mul h1 h2 h2xy (mul_nonneg h1x h1y)
      _ = (w₁.val x * w₂.val x) * (w₁.val y * w₂.val y) := by ring
  locBound x := by
    obtain ⟨U₁, hU₁, hx₁, C₁, hC₁⟩ := w₁.locBound x
    obtain ⟨U₂, hU₂, hx₂, C₂, hC₂⟩ := w₂.locBound x
    have hC₁0 : 0 ≤ C₁ := by linarith [w₁.one_le x, hC₁ x hx₁]
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, C₁ * C₂, fun y hy => ?_⟩
    have h2y : 0 ≤ w₂.val y := by linarith [w₂.one_le y]
    exact mul_le_mul (hC₁ y hy.1) (hC₂ y hy.2) h2y hC₁0

private lemma expType_const {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] (c : ℂ) : expType (G := G) (n := n) (fun _ => c) := by
  refine ⟨mdifferentiable_const, constWeight (max 1 ‖c‖) (le_max_left 1 ‖c‖), fun _ => ?_⟩
  exact le_max_right 1 ‖c‖

private lemma expType_add {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {f g : G → ℂ} (hf : expType (n := n) f) (hg : expType (n := n) g) :
    expType (n := n) (f + g) := by
  rcases hf with ⟨hfd, w₁, hw₁⟩
  rcases hg with ⟨hgd, w₂, hw₂⟩
  refine ⟨hfd.add hgd, addWeight w₁ w₂, fun x => ?_⟩
  exact (norm_add_le (f x) (g x)).trans (add_le_add (hw₁ x) (hw₂ x))

private lemma expType_mul {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {f g : G → ℂ} (hf : expType (n := n) f) (hg : expType (n := n) g) :
    expType (n := n) (f * g) := by
  rcases hf with ⟨hfd, w₁, hw₁⟩
  rcases hg with ⟨hgd, w₂, hw₂⟩
  refine ⟨hfd.mul hgd, mulWeight w₁ w₂, fun x => ?_⟩
  calc
    ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
    _ ≤ w₁.val x * w₂.val x :=
      mul_le_mul (hw₁ x) (hw₂ x) (norm_nonneg _) (by linarith [w₁.one_le x])

private lemma expType_of_mem_expAlgebra {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {f : G → ℂ} (hf : f ∈ expAlgebra (G := G) (n := n)) :
    expType (n := n) f := by
  let S : Subalgebra ℂ (G → ℂ) :=
    { carrier := {g | expType (n := n) g}
      mul_mem' := fun ha hb => expType_mul ha hb
      one_mem' := expType_const 1
      add_mem' := fun ha hb => expType_add ha hb
      zero_mem' := expType_const 0
      algebraMap_mem' := fun c => expType_const c }
  exact (Algebra.adjoin_le (S := S) fun _ hg => hg) hf

private lemma expType_right_translate {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] [LieGroup 𝓘(ℂ, V n) ω G]
    {f : G → ℂ} (hf : expType (n := n) f) (z : G) :
    expType (n := n) (fun x => f (x * z)) := by
  rcases hf with ⟨hfd, w, hw⟩
  have hmul_mdiff : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ, V n) (fun x : G => x * z) :=
    (contMDiff_mul_right (I := 𝓘(ℂ, V n)) (n := ω) (a := z)).mdifferentiable (by simp)
  refine ⟨hfd.comp hmul_mdiff, mulWeight (constWeight (w.val z) (w.one_le z)) w, fun x => ?_⟩
  calc
    ‖f (x * z)‖ ≤ w.val (x * z) := hw (x * z)
    _ ≤ w.val x * w.val z := w.mul_le x z
    _ = w.val z * w.val x := mul_comm _ _

private lemma mdifferentiable_of_locally_const {n : ℕ} {G : Type*} [TopologicalSpace G]
    [ChartedSpace (V n) G] {f : G → ℂ}
    (hloc : ∀ x : G, ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y = f x) :
    MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f := by
  intro x
  obtain ⟨U, hU, hxU, hconst⟩ := hloc x
  refine (mdifferentiableAt_const (c := f x)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hxU] with y hy
  exact hconst y hy

private noncomputable def clopenInd {G : Type*} (S : Set G) : G → ℂ := by
  classical
  exact fun x => if x ∈ S then (1 : ℂ) else 0

private lemma expType_clopenInd {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {S : Set G} (hS : IsClopen S) :
    expType (G := G) (n := n) (clopenInd S) := by
  classical
  refine ⟨mdifferentiable_of_locally_const fun x => ?_, constWeight 1 le_rfl, fun x => ?_⟩
  · by_cases hx : x ∈ S
    · refine ⟨S, hS.2, hx, fun y hy => ?_⟩
      simp [clopenInd, hx, hy]
    · refine ⟨Sᶜ, hS.1.isOpen_compl, hx, fun y hy => ?_⟩
      simp [clopenInd, hx, show y ∉ S from hy]
  · change ‖if x ∈ S then (1 : ℂ) else 0‖ ≤ 1
    split_ifs <;> simp

private noncomputable def clopenIndEl {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {S : Set G} (hS : IsClopen S) : expAlgebra (G := G) (n := n) :=
  ⟨clopenInd S, Algebra.subset_adjoin (expType_clopenInd hS)⟩

private lemma clopenIndEl_mul_self {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] {S : Set G} (hS : IsClopen S) :
    clopenIndEl (n := n) hS * clopenIndEl (n := n) hS = clopenIndEl (n := n) hS := by
  classical
  apply Subtype.ext
  funext x
  change (if x ∈ S then (1 : ℂ) else 0) * (if x ∈ S then (1 : ℂ) else 0) =
    if x ∈ S then (1 : ℂ) else 0
  split_ifs <;> simp

-- ## Section 2: Open-closed normal identity component G0 and discrete quotient G / G0

private lemma isOpen_connectedComponent_one {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] : IsOpen (connectedComponent (1 : G)) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let φ := chartAt (V n) x
  have hxsrc : x ∈ φ.source := mem_chart_source (V n) x
  have hxtgt : φ x ∈ φ.target := φ.map_source hxsrc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) hxtgt
  let B : Set (V n) := Metric.ball (φ x) r
  let U : Set G := φ.source ∩ φ ⁻¹' B
  have hU_open : IsOpen U :=
    φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hxU : x ∈ U := ⟨hxsrc, Metric.mem_ball_self hr⟩
  have hU_eq : U = φ.symm '' B := by
    ext y
    simp only [U, B, mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨hy, hyB⟩
      exact ⟨φ y, hyB, φ.left_inv hy⟩
    · rintro ⟨z, hzB, rfl⟩
      have hztgt : z ∈ φ.target := hball hzB
      exact ⟨φ.map_target hztgt, by simpa [φ.right_inv hztgt] using hzB⟩
  have hB_conn : IsConnected B := (convex_ball (φ x) r).isConnected ⟨φ x, Metric.mem_ball_self hr⟩
  have hU_conn : IsConnected U := by
    rw [hU_eq]
    exact hB_conn.image φ.symm (φ.continuousOn_invFun.mono hball)
  have hU_sub : U ⊆ connectedComponent (1 : G) := by
    have hx_eq : connectedComponent x = connectedComponent (1 : G) :=
      (connectedComponent_eq hx).symm
    rw [← hx_eq]
    exact hU_conn.isPreconnected.subset_connectedComponent hxU
  exact Filter.mem_of_superset (hU_open.mem_nhds hxU) hU_sub

private lemma isClopen_connectedComponent_one {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] : IsClopen (connectedComponent (1 : G)) :=
  ⟨isClosed_connectedComponent, isOpen_connectedComponent_one (n := n)⟩

private lemma connectedComponentOfOne_normal {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : (Subgroup.connectedComponentOfOne G).Normal := by
  constructor
  intro x hx g
  change g * x * g⁻¹ ∈ connectedComponent (1 : G)
  let c : G → G := fun y => g * y * g⁻¹
  have hc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  have h1 : c 1 = 1 := by simp [c]
  have himg := hc.image_connectedComponent_subset (1 : G)
  rw [h1] at himg
  exact himg ⟨x, hx, rfl⟩

private lemma isClopen_right_coset {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ChartedSpace (V n) G] (g : G) :
    IsClopen ((fun x : G => x * g⁻¹) ⁻¹' connectedComponent (1 : G)) := by
  have hcl := isClopen_connectedComponent_one (n := n) (G := G)
  have hcont : Continuous (fun x : G => x * g⁻¹) := continuous_id.mul continuous_const
  exact ⟨hcl.1.preimage hcont, hcl.2.preimage hcont⟩

private lemma mem_quotient_eq_iff {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (hN : (Subgroup.connectedComponentOfOne G).Normal) (g x : G) :
    (QuotientGroup.mk' (Subgroup.connectedComponentOfOne G) x =
      QuotientGroup.mk' (Subgroup.connectedComponentOfOne G) g) ↔
    x * g⁻¹ ∈ connectedComponent (1 : G) := by
  have := hN
  simp only [QuotientGroup.mk'_apply, QuotientGroup.eq]
  constructor
  · intro h
    have h1 : g⁻¹ * x ∈ Subgroup.connectedComponentOfOne G := by
      simpa [mul_inv_rev] using (Subgroup.connectedComponentOfOne G).inv_mem h
    have h2 : g * (g⁻¹ * x) * g⁻¹ ∈ Subgroup.connectedComponentOfOne G := hN.conj_mem _ h1 g
    have h3 : x * g⁻¹ ∈ Subgroup.connectedComponentOfOne G := by simpa [mul_assoc] using h2
    exact h3
  · intro h
    have h1 : x * g⁻¹ ∈ Subgroup.connectedComponentOfOne G := h
    have h2 : g⁻¹ * (x * g⁻¹) * g ∈ Subgroup.connectedComponentOfOne G := by
      simpa using hN.conj_mem _ h1 g⁻¹
    have h3 : g⁻¹ * x ∈ Subgroup.connectedComponentOfOne G := by simpa [mul_assoc] using h2
    simpa [mul_inv_rev] using (Subgroup.connectedComponentOfOne G).inv_mem h3

private lemma isOpen_quotient_singleton {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ChartedSpace (V n) G]
    (hN : (Subgroup.connectedComponentOfOne G).Normal)
    (q : G ⧸ Subgroup.connectedComponentOfOne G) :
    IsOpen ((QuotientGroup.mk' (Subgroup.connectedComponentOfOne G)) ⁻¹' {q}) := by
  have := hN
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hpre : (QuotientGroup.mk' (Subgroup.connectedComponentOfOne G)) ⁻¹'
      {QuotientGroup.mk g} = (fun x : G => x * g⁻¹) ⁻¹' connectedComponent (1 : G) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact mem_quotient_eq_iff hN g x
  rw [hpre]
  exact (isClopen_right_coset (n := n) g).2

private lemma discrete_quotient {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ChartedSpace (V n) G]
    (hN : (Subgroup.connectedComponentOfOne G).Normal) :
    DiscreteTopology (G ⧸ Subgroup.connectedComponentOfOne G) := by
  have := hN
  rw [discreteTopology_iff_isOpen_singleton]
  intro q
  exact (isQuotientMap_quotient_mk'.isOpen_preimage).mp (isOpen_quotient_singleton (n := n) hN q)

private lemma compact_connectedComponent_one_of_zero {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V 0) G] : IsCompact (connectedComponent (1 : G)) := by
  let φ := chartAt (V 0) (1 : G)
  have h1src : (1 : G) ∈ φ.source := mem_chart_source (V 0) 1
  have hsing : φ.source = {(1 : G)} := by
    ext x
    simp only [mem_singleton_iff]
    constructor
    · intro hx
      have heq : φ x = φ 1 := Subsingleton.elim _ _
      exact φ.injOn hx h1src heq
    · rintro rfl
      exact h1src
  have hopen1 : IsOpen ({(1 : G)} : Set G) := hsing ▸ φ.open_source
  have hsub : connectedComponent (1 : G) ⊆ {(1 : G)} := by
    have hclosed1 : IsClosed ({(1 : G)} : Set G) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro y hy
      let ψ := chartAt (V 0) y
      have hysrc : y ∈ ψ.source := mem_chart_source (V 0) y
      have hsuby : ψ.source ⊆ ({(1 : G)} : Set G)ᶜ := by
        intro z hz hz1
        rw [mem_singleton_iff] at hz1
        subst hz1
        have heq : ψ 1 = ψ y := Subsingleton.elim _ _
        exact hy (ψ.injOn hz hysrc heq).symm
      exact Filter.mem_of_superset (ψ.open_source.mem_nhds hysrc) hsuby
    exact isConnected_connectedComponent.isPreconnected.subset_left_of_subset_union
      hopen1 hclosed1.isOpen_compl
      disjoint_compl_right
      (by intro z _; exact eq_or_ne z 1)
      ⟨1, mem_connectedComponent, rfl⟩
  have heq : connectedComponent (1 : G) = {(1 : G)} :=
    Subset.antisymm hsub (singleton_subset_iff.mpr mem_connectedComponent)
  rw [heq]
  exact isCompact_singleton

-- ## Section 3: Word-length weight and Finite-Component Localization Theorem

private def wordBall {Q : Type*} [Group Q] [DecidableEq Q] (S : Finset Q) : ℕ → Finset Q
  | 0 => {1}
  | r + 1 => wordBall S r ∪ (wordBall S r).biUnion fun x => S.image fun s => x * s

private lemma wordBall_mono {Q : Type*} [Group Q] [DecidableEq Q] (S : Finset Q) :
    ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → wordBall S r₁ ⊆ wordBall S r₂ := by
  intro r₁ r₂ hle
  induction hle with
  | refl => exact Subset.rfl
  | @step m _ ih => exact ih.trans Finset.subset_union_left

private lemma one_mem_wordBall {Q : Type*} [Group Q] [DecidableEq Q] (S : Finset Q) (r : ℕ) :
    (1 : Q) ∈ wordBall S r :=
  wordBall_mono S (Nat.zero_le r) (by simp [wordBall])

private lemma wordBall_mul_mem {Q : Type*} [Group Q] [DecidableEq Q] (S : Finset Q)
    {x y : Q} {r₁ r₂ : ℕ} (hx : x ∈ wordBall S r₁) (hy : y ∈ wordBall S r₂) :
    x * y ∈ wordBall S (r₁ + r₂) := by
  induction r₂ generalizing y with
  | zero =>
    simp only [wordBall, Finset.mem_singleton] at hy
    subst hy
    simpa using hx
  | succ r₂ ih =>
    simp only [wordBall, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hy
    rcases hy with hy | ⟨z, hz, s, hs, rfl⟩
    · exact wordBall_mono S (by omega) (ih hy)
    · have hxz : x * z ∈ wordBall S (r₁ + r₂) := ih hz
      have hstep : (x * z) * s ∈ wordBall S (r₁ + r₂ + 1) := by
        simp only [wordBall, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
        right
        exact ⟨x * z, hxz, s, hs, rfl⟩
      simpa [mul_assoc, Nat.add_assoc] using hstep

private lemma wordBall_inv_mem {Q : Type*} [Group Q] [DecidableEq Q] {S : Finset Q}
    (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) {x : Q} {r : ℕ} (hx : x ∈ wordBall S r) :
    x⁻¹ ∈ wordBall S r := by
  induction r generalizing x with
  | zero =>
    simp only [wordBall, Finset.mem_singleton] at hx
    subst hx
    simp [wordBall]
  | succ r ih =>
    simp only [wordBall, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at hx
    rcases hx with hx | ⟨z, hz, s, hs, rfl⟩
    · exact wordBall_mono S (by omega) (ih hx)
    · have hs1 : s⁻¹ ∈ wordBall S 1 := by
        simp only [wordBall, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_singleton]
        right
        exact ⟨1, rfl, s⁻¹, hSinv s hs, one_mul _⟩
      have hmul := wordBall_mul_mem S hs1 (ih hz)
      have hadd : 1 + r = r + 1 := Nat.add_comm 1 r
      rw [hadd] at hmul
      simpa [mul_inv_rev] using hmul

private lemma wordBall_exhaust {Q : Type*} [Group Q] [DecidableEq Q] {S : Finset Q}
    (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set Q) = ⊤) (q : Q) :
    ∃ r : ℕ, q ∈ wordBall S r := by
  let H : Subgroup Q :=
    { carrier := {x : Q | ∃ r : ℕ, x ∈ wordBall S r}
      one_mem' := ⟨0, one_mem_wordBall S 0⟩
      mul_mem' := by
        rintro x y ⟨r₁, hx⟩ ⟨r₂, hy⟩
        exact ⟨r₁ + r₂, wordBall_mul_mem S hx hy⟩
      inv_mem' := by
        rintro x ⟨r, hx⟩
        exact ⟨r, wordBall_inv_mem hSinv hx⟩ }
  have hSH : (S : Set Q) ⊆ H := by
    intro s hs
    refine ⟨1, ?_⟩
    simp only [wordBall, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_singleton]
    right
    exact ⟨1, rfl, s, hs, one_mul s⟩
  have htop : H = ⊤ := eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le H).mpr hSH)
  have hmem : q ∈ H := htop ▸ Subgroup.mem_top q
  exact hmem

private noncomputable def wordLen {Q : Type*} [Group Q] [DecidableEq Q] {S : Finset Q}
    (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set Q) = ⊤) (q : Q) : ℕ :=
  Nat.find (wordBall_exhaust hSinv hgen q)

private lemma mem_wordBall_wordLen {Q : Type*} [Group Q] [DecidableEq Q] {S : Finset Q}
    (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set Q) = ⊤) (q : Q) :
    q ∈ wordBall S (wordLen hSinv hgen q) :=
  Nat.find_spec (wordBall_exhaust hSinv hgen q)

private lemma wordLen_le_iff {Q : Type*} [Group Q] [DecidableEq Q] {S : Finset Q}
    (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set Q) = ⊤) (q : Q) (r : ℕ) :
    wordLen hSinv hgen q ≤ r ↔ q ∈ wordBall S r := by
  constructor
  · intro hle
    exact wordBall_mono S hle (mem_wordBall_wordLen hSinv hgen q)
  · intro hmem
    exact Nat.find_min' (wordBall_exhaust hSinv hgen q) hmem

private lemma wordLen_mul_le {Q : Type*} [Group Q] [DecidableEq Q] {S : Finset Q}
    (hSinv : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set Q) = ⊤) (q₁ q₂ : Q) :
    wordLen hSinv hgen (q₁ * q₂) ≤ wordLen hSinv hgen q₁ + wordLen hSinv hgen q₂ := by
  rw [wordLen_le_iff]
  exact wordBall_mul_mem S (mem_wordBall_wordLen hSinv hgen q₁) (mem_wordBall_wordLen hSinv hgen q₂)

private lemma nat_succ_le_two_pow (k : ℕ) : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    rw [pow_succ]
    linarith

private lemma seminorm_sum_le {E : Type*} [AddCommGroup E] [Module ℂ E] {ι : Type*}
    (p : Seminorm ℂ E) (f : ι → E) (s : Finset ι) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

private lemma finite_component_localization {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ChartedSpace (V n) G] [LieGroup 𝓘(ℂ, V n) ω G]
    (hcg : ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤)
    (p : Seminorm ℂ (expAlgebra (G := G) (n := n)))
    (hpmul : ∀ f g, p (f * g) ≤ p f * p g)
    (hpbound : ∀ w : Weight G, ∃ C : ℝ, 0 < C ∧ ∀ f : expAlgebra (G := G) (n := n),
      (∀ x, ‖(f : G → ℂ) x‖ ≤ w.val x) → p f ≤ C) :
    ∃ F : Finset G, F.Nonempty ∧
      ∀ f : expAlgebra (G := G) (n := n),
        p f ≤ ∑ g ∈ F,
          p ⟨fun x => (f : G → ℂ) x * clopenInd ((fun y : G => y * g⁻¹) ⁻¹' connectedComponent 1) x,
            (expAlgebra (G := G) (n := n)).mul_mem f.2
              (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ := by
  classical
  have hN : (Subgroup.connectedComponentOfOne G).Normal := connectedComponentOfOne_normal
  let Q := G ⧸ Subgroup.connectedComponentOfOne G
  let π : G →* Q := QuotientGroup.mk' (Subgroup.connectedComponentOfOne G)
  have hQdisc : DiscreteTopology Q := discrete_quotient (n := n) hN
  rcases hcg with ⟨K₀, hK₀, hgen₀⟩
  have hK₀_img_fin : (π '' K₀).Finite :=
    (hK₀.image QuotientGroup.continuous_mk).finite_of_discrete
  let S₀ : Finset Q := hK₀_img_fin.toFinset
  let S : Finset Q := S₀ ∪ S₀.image (·⁻¹)
  have hSinv : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s hs
    simp only [S, Finset.mem_union, Finset.mem_image] at hs ⊢
    rcases hs with hs | ⟨t, ht, rfl⟩
    · right; exact ⟨s, hs, rfl⟩
    · left; rw [inv_inv]; exact ht
  have hSgen : Subgroup.closure (S : Set Q) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ Subgroup.closure K₀ := hgen₀ ▸ Subgroup.mem_top g
    have hmap : π g ∈ Subgroup.map π (Subgroup.closure K₀) := ⟨g, hg, rfl⟩
    rw [MonoidHom.map_closure] at hmap
    refine Subgroup.closure_mono ?_ hmap
    intro y hy
    simp only [S, S₀, Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]
    exact Or.inl hy
  let L : Q → ℕ := wordLen hSinv hSgen
  have hLmul : ∀ q₁ q₂ : Q, L (q₁ * q₂) ≤ L q₁ + L q₂ := wordLen_mul_le hSinv hSgen
  have hopen_fiber : ∀ x : G, IsOpen (π ⁻¹' {π x}) := fun x =>
    isOpen_quotient_singleton (n := n) hN (π x)
  let wL : Weight G :=
    { val := fun x => (2 : ℝ) ^ L (π x)
      one_le := fun x => one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      mul_le := fun x y => by
        rw [map_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hLmul (π x) (π y))
      locBound := fun x => by
        refine ⟨π ⁻¹' {π x}, hopen_fiber x, rfl, (2 : ℝ) ^ L (π x), fun y hy => ?_⟩
        have hpy : π y = π x := hy
        rw [hpy] }
  let fLfun : G → ℂ := fun x => ((L (π x) + 1 : ℕ) : ℂ)
  have hfL_exp : expType (G := G) (n := n) fLfun := by
    refine ⟨mdifferentiable_of_locally_const fun x =>
      ⟨π ⁻¹' {π x}, hopen_fiber x, rfl, fun y hy => by
        have hpy : π y = π x := hy
        simp [fLfun, hpy]⟩, wL, fun x => ?_⟩
    change ‖((L (π x) + 1 : ℕ) : ℂ)‖ ≤ (2 : ℝ) ^ L (π x)
    rw [Complex.norm_natCast]
    simpa [Nat.cast_add, Nat.cast_one] using nat_succ_le_two_pow (L (π x))
  let fL : expAlgebra (G := G) (n := n) := ⟨fLfun, Algebra.subset_adjoin hfL_exp⟩
  obtain ⟨C₁, hC₁pos, hC₁⟩ := hpbound (constWeight 1 le_rfl)
  obtain ⟨r, hr⟩ := exists_nat_gt (p fL * C₁)
  let U : Set G := {x : G | L (π x) ≤ r}
  have hU_clopen : IsClopen U := by
    have hU_eq : U = π ⁻¹' (wordBall S r : Set Q) := by
      ext x
      simp only [U, mem_ofPred_eq, mem_preimage, Finset.mem_coe, L, wordLen_le_iff]
    rw [hU_eq]
    have hfin_clopen : IsClopen (wordBall S r : Set Q) := isClopen_discrete _
    exact ⟨hfin_clopen.1.preimage QuotientGroup.continuous_mk,
      hfin_clopen.2.preimage QuotientGroup.continuous_mk⟩
  have hUc_clopen : IsClopen Uᶜ := hU_clopen.compl
  let eOut : expAlgebra (G := G) (n := n) := clopenIndEl (n := n) hUc_clopen
  let gFun : G → ℂ := fun x =>
    if x ∈ Uᶜ then (((L (π x) + 1 : ℕ) : ℂ))⁻¹ else 0
  have hg_exp : expType (G := G) (n := n) gFun := by
    refine ⟨mdifferentiable_of_locally_const fun x =>
      ⟨π ⁻¹' {π x}, hopen_fiber x, rfl, fun y hy => by
        have hpy : π y = π x := hy
        simp [gFun, U, hpy]⟩, constWeight 1 le_rfl, fun x => ?_⟩
    change ‖gFun x‖ ≤ 1
    dsimp only [gFun]
    split_ifs
    · rw [norm_inv, Complex.norm_natCast]
      have hge1 : (1 : ℝ) ≤ (L (π x) + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (L (π x))
      exact inv_le_one_of_one_le₀ hge1
    · simp
  let gEl : expAlgebra (G := G) (n := n) := ⟨gFun, Algebra.subset_adjoin hg_exp⟩
  have hfg : fL * gEl = eOut := by
    apply Subtype.ext
    funext x
    change fLfun x * gFun x = clopenInd Uᶜ x
    dsimp only [fLfun, gFun, clopenInd]
    split_ifs with hx
    · have hne : (((L (π x) + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (L (π x))
      exact mul_inv_cancel₀ hne
    · simp
  have hg_scaled : ∀ x : G, ‖(((r + 1 : ℕ) : ℂ) • gEl : G → ℂ) x‖ ≤ (constWeight 1 le_rfl).val x := by
    intro x
    change ‖((r + 1 : ℕ) : ℂ) * gFun x‖ ≤ 1
    dsimp only [gFun]
    split_ifs with hx
    · have hgt : r < L (π x) := not_le.mp hx
      rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
      have hpos : (0 : ℝ) < (L (π x) + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
      rw [mul_inv_le_iff₀ hpos, one_mul]
      exact_mod_cast (by omega : r + 1 ≤ L (π x) + 1)
    · simp
  have hpg : ((r + 1 : ℕ) : ℝ) * p gEl ≤ C₁ := by
    have h1 := hC₁ (((r + 1 : ℕ) : ℂ) • gEl) hg_scaled
    rw [map_smul_eq_mul, Complex.norm_natCast] at h1
    exact h1
  have hrpos : (0 : ℝ) < (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
  have hp_eOut_lt : p eOut < 1 := by
    have h1 : p eOut ≤ p fL * p gEl := by rw [← hfg]; exact hpmul fL gEl
    have h2 : p gEl ≤ C₁ / (r + 1 : ℕ) := (le_div_iff₀ hrpos).mpr (by linarith)
    have h3 : p fL * p gEl ≤ p fL * (C₁ / (r + 1 : ℕ)) :=
      mul_le_mul_of_nonneg_left h2 (apply_nonneg p fL)
    have h4 : p fL * (C₁ / (r + 1 : ℕ)) = (p fL * C₁) / (r + 1 : ℕ) := by ring
    have h5 : (p fL * C₁) / (r + 1 : ℕ) < 1 := by
      rw [div_lt_one hrpos]
      have : (r : ℝ) < (r + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self r
      linarith
    linarith
  have hp_eOut : p eOut = 0 := by
    have hidem : eOut * eOut = eOut := clopenIndEl_mul_self hUc_clopen
    have hsq : p eOut ≤ p eOut * p eOut := by
      calc p eOut = p (eOut * eOut) := by rw [hidem]
        _ ≤ p eOut * p eOut := hpmul eOut eOut
    have hnn : 0 ≤ p eOut := apply_nonneg p eOut
    nlinarith
  -- Choose one representative g_q in G for each q in wordBall S r
  let rep : Q → G := fun q => (QuotientGroup.mk_surjective q).choose
  have hrep : ∀ q : Q, π (rep q) = q := fun q => (QuotientGroup.mk_surjective q).choose_spec
  let F : Finset G := (wordBall S r).image rep
  have hFne : F.Nonempty := Finset.Nonempty.image ⟨1, one_mem_wordBall S r⟩ rep
  refine ⟨F, hFne, fun f => ?_⟩
  have hrep_inj : Set.InjOn rep (wordBall S r : Set Q) := by
    intro q₁ _ q₂ _ hq
    have := congrArg π hq
    rwa [hrep, hrep] at this
  have hcoset_iff : ∀ (q : Q) (x : G),
      x ∈ (fun y : G => y * (rep q)⁻¹) ⁻¹' connectedComponent (1 : G) ↔ π x = q := by
    intro q x
    conv_rhs => rw [← hrep q]
    exact (mem_quotient_eq_iff hN (rep q) x).symm
  have hdecomp : f = f * eOut +
      ∑ g ∈ F,
        ⟨fun x => (f : G → ℂ) x * clopenInd ((fun y : G => y * g⁻¹) ⁻¹' connectedComponent 1) x,
          (expAlgebra (G := G) (n := n)).mul_mem f.2
            (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ := by
    apply Subtype.ext
    funext x
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Pi.add_apply, Pi.mul_apply]
    have hval : ∀ (s : Finset G) (φ : G → expAlgebra (G := G) (n := n)),
        ((∑ g ∈ s, φ g : expAlgebra (G := G) (n := n)) : G → ℂ) x =
        ∑ g ∈ s, (φ g : G → ℂ) x := by
      intro s φ
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hval F _, Finset.sum_image hrep_inj]
    change (f : G → ℂ) x = (f : G → ℂ) x * clopenInd Uᶜ x + _
    by_cases hxU : x ∈ U
    · have hxBall : π x ∈ wordBall S r := (wordLen_le_iff hSinv hSgen (π x) r).mp hxU
      have hnotc : x ∉ Uᶜ := fun h => h hxU
      simp only [clopenInd, if_neg hnotc, mul_zero, zero_add]
      rw [Finset.sum_eq_single (π x)]
      · rw [if_pos ((hcoset_iff (π x) x).mpr rfl), mul_one]
      · intro q _ hqne
        have hnot : x ∉ (fun z : G => z * (rep q)⁻¹) ⁻¹' connectedComponent (1 : G) := by
          rw [hcoset_iff]; exact Ne.symm hqne
        rw [if_neg hnot, mul_zero]
      · intro hnot; exact (hnot hxBall).elim
    · have hxc : x ∈ Uᶜ := hxU
      have hxNotBall : π x ∉ wordBall S r := fun h => hxU ((wordLen_le_iff hSinv hSgen (π x) r).mpr h)
      simp only [clopenInd, if_pos hxc, mul_one]
      have hzero : ∑ q ∈ wordBall S r,
          (f : G → ℂ) x *
            (if x ∈ (fun z : G => z * (rep q)⁻¹) ⁻¹' connectedComponent (1 : G) then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hnot : x ∉ (fun z : G => z * (rep q)⁻¹) ⁻¹' connectedComponent (1 : G) := by
          rw [hcoset_iff]
          intro heq
          rw [heq] at hxNotBall
          exact hxNotBall hq
        rw [if_neg hnot, mul_zero]
      rw [hzero, add_zero]
  have hp_out0 : p (f * eOut) = 0 := by
    have hle := hpmul f eOut
    rw [hp_eOut, mul_zero] at hle
    exact le_antisymm hle (apply_nonneg p _)
  have hsum_le : p (∑ g ∈ F,
      (⟨fun x => (f : G → ℂ) x * clopenInd ((fun y : G => y * g⁻¹) ⁻¹' connectedComponent 1) x,
        (expAlgebra (G := G) (n := n)).mul_mem f.2
          (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ :
        expAlgebra (G := G) (n := n))) ≤
      ∑ g ∈ F,
        p ⟨fun x => (f : G → ℂ) x * clopenInd ((fun y : G => y * g⁻¹) ⁻¹' connectedComponent 1) x,
          (expAlgebra (G := G) (n := n)).mul_mem f.2
            (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ :=
    seminorm_sum_le p _ F
  calc
    p f = p (f * eOut + ∑ g ∈ F,
        (⟨fun x => (f : G → ℂ) x * clopenInd ((fun y : G => y * g⁻¹) ⁻¹' connectedComponent 1) x,
          (expAlgebra (G := G) (n := n)).mul_mem f.2
            (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ :
          expAlgebra (G := G) (n := n))) := by rw [← hdecomp]
    _ ≤ p (f * eOut) + p (∑ g ∈ F, _) := map_add_le_add p _ _
    _ = p (∑ g ∈ F, _) := by rw [hp_out0, zero_add]
    _ ≤ _ := hsum_le

private noncomputable def cosetSeminorm {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ChartedSpace (V n) G] [LieGroup 𝓘(ℂ, V n) ω G]
    (p : Seminorm ℂ (expAlgebra (G := G) (n := n))) (g : G) :
    Seminorm ℂ (expAlgebra (G := G) (n := n)) := by
  let ψ : expAlgebra (G := G) (n := n) →ₗ[ℂ] expAlgebra (G := G) (n := n) :=
    { toFun := fun f =>
        ⟨fun x => (f : G → ℂ) (x * g⁻¹) *
            clopenInd ((fun y : G => y * g⁻¹) ⁻¹' connectedComponent (1 : G)) x,
          (expAlgebra (G := G) (n := n)).mul_mem
            (Algebra.subset_adjoin (expType_right_translate (expType_of_mem_expAlgebra f.2) g⁻¹))
            (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext; funext x
        simp only [Subalgebra.coe_add, Pi.add_apply]
        ring
      map_smul' := fun c f => by
        apply Subtype.ext; funext x
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  exact p.comp ψ

private lemma cosetSeminorm_props {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ChartedSpace (V n) G] [LieGroup 𝓘(ℂ, V n) ω G]
    (p : Seminorm ℂ (expAlgebra (G := G) (n := n)))
    (hpmul : ∀ f₁ f₂, p (f₁ * f₂) ≤ p f₁ * p f₂)
    (hpbound : ∀ w : Weight G, ∃ C : ℝ, 0 < C ∧ ∀ f : expAlgebra (G := G) (n := n),
      (∀ x, ‖(f : G → ℂ) x‖ ≤ w.val x) → p f ≤ C)
    (g : G) :
    (∀ f₁ f₂, cosetSeminorm p g (f₁ * f₂) ≤ cosetSeminorm p g f₁ * cosetSeminorm p g f₂) ∧
    (∀ w : Weight G, ∃ C : ℝ, 0 < C ∧ ∀ f : expAlgebra (G := G) (n := n),
      (∀ x, ‖(f : G → ℂ) x‖ ≤ w.val x) → cosetSeminorm p g f ≤ C) ∧
    (∀ f : expAlgebra (G := G) (n := n),
      (∀ x ∈ connectedComponent (1 : G), (f : G → ℂ) x = 0) → cosetSeminorm p g f = 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro f₁ f₂
    have hmul_eq :
        (⟨fun x => ((f₁ * f₂ : expAlgebra (G := G) (n := n)) : G → ℂ) (x * g⁻¹) *
            clopenInd ((fun y : G => y * g⁻¹) ⁻¹' connectedComponent (1 : G)) x,
          (expAlgebra (G := G) (n := n)).mul_mem
            (Algebra.subset_adjoin (expType_right_translate (expType_of_mem_expAlgebra (f₁ * f₂).2) g⁻¹))
            (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ :
          expAlgebra (G := G) (n := n)) =
        ⟨fun x => (f₁ : G → ℂ) (x * g⁻¹) *
            clopenInd ((fun y : G => y * g⁻¹) ⁻¹' connectedComponent (1 : G)) x,
          (expAlgebra (G := G) (n := n)).mul_mem
            (Algebra.subset_adjoin (expType_right_translate (expType_of_mem_expAlgebra f₁.2) g⁻¹))
            (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ *
        ⟨fun x => (f₂ : G → ℂ) (x * g⁻¹) *
            clopenInd ((fun y : G => y * g⁻¹) ⁻¹' connectedComponent (1 : G)) x,
          (expAlgebra (G := G) (n := n)).mul_mem
            (Algebra.subset_adjoin (expType_right_translate (expType_of_mem_expAlgebra f₂.2) g⁻¹))
            (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ := by
      apply Subtype.ext
      funext x
      change ((f₁ : G → ℂ) (x * g⁻¹) * (f₂ : G → ℂ) (x * g⁻¹)) * clopenInd _ x =
        ((f₁ : G → ℂ) (x * g⁻¹) * clopenInd _ x) * ((f₂ : G → ℂ) (x * g⁻¹) * clopenInd _ x)
      dsimp only [clopenInd]
      split_ifs <;> ring
    dsimp only [cosetSeminorm, Seminorm.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hmul_eq]
    exact hpmul _ _
  · intro w
    let w' : Weight G := mulWeight (constWeight (w.val g⁻¹) (w.one_le g⁻¹)) w
    obtain ⟨C, hCpos, hC⟩ := hpbound w'
    refine ⟨C, hCpos, fun f hf => ?_⟩
    apply hC
    intro x
    change ‖(f : G → ℂ) (x * g⁻¹) * clopenInd _ x‖ ≤ w.val g⁻¹ * w.val x
    have hind : ‖clopenInd ((fun y : G => y * g⁻¹) ⁻¹' connectedComponent (1 : G)) x‖ ≤ 1 := by
      dsimp only [clopenInd]; split_ifs <;> simp
    calc
      ‖(f : G → ℂ) (x * g⁻¹) * clopenInd _ x‖
          = ‖(f : G → ℂ) (x * g⁻¹)‖ * ‖clopenInd _ x‖ := norm_mul _ _
      _ ≤ ‖(f : G → ℂ) (x * g⁻¹)‖ * 1 :=
        mul_le_mul_of_nonneg_left hind (norm_nonneg _)
      _ = ‖(f : G → ℂ) (x * g⁻¹)‖ := mul_one _
      _ ≤ w.val (x * g⁻¹) := hf (x * g⁻¹)
      _ ≤ w.val x * w.val g⁻¹ := w.mul_le x g⁻¹
      _ = w.val g⁻¹ * w.val x := mul_comm _ _
  · intro f hf0
    have hzero :
        (⟨fun x => (f : G → ℂ) (x * g⁻¹) *
            clopenInd ((fun y : G => y * g⁻¹) ⁻¹' connectedComponent (1 : G)) x,
          (expAlgebra (G := G) (n := n)).mul_mem
            (Algebra.subset_adjoin (expType_right_translate (expType_of_mem_expAlgebra f.2) g⁻¹))
            (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ :
          expAlgebra (G := G) (n := n)) = 0 := by
      apply Subtype.ext
      funext x
      change (f : G → ℂ) (x * g⁻¹) * clopenInd _ x = 0
      dsimp only [clopenInd]
      split_ifs with hx
      · rw [hf0 (x * g⁻¹) hx, zero_mul]
      · rw [mul_zero]
    dsimp only [cosetSeminorm, Seminorm.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hzero, map_zero]

private lemma envelopeSeminorms_of_G₀_supported {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [ChartedSpace (V n) G] [LieGroup 𝓘(ℂ, V n) ω G]
    (hcg : ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤)
    (hsupp : ∀ q : Seminorm ℂ (expAlgebra (G := G) (n := n)),
      (∀ f₁ f₂, q (f₁ * f₂) ≤ q f₁ * q f₂) →
      (∀ w : Weight G, ∃ C : ℝ, 0 < C ∧ ∀ f : expAlgebra (G := G) (n := n),
        (∀ x, ‖(f : G → ℂ) x‖ ≤ w.val x) → q f ≤ C) →
      (∀ f : expAlgebra (G := G) (n := n),
        (∀ x ∈ connectedComponent (1 : G), (f : G → ℂ) x = 0) → q f = 0) →
      ∃ K : Set G, IsCompact K ∧ K.Nonempty ∧ ∃ C : ℝ, 0 < C ∧
        ∀ f : expAlgebra (G := G) (n := n), ∃ x ∈ K, q f ≤ C * ‖(f : G → ℂ) x‖) :
    envelopeSeminorms (G := G) (n := n) := by
  classical
  intro p hpmul hpbound
  obtain ⟨F, hFne, hFbound⟩ := finite_component_localization (n := n) hcg p hpmul hpbound
  have hpiece : ∀ g : G,
      ∃ K : Set G, IsCompact K ∧ K.Nonempty ∧ ∃ C : ℝ, 0 < C ∧
        ∀ f : expAlgebra (G := G) (n := n), ∃ x ∈ K,
          p ⟨fun y => (f : G → ℂ) y * clopenInd ((fun z : G => z * g⁻¹) ⁻¹' connectedComponent 1) y,
            (expAlgebra (G := G) (n := n)).mul_mem f.2
              (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ ≤
            C * ‖(f : G → ℂ) x‖ := by
    intro g
    obtain ⟨hqmul, hqbound, hqsupp⟩ := cosetSeminorm_props p hpmul hpbound g
    obtain ⟨K₀, hK₀, hK₀ne, C₀, hC₀pos, hdom₀⟩ := hsupp (cosetSeminorm p g) hqmul hqbound hqsupp
    refine ⟨(fun y : G => y * g) '' K₀, hK₀.image (continuous_id.mul continuous_const),
      hK₀ne.image _, C₀, hC₀pos, fun f => ?_⟩
    let fg : expAlgebra (G := G) (n := n) :=
      ⟨fun y => (f : G → ℂ) (y * g),
        Algebra.subset_adjoin (expType_right_translate (expType_of_mem_expAlgebra f.2) g)⟩
    obtain ⟨x₀, hx₀K, hx₀le⟩ := hdom₀ fg
    refine ⟨x₀ * g, ⟨x₀, hx₀K, rfl⟩, ?_⟩
    have heq : cosetSeminorm p g fg =
        p ⟨fun y => (f : G → ℂ) y * clopenInd ((fun z : G => z * g⁻¹) ⁻¹' connectedComponent 1) y,
          (expAlgebra (G := G) (n := n)).mul_mem f.2
            (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ := by
      change p _ = p _
      congr 1
      apply Subtype.ext
      funext y
      change (f : G → ℂ) (y * g⁻¹ * g) * _ = (f : G → ℂ) y * _
      rw [inv_mul_cancel_right]
    rw [← heq]
    exact hx₀le
  choose Kf hKf_comp hKf_ne Cf hCf_pos hKf_dom using hpiece
  let K : Set G := ⋃ g ∈ F, Kf g
  have hK_comp : IsCompact K := F.isCompact_biUnion fun g _ => hKf_comp g
  have hK_ne : K.Nonempty := by
    obtain ⟨g₀, hg₀⟩ := hFne
    obtain ⟨x₀, hx₀⟩ := hKf_ne g₀
    exact ⟨x₀, mem_biUnion hg₀ hx₀⟩
  let C : ℝ := ∑ g ∈ F, Cf g
  have hC_pos : 0 < C := Finset.sum_pos (fun g _ => hCf_pos g) hFne
  refine ⟨K, hK_comp, hK_ne, C, hC_pos, fun f => ?_⟩
  have hcont : Continuous fun x : G => ‖(f : G → ℂ) x‖ :=
    (expType_of_mem_expAlgebra f.2).1.continuous.norm
  obtain ⟨x_max, hx_maxK, hx_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont.continuousOn
  refine ⟨x_max, hx_maxK, ?_⟩
  calc
    p f ≤ ∑ g ∈ F,
        p ⟨fun y => (f : G → ℂ) y * clopenInd ((fun z : G => z * g⁻¹) ⁻¹' connectedComponent 1) y,
          (expAlgebra (G := G) (n := n)).mul_mem f.2
            (Algebra.subset_adjoin (expType_clopenInd (isClopen_right_coset (n := n) g)))⟩ :=
      hFbound f
    _ ≤ ∑ g ∈ F, Cf g * ‖(f : G → ℂ) x_max‖ := by
      refine Finset.sum_le_sum fun g hg => ?_
      obtain ⟨xg, hxg, hle⟩ := hKf_dom g f
      have hxgK : xg ∈ K := mem_biUnion hg hxg
      have hnorm : ‖(f : G → ℂ) xg‖ ≤ ‖(f : G → ℂ) x_max‖ := hx_max hxgK
      exact hle.trans (mul_le_mul_of_nonneg_left hnorm (hCf_pos g).le)
    _ = C * ‖(f : G → ℂ) x_max‖ := by rw [← Finset.sum_mul]

-- ## Section 4: Complete unconditional discharge of compact-G0 groups (including n = 0)

private lemma compact_G₀_supported_domination {n : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [ChartedSpace (V n) G] (hcomp₀ : IsCompact (connectedComponent (1 : G)))
    (q : Seminorm ℂ (expAlgebra (G := G) (n := n)))
    (hqbound : ∀ w : Weight G, ∃ C : ℝ, 0 < C ∧ ∀ f : expAlgebra (G := G) (n := n),
      (∀ x, ‖(f : G → ℂ) x‖ ≤ w.val x) → q f ≤ C)
    (hqsupp : ∀ f : expAlgebra (G := G) (n := n),
      (∀ x ∈ connectedComponent (1 : G), (f : G → ℂ) x = 0) → q f = 0) :
    ∃ K : Set G, IsCompact K ∧ K.Nonempty ∧ ∃ C : ℝ, 0 < C ∧
      ∀ f : expAlgebra (G := G) (n := n), ∃ x ∈ K, q f ≤ C * ‖(f : G → ℂ) x‖ := by
  classical
  obtain ⟨C, hCpos, hC⟩ := hqbound (constWeight 1 le_rfl)
  let K₀ : Set G := connectedComponent (1 : G)
  have hK₀_ne : K₀.Nonempty := ⟨1, mem_connectedComponent⟩
  have hK₀_clopen : IsClopen K₀ := isClopen_connectedComponent_one (n := n)
  let e₀ : expAlgebra (G := G) (n := n) := clopenIndEl (n := n) hK₀_clopen
  refine ⟨K₀, hcomp₀, hK₀_ne, C, hCpos, fun f => ?_⟩
  have hcont : Continuous fun x : G => ‖(f : G → ℂ) x‖ :=
    (expType_of_mem_expAlgebra f.2).1.continuous.norm
  obtain ⟨x₀, hx₀, hx₀max⟩ := hcomp₀.exists_isMaxOn hK₀_ne hcont.continuousOn
  refine ⟨x₀, hx₀, ?_⟩
  have hdiff0 : q (f - f * e₀) = 0 := by
    apply hqsupp
    intro x hx
    change (f : G → ℂ) x - (f : G → ℂ) x * clopenInd K₀ x = 0
    simp [clopenInd, K₀, hx]
  have hqf_eq : q f ≤ q (f * e₀) := by
    have hsplit : f = (f - f * e₀) + f * e₀ := by abel
    calc
      q f = q ((f - f * e₀) + f * e₀) := by rw [← hsplit]
      _ ≤ q (f - f * e₀) + q (f * e₀) := map_add_le_add q _ _
      _ = q (f * e₀) := by rw [hdiff0, zero_add]
  set M : ℝ := ‖(f : G → ℂ) x₀‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  by_cases hM0 : M = 0
  · have hfe0 : f * e₀ = 0 := by
      apply Subtype.ext
      funext x
      change (f : G → ℂ) x * clopenInd K₀ x = 0
      dsimp only [clopenInd]
      split_ifs with hx
      · have hle : ‖(f : G → ℂ) x‖ ≤ 0 := by simpa [M, hM0] using hx₀max hx
        rw [norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)), zero_mul]
      · rw [mul_zero]
    have hq0 : q f = 0 := le_antisymm (by rw [hfe0, map_zero] at hqf_eq; exact hqf_eq) (apply_nonneg q f)
    rw [hq0, hM0, mul_zero]
  · have hMpos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    let g : expAlgebra (G := G) (n := n) := ((M : ℂ)⁻¹) • (f * e₀)
    have hg_le : ∀ x : G, ‖(g : G → ℂ) x‖ ≤ (constWeight 1 le_rfl).val x := by
      intro x
      change ‖(M : ℂ)⁻¹ * ((f : G → ℂ) x * clopenInd K₀ x)‖ ≤ 1
      dsimp only [clopenInd]
      split_ifs with hx
      · rw [mul_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_nn,
          inv_mul_le_iff₀ hMpos, mul_one]
        exact hx₀max hx
      · simp
    have hqg : q g ≤ C := hC g hg_le
    have hqg_eq : q g = M⁻¹ * q (f * e₀) := by
      change q (((M : ℂ)⁻¹) • (f * e₀)) = M⁻¹ * q (f * e₀)
      rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_nn]
    rw [hqg_eq, inv_mul_le_iff₀ hMpos] at hqg
    linarith

-- ## Section 5: Finite-Index Weight Extension and Lie/Stein inheritance on G0

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_single_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  have hrest : 1 ≤ ∏ i ∈ s.erase a, f i :=
    finset_one_le_prod (s.erase a) f fun i hi => hf i (Finset.mem_of_mem_erase hi)
  have hfa : 0 ≤ f a := by linarith [hf a ha]
  nlinarith

private noncomputable def extendWeightOfFiniteQuotient {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (hopen : IsOpen (connectedComponent (1 : G)))
    (hfin : Finite (G ⧸ Subgroup.connectedComponentOfOne G))
    (w₀ : Weight (Subgroup.connectedComponentOfOne G)) :
    {w : Weight G // ∀ y : Subgroup.connectedComponentOfOne G, w₀.val y ≤ w.val y.1} := by
  classical
  haveI hN : (Subgroup.connectedComponentOfOne G).Normal := connectedComponentOfOne_normal
  haveI : Fintype (G ⧸ Subgroup.connectedComponentOfOne G) := Fintype.ofFinite _
  let G₀ := Subgroup.connectedComponentOfOne G
  let Q := G ⧸ G₀
  let π : G →* Q := QuotientGroup.mk' G₀
  -- Section s : Q -> G with s 1 = 1 and pi (s q) = q
  let s : Q → G := fun q => if q = 1 then 1 else (QuotientGroup.mk_surjective q).choose
  have hs1 : s 1 = 1 := by simp [s]
  have hs_sec : ∀ q : Q, π (s q) = q := by
    intro q
    dsimp only [s]
    split_ifs with hq
    · subst hq; exact map_one π
    · exact (QuotientGroup.mk_surjective q).choose_spec
  -- Conjugation action of G on G0
  let conjG₀ : G → G₀ → G₀ := fun g y => ⟨g * y.1 * g⁻¹, hN.conj_mem y.1 y.2 g⟩
  have hconj_mul : ∀ g y₁ y₂, conjG₀ g (y₁ * y₂) = conjG₀ g y₁ * conjG₀ g y₂ := by
    intro g y₁ y₂
    apply Subtype.ext
    change g * (y₁.1 * y₂.1) * g⁻¹ = (g * y₁.1 * g⁻¹) * (g * y₂.1 * g⁻¹)
    group
  have hconj_one : ∀ y, conjG₀ 1 y = y := by
    intro y; apply Subtype.ext; change 1 * y.1 * 1⁻¹ = y.1; group
  have hconj_comp : ∀ g₁ g₂ y, conjG₀ g₁ (conjG₀ g₂ y) = conjG₀ (g₁ * g₂) y := by
    intro g₁ g₂ y; apply Subtype.ext
    change g₁ * (g₂ * y.1 * g₂⁻¹) * g₁⁻¹ = (g₁ * g₂) * y.1 * (g₁ * g₂)⁻¹
    group
  -- Conjugation-symmetrized product weight W on G0
  let W : G₀ → ℝ := fun y => ∏ q : Q, w₀.val (conjG₀ (s q)⁻¹ y)
  have hW_one_le : ∀ y : G₀, 1 ≤ W y := fun y =>
    finset_one_le_prod Finset.univ _ fun q _ => w₀.one_le _
  have hW_ge_w₀ : ∀ y : G₀, w₀.val y ≤ W y := by
    intro y
    have h1 : w₀.val (conjG₀ (s 1)⁻¹ y) = w₀.val y := by rw [hs1, inv_one, hconj_one]
    rw [← h1]
    exact finset_single_le_prod Finset.univ (fun q => w₀.val (conjG₀ (s q)⁻¹ y))
      (fun q _ => w₀.one_le _) (Finset.mem_univ (1 : Q))
  have hW_mul : ∀ y₁ y₂ : G₀, W (y₁ * y₂) ≤ W y₁ * W y₂ := by
    intro y₁ y₂
    dsimp only [W]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun q _ => by linarith [w₀.one_le (conjG₀ (s q)⁻¹ (y₁ * y₂))]) ?_
    intro q _
    rw [hconj_mul]
    exact w₀.mul_le _ _
  -- Quasi-conjugation bound W (conjG₀ (s r) y) <= C_r * W y
  have hu_mem : ∀ q r : Q, (s q)⁻¹ * s r * s (r⁻¹ * q) ∈ G₀ := by
    intro q r
    rw [← QuotientGroup.eq_one_iff]
    change π ((s q)⁻¹ * s r * s (r⁻¹ * q)) = 1
    simp only [map_mul, map_inv, hs_sec]
    group
  let u : Q → Q → G₀ := fun q r => ⟨(s q)⁻¹ * s r * s (r⁻¹ * q), hu_mem q r⟩
  let Cr : Q → ℝ := fun r => ∏ q : Q, (w₀.val (u q r) * w₀.val (u q r)⁻¹)
  have hCr_one_le : ∀ r : Q, 1 ≤ Cr r := fun r =>
    finset_one_le_prod Finset.univ _ fun q _ =>
      one_le_mul_of_one_le_of_one_le (w₀.one_le _) (w₀.one_le _)
  have hW_conj : ∀ (r : Q) (y : G₀), W (conjG₀ (s r) y) ≤ Cr r * W y := by
    intro r y
    have hW_reindex : W y = ∏ q : Q, w₀.val (conjG₀ (s (r⁻¹ * q))⁻¹ y) :=
      (Fintype.prod_equiv (Equiv.mulLeft r⁻¹) _ _ (fun _ => rfl)).symm
    rw [hW_reindex]
    dsimp only [W, Cr]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod
      (fun q _ => by linarith [w₀.one_le (conjG₀ (s q)⁻¹ (conjG₀ (s r) y))]) ?_
    intro q _
    have hstep_eq : conjG₀ (s q)⁻¹ (conjG₀ (s r) y) =
        u q r * conjG₀ (s (r⁻¹ * q))⁻¹ y * (u q r)⁻¹ := by
      apply Subtype.ext
      change (s q)⁻¹ * (s r * y.1 * (s r)⁻¹) * (s q)⁻¹⁻¹ =
        ((s q)⁻¹ * s r * s (r⁻¹ * q)) * ((s (r⁻¹ * q))⁻¹ * y.1 * (s (r⁻¹ * q))⁻¹⁻¹) *
          ((s q)⁻¹ * s r * s (r⁻¹ * q))⁻¹
      group
    rw [hstep_eq]
    have h1 := w₀.mul_le (u q r * conjG₀ (s (r⁻¹ * q))⁻¹ y) (u q r)⁻¹
    have h2 := w₀.mul_le (u q r) (conjG₀ (s (r⁻¹ * q))⁻¹ y)
    have h3 : 0 ≤ w₀.val (u q r)⁻¹ := by linarith [w₀.one_le (u q r)⁻¹]
    calc
      w₀.val (u q r * conjG₀ (s (r⁻¹ * q))⁻¹ y * (u q r)⁻¹)
          ≤ w₀.val (u q r * conjG₀ (s (r⁻¹ * q))⁻¹ y) * w₀.val (u q r)⁻¹ := h1
      _ ≤ (w₀.val (u q r) * w₀.val (conjG₀ (s (r⁻¹ * q))⁻¹ y)) * w₀.val (u q r)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 h3
      _ = (w₀.val (u q r) * w₀.val (u q r)⁻¹) * w₀.val (conjG₀ (s (r⁻¹ * q))⁻¹ y) := by ring
  -- Cocycle c (r1, r2) = s r1 * s r2 * (s (r1 * r2))^-1 in G0
  have hc_mem : ∀ r₁ r₂ : Q, s r₁ * s r₂ * (s (r₁ * r₂))⁻¹ ∈ G₀ := by
    intro r₁ r₂
    rw [← QuotientGroup.eq_one_iff]
    change π (s r₁ * s r₂ * (s (r₁ * r₂))⁻¹) = 1
    simp only [map_mul, map_inv, hs_sec]
    group
  let coc : Q → Q → G₀ := fun r₁ r₂ => ⟨s r₁ * s r₂ * (s (r₁ * r₂))⁻¹, hc_mem r₁ r₂⟩
  -- Section projection yPart x = x * (s (pi x))^-1 in G0
  have hy_mem : ∀ x : G, x * (s (π x))⁻¹ ∈ G₀ := by
    intro x
    rw [← QuotientGroup.eq_one_iff]
    change π (x * (s (π x))⁻¹) = 1
    simp only [map_mul, map_inv, hs_sec, mul_inv_cancel]
  let yPart : G → G₀ := fun x => ⟨x * (s (π x))⁻¹, hy_mem x⟩
  let M : ℝ := 1 + ∑ r₁ : Q, ∑ r₂ : Q, Cr r₁ * W (coc r₁ r₂)
  have hM_one_le : 1 ≤ M := by
    dsimp only [M]
    have hnn : 0 ≤ ∑ r₁ : Q, ∑ r₂ : Q, Cr r₁ * W (coc r₁ r₂) :=
      Finset.sum_nonneg fun r₁ _ => Finset.sum_nonneg fun r₂ _ =>
        mul_nonneg (by linarith [hCr_one_le r₁]) (by linarith [hW_one_le (coc r₁ r₂)])
    linarith
  have hM_ge : ∀ r₁ r₂ : Q, Cr r₁ * W (coc r₁ r₂) ≤ M := by
    intro r₁ r₂
    have h1 : Cr r₁ * W (coc r₁ r₂) ≤ ∑ r₂' : Q, Cr r₁ * W (coc r₁ r₂') :=
      Finset.single_le_sum (f := fun r₂' => Cr r₁ * W (coc r₁ r₂'))
        (fun r₂' _ => mul_nonneg (by linarith [hCr_one_le r₁]) (by linarith [hW_one_le (coc r₁ r₂')]))
        (Finset.mem_univ r₂)
    have h2 : ∑ r₂' : Q, Cr r₁ * W (coc r₁ r₂') ≤
        ∑ r₁' : Q, ∑ r₂' : Q, Cr r₁' * W (coc r₁' r₂') :=
      Finset.single_le_sum (f := fun r₁' => ∑ r₂' : Q, Cr r₁' * W (coc r₁' r₂'))
        (fun r₁' _ => Finset.sum_nonneg fun r₂' _ =>
          mul_nonneg (by linarith [hCr_one_le r₁']) (by linarith [hW_one_le (coc r₁' r₂')]))
        (Finset.mem_univ r₁)
    dsimp only [M]
    linarith
  -- Local boundedness of W on G0
  have hW_loc : ∀ y : G₀, ∃ V : Set G₀, IsOpen V ∧ y ∈ V ∧ ∃ B : ℝ, ∀ z ∈ V, W z ≤ B := by
    intro y
    have hfactor : ∀ q : Q, ∃ Vq : Set G₀, IsOpen Vq ∧ y ∈ Vq ∧
        ∃ Bq : ℝ, 0 ≤ Bq ∧ ∀ z ∈ Vq, w₀.val (conjG₀ (s q)⁻¹ z) ≤ Bq := by
      intro q
      obtain ⟨U₀, hU₀, hyU₀, Bq, hBq⟩ := w₀.locBound (conjG₀ (s q)⁻¹ y)
      have hconj_cont : Continuous (conjG₀ (s q)⁻¹) := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_const.mul continuous_subtype_val).mul continuous_const)
      refine ⟨conjG₀ (s q)⁻¹ ⁻¹' U₀, hU₀.preimage hconj_cont, hyU₀, Bq, ?_,
        fun z hz => hBq _ hz⟩
      linarith [w₀.one_le (conjG₀ (s q)⁻¹ y), hBq _ hyU₀]
    choose Vq hVq_open hVq_mem Bq hBq_nn hBq_le using hfactor
    refine ⟨⋂ q : Q, Vq q, isOpen_iInter_of_finite hVq_open, mem_iInter.mpr hVq_mem,
      ∏ q : Q, Bq q, fun z hz => ?_⟩
    exact Finset.prod_le_prod
      (fun q _ => by linarith [w₀.one_le (conjG₀ (s q)⁻¹ z)])
      (fun q _ => hBq_le q z (mem_iInter.mp hz q))
  refine ⟨{
    val := fun x => M * W (yPart x)
    one_le := fun x => one_le_mul_of_one_le_of_one_le hM_one_le (hW_one_le _)
    mul_le := fun x₁ x₂ => by
      have hy_eq : yPart (x₁ * x₂) =
          yPart x₁ * conjG₀ (s (π x₁)) (yPart x₂) * coc (π x₁) (π x₂) := by
        apply Subtype.ext
        change x₁ * x₂ * (s (π (x₁ * x₂)))⁻¹ =
          (x₁ * (s (π x₁))⁻¹) * (s (π x₁) * (x₂ * (s (π x₂))⁻¹) * (s (π x₁))⁻¹) *
            (s (π x₁) * s (π x₂) * (s (π x₁ * π x₂))⁻¹)
        rw [map_mul]
        group
      have h1 := hW_mul (yPart x₁ * conjG₀ (s (π x₁)) (yPart x₂)) (coc (π x₁) (π x₂))
      have h2 := hW_mul (yPart x₁) (conjG₀ (s (π x₁)) (yPart x₂))
      have h3 := hW_conj (π x₁) (yPart x₂)
      have hW1 : 0 ≤ W (yPart x₁) := by linarith [hW_one_le (yPart x₁)]
      have hW2 : 0 ≤ W (yPart x₂) := by linarith [hW_one_le (yPart x₂)]
      have hWc : 0 ≤ W (coc (π x₁) (π x₂)) := by linarith [hW_one_le (coc (π x₁) (π x₂))]
      have hM0 : 0 ≤ M := by linarith
      have hW_step : W (yPart (x₁ * x₂)) ≤ M * W (yPart x₁) * W (yPart x₂) := by
        rw [hy_eq]
        calc
          W (yPart x₁ * conjG₀ (s (π x₁)) (yPart x₂) * coc (π x₁) (π x₂))
              ≤ W (yPart x₁ * conjG₀ (s (π x₁)) (yPart x₂)) * W (coc (π x₁) (π x₂)) := h1
          _ ≤ (W (yPart x₁) * W (conjG₀ (s (π x₁)) (yPart x₂))) * W (coc (π x₁) (π x₂)) :=
            mul_le_mul_of_nonneg_right h2 hWc
          _ ≤ (W (yPart x₁) * (Cr (π x₁) * W (yPart x₂))) * W (coc (π x₁) (π x₂)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hW1) hWc
          _ = (Cr (π x₁) * W (coc (π x₁) (π x₂))) * (W (yPart x₁) * W (yPart x₂)) := by ring
          _ ≤ M * (W (yPart x₁) * W (yPart x₂)) :=
            mul_le_mul_of_nonneg_right (hM_ge (π x₁) (π x₂)) (mul_nonneg hW1 hW2)
          _ = M * W (yPart x₁) * W (yPart x₂) := by ring
      calc
        M * W (yPart (x₁ * x₂)) ≤ M * (M * W (yPart x₁) * W (yPart x₂)) :=
          mul_le_mul_of_nonneg_left hW_step hM0
        _ = (M * W (yPart x₁)) * (M * W (yPart x₂)) := by ring
    locBound := fun x => by
      obtain ⟨V, hV_open, hyV, B, hB⟩ := hW_loc (yPart x)
      let g := s (π x)
      let Cx : Set G := (fun z : G => z * g⁻¹) ⁻¹' connectedComponent (1 : G)
      have hCx_open : IsOpen Cx := hopen.preimage (continuous_id.mul continuous_const)
      have hxCx : x ∈ Cx := hy_mem x
      obtain ⟨V', hV'_open, hV'_eq⟩ := isOpen_induced_iff.mp hV_open
      let U : Set G := Cx ∩ (fun z : G => z * g⁻¹) ⁻¹' V'
      have hU_open : IsOpen U := hCx_open.inter (hV'_open.preimage (continuous_id.mul continuous_const))
      have hxU : x ∈ U := by
        refine ⟨hxCx, ?_⟩
        have : (yPart x : G) ∈ V' := by
          have := Set.mem_preimage.mp (hV'_eq ▸ hyV)
          exact this
        exact this
      refine ⟨U, hU_open, hxU, M * B, fun z hz => ?_⟩
      have hz_pi : π z = π x := by
        have hzG₀ : z * g⁻¹ ∈ G₀ := hz.1
        have h1 : π (z * g⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hzG₀
        rw [map_mul, map_inv, hs_sec] at h1
        exact mul_inv_eq_one.mp h1
      have hyz_eq : yPart z = ⟨z * g⁻¹, hz.1⟩ := by
        apply Subtype.ext
        change z * (s (π z))⁻¹ = z * g⁻¹
        rw [hz_pi]
      have hyzV : yPart z ∈ V := by
        rw [← hV'_eq, mem_preimage, hyz_eq]
        exact hz.2
      exact mul_le_mul_of_nonneg_left (hB _ hyzV) (by linarith) }, ?_⟩
  intro y
  have hpi : π y.1 = 1 := (QuotientGroup.eq_one_iff y.1).mpr y.2
  have hy_eq : yPart y.1 = y := by
    apply Subtype.ext
    change y.1 * (s (π y.1))⁻¹ = y.1
    rw [hpi, hs1, inv_one, mul_one]
  change w₀.val y ≤ M * W (yPart y.1)
  rw [hy_eq]
  have h1 := hW_ge_w₀ y
  have h2 : 0 ≤ W y := by linarith [hW_one_le y]
  nlinarith

private lemma mdifferentiable_zeroExt_clopen {n : ℕ} {G : Type*} [TopologicalSpace G]
    [ChartedSpace (V n) G] [IsManifold 𝓘(ℂ, V n) ω G] {U : TopologicalSpace.Opens G}
    (hclosed : IsClosed (U : Set G)) {f : U → ℂ} (hf : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) (fun x : G => by
      classical exact if h : x ∈ U then f ⟨x, h⟩ else 0) := by
  classical
  let F : G → ℂ := fun x => if h : x ∈ U then f ⟨x, h⟩ else 0
  intro x
  by_cases hx : x ∈ U
  · let ι : G → U := fun y => if h : y ∈ U then ⟨y, h⟩ else ⟨x, hx⟩
    have hval_ι : (Subtype.val : U → G) ∘ ι =ᶠ[𝓝 x] id := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy
      have hyU : y ∈ U := hy
      simp [ι, hyU]
    have hι_smooth : ContMDiffAt 𝓘(ℂ, V n) 𝓘(ℂ, V n) ω ι x := by
      rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
      exact contMDiffAt_id.congr_of_eventuallyEq hval_ι
    have hι_mdiff : MDifferentiableAt 𝓘(ℂ, V n) 𝓘(ℂ, V n) ι x :=
      hι_smooth.mdifferentiableAt (by simp)
    have hιx : ι x = ⟨x, hx⟩ := by simp [ι, hx]
    have hcomp : MDifferentiableAt 𝓘(ℂ, V n) 𝓘(ℂ) (f ∘ ι) x :=
      (hιx ▸ hf ⟨x, hx⟩).comp x hι_mdiff
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    have hyU : y ∈ U := hy
    simp [ι, hyU]
  · refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
    have hny : y ∉ U := hy
    simp [hny]

private lemma finite_quotient_envelopeSeminorms {n : ℕ} {G : Type} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [ChartedSpace (V n) G]
    [LieGroup 𝓘(ℂ, V n) ω G]
    (hn : 1 ≤ n) (hnoncomp₀ : ¬ IsCompact (connectedComponent (1 : G)))
    (hfin : Finite (G ⧸ Subgroup.connectedComponentOfOne G))
    (hstein : stein n G) (hcg : ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤)
    (hsep : ∀ x y : G, x ≠ y → ∃ f : G → ℂ, expType (n := n) f ∧ f x ≠ f y)
    (h1 : H1) :
    envelopeSeminorms (G := G) (n := n) := by
  classical
  have hG₀_open : IsOpen (connectedComponent (1 : G)) := isOpen_connectedComponent_one (n := n)
  have hG₀_closed : IsClosed (connectedComponent (1 : G)) := isClosed_connectedComponent
  let U₀ : TopologicalSpace.Opens G := ⟨connectedComponent (1 : G), hG₀_open⟩
  let _ : Group U₀ := (Subgroup.connectedComponentOfOne G).toGroup
  have _ : IsTopologicalGroup U₀ :=
    { continuous_mul := Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)) _
      continuous_inv := Continuous.subtype_mk (continuous_inv.comp continuous_subtype_val) _ }
  have hconn_U₀ : ConnectedSpace U₀ := Subtype.connectedSpace isConnected_connectedComponent
  have hnotcomp_U₀ : ¬ CompactSpace U₀ := by
    intro hc
    exact hnoncomp₀ (isCompact_iff_compactSpace.mpr hc)
  have _ : LieGroup 𝓘(ℂ, V n) ω U₀ :=
    { toIsManifold := inferInstance
      contMDiff_mul := by
        intro p
        rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
        exact ((contMDiff_mul (I := 𝓘(ℂ, V n)) (n := ω) (G := G)).comp
          ((contMDiff_subtype_val.comp contMDiff_fst).prodMk
            (contMDiff_subtype_val.comp contMDiff_snd))) p
      contMDiff_inv := by
        intro x
        rw [ContMDiffAt, ContMDiffWithinAt, ← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
        exact ((contMDiff_inv (I := 𝓘(ℂ, V n)) (n := ω) (G := G)).comp contMDiff_subtype_val) x }
  have hval_mdiff : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ, V n) (Subtype.val : U₀ → G) :=
    (contMDiff_subtype_val (I := 𝓘(ℂ, V n)) (n := ω) (U := U₀)).mdifferentiable (by simp)
  -- Stein property on U0 via restriction
  have hstein₀ : stein n U₀ := by
    constructor
    · intro K hK
      have hK_img : IsCompact ((Subtype.val : U₀ → G) '' K) := hK.image continuous_subtype_val
      have hH_comp : IsCompact (holHull (n := n) ((Subtype.val : U₀ → G) '' K)) :=
        hstein.1 _ hK_img
      have hH_closed : IsClosed (holHull (G := U₀) (n := n) K) := by
        have hsub : holHull (G := U₀) (n := n) K =
            ⋂ (f : U₀ → ℂ) (_ : MDifferentiable 𝓘(ℂ, V n) 𝓘(ℂ) f),
              {x : U₀ | ∃ y ∈ K, ‖f x‖ ≤ ‖f y‖} := by
          ext x; simp [holHull]
        rw [hsub]
        refine isClosed_iInter fun f => isClosed_iInter fun hf => ?_
        by_cases hKne : K.Nonempty
        · obtain ⟨y₀, hy₀, hy₀max⟩ := hK.exists_isMaxOn hKne hf.continuous.norm.continuousOn
          have heq : {x : U₀ | ∃ y ∈ K, ‖f x‖ ≤ ‖f y‖} = {x : U₀ | ‖f x‖ ≤ ‖f y₀‖} := by
            ext x
            simp only [mem_ofPred_eq]
            exact ⟨fun ⟨y, hy, hle⟩ => hle.trans (hy₀max hy), fun hle => ⟨y₀, hy₀, hle⟩⟩
          rw [heq]
          exact isClosed_le hf.continuous.norm continuous_const
        · have hKe : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
          simp [hKe]
      have hsub_hull : (Subtype.val : U₀ → G) '' holHull (G := U₀) (n := n) K ⊆
          holHull (G := G) (n := n) ((Subtype.val : U₀ → G) '' K) := by
        rintro _ ⟨x, hx, rfl⟩ F hF
        obtain ⟨y, hyK, hle⟩ := hx (F ∘ Subtype.val) (hF.comp hval_mdiff)
        exact ⟨y.1, ⟨y, hyK, rfl⟩, hle⟩
      have hpre_sub : holHull (G := U₀) (n := n) K ⊆
          (Subtype.val : U₀ → G) ⁻¹' holHull (G := G) (n := n) ((Subtype.val : U₀ → G) '' K) := by
        intro x hx
        exact hsub_hull ⟨x, hx, rfl⟩
      have hpre_comp : IsCompact ((Subtype.val : U₀ → G) ⁻¹'
          holHull (G := G) (n := n) ((Subtype.val : U₀ → G) '' K)) := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have hset : (Subtype.val : U₀ → G) '' ((Subtype.val : U₀ → G) ⁻¹'
            holHull (G := G) (n := n) ((Subtype.val : U₀ → G) '' K)) =
            holHull (G := G) (n := n) ((Subtype.val : U₀ → G) '' K) ∩ connectedComponent (1 : G) := by
          ext z; simp only [mem_image, mem_preimage, mem_inter_iff]
          exact ⟨fun ⟨w, hw, heq⟩ => ⟨heq ▸ hw, heq ▸ w.2⟩, fun ⟨hz, hz₀⟩ => ⟨⟨z, hz₀⟩, hz, rfl⟩⟩
        exact hset ▸ hH_comp.inter_right hG₀_closed
      exact hpre_comp.of_isClosed_subset hH_closed hpre_sub
    · intro x y hxy
      obtain ⟨F, hF, hFne⟩ := hstein.2 x.1 y.1 (Subtype.coe_ne_coe.mpr hxy)
      exact ⟨F ∘ Subtype.val, hF.comp hval_mdiff, hFne⟩
  -- Pairwise expType separation on U0 by restriction
  have hsep₀ : ∀ x y : U₀, x ≠ y → ∃ f : U₀ → ℂ, expType (n := n) f ∧ f x ≠ f y := by
    intro x y hxy
    obtain ⟨F, ⟨hFd, w, hw⟩, hFne⟩ := hsep x.1 y.1 (Subtype.coe_ne_coe.mpr hxy)
    let w₀ : Weight U₀ :=
      { val := fun z => w.val z.1
        one_le := fun z => w.one_le z.1
        mul_le := fun z₁ z₂ => w.mul_le z₁.1 z₂.1
        locBound := fun z => by
          obtain ⟨V', hV', hzV', C, hC⟩ := w.locBound z.1
          exact ⟨Subtype.val ⁻¹' V', hV'.preimage continuous_subtype_val, hzV', C, fun u hu => hC u.1 hu⟩ }
    exact ⟨F ∘ Subtype.val, ⟨hFd.comp hval_mdiff, w₀, fun z => hw z.1⟩, hFne⟩
  -- Invoke H1 on the connected non-compact Stein complex Lie group U0
  have henv₀ : envelopeSeminorms (G := U₀) (n := n) :=
    h1 n U₀ hn hconn_U₀ hnotcomp_U₀ hstein₀ hsep₀
  -- Transfer envelopeSeminorms from U0 to all G0-supported seminorms on G via weight extension
  apply envelopeSeminorms_of_G₀_supported (n := n) hcg
  intro q hqmul hqbound hqsupp
  let ext₀ : (U₀ → ℂ) → (G → ℂ) := fun f x => if h : x ∈ U₀ then f ⟨x, h⟩ else 0
  have hext₀_exp : ∀ f : expAlgebra (G := U₀) (n := n),
      ext₀ f.1 ∈ expAlgebra (G := G) (n := n) := by
    intro f
    obtain ⟨hfd, w₀, hw₀⟩ := expType_of_mem_expAlgebra f.2
    obtain ⟨w, hw⟩ := extendWeightOfFiniteQuotient hG₀_open hfin w₀
    refine Algebra.subset_adjoin ⟨mdifferentiable_zeroExt_clopen hG₀_closed hfd, w, fun x => ?_⟩
    dsimp only [ext₀]
    split_ifs with hx
    · exact (hw₀ ⟨x, hx⟩).trans (hw ⟨x, hx⟩)
    · simp; linarith [w.one_le x]
  let Φ : expAlgebra (G := U₀) (n := n) →ₗ[ℂ] expAlgebra (G := G) (n := n) :=
    { toFun := fun f => ⟨ext₀ f.1, hext₀_exp f⟩
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext; funext x
        simp only [Subalgebra.coe_add, Pi.add_apply, ext₀]
        by_cases hx : x ∈ U₀
        · simp [hx]
        · simp [hx]
      map_smul' := fun c f => by
        apply Subtype.ext; funext x
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ext₀]
        by_cases hx : x ∈ U₀
        · simp [hx]
        · simp [hx] }
  let q₀ : Seminorm ℂ (expAlgebra (G := U₀) (n := n)) := q.comp Φ
  have hq₀_mul : ∀ f₁ f₂, q₀ (f₁ * f₂) ≤ q₀ f₁ * q₀ f₂ := by
    intro f₁ f₂
    have hΦ_mul : Φ (f₁ * f₂) = Φ f₁ * Φ f₂ := by
      apply Subtype.ext; funext x
      simp only [Subalgebra.coe_mul, Pi.mul_apply, Φ, LinearMap.coe_mk, AddHom.coe_mk, ext₀]
      by_cases hx : x ∈ U₀
      · simp [hx]
      · simp [hx]
    change q (Φ (f₁ * f₂)) ≤ q (Φ f₁) * q (Φ f₂)
    rw [hΦ_mul]
    exact hqmul (Φ f₁) (Φ f₂)
  have hq₀_bound : ∀ w₀ : Weight U₀, ∃ C : ℝ, 0 < C ∧ ∀ f : expAlgebra (G := U₀) (n := n),
      (∀ y, ‖(f : U₀ → ℂ) y‖ ≤ w₀.val y) → q₀ f ≤ C := by
    intro w₀
    obtain ⟨w, hw⟩ := extendWeightOfFiniteQuotient hG₀_open hfin w₀
    obtain ⟨C, hCpos, hC⟩ := hqbound w
    refine ⟨C, hCpos, fun f hf => hC (Φ f) fun x => ?_⟩
    change ‖ext₀ f.1 x‖ ≤ w.val x
    dsimp only [ext₀]
    split_ifs with hx
    · exact (hf ⟨x, hx⟩).trans (hw ⟨x, hx⟩)
    · simp; linarith [w.one_le x]
  obtain ⟨K₀, hK₀, hK₀ne, C, hCpos, hdom₀⟩ := henv₀ q₀ hq₀_mul hq₀_bound
  refine ⟨(Subtype.val : U₀ → G) '' K₀, hK₀.image continuous_subtype_val, hK₀ne.image _,
    C, hCpos, fun f => ?_⟩
  -- Restrict f to U0
  have hf_res_mem : (f.1 ∘ (Subtype.val : U₀ → G)) ∈ expAlgebra (G := U₀) (n := n) := by
    obtain ⟨hfd, w, hw⟩ := expType_of_mem_expAlgebra f.2
    let w₀ : Weight U₀ :=
      { val := fun z => w.val z.1
        one_le := fun z => w.one_le z.1
        mul_le := fun z₁ z₂ => w.mul_le z₁.1 z₂.1
        locBound := fun z => by
          obtain ⟨V', hV', hzV', B, hB⟩ := w.locBound z.1
          exact ⟨Subtype.val ⁻¹' V', hV'.preimage continuous_subtype_val, hzV', B, fun u hu => hB u.1 hu⟩ }
    exact Algebra.subset_adjoin ⟨hfd.comp hval_mdiff, w₀, fun z => hw z.1⟩
  let f₀ : expAlgebra (G := U₀) (n := n) := ⟨f.1 ∘ Subtype.val, hf_res_mem⟩
  obtain ⟨y, hyK₀, hle⟩ := hdom₀ f₀
  refine ⟨y.1, ⟨y, hyK₀, rfl⟩, ?_⟩
  have hdiff0 : q (f - Φ f₀) = 0 := by
    apply hqsupp
    intro x hx
    have hxU : x ∈ U₀ := hx
    change (f : G → ℂ) x - ext₀ (f.1 ∘ Subtype.val) x = 0
    simp [ext₀, hxU]
  have hqf_le : q f ≤ q₀ f₀ := by
    have hsplit : f = (f - Φ f₀) + Φ f₀ := by abel
    calc
      q f = q ((f - Φ f₀) + Φ f₀) := by rw [← hsplit]
      _ ≤ q (f - Φ f₀) + q (Φ f₀) := map_add_le_add q _ _
      _ = q₀ f₀ := by rw [hdiff0, zero_add]; rfl
  exact hqf_le.trans hle

end

/-- Main reduction of `arxiv-2002.03617.R1.H2` into connected Stein complex Lie groups (`H1`)
and infinite-component `G0`-supported seminorms (`H2`). -/
theorem main : H1 → H2 → OMA.R_arxiv_2002_03617_R1.H2 := by
  intro h1 h2 n G _ _ _ _ _ _ _ hnotcomp hstein hcg hsep
  by_cases hcomp₀ : IsCompact (connectedComponent (1 : G))
  · exact envelopeSeminorms_of_G₀_supported (n := n) hcg fun q _ hqbound hqsupp =>
      compact_G₀_supported_domination (n := n) hcomp₀ q hqbound hqsupp
  · have hn : 1 ≤ n := by
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0
      exact hcomp₀ (compact_connectedComponent_one_of_zero (G := G))
    by_cases hfin : Finite (G ⧸ Subgroup.connectedComponentOfOne G)
    · exact finite_quotient_envelopeSeminorms hn hcomp₀ hfin hstein hcg hsep h1
    · have hinf : Infinite (G ⧸ Subgroup.connectedComponentOfOne G) := not_finite_iff_infinite.mp hfin
      exact envelopeSeminorms_of_G₀_supported (n := n) hcg fun q hqmul hqbound hqsupp =>
        h2 n G hn hcomp₀ hinf hstein hcg hsep q hqmul hqbound hqsupp

end OMA.R_arxiv_2002_03617_R1_H2_R1
