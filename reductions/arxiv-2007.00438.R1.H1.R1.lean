import OMAReductions.R_arxiv_2007_00438_R1
import Mathlib

-- Reduction 1 of arxiv-2007.00438.R1.H1 (Damjanovic-Tanis-Wang Conjecture 2, compact regime)
--
-- We prove unconditionally for every globally hypoelliptic homogeneous abelian R^k-action
-- (k >= 2) on a compact finite-volume connected homogeneous space (M, mu) of a connected
-- Lie group G (dim G >= 1, dim M >= 1):
--   1. Full topological support of mu (every nonempty open set has positive mu-measure) and
--      atomlessness of mu (every singleton has zero mu-measure).
--   2. Smooth distributional identity for every rho-invariant finite Borel measure nu, proved via
--      symmetric second difference quotients and dominated convergence.
--   3. Ergodicity of rho with respect to mu.
--   4. Unique ergodicity of rho (every rho-invariant probability measure on M equals mu).
--   5. Absence of fixed points of rho (via unique ergodicity on Dirac measures and atomlessness).
--   6. Full-measure dense rho-orbits (mu-almost every x in M has dense rho-orbit).
--   7. Complete unconditional discharge of:
--      (a) already simply connected <=k-step nilpotent G with a discrete point stabilizer, and
--      (b) all full-rank transitive torus actions (rho transitive on M with a discrete stabilizer,
--          witnessed explicitly via the simply connected abelian Lie group N = Multiplicative (E k)).
--
-- Equipped with all seven unconditional results, we split the remaining compact regime
-- orthogonally along the algebraic Levi-Malcev hierarchy of G:
--   - H1: Group.IsNilpotent G (compact nilmanifold rank-vs-step rigidity regime),
--   - H2: Group.IsSolvable G and not Group.IsNilpotent G (compact solvmanifold regime),
--   - H3: not Group.IsSolvable G (compact non-solvable / semisimple Levi regime).

namespace OMA.R_arxiv_2007_00438_R1_H1_R1

open Manifold MeasureTheory Set Filter Topology OMA.S_arxiv_2007_00438 OMA.R_arxiv_2007_00438_R1
open scoped BigOperators ContDiff Manifold ENNReal

/-- Compact nilpotent regime (`Group.IsNilpotent G`), after discharging simply connected
`≤ k`-step discrete-stabilizer cases and full-rank transitive torus actions, equipped with
unconditionally proved full support, atomlessness, ergodicity, unique ergodicity, absence of
fixed points, and full-measure dense `ρ`-orbits. -/
def H1 : Prop :=
  ∀ (k d n : ℕ), 2 ≤ k → 1 ≤ d → 1 ≤ n →
    ∀ (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace (E d) G]
      [LieGroup 𝓘(ℝ, E d) ∞ G]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [CompactSpace M]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [MulAction G M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (ρ : E k → M → M),
      Group.IsNilpotent G →
      ¬ (SimplyConnectedSpace G ∧ (⊤ : Subgroup G).lowerCentralSeries k = ⊥ ∧
        ∃ x : M, DiscreteTopology {g : G // g • x = x}) →
      ¬ ((∀ x y : M, ∃ a : E k, ρ a x = y) ∧
        ∃ x : M, DiscreteTopology {a : E k // ρ a x = x}) →
      IsProbabilityMeasure μ → (∀ g : G, MeasurePreserving (fun x : M ↦ g • x) μ μ) →
      (∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U) →
      (∀ x : M, μ {x} = 0) →
      IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M) →
      IsTranslationAction (d := d) (G := G) ρ →
      IsGloballyHypoelliptic (d := d) (n := n) (G := G) μ ρ →
      (∀ A : Set M, MeasurableSet A → (∀ a : E k, ρ a ⁻¹' A = A) → μ A = 0 ∨ μ Aᶜ = 0) →
      (∀ ν : Measure M, IsProbabilityMeasure ν →
        (∀ a : E k, MeasurePreserving (ρ a) ν ν) → ν = μ) →
      (∀ x : M, ∃ a : E k, ρ a x ≠ x) →
      (∀ᵐ x ∂μ, Dense (Set.range fun a : E k ↦ ρ a x)) →
      IsConjugateToNilmanifoldAction (n := n) ρ

/-- Compact solvable non-nilpotent regime (`Group.IsSolvable G ∧ ¬ Group.IsNilpotent G`), after
discharging full-rank transitive torus actions, equipped with unconditionally proved full support,
atomlessness, ergodicity, unique ergodicity, absence of fixed points, and full-measure dense
`ρ`-orbits. -/
def H2 : Prop :=
  ∀ (k d n : ℕ), 2 ≤ k → 1 ≤ d → 1 ≤ n →
    ∀ (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace (E d) G]
      [LieGroup 𝓘(ℝ, E d) ∞ G]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [CompactSpace M]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [MulAction G M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (ρ : E k → M → M),
      Group.IsSolvable G →
      ¬ Group.IsNilpotent G →
      ¬ ((∀ x y : M, ∃ a : E k, ρ a x = y) ∧
        ∃ x : M, DiscreteTopology {a : E k // ρ a x = x}) →
      IsProbabilityMeasure μ → (∀ g : G, MeasurePreserving (fun x : M ↦ g • x) μ μ) →
      (∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U) →
      (∀ x : M, μ {x} = 0) →
      IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M) →
      IsTranslationAction (d := d) (G := G) ρ →
      IsGloballyHypoelliptic (d := d) (n := n) (G := G) μ ρ →
      (∀ A : Set M, MeasurableSet A → (∀ a : E k, ρ a ⁻¹' A = A) → μ A = 0 ∨ μ Aᶜ = 0) →
      (∀ ν : Measure M, IsProbabilityMeasure ν →
        (∀ a : E k, MeasurePreserving (ρ a) ν ν) → ν = μ) →
      (∀ x : M, ∃ a : E k, ρ a x ≠ x) →
      (∀ᵐ x ∂μ, Dense (Set.range fun a : E k ↦ ρ a x)) →
      IsConjugateToNilmanifoldAction (n := n) ρ

/-- Compact non-solvable regime (`¬ Group.IsSolvable G`), after discharging full-rank transitive
torus actions, equipped with unconditionally proved full support, atomlessness, ergodicity,
unique ergodicity, absence of fixed points, and full-measure dense `ρ`-orbits. -/
def H3 : Prop :=
  ∀ (k d n : ℕ), 2 ≤ k → 1 ≤ d → 1 ≤ n →
    ∀ (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace (E d) G]
      [LieGroup 𝓘(ℝ, E d) ∞ G]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [CompactSpace M]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [MulAction G M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (ρ : E k → M → M),
      ¬ Group.IsSolvable G →
      ¬ ((∀ x y : M, ∃ a : E k, ρ a x = y) ∧
        ∃ x : M, DiscreteTopology {a : E k // ρ a x = x}) →
      IsProbabilityMeasure μ → (∀ g : G, MeasurePreserving (fun x : M ↦ g • x) μ μ) →
      (∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U) →
      (∀ x : M, μ {x} = 0) →
      IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M) →
      IsTranslationAction (d := d) (G := G) ρ →
      IsGloballyHypoelliptic (d := d) (n := n) (G := G) μ ρ →
      (∀ A : Set M, MeasurableSet A → (∀ a : E k, ρ a ⁻¹' A = A) → μ A = 0 ∨ μ Aᶜ = 0) →
      (∀ ν : Measure M, IsProbabilityMeasure ν →
        (∀ a : E k, MeasurePreserving (ρ a) ν ν) → ν = μ) →
      (∀ x : M, ∃ a : E k, ρ a x ≠ x) →
      (∀ᵐ x ∂μ, Dense (Set.range fun a : E k ↦ ρ a x)) →
      IsConjugateToNilmanifoldAction (n := n) ρ

section

private lemma nonempty_of_prob {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (hμ : IsProbabilityMeasure μ) : Nonempty M := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : μ Set.univ = 1 := hμ.measure_univ
  have h0 : (Set.univ : Set M) = ∅ := Set.eq_empty_of_isEmpty _
  rw [h0, measure_empty] at h1
  exact zero_ne_one h1

private lemma continuous_smul_left {d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [MulAction G M]
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M)) (g : G) :
    Continuous (fun x : M ↦ g • x) :=
  htrans.1.continuous.comp (continuous_const.prodMk continuous_id)

private lemma full_support_mu {d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (E n) M] [MulAction G M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (hμ : IsProbabilityMeasure μ)
    (hinv : ∀ g : G, MeasurePreserving (fun x : M ↦ g • x) μ μ)
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (U : Set M) (hU : IsOpen U) (hne : U.Nonempty) : 0 < μ U := by
  rcases hne with ⟨x₀, hx₀⟩
  let s : G → Set M := fun g ↦ (fun x : M ↦ g⁻¹ • x) ⁻¹' U
  have hs_open : ∀ g : G, IsOpen (s g) := fun g ↦
    hU.preimage (continuous_smul_left htrans g⁻¹)
  have hs_union : (⋃ g : G, s g) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := htrans.2 x₀ y
    refine ⟨g, ?_⟩
    show g⁻¹ • (g • x₀) ∈ U
    simpa [inv_smul_smul] using hx₀
  obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable s hs_open
  rw [hs_union] at hT_eq
  by_contra hle
  have hzero : μ U = 0 := le_antisymm (not_lt.mp hle) zero_le
  have h1 : μ Set.univ = 1 := hμ.measure_univ
  have hle0 : μ Set.univ ≤ 0 := by
    rw [← hT_eq]
    calc
      μ (⋃ g ∈ T, s g) ≤ ∑' g : T, μ (s g.1) := by
        rw [Set.biUnion_eq_iUnion]
        have : Countable T := hT_count.to_subtype
        exact measure_iUnion_le _
      _ = ∑' _ : T, (0 : ℝ≥0∞) := by
        refine tsum_congr fun g ↦ ?_
        rw [(hinv g.1⁻¹).measure_preimage hU.measurableSet.nullMeasurableSet, hzero]
      _ = 0 := by simp
  rw [h1] at hle0
  exact one_ne_zero (le_antisymm hle0 zero_le)

private lemma infinite_of_dim_pos {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [Nonempty M] (hn : 1 ≤ n) :
    Infinite M := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let φ := chartAt (E n) x₀
  have hz : φ x₀ ∈ φ.target := φ.map_source (mem_chart_source (E n) x₀)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x₀) hz
  let i0 : Fin n := ⟨0, hn⟩
  let f : ℕ → M := fun m ↦
    φ.symm (φ x₀ + (ε / (m + 2 : ℝ)) • EuclideanSpace.single i0 (1 : ℝ))
  have hmem : ∀ m : ℕ,
      φ x₀ + (ε / (m + 2 : ℝ)) • EuclideanSpace.single i0 (1 : ℝ) ∈ φ.target := by
    intro m
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub :
        (φ x₀ + (ε / (m + 2 : ℝ)) • EuclideanSpace.single i0 (1 : ℝ)) - φ x₀ =
          (ε / (m + 2 : ℝ)) • EuclideanSpace.single i0 (1 : ℝ) := by
      abel
    rw [hsub, norm_smul, PiLp.norm_single, norm_one, mul_one]
    have hm_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
    rw [Real.norm_of_nonneg (div_nonneg hε.le hm_pos.le)]
    have h1lt : (1 : ℝ) < (m + 2 : ℝ) := by linarith
    exact (div_lt_iff₀ hm_pos).mpr (by nlinarith)
  have hinj : Function.Injective f := by
    intro m₁ m₂ heq
    have h1 := congrArg φ heq
    rw [φ.right_inv (hmem m₁), φ.right_inv (hmem m₂)] at h1
    have h2 := congrArg (fun v : E n ↦ v i0) h1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ite_true, mul_one] at h2
    have h3 : ε / (m₁ + 2 : ℝ) = ε / (m₂ + 2 : ℝ) := add_left_cancel h2
    have hpos1 : (0 : ℝ) < (m₁ + 2 : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (m₂ + 2 : ℝ) := by positivity
    have h4 : ε * (m₂ + 2 : ℝ) = ε * (m₁ + 2 : ℝ) := by
      have := (div_eq_div_iff hpos1.ne' hpos2.ne').mp h3
      linarith
    have h5 : (m₂ + 2 : ℝ) = (m₁ + 2 : ℝ) := mul_left_cancel₀ hε.ne' h4
    exact_mod_cast (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
  exact Infinite.of_injective f hinj

private lemma singleton_measure_zero {d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [MulAction G M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    (hn : 1 ≤ n)
    (hμ : IsProbabilityMeasure μ)
    (hinv : ∀ g : G, MeasurePreserving (fun x : M ↦ g • x) μ μ)
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (x : M) : μ {x} = 0 := by
  have : Nonempty M := nonempty_of_prob μ hμ
  have : Infinite M := infinite_of_dim_pos hn
  have hconst : ∀ y : M, μ {y} = μ {x} := by
    intro y
    obtain ⟨g, rfl⟩ := htrans.2 x y
    have hpre : (fun z : M ↦ g • z) ⁻¹' {g • x} = {x} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        have := congrArg (fun w : M ↦ g⁻¹ • w) h
        simpa [inv_smul_smul] using this
      · rintro rfl; rfl
    have hmp := (hinv g).measure_preimage (isClosed_singleton (x := g • x)).measurableSet.nullMeasurableSet
    rw [hpre] at hmp
    exact hmp.symm
  by_contra hne
  have hlt_top : μ {x} ≠ ⊤ := measure_ne_top μ {x}
  have hr_pos : 0 < (μ {x}).toReal := ENNReal.toReal_pos hne hlt_top
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ {x}).toReal)
  obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq M N
  have hsum : μ (S : Set M) = (N : ℝ≥0∞) * μ {x} := by
    have hS_eq : (S : Set M) = ⋃ y ∈ S, ({y} : Set M) := by
      ext z
      simp
    rw [hS_eq]
    have hdisj : (S : Set M).PairwiseDisjoint (fun y ↦ ({y} : Set M)) := by
      intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    rw [measure_biUnion_finset hdisj (fun y _ ↦ (isClosed_singleton (x := y)).measurableSet)]
    calc
      ∑ y ∈ S, μ {y} = ∑ _y ∈ S, μ {x} := Finset.sum_congr rfl (fun y _ ↦ hconst y)
      _ = (S.card : ℝ≥0∞) * μ {x} := by simp
      _ = (N : ℝ≥0∞) * μ {x} := by rw [hScard]
  have hle1 : (N : ℝ≥0∞) * μ {x} ≤ 1 := by
    rw [← hsum, ← hμ.measure_univ]
    exact measure_mono (Set.subset_univ _)
  have hle1_real : (N : ℝ) * (μ {x}).toReal ≤ 1 := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h1
    exact h1
  have hgt1 : 1 < (N : ℝ) * (μ {x}).toReal := (div_lt_iff₀ hr_pos).mp hN
  linarith

-- Smooth chart bump construction on M

private lemma exists_chart_bump {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (x₀ : M) (U : Set M) (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ (φ : testFunctions n M) (V : Set M),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      (∀ x, 0 ≤ φ.1 x) ∧ (∀ x, φ.1 x ≤ 1) ∧
      (∀ x ∈ V, φ.1 x = 1) ∧ tsupport φ.1 ⊆ U := by
  classical
  let c := chartAt (E n) x₀
  have hx_src : x₀ ∈ c.source := mem_chart_source (E n) x₀
  let z₀ : E n := c x₀
  have hz₀_open : IsOpen (c.target ∩ c.symm ⁻¹' U) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hU
  have hz₀_mem : z₀ ∈ c.target ∩ c.symm ⁻¹' U :=
    ⟨c.map_source hx_src, by simpa [z₀, c.left_inv hx_src] using hx₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hz₀_open z₀ hz₀_mem
  have hcb_sub : Metric.closedBall z₀ (r / 2) ⊆ c.target ∩ c.symm ⁻¹' U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let b : ContDiffBump z₀ :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let f : M → ℝ := fun x ↦ if x ∈ c.source then b (c x) else 0
  let K : Set M := c.symm '' Metric.closedBall z₀ (r / 2)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall z₀ (r / 2)).image_of_continuousOn
      (c.continuousOn_symm.mono (hcb_sub.trans Set.inter_subset_left))
  have hK_sub_src : K ⊆ c.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.map_target (hcb_sub hz).1
  have hK_sub_U : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hcb_sub hz).2
  have hf_zero_outside : ∀ x ∉ K, f x = 0 := by
    intro x hx
    by_cases hxs : x ∈ c.source
    · simp only [f, hxs, ite_true]
      have hnot : c x ∉ Metric.closedBall z₀ (r / 2) := by
        intro hmem
        exact hx ⟨c x, hmem, c.left_inv hxs⟩
      have hge : b.rOut ≤ dist (c x) z₀ := by
        simp only [Metric.mem_closedBall, not_le] at hnot
        exact hnot.le
      exact b.zero_of_le_dist hge
    · simp [f, hxs]
  have hsupp_sub : tsupport f ⊆ K :=
    closure_minimal (fun x hx ↦ by_contra fun hnx ↦ hx (hf_zero_outside x hnx)) hK_comp.isClosed
  have hf_csupp : HasCompactSupport f := hK_comp.of_isClosed_subset isClosed_closure hsupp_sub
  have hf_smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ f := by
    intro x
    by_cases hxs : x ∈ c.source
    · have hcomp : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ) ∞ (fun y ↦ b (c y)) x := by
        have hb_md : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ (b : E n → ℝ) := (b.contDiff (n := (⊤ : ℕ∞))).contMDiff
        have hc_at : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ c x :=
          (contMDiffOn_chart (H := E n) (x := x₀)).contMDiffAt (c.open_source.mem_nhds hxs)
        exact (hb_md (c x)).comp x hc_at
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.mem_nhds hxs] with y hy
      simp [f, hy]
    · have hxK : x ∉ K := fun hxK ↦ hxs (hK_sub_src hxK)
      have h0 : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ) ∞ (fun _ : M ↦ (0 : ℝ)) x := contMDiffAt_const
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hf_zero_outside y hy
  let V : Set M := c.source ∩ c ⁻¹' Metric.ball z₀ (r / 4)
  have hV_open : IsOpen V :=
    c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hx₀_V : x₀ ∈ V := ⟨hx_src, Metric.mem_ball_self (by linarith)⟩
  have hV_sub_U : V ⊆ U := by
    intro x hx
    have hmem : c x ∈ Metric.closedBall z₀ (r / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx.2)
    have hmem_K : x ∈ K := ⟨c x, hmem, c.left_inv hx.1⟩
    exact hK_sub_U hmem_K
  refine ⟨⟨f, hf_smooth, hf_csupp⟩, V, hV_open, hx₀_V, hV_sub_U, ?_, ?_, ?_, hsupp_sub.trans hK_sub_U⟩
  · intro x
    by_cases hxs : x ∈ c.source
    · simp only [f, hxs, ite_true]; exact b.nonneg
    · simp [f, hxs]
  · intro x
    by_cases hxs : x ∈ c.source
    · simp only [f, hxs, ite_true]; exact b.le_one
    · simp [f, hxs]
  · intro x hx
    simp only [f, hx.1, ite_true]
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2)

private lemma prod_one_sub_nonneg {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ g i) (h1 : ∀ i ∈ s, g i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1 - g i) ∧ ∏ i ∈ s, (1 - g i) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ 1 - g a := by linarith [h1 a (Finset.mem_insert_self a s)]
    have ha1 : 1 - g a ≤ 1 := by linarith [h0 a (Finset.mem_insert_self a s)]
    obtain ⟨hs0, hs1⟩ := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_nonneg ha0 hs0, mul_le_one₀ ha1 hs0 hs1⟩

private lemma exists_testFunction_approx_open {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (U : Set M) (hU : IsOpen U) :
    ∃ φ : ℕ → testFunctions n M,
      (∀ m x, 0 ≤ (φ m).1 x) ∧
      (∀ m x, (φ m).1 x ≤ 1) ∧
      (∀ x : M, Tendsto (fun m ↦ (φ m).1 x) atTop (𝓝 (U.indicator (fun _ ↦ (1 : ℝ)) x))) := by
  classical
  by_cases hUne : U.Nonempty
  · choose b V hV_open hxV hVU hb0 hb1 hb_one hb_supp using
      fun x : U ↦ exists_chart_bump (n := n) x.1 U hU x.2
    have hV_union : (⋃ x : U, V x) = U := by
      ext y
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨x, hy⟩; exact hVU x hy
      · intro hy; exact ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
    obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
    rw [hV_union] at hT_eq
    have hT_ne : T.Nonempty := by
      rcases hUne with ⟨y₀, hy₀⟩
      have : y₀ ∈ ⋃ x ∈ T, V x := by rw [hT_eq]; exact hy₀
      rcases Set.mem_iUnion₂.mp this with ⟨x, hxT, _⟩
      exact ⟨x, hxT⟩
    obtain ⟨seq, hseq_surj⟩ := hT_count.exists_eq_range hT_ne
    let ψ : ℕ → M → ℝ := fun m x ↦ 1 - ∏ j ∈ Finset.range m, (1 - (b (seq j)).1 x)
    have hψ_smooth : ∀ m, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ (ψ m) := by
      intro m
      have hprod : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞
          (fun x ↦ ∏ j ∈ Finset.range m, (1 - (b (seq j)).1 x)) := by
        induction m with
        | zero => simpa using (contMDiff_const (c := (1 : ℝ)))
        | succ m ih =>
          have hstep :
              (fun x ↦ ∏ j ∈ Finset.range (m + 1), (1 - (b (seq j)).1 x)) =
                fun x ↦ (∏ j ∈ Finset.range m, (1 - (b (seq j)).1 x)) *
                  (1 - (b (seq m)).1 x) := by
            funext x
            rw [Finset.prod_range_succ]
          rw [hstep]
          exact ih.mul (contMDiff_const.sub (b (seq m)).2.1)
      exact contMDiff_const.sub hprod
    have hψ_csupp : ∀ m, HasCompactSupport (ψ m) := by
      intro m
      let K : Set M := ⋃ j ∈ Finset.range m, tsupport (b (seq j)).1
      have hK_comp : IsCompact K :=
        (Finset.range m).isCompact_biUnion fun j _ ↦ (b (seq j)).2.2
      have hsub : tsupport (ψ m) ⊆ K := by
        refine closure_minimal (fun x hx ↦ ?_) hK_comp.isClosed
        by_contra hnx
        apply hx
        have hall0 : ∀ j ∈ Finset.range m, (b (seq j)).1 x = 0 := by
          intro j hj
          have hnt : x ∉ tsupport (b (seq j)).1 := fun hmem ↦
            hnx (Set.mem_biUnion hj hmem)
          exact image_eq_zero_of_notMem_tsupport hnt
        have hprod1 : ∏ j ∈ Finset.range m, (1 - (b (seq j)).1 x) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          rw [hall0 j hj, sub_zero]
        simp [ψ, hprod1]
      exact hK_comp.of_isClosed_subset isClosed_closure hsub
    refine ⟨fun m ↦ ⟨ψ m, hψ_smooth m, hψ_csupp m⟩, ?_, ?_, ?_⟩
    · intro m x
      have hp := (prod_one_sub_nonneg (Finset.range m) (fun j ↦ (b (seq j)).1 x)
        (fun j _ ↦ hb0 (seq j) x) (fun j _ ↦ hb1 (seq j) x)).2
      show 0 ≤ 1 - ∏ j ∈ Finset.range m, (1 - (b (seq j)).1 x)
      linarith
    · intro m x
      have hp := (prod_one_sub_nonneg (Finset.range m) (fun j ↦ (b (seq j)).1 x)
        (fun j _ ↦ hb0 (seq j) x) (fun j _ ↦ hb1 (seq j) x)).1
      show 1 - ∏ j ∈ Finset.range m, (1 - (b (seq j)).1 x) ≤ 1
      linarith
    · intro x
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU]
        have hx_cov : x ∈ ⋃ u ∈ T, V u := by rw [hT_eq]; exact hxU
        rcases Set.mem_iUnion₂.mp hx_cov with ⟨u, huT, hxu⟩
        rw [hseq_surj] at huT
        rcases huT with ⟨j₀, rfl⟩
        refine tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun m hm ↦ ?_
        have hj0 : j₀ ∈ Finset.range m := Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self j₀) hm)
        have h0 : ∏ j ∈ Finset.range m, (1 - (b (seq j)).1 x) = 0 := by
          refine Finset.prod_eq_zero hj0 ?_
          rw [hb_one (seq j₀) x hxu, sub_self]
        show 1 - ∏ j ∈ Finset.range m, (1 - (b (seq j)).1 x) = 1
        rw [h0, sub_zero]
      · rw [Set.indicator_of_notMem hxU]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ ↦ ?_
        have hall0 : ∀ j ∈ Finset.range m, (b (seq j)).1 x = 0 := by
          intro j _
          have hnt : x ∉ tsupport (b (seq j)).1 := fun hmem ↦ hxU (hb_supp (seq j) hmem)
          exact image_eq_zero_of_notMem_tsupport hnt
        have h1 : ∏ j ∈ Finset.range m, (1 - (b (seq j)).1 x) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          rw [hall0 j hj, sub_zero]
        show 1 - ∏ j ∈ Finset.range m, (1 - (b (seq j)).1 x) = 0
        rw [h1, sub_self]
  · rw [Set.not_nonempty_iff_eq_empty] at hUne
    subst hUne
    refine ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, fun _ _ ↦ zero_le_one, fun x ↦ ?_⟩
    simp

private lemma measure_eq_of_integral_testFunctions_eq {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (ν₁ ν₂ : Measure M) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (heq : ∀ φ : testFunctions n M, ∫ x, φ.1 x ∂ν₁ = ∫ x, φ.1 x ∂ν₂) :
    ν₁ = ν₂ := by
  have hopen : ∀ U : Set M, IsOpen U → ν₁ U = ν₂ U := by
    intro U hU
    obtain ⟨φ, hφ0, hφ1, hφ_lim⟩ := exists_testFunction_approx_open (n := n) U hU
    have hdom1 : Tendsto (fun m ↦ ∫ x, (φ m).1 x ∂ν₁) atTop
        (𝓝 (∫ x, U.indicator (fun _ ↦ (1 : ℝ)) x ∂ν₁)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (φ m).2.1.continuous.aestronglyMeasurable) (integrable_const 1)
        (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hφ0 m x)]; exact hφ1 m x)
        (Filter.Eventually.of_forall hφ_lim)
    have hdom2 : Tendsto (fun m ↦ ∫ x, (φ m).1 x ∂ν₂) atTop
        (𝓝 (∫ x, U.indicator (fun _ ↦ (1 : ℝ)) x ∂ν₂)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (φ m).2.1.continuous.aestronglyMeasurable) (integrable_const 1)
        (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hφ0 m x)]; exact hφ1 m x)
        (Filter.Eventually.of_forall hφ_lim)
    have hdom2' : Tendsto (fun m ↦ ∫ x, (φ m).1 x ∂ν₁) atTop
        (𝓝 (∫ x, U.indicator (fun _ ↦ (1 : ℝ)) x ∂ν₂)) := by
      simpa only [fun m ↦ heq (φ m)] using hdom2
    have hint_eq :
        ∫ x, U.indicator (1 : M → ℝ) x ∂ν₁ = ∫ x, U.indicator (1 : M → ℝ) x ∂ν₂ :=
      tendsto_nhds_unique hdom1 hdom2'
    rw [integral_indicator_one hU.measurableSet, integral_indicator_one hU.measurableSet] at hint_eq
    have hr1 : ν₁.real U = (ν₁ U).toReal := rfl
    have hr2 : ν₂.real U = (ν₂ U).toReal := rfl
    rw [hr1, hr2] at hint_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν₁ U) (measure_ne_top ν₂ U)).mp hint_eq
  refine Measure.ext_of_generateFrom_of_iUnion {U : Set M | IsOpen U} (fun _ ↦ Set.univ)
    BorelSpace.measurable_eq ?_ (Set.iUnion_const Set.univ) (fun _ ↦ isOpen_univ)
    (fun _ ↦ measure_ne_top ν₁ Set.univ) hopen
  intro U hU V hV _
  exact hU.inter hV

-- Symmetric second difference quotient and invariance of leafLaplacian under rho-invariant measures

private lemma second_diff_eq_iteratedDeriv_two (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {h : ℝ} (hh : 0 < h) :
    ∃ ξ ∈ Set.Ioo (-h) h, (f h - 2 * f 0 + f (-h)) / h ^ 2 = iteratedDeriv 2 f ξ := by
  let f' : ℝ → ℝ := deriv f
  let f'' : ℝ → ℝ := deriv f'
  have hf_diff : ∀ t, HasDerivAt f (f' t) t := fun t ↦
    (hf.differentiable (by simp) t).hasDerivAt
  have hf'_contDiff : ContDiff ℝ ∞ f' := by
    simpa [f'] using (contDiff_succ_iff_deriv (n := (∞ : WithTop ℕ∞))).mp (by simpa using hf) |>.2.2
  have hf'_diff : ∀ t, HasDerivAt f' (f'' t) t := fun t ↦
    (hf'_contDiff.differentiable (by simp) t).hasDerivAt
  let H : ℝ → ℝ := fun t ↦ f t + f (-t) - 2 * f 0
  let H' : ℝ → ℝ := fun t ↦ f' t - f' (-t)
  have hH_deriv : ∀ t, HasDerivAt H (H' t) t := by
    intro t
    have h1 := hf_diff t
    have h2 : HasDerivAt (fun s : ℝ ↦ f (-s)) (f' (-t) * (-1)) t :=
      (hf_diff (-t)).comp t (hasDerivAt_neg t)
    have h3 : HasDerivAt (fun s : ℝ ↦ f s + f (-s) - 2 * f 0)
        (f' t + f' (-t) * (-1) - 0) t :=
      (h1.add h2).sub (hasDerivAt_const t (2 * f 0))
    exact h3.congr_deriv (by dsimp only [H']; ring)
  have hH_cont : ContinuousOn H (Set.Icc 0 h) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hH_deriv t).continuousAt).continuousOn
  have hg_deriv : ∀ t, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦ by
    simpa [pow_one] using hasDerivAt_pow 2 t
  have hg_cont : ContinuousOn (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 h) :=
    (continuous_pow 2).continuousOn
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope H H' hh hH_cont
    (fun t _ ↦ hH_deriv t) (fun s ↦ s ^ 2) (fun t ↦ 2 * t) hg_cont (fun t _ ↦ hg_deriv t)
  have hc_pos : 0 < c := hc.1
  have hc_lt : c < h := hc.2
  have hneg_lt : -c < c := by linarith
  have hf'_cont : ContinuousOn f' (Set.Icc (-c) c) := hf'_contDiff.continuous.continuousOn
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' hneg_lt hf'_cont
    (fun t _ ↦ hf'_diff t)
  refine ⟨ξ, ⟨by linarith [hξ.1], by linarith [hξ.2]⟩, ?_⟩
  have hiter2 : iteratedDeriv 2 f ξ = f'' ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hiter2, hslope]
  have hH0 : H 0 = 0 := by simp [H]; ring
  have hHh : H h = f h - 2 * f 0 + f (-h) := by simp [H]; ring
  have hratio' : h ^ 2 * (f' c - f' (-c)) = (f h - 2 * f 0 + f (-h)) * (2 * c) := by
    simpa [H', hH0, hHh] using hratio
  have h2c : (2 * c : ℝ) ≠ 0 := by positivity
  have hh2 : (h ^ 2 : ℝ) ≠ 0 := by positivity
  have hdenom : c - (-c) = 2 * c := by ring
  rw [hdenom]
  field_simp [h2c, hh2]
  linarith

private lemma rho_continuous {k d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [MulAction G M]
    {ρ : E k → M → M}
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (htransl : IsTranslationAction (d := d) (G := G) ρ) (a : E k) :
    Continuous (ρ a) := by
  rcases htransl with ⟨τ, _, hρ_eq⟩
  have hfun : ρ a = fun x : M ↦ τ (Multiplicative.ofAdd a) • x := funext (hρ_eq a)
  rw [hfun]
  exact continuous_smul_left htrans _

private lemma rho_zero {k d : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [MulAction G M]
    {ρ : E k → M → M}
    (htransl : IsTranslationAction (d := d) (G := G) ρ) (x : M) :
    ρ 0 x = x := by
  rcases htransl with ⟨τ, _, hρ_eq⟩
  rw [hρ_eq]
  change τ 1 • x = x
  rw [map_one, one_smul]

private lemma rho_add {k d : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [MulAction G M]
    {ρ : E k → M → M}
    (htransl : IsTranslationAction (d := d) (G := G) ρ) (a b : E k) (x : M) :
    ρ (a + b) x = ρ a (ρ b x) := by
  rcases htransl with ⟨τ, _, hρ_eq⟩
  rw [hρ_eq, hρ_eq, hρ_eq, ofAdd_add, map_mul, mul_smul]

private lemma rho_single_smooth_line {k d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [MulAction G M]
    {ρ : E k → M → M}
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (htransl : IsTranslationAction (d := d) (G := G) ρ)
    (φ : testFunctions n M) (i : Fin k) (x : M) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) := by
  rcases htransl with ⟨τ, hτ_sm, hρ_eq⟩
  have hsingle : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E k) ∞ (fun t : ℝ ↦ EuclideanSpace.single i t) := by
    have hclm : ContDiff ℝ ∞ (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ)) :=
      contDiff_id.smul contDiff_const
    have heq : (fun t : ℝ ↦ EuclideanSpace.single i t) =
        fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ) := by
      funext t
      ext j
      simp [PiLp.single_apply]
    rw [heq]
    exact hclm.contMDiff
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E d) ∞
      (fun t : ℝ ↦ τ (Multiplicative.ofAdd (EuclideanSpace.single i t))) :=
    hτ_sm.comp hsingle
  have h2 : ContMDiff 𝓘(ℝ) (𝓘(ℝ, E d).prod 𝓘(ℝ, E n)) ∞
      (fun t : ℝ ↦ (τ (Multiplicative.ofAdd (EuclideanSpace.single i t)), x)) :=
    h1.prodMk contMDiff_const
  have h3 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) := by
    have heq : (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) =
        fun t : ℝ ↦ φ.1 (τ (Multiplicative.ofAdd (EuclideanSpace.single i t)) • x) := by
      funext t; rw [hρ_eq]
    rw [heq]
    exact φ.2.1.comp (htrans.1.comp h2)
  exact contMDiff_iff_contDiff.mp h3

private lemma directional_second_deriv_continuous_bounded {k d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [MulAction G M]
    {ρ : E k → M → M}
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (htransl : IsTranslationAction (d := d) (G := G) ρ)
    (φ : testFunctions n M) (i : Fin k) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ y : M, |iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) y)) 0| ≤ B := by
  let h : M → ℝ := fun y ↦ iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) y)) 0
  rcases htransl with ⟨τ, hτ_sm, hρ_eq⟩
  have hh_cont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro y₀
    let c := chartAt (E n) y₀
    let F : ℝ × E n → ℝ := fun p ↦ φ.1 (ρ (EuclideanSpace.single i p.1) (c.symm p.2))
    let Ω : Set (ℝ × E n) := Set.univ ×ˢ c.target
    have hΩ_open : IsOpen Ω := isOpen_univ.prod c.open_target
    have hF_smooth : ContDiffOn ℝ ∞ F Ω := by
      have hsingle : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E k) ∞ (fun t : ℝ ↦ EuclideanSpace.single i t) := by
        have hclm : ContDiff ℝ ∞ (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ)) :=
          contDiff_id.smul contDiff_const
        have heq : (fun t : ℝ ↦ EuclideanSpace.single i t) =
            fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ) := by
          funext t; ext j; simp [PiLp.single_apply]
        rw [heq]; exact hclm.contMDiff
      have h1 : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E d) ∞
          (fun p : ℝ × E n ↦ τ (Multiplicative.ofAdd (EuclideanSpace.single i p.1))) Ω :=
        (hτ_sm.comp (hsingle.comp contMDiff_fst)).contMDiffOn
      have h2 : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E n)) 𝓘(ℝ, E n) ∞
          (fun p : ℝ × E n ↦ c.symm p.2) Ω :=
        (contMDiffOn_chart_symm (H := E n) (x := y₀)).comp contMDiff_snd.contMDiffOn
          (fun p hp ↦ hp.2)
      have h3 : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E n)) 𝓘(ℝ) ∞ F Ω := by
        have heq : F = fun p : ℝ × E n ↦
            φ.1 (τ (Multiplicative.ofAdd (EuclideanSpace.single i p.1)) • c.symm p.2) := by
          funext p; simp only [F, hρ_eq]
        rw [heq]
        exact φ.2.1.comp_contMDiffOn (htrans.1.comp_contMDiffOn (h1.prodMk h2))
      have hprod_id :
          ContMDiff 𝓘(ℝ, ℝ × E n) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E n)) ∞ (fun p : ℝ × E n ↦ (p.1, p.2)) :=
        contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
      exact contMDiffOn_iff_contDiffOn.mp (h3.comp hprod_id.contMDiffOn (fun p hp ↦ hp))
    let e₁ : ℝ × E n := (1, 0)
    let G₁ : ℝ × E n → ℝ := fun p ↦ fderiv ℝ F p e₁
    let G₂ : ℝ × E n → ℝ := fun p ↦ fderiv ℝ G₁ p e₁
    have hF2 : ContDiffOn ℝ 2 F Ω := hF_smooth.of_le (by decide)
    have hG₁_cd : ContDiffOn ℝ 1 G₁ Ω := by
      have hfd : ContDiffOn ℝ 1 (fderiv ℝ F) Ω := by
        simpa using hF2.fderiv_of_isOpen hΩ_open (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
      exact (ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn hfd
    have hG₂_cont : ContinuousOn G₂ Ω := by
      have hfd2 : ContDiffOn ℝ 0 (fderiv ℝ G₁) Ω := by
        simpa using hG₁_cd.fderiv_of_isOpen hΩ_open (by decide : (0 : WithTop ℕ∞) + 1 ≤ 1)
      exact ((ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn hfd2).continuousOn
    have hEq_on : ∀ z ∈ c.target, h (c.symm z) = G₂ (0, z) := by
      intro z hz
      have hd1 : ∀ t : ℝ, deriv (fun s ↦ F (s, z)) t = G₁ (t, z) := by
        intro t
        have hmem : (t, z) ∈ Ω := ⟨Set.mem_univ t, hz⟩
        have hF_at : HasFDerivAt F (fderiv ℝ F (t, z)) (t, z) :=
          ((hF2.differentiableOn (by decide)).differentiableAt (hΩ_open.mem_nhds hmem)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ ↦ (s, z)) e₁ t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
        exact (hF_at.comp_hasDerivAt t hline).deriv
      have hd2 : deriv (fun t : ℝ ↦ G₁ (t, z)) 0 = G₂ (0, z) := by
        have hmem : (0, z) ∈ Ω := ⟨Set.mem_univ 0, hz⟩
        have hG1_at : HasFDerivAt G₁ (fderiv ℝ G₁ (0, z)) (0, z) :=
          ((hG₁_cd.differentiableOn (by decide)).differentiableAt (hΩ_open.mem_nhds hmem)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ ↦ (s, z)) e₁ 0 :=
          (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 z)
        exact (hG1_at.comp_hasDerivAt 0 hline).deriv
      show iteratedDeriv 2 (fun t ↦ F (t, z)) 0 = G₂ (0, z)
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hfun : deriv (fun s ↦ F (s, z)) = fun t ↦ G₁ (t, z) := funext hd1
      rw [hfun, hd2]
    have hcont_rhs : ContinuousAt (fun y : M ↦ G₂ ((0 : ℝ), c y)) y₀ := by
      have hc_at : ContinuousAt c y₀ :=
        c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds (mem_chart_source (E n) y₀))
      have hpair : ContinuousAt (fun y : M ↦ ((0 : ℝ), c y)) y₀ :=
        continuousAt_const.prodMk hc_at
      have hG2_at : ContinuousAt G₂ ((0 : ℝ), c y₀) :=
        hG₂_cont.continuousAt (hΩ_open.mem_nhds ⟨Set.mem_univ (0 : ℝ), c.map_source (mem_chart_source (E n) y₀)⟩)
      exact ContinuousAt.comp (g := G₂) (f := fun y : M ↦ ((0 : ℝ), c y)) hG2_at hpair
    refine hcont_rhs.congr ?_
    filter_upwards [c.open_source.mem_nhds (mem_chart_source (E n) y₀)] with y hy
    have hcy : c y ∈ c.target := c.map_source hy
    have hval := hEq_on (c y) hcy
    rw [c.left_inv hy] at hval
    exact hval.symm
  have hh_zero_out : ∀ y ∉ tsupport φ.1, h y = 0 := by
    intro y hy
    have hopen_compl : IsOpen (tsupport φ.1)ᶜ := isClosed_closure.isOpen_compl
    have hcont_t : Continuous (fun t : ℝ ↦ ρ (EuclideanSpace.single i t) y) := by
      have h1 : Continuous (fun t : ℝ ↦ τ (Multiplicative.ofAdd (EuclideanSpace.single i t))) := by
        have hsingle : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E k) ∞ (fun t : ℝ ↦ EuclideanSpace.single i t) := by
          have hclm : ContDiff ℝ ∞ (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ)) :=
            contDiff_id.smul contDiff_const
          have heq : (fun t : ℝ ↦ EuclideanSpace.single i t) =
              fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ) := by
            funext t; ext j; simp [PiLp.single_apply]
          rw [heq]; exact hclm.contMDiff
        exact (hτ_sm.comp hsingle).continuous
      have hfun : (fun t : ℝ ↦ ρ (EuclideanSpace.single i t) y) =
          fun t : ℝ ↦ τ (Multiplicative.ofAdd (EuclideanSpace.single i t)) • y := by
        funext t; exact hρ_eq _ _
      rw [hfun]
      exact htrans.1.continuous.comp (h1.prodMk continuous_const)
    have h0mem : ρ (EuclideanSpace.single i (0 : ℝ)) y ∈ (tsupport φ.1)ᶜ := by
      have hsz : EuclideanSpace.single i (0 : ℝ) = 0 := by
        ext j; simp [PiLp.single_apply]
      rw [hsz, rho_zero ⟨τ, hτ_sm, hρ_eq⟩]
      exact hy
    have hev : (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) y)) =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 0) := by
      filter_upwards [hcont_t.continuousAt.preimage_mem_nhds (hopen_compl.mem_nhds h0mem)] with t ht
      exact image_eq_zero_of_notMem_tsupport ht
    show iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) y)) 0 = 0
    rw [hev.iteratedDeriv_eq 2]
    simp
  obtain ⟨B, hB⟩ := φ.2.2.exists_bound_of_continuousOn hh_cont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : y ∈ tsupport φ.1
  · exact (hB y hy).trans (le_max_left _ _)
  · change |h y| ≤ max B 0
    rw [hh_zero_out y hy, abs_zero]
    exact le_max_right _ _

private lemma integral_leafLaplacian_eq_zero {k d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [MulAction G M] [MeasurableSpace M] [BorelSpace M]
    {ρ : E k → M → M}
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (htransl : IsTranslationAction (d := d) (G := G) ρ)
    (ν : Measure M) [IsFiniteMeasure ν]
    (hν_inv : ∀ a : E k, MeasurePreserving (ρ a) ν ν)
    (φ : testFunctions n M) :
    ∫ x, leafLaplacian ρ φ.1 x ∂ν = 0 := by
  have hφ_int : Integrable φ.1 ν :=
    φ.2.1.continuous.integrable_of_hasCompactSupport φ.2.2
  have hterm : ∀ i : Fin k,
      Integrable (fun x : M ↦ iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) 0) ν ∧
      ∫ x, iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) 0 ∂ν = 0 := by
    intro i
    obtain ⟨B, hB0, hB⟩ := directional_second_deriv_continuous_bounded htrans htransl φ i
    let hseq : ℕ → ℝ := fun m ↦ 1 / (m + 1 : ℝ)
    have hh_pos : ∀ m, 0 < hseq m := fun m ↦ by positivity
    let D : ℕ → M → ℝ := fun m x ↦
      (φ.1 (ρ (EuclideanSpace.single i (hseq m)) x) - 2 * φ.1 x +
        φ.1 (ρ (EuclideanSpace.single i (-(hseq m))) x)) / (hseq m) ^ 2
    have hD_meas : ∀ m, AEStronglyMeasurable (D m) ν := by
      intro m
      have hc1 : Continuous (fun x ↦ φ.1 (ρ (EuclideanSpace.single i (hseq m)) x)) :=
        φ.2.1.continuous.comp (rho_continuous htrans htransl _)
      have hc2 : Continuous (fun x ↦ φ.1 (ρ (EuclideanSpace.single i (-(hseq m))) x)) :=
        φ.2.1.continuous.comp (rho_continuous htrans htransl _)
      exact (((hc1.sub (continuous_const.mul φ.2.1.continuous)).add hc2).div_const _).aestronglyMeasurable
    have hD_bound : ∀ m x, ‖D m x‖ ≤ B := by
      intro m x
      have hf := rho_single_smooth_line htrans htransl φ i x
      obtain ⟨ξ, _, hξ⟩ := second_diff_eq_iteratedDeriv_two _ hf (hh_pos m)
      have h0 : ρ (EuclideanSpace.single i (0 : ℝ)) x = x := by
        have hsz : EuclideanSpace.single i (0 : ℝ) = 0 := by
          ext j; simp [PiLp.single_apply]
        rw [hsz, rho_zero htransl]
      have hD_eq : D m x = iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) ξ := by
        simpa [D, h0] using hξ
      have hshift :
          iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) ξ =
            iteratedDeriv 2 (fun u : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i u)
              (ρ (EuclideanSpace.single i ξ) x))) 0 := by
        have hfun : (fun u : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i u)
              (ρ (EuclideanSpace.single i ξ) x))) =
            fun u : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i (u + ξ)) x) := by
          funext u
          have hadd_s : EuclideanSpace.single i u + EuclideanSpace.single i ξ =
              EuclideanSpace.single i (u + ξ) := by
            ext j
            simp only [PiLp.add_apply, PiLp.single_apply]
            split_ifs <;> ring
          rw [← rho_add htransl, hadd_s]
        rw [hfun, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
        have h1 : deriv (fun u : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i (u + ξ)) x)) =
            fun u : ℝ ↦ deriv (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) (u + ξ) := by
          funext u
          exact deriv_comp_add_const (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) ξ u
        rw [h1, deriv_comp_add_const, zero_add]
      rw [hD_eq, hshift, Real.norm_eq_abs]
      exact hB (ρ (EuclideanSpace.single i ξ) x)
    have hD_lim : ∀ x : M,
        Tendsto (fun m ↦ D m x) atTop
          (𝓝 (iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) 0)) := by
      intro x
      have hf := rho_single_smooth_line htrans htransl φ i x
      have hf2_cont : Continuous (iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x))) :=
        hf.continuous_iteratedDeriv 2 (by decide)
      have h0 : ρ (EuclideanSpace.single i (0 : ℝ)) x = x := by
        have hsz : EuclideanSpace.single i (0 : ℝ) = 0 := by
          ext j; simp [PiLp.single_apply]
        rw [hsz, rho_zero htransl]
      have hξ_ex : ∀ m, ∃ ξ : ℝ, ξ ∈ Set.Ioo (-(hseq m)) (hseq m) ∧
          D m x = iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) ξ := by
        intro m
        obtain ⟨ξ, hξI, hξeq⟩ := second_diff_eq_iteratedDeriv_two _ hf (hh_pos m)
        exact ⟨ξ, hξI, by simpa [D, h0] using hξeq⟩
      choose ξ hξI hξeq using hξ_ex
      have hξ_lim : Tendsto ξ atTop (𝓝 (0 : ℝ)) := by
        refine squeeze_zero_norm (a := hseq) (fun m ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(hξI m).1.le, (hξI m).2.le⟩
      have hcomp := (hf2_cont.continuousAt (x := 0)).tendsto.comp hξ_lim
      exact hcomp.congr (fun m ↦ (hξeq m).symm)
    have hD_int_zero : ∀ m, ∫ x, D m x ∂ν = 0 := by
      intro m
      let hme : E k → MeasurableEquiv M M := fun a ↦
        { toFun := ρ a
          invFun := ρ (-a)
          left_inv := fun x ↦ by rw [← rho_add htransl, neg_add_cancel, rho_zero htransl]
          right_inv := fun x ↦ by rw [← rho_add htransl, add_neg_cancel, rho_zero htransl]
          measurable_toFun := (rho_continuous htrans htransl a).measurable
          measurable_invFun := (rho_continuous htrans htransl (-a)).measurable }
      have hint_shift : ∀ a : E k, Integrable (fun x ↦ φ.1 (ρ a x)) ν ∧
          ∫ x, φ.1 (ρ a x) ∂ν = ∫ x, φ.1 x ∂ν := by
        intro a
        have hint : Integrable (fun x ↦ φ.1 (ρ a x)) ν :=
          ((hν_inv a).integrable_comp φ.2.1.continuous.aestronglyMeasurable).mpr hφ_int
        have hmp_me : MeasurePreserving (hme a) ν ν := hν_inv a
        have heq : ∫ x, φ.1 (ρ a x) ∂ν = ∫ x, φ.1 x ∂ν :=
          hmp_me.integral_comp' φ.1
        exact ⟨hint, heq⟩
      obtain ⟨hint1, heq1⟩ := hint_shift (EuclideanSpace.single i (hseq m))
      obtain ⟨hint2, heq2⟩ := hint_shift (EuclideanSpace.single i (-(hseq m)))
      have h1 : ∫ x, D m x ∂ν =
          (∫ x, ((φ.1 (ρ (EuclideanSpace.single i (hseq m)) x) - 2 * φ.1 x) +
            φ.1 (ρ (EuclideanSpace.single i (-(hseq m))) x)) ∂ν) / (hseq m) ^ 2 :=
        integral_div _ _
      have hsub_int : Integrable (fun x ↦ φ.1 (ρ (EuclideanSpace.single i (hseq m)) x) - 2 * φ.1 x) ν :=
        hint1.sub (hφ_int.const_mul 2)
      rw [h1, integral_add hsub_int hint2,
        integral_sub hint1 (hφ_int.const_mul 2), integral_const_mul, heq1, heq2]
      ring
    have hlim_int : Tendsto (fun m ↦ ∫ x, D m x ∂ν) atTop
        (𝓝 (∫ x, iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) 0 ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ B) hD_meas (integrable_const B)
        (fun m ↦ Filter.Eventually.of_forall (hD_bound m)) (Filter.Eventually.of_forall hD_lim)
    have hlim_zero : Tendsto (fun m ↦ ∫ x, D m x ∂ν) atTop (𝓝 (0 : ℝ)) := by
      simpa only [hD_int_zero] using tendsto_const_nhds
    have hint_lim : Integrable
        (fun x : M ↦ iteratedDeriv 2 (fun t : ℝ ↦ φ.1 (ρ (EuclideanSpace.single i t) x)) 0) ν := by
      refine Integrable.mono' (integrable_const B)
        (aestronglyMeasurable_of_tendsto_ae atTop hD_meas (Filter.Eventually.of_forall hD_lim))
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact hB x
    exact ⟨hint_lim, tendsto_nhds_unique hlim_int hlim_zero⟩
  unfold leafLaplacian
  rw [integral_finsetSum Finset.univ (fun i _ ↦ (hterm i).1)]
  exact Finset.sum_eq_zero fun i _ ↦ (hterm i).2

-- Smooth density theorem for any rho-invariant finite Borel measure

private lemma isDistribution_integral {d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [MulAction G M]
    [MeasurableSpace M] [BorelSpace M]
    (ν : Measure M) [IsFiniteMeasure ν] :
    IsDistribution (d := d) (G := G)
      { toFun := fun φ : testFunctions n M ↦ ∫ x, φ.1 x ∂ν
        map_add' := fun φ ψ ↦ integral_add
          (φ.2.1.continuous.integrable_of_hasCompactSupport φ.2.2)
          (ψ.2.1.continuous.integrable_of_hasCompactSupport ψ.2.2)
        map_smul' := fun c φ ↦ by
          change ∫ x, c * φ.1 x ∂ν = c * ∫ x, φ.1 x ∂ν
          exact integral_const_mul c φ.1 } := by
  intro K hK
  refine ⟨(ν Set.univ).toReal, 0, ENNReal.toReal_nonneg, fun f hf ↦ ?_⟩
  change |∫ x, f.1 x ∂ν| ≤ _
  let chart := chartAt (E d) (1 : G)
  have hnorm0 : ∀ x : K,
      ‖iteratedFDeriv ℝ 0 (fun z : E d ↦ f.1 (chart.symm z • x.1)) (chart 1)‖ = |f.1 x.1| := by
    intro x
    rw [norm_iteratedFDeriv_zero, chart.left_inv (mem_chart_source (E d) (1 : G)), one_smul,
      Real.norm_eq_abs]
  have hsup_eq :
      (⨆ (j : Fin 1) (x : K),
          ‖iteratedFDeriv ℝ j.val (fun z : E d ↦ f.1 (chart.symm z • x.1)) (chart 1)‖) =
        ⨆ (x : K), |f.1 x.1| := by
    rw [ciSup_unique]
    exact iSup_congr hnorm0
  rw [hsup_eq]
  by_cases hKne : K.Nonempty
  · have : Nonempty K := hKne.to_subtype
    have hbdd : BddAbove (Set.range fun x : K ↦ |f.1 x.1|) := by
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn f.2.1.continuous.continuousOn
      refine ⟨C, ?_⟩
      rintro _ ⟨x, rfl⟩
      simpa [Real.norm_eq_abs] using hC x.1 x.2
    let S : ℝ := ⨆ x : K, |f.1 x.1|
    have hS0 : 0 ≤ S := by
      rcases hKne with ⟨x₀, hx₀⟩
      exact (abs_nonneg (f.1 x₀)).trans (le_ciSup hbdd ⟨x₀, hx₀⟩)
    have hleS : ∀ x : M, |f.1 x| ≤ S := by
      intro x
      by_cases hx : x ∈ K
      · exact le_ciSup hbdd ⟨x, hx⟩
      · have hnt : x ∉ tsupport f.1 := fun h ↦ hx (hf h)
        rw [image_eq_zero_of_notMem_tsupport hnt, abs_zero]
        exact hS0
    calc
      |∫ x, f.1 x ∂ν| ≤ ∫ x, |f.1 x| ∂ν := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f.1
      _ ≤ ∫ _x, S ∂ν := integral_mono (f.2.1.continuous.integrable_of_hasCompactSupport f.2.2).norm
          (integrable_const S) hleS
      _ = (ν Set.univ).toReal * S := by
        rw [integral_const, smul_eq_mul]; rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    have hf0 : ∀ x : M, f.1 x = 0 := by
      intro x
      have hnt : x ∉ tsupport f.1 := by
        intro h
        have := hf h
        rw [hKne] at this
        exact this
      exact image_eq_zero_of_notMem_tsupport hnt
    have h0 : ∫ x, f.1 x ∂ν = 0 := by simp [hf0]
    have : IsEmpty K := by rw [hKne]; infer_instance
    simp [h0]

private lemma exists_smooth_density_of_rho_invariant {k d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [MulAction G M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} {ρ : E k → M → M}
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (htransl : IsTranslationAction (d := d) (G := G) ρ)
    (hgh : IsGloballyHypoelliptic (d := d) (n := n) (G := G) μ ρ)
    (ν : Measure M) [IsFiniteMeasure ν]
    (hν_inv : ∀ a : E k, MeasurePreserving (ρ a) ν ν) :
    ∃ u : M → ℝ, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ u ∧
      ∀ φ : testFunctions n M, ∫ x, φ.1 x ∂ν = ∫ x, u x * φ.1 x ∂μ := by
  let T : testFunctions n M →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ ∫ x, φ.1 x ∂ν
      map_add' := fun φ ψ ↦ integral_add
        (φ.2.1.continuous.integrable_of_hasCompactSupport φ.2.2)
        (ψ.2.1.continuous.integrable_of_hasCompactSupport ψ.2.2)
      map_smul' := fun c φ ↦ by
        change ∫ x, c * φ.1 x ∂ν = c * ∫ x, φ.1 x ∂ν
        exact integral_const_mul c φ.1 }
  have hT_dist : IsDistribution (d := d) (G := G) T := isDistribution_integral ν
  refine hgh T hT_dist (fun _ ↦ 0) contMDiff_const ?_
  intro φ ψ hψ
  have hEq : ∫ x, ψ.1 x ∂ν = ∫ x, leafLaplacian ρ φ.1 x ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall hψ)
  change ∫ x, ψ.1 x ∂ν = ∫ x, 0 * φ.1 x ∂μ
  rw [hEq, integral_leafLaplacian_eq_zero htrans htransl ν hν_inv φ]
  simp

private lemma continuous_nonneg_of_integral_testFunctions_nonneg {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (hsupp : ∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U)
    (g : M → ℝ) (hg : Continuous g)
    (hge : ∀ φ : testFunctions n M, (∀ x, 0 ≤ φ.1 x) → 0 ≤ ∫ x, g x * φ.1 x ∂μ) :
    ∀ x : M, 0 ≤ g x := by
  intro x₀
  by_contra hlt
  push Not at hlt
  let U : Set M := {x | g x < 0}
  have hU_open : IsOpen U := isOpen_lt hg continuous_const
  obtain ⟨φ, V, hV_open, hx₀V, _, hφ0, _, hφ1, hφ_supp⟩ :=
    exists_chart_bump (n := n) x₀ U hU_open hlt
  have hnonneg : ∀ x, 0 ≤ -(g x * φ.1 x) := by
    intro x
    by_cases hx : x ∈ tsupport φ.1
    · have hgx : g x < 0 := hφ_supp hx
      have hmul : g x * φ.1 x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hgx.le (hφ0 x)
      linarith
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, neg_zero]
  have hint : Integrable (fun x ↦ -(g x * φ.1 x)) μ :=
    ((hg.mul φ.2.1.continuous).neg).integrable_of_hasCompactSupport
      (φ.2.2.mul_left.neg)
  have hpos_int : 0 < ∫ x, -(g x * φ.1 x) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hnonneg) hint]
    have hV_sub : V ⊆ Function.support (fun x ↦ -(g x * φ.1 x)) := by
      intro x hx
      show -(g x * φ.1 x) ≠ 0
      have hxU : x ∈ U := hφ_supp (subset_tsupport φ.1 (by simp [hφ1 x hx]))
      rw [hφ1 x hx, mul_one]
      exact neg_ne_zero.mpr (ne_of_lt hxU)
    exact lt_of_lt_of_le (hsupp V hV_open ⟨x₀, hx₀V⟩) (measure_mono hV_sub)
  rw [integral_neg] at hpos_int
  have hge0 := hge φ hφ0
  linarith

-- Ergodicity, unique ergodicity, absence of fixed points, and full-measure dense orbits

private lemma rho_ergodic {k d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [MulAction G M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) {ρ : E k → M → M}
    (hμ : IsProbabilityMeasure μ)
    (hinv : ∀ g : G, MeasurePreserving (fun x : M ↦ g • x) μ μ)
    (hsupp : ∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U)
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (htransl : IsTranslationAction (d := d) (G := G) ρ)
    (hgh : IsGloballyHypoelliptic (d := d) (n := n) (G := G) μ ρ)
    (A : Set M) (hA_meas : MeasurableSet A) (hA_inv : ∀ a : E k, ρ a ⁻¹' A = A) :
    μ A = 0 ∨ μ Aᶜ = 0 := by
  have : IsProbabilityMeasure μ := hμ
  have hρ_mp : ∀ a : E k, MeasurePreserving (ρ a) μ μ := by
    have ⟨τ, _, hρ_eq⟩ := htransl
    intro a
    have hfun : ρ a = fun x : M ↦ τ (Multiplicative.ofAdd a) • x := funext (hρ_eq a)
    rw [hfun]
    exact hinv _
  let ν₁ : Measure M := μ.restrict A
  have hν₁_inv : ∀ a : E k, MeasurePreserving (ρ a) ν₁ ν₁ := by
    intro a
    refine ⟨(rho_continuous htrans htransl a).measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (rho_continuous htrans htransl a).measurable hs,
      Measure.restrict_apply ((rho_continuous htrans htransl a).measurable hs),
      Measure.restrict_apply hs]
    have hpre : ρ a ⁻¹' (s ∩ A) = ρ a ⁻¹' s ∩ A := by
      rw [Set.preimage_inter, hA_inv a]
    rw [← hpre]
    exact (hρ_mp a).measure_preimage (hs.inter hA_meas).nullMeasurableSet
  obtain ⟨u, hu_sm, hu_eq⟩ :=
    exists_smooth_density_of_rho_invariant (n := n) htrans htransl hgh ν₁ hν₁_inv
  have hu_cont : Continuous u := hu_sm.continuous
  have hu_nonneg : ∀ x, 0 ≤ u x := by
    refine continuous_nonneg_of_integral_testFunctions_nonneg (n := n) μ hsupp u hu_cont fun φ hφ0 ↦ ?_
    rw [← hu_eq φ]
    exact integral_nonneg hφ0
  have hu_le_one : ∀ x, u x ≤ 1 := by
    have h1u : ∀ x, 0 ≤ 1 - u x := by
      refine continuous_nonneg_of_integral_testFunctions_nonneg (n := n) μ hsupp (fun x ↦ 1 - u x)
        (continuous_const.sub hu_cont) fun φ hφ0 ↦ ?_
      have hsub :
          ∫ x, (1 - u x) * φ.1 x ∂μ = ∫ x, φ.1 x ∂μ - ∫ x, u x * φ.1 x ∂μ := by
        have hfun : (fun x ↦ (1 - u x) * φ.1 x) = fun x ↦ φ.1 x - u x * φ.1 x := by
          funext x; ring
        rw [hfun]
        exact integral_sub (φ.2.1.continuous.integrable_of_hasCompactSupport φ.2.2)
          ((hu_cont.mul φ.2.1.continuous).integrable_of_hasCompactSupport φ.2.2.mul_left)
      rw [hsub, ← hu_eq φ]
      have hle : ∫ x, φ.1 x ∂ν₁ ≤ ∫ x, φ.1 x ∂μ :=
        setIntegral_le_integral (φ.2.1.continuous.integrable_of_hasCompactSupport φ.2.2)
          (Filter.Eventually.of_forall hφ0)
      linarith
    intro x; linarith [h1u x]
  let ν₂ : Measure M := μ.withDensity (fun x ↦ ENNReal.ofReal (u x))
  have : IsFiniteMeasure ν₂ := by
    refine isFiniteMeasure_withDensity ?_
    have hle : (∫⁻ x, ENNReal.ofReal (u x) ∂μ) ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      simpa using ENNReal.ofReal_le_ofReal (hu_le_one x)
    have h1 : (∫⁻ _x, (1 : ℝ≥0∞) ∂μ) = 1 := by simp [hμ.measure_univ]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans_eq h1)
  have hν_eq : ν₁ = ν₂ := by
    refine measure_eq_of_integral_testFunctions_eq (n := n) ν₁ ν₂ fun φ ↦ ?_
    rw [hu_eq φ]
    symm
    have hmeas : Measurable (fun x ↦ ENNReal.ofReal (u x)) := hu_cont.measurable.ennreal_ofReal
    have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (u x) < ⊤ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hu_nonneg x), smul_eq_mul]
  let W : Set M := {x | 0 < u x ∧ u x < 1}
  have hW_open : IsOpen W := (isOpen_lt continuous_const hu_cont).inter (isOpen_lt hu_cont continuous_const)
  have hW_empty : W = ∅ := by
    by_contra hWne
    have hW_pos : 0 < μ W := hsupp W hW_open (Set.nonempty_iff_ne_empty.mpr hWne)
    let S₁ : Set M := W ∩ Aᶜ
    let S₂ : Set M := W ∩ A
    have hS1_meas : MeasurableSet S₁ := hW_open.measurableSet.inter hA_meas.compl
    have hS2_meas : MeasurableSet S₂ := hW_open.measurableSet.inter hA_meas
    have hS1_zero : μ S₁ = 0 := by
      have h1 : ν₁ S₁ = 0 := by
        have hdisj : S₁ ∩ A = ∅ := by ext x; simp [S₁]
        rw [Measure.restrict_apply hS1_meas, hdisj, measure_empty]
      have h2 : ν₂ S₁ = 0 := by rw [← hν_eq]; exact h1
      rw [withDensity_apply _ hS1_meas] at h2
      have hae : (fun x ↦ ENNReal.ofReal (u x)) =ᵐ[μ.restrict S₁] 0 :=
        (lintegral_eq_zero_iff hu_cont.measurable.ennreal_ofReal).mp h2
      have h0 : μ (S₁ ∩ {x | ENNReal.ofReal (u x) ≠ 0}) = 0 := by
        have := ae_iff.mp hae
        rw [Measure.restrict_apply' hS1_meas] at this
        simpa [Set.inter_comm] using this
      have hsub : S₁ ⊆ S₁ ∩ {x | ENNReal.ofReal (u x) ≠ 0} := fun x hx ↦
        ⟨hx, (ENNReal.ofReal_pos.mpr hx.1.1).ne'⟩
      exact le_antisymm ((measure_mono hsub).trans_eq h0) zero_le
    have hS2_zero : μ S₂ = 0 := by
      have h1 : ν₁ S₂ = μ S₂ := by
        have hsub : S₂ ∩ A = S₂ := Set.inter_eq_left.mpr Set.inter_subset_right
        rw [Measure.restrict_apply hS2_meas, hsub]
      have h2 : ν₂ S₂ = μ S₂ := by rw [← hν_eq]; exact h1
      rw [withDensity_apply _ hS2_meas] at h2
      have hcompl_eq : ∫⁻ x in S₂, ENNReal.ofReal (1 - u x) ∂μ = 0 := by
        have hadd :
            (∫⁻ x in S₂, ENNReal.ofReal (u x) ∂μ) + (∫⁻ x in S₂, ENNReal.ofReal (1 - u x) ∂μ) =
              μ S₂ := by
          rw [← lintegral_add_left hu_cont.measurable.ennreal_ofReal]
          have h1fun : ∀ x, ENNReal.ofReal (u x) + ENNReal.ofReal (1 - u x) = 1 := fun x ↦ by
            rw [← ENNReal.ofReal_add (hu_nonneg x) (by linarith [hu_le_one x])]
            simp
          simp [h1fun]
        rw [h2] at hadd
        have hfin : μ S₂ ≠ ⊤ := measure_ne_top μ S₂
        exact ENNReal.add_left_inj hfin |>.mp (by simpa using hadd)
      have hae : (fun x ↦ ENNReal.ofReal (1 - u x)) =ᵐ[μ.restrict S₂] 0 :=
        (lintegral_eq_zero_iff (continuous_const.sub hu_cont).measurable.ennreal_ofReal).mp hcompl_eq
      have h0 : μ (S₂ ∩ {x | ENNReal.ofReal (1 - u x) ≠ 0}) = 0 := by
        have := ae_iff.mp hae
        rw [Measure.restrict_apply' hS2_meas] at this
        simpa [Set.inter_comm] using this
      have hsub : S₂ ⊆ S₂ ∩ {x | ENNReal.ofReal (1 - u x) ≠ 0} := fun x hx ↦
        ⟨hx, (ENNReal.ofReal_pos.mpr (by linarith [hx.1.2])).ne'⟩
      exact le_antisymm ((measure_mono hsub).trans_eq h0) zero_le
    have hW_union : W = S₁ ∪ S₂ := by
      ext x; simp [S₁, S₂]; tauto
    have hW0 : μ W = 0 := by
      rw [hW_union]
      exact le_antisymm ((measure_union_le S₁ S₂).trans (by simp [hS1_zero, hS2_zero])) zero_le
    exact hW_pos.ne' hW0
  have hu_01 : ∀ x : M, u x = 0 ∨ u x = 1 := by
    intro x
    rcases eq_or_lt_of_le (hu_nonneg x) with h0 | hpos
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le (hu_le_one x) with h1 | hlt1
      · exact Or.inr h1
      · exfalso
        have hxW : x ∈ W := ⟨hpos, hlt1⟩
        rw [hW_empty] at hxW
        exact hxW
  have hU0_open : IsOpen {x : M | u x = 0} := by
    have heq : {x : M | u x = 0} = {x : M | u x < 1 / 2} := by
      ext x
      rcases hu_01 x with h | h <;> simp [h]
      norm_num
    rw [heq]
    exact isOpen_lt hu_cont continuous_const
  have hU0_closed : IsClosed {x : M | u x = 0} := isClosed_eq hu_cont continuous_const
  have hclopen : IsClopen {x : M | u x = 0} := ⟨hU0_closed, hU0_open⟩
  rcases isClopen_iff.mp hclopen with h0empty | h0univ
  · right
    have hu1 : ∀ x : M, u x = 1 := by
      intro x
      rcases hu_01 x with h | h
      · exfalso
        have hx : x ∈ {y : M | u y = 0} := h
        rw [h0empty] at hx
        exact hx
      · exact h
    have hA_one : μ A = 1 := by
      have h1 : ν₁ Set.univ = μ A := by simp [ν₁]
      rw [hν_eq] at h1
      have h2 : ν₂ Set.univ = 1 := by
        rw [withDensity_apply _ MeasurableSet.univ]
        simp [hu1, hμ.measure_univ]
      rw [h2] at h1
      exact h1.symm
    have hsum : μ A + μ Aᶜ = μ Set.univ := measure_add_measure_compl hA_meas
    rw [hA_one, hμ.measure_univ] at hsum
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using hsum)
  · left
    have hu0 : ∀ x : M, u x = 0 := fun x ↦ by
      have : x ∈ {y : M | u y = 0} := by rw [h0univ]; trivial
      exact this
    have h1 : ν₁ Set.univ = μ A := by simp [ν₁]
    rw [hν_eq, withDensity_apply _ MeasurableSet.univ] at h1
    simpa [hu0] using h1.symm

private lemma rho_uniquely_ergodic {k d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [MulAction G M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) {ρ : E k → M → M}
    (hμ : IsProbabilityMeasure μ)
    (hinv : ∀ g : G, MeasurePreserving (fun x : M ↦ g • x) μ μ)
    (hsupp : ∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U)
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (htransl : IsTranslationAction (d := d) (G := G) ρ)
    (hgh : IsGloballyHypoelliptic (d := d) (n := n) (G := G) μ ρ)
    (herg : ∀ A : Set M, MeasurableSet A → (∀ a : E k, ρ a ⁻¹' A = A) → μ A = 0 ∨ μ Aᶜ = 0)
    (ν : Measure M) (hν : IsProbabilityMeasure ν)
    (hν_inv : ∀ a : E k, MeasurePreserving (ρ a) ν ν) :
    ν = μ := by
  have : IsProbabilityMeasure μ := hμ
  have : IsProbabilityMeasure ν := hν
  have hρ_mp : ∀ a : E k, MeasurePreserving (ρ a) μ μ := by
    have ⟨τ, _, hρ_eq⟩ := htransl
    intro a
    have hfun : ρ a = fun x : M ↦ τ (Multiplicative.ofAdd a) • x := funext (hρ_eq a)
    rw [hfun]
    exact hinv _
  obtain ⟨u, hu_sm, hu_eq⟩ :=
    exists_smooth_density_of_rho_invariant (n := n) htrans htransl hgh ν hν_inv
  have hu_cont : Continuous u := hu_sm.continuous
  have hu_nonneg : ∀ x, 0 ≤ u x := by
    refine continuous_nonneg_of_integral_testFunctions_nonneg (n := n) μ hsupp u hu_cont fun φ hφ0 ↦ ?_
    rw [← hu_eq φ]
    exact integral_nonneg hφ0
  have hu_inv : ∀ a : E k, ∀ x : M, u (ρ a x) = u x := by
    intro a
    let hme : MeasurableEquiv M M :=
      { toFun := ρ a
        invFun := ρ (-a)
        left_inv := fun x ↦ by rw [← rho_add htransl, neg_add_cancel, rho_zero htransl]
        right_inv := fun x ↦ by rw [← rho_add htransl, add_neg_cancel, rho_zero htransl]
        measurable_toFun := (rho_continuous htrans htransl a).measurable
        measurable_invFun := (rho_continuous htrans htransl (-a)).measurable }
    have hpull : ∀ φ : testFunctions n M,
        ∫ x, u (ρ a x) * φ.1 x ∂μ = ∫ x, u x * φ.1 x ∂μ := by
      intro φ
      have ⟨τ, _, hρ_eq⟩ := htransl
      have hρneg_sm : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ (ρ (-a)) := by
        have hfun : ρ (-a) = fun x : M ↦ τ (Multiplicative.ofAdd (-a)) • x := funext (hρ_eq (-a))
        rw [hfun]
        exact htrans.1.comp (contMDiff_const.prodMk contMDiff_id)
      have hφneg_sm : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ) ∞ (fun x ↦ φ.1 (ρ (-a) x)) :=
        φ.2.1.comp hρneg_sm
      have hφneg_csupp : HasCompactSupport (fun x ↦ φ.1 (ρ (-a) x)) := by
        let K := (ρ a) '' tsupport φ.1
        have hK_comp : IsCompact K := φ.2.2.image (rho_continuous htrans htransl a)
        have hsub : tsupport (fun x ↦ φ.1 (ρ (-a) x)) ⊆ K := by
          refine closure_minimal (fun x hx ↦ ?_) hK_comp.isClosed
          refine ⟨ρ (-a) x, subset_tsupport φ.1 hx, ?_⟩
          rw [← rho_add htransl, add_neg_cancel, rho_zero htransl]
        exact hK_comp.of_isClosed_subset isClosed_closure hsub
      let φneg : testFunctions n M := ⟨fun x ↦ φ.1 (ρ (-a) x), hφneg_sm, hφneg_csupp⟩
      have h1 : ∫ x, u (ρ a x) * φ.1 x ∂μ = ∫ y, u y * φneg.1 y ∂μ := by
        have hfun : (fun x ↦ u (ρ a x) * φ.1 x) = fun x ↦ (fun y ↦ u y * φneg.1 y) (ρ a x) := by
          funext x
          change u (ρ a x) * φ.1 x = u (ρ a x) * φ.1 (ρ (-a) (ρ a x))
          rw [← rho_add htransl, neg_add_cancel, rho_zero htransl]
        rw [hfun]
        have hmp_me : MeasurePreserving hme μ μ := hρ_mp a
        exact hmp_me.integral_comp' (fun y ↦ u y * φneg.1 y)
      have h2 : ∫ y, u y * φneg.1 y ∂μ = ∫ y, φneg.1 y ∂ν := (hu_eq φneg).symm
      have h3 : ∫ y, φneg.1 y ∂ν = ∫ x, φ.1 x ∂ν := by
        let hme_neg : MeasurableEquiv M M := hme.symm
        have hmp_neg : MeasurePreserving hme_neg ν ν := hν_inv (-a)
        exact hmp_neg.integral_comp' φ.1
      rw [h1, h2, h3, hu_eq φ]
    have hge : ∀ x : M, 0 ≤ u (ρ a x) - u x := by
      refine continuous_nonneg_of_integral_testFunctions_nonneg (n := n) μ hsupp
        (fun x ↦ u (ρ a x) - u x) ((hu_cont.comp (rho_continuous htrans htransl a)).sub hu_cont)
        fun φ _ ↦ ?_
      have hsub : ∫ x, (u (ρ a x) - u x) * φ.1 x ∂μ =
          ∫ x, u (ρ a x) * φ.1 x ∂μ - ∫ x, u x * φ.1 x ∂μ := by
        have hfun : (fun x ↦ (u (ρ a x) - u x) * φ.1 x) =
            fun x ↦ u (ρ a x) * φ.1 x - u x * φ.1 x := by
          funext x; ring
        rw [hfun]
        exact integral_sub
          (((hu_cont.comp (rho_continuous htrans htransl a)).mul φ.2.1.continuous).integrable_of_hasCompactSupport
            φ.2.2.mul_left)
          ((hu_cont.mul φ.2.1.continuous).integrable_of_hasCompactSupport φ.2.2.mul_left)
      rw [hsub, hpull φ, sub_self]
    have hle : ∀ x : M, 0 ≤ u x - u (ρ a x) := by
      refine continuous_nonneg_of_integral_testFunctions_nonneg (n := n) μ hsupp
        (fun x ↦ u x - u (ρ a x)) (hu_cont.sub (hu_cont.comp (rho_continuous htrans htransl a)))
        fun φ _ ↦ ?_
      have hsub : ∫ x, (u x - u (ρ a x)) * φ.1 x ∂μ =
          ∫ x, u x * φ.1 x ∂μ - ∫ x, u (ρ a x) * φ.1 x ∂μ := by
        have hfun : (fun x ↦ (u x - u (ρ a x)) * φ.1 x) =
            fun x ↦ u x * φ.1 x - u (ρ a x) * φ.1 x := by
          funext x; ring
        rw [hfun]
        exact integral_sub
          ((hu_cont.mul φ.2.1.continuous).integrable_of_hasCompactSupport φ.2.2.mul_left)
          (((hu_cont.comp (rho_continuous htrans htransl a)).mul φ.2.1.continuous).integrable_of_hasCompactSupport
            φ.2.2.mul_left)
      rw [hsub, hpull φ, sub_self]
    intro x
    linarith [hge x, hle x]
  obtain ⟨x₀⟩ := nonempty_of_prob μ hμ
  let c : ℝ := u x₀
  have hu_const : ∀ x : M, u x = c := by
    intro x
    by_contra hne
    have hlt_or : u x < c ∨ c < u x := lt_or_gt_of_ne hne
    have hsep : ∀ p q : M, u p < u q → False := by
      intro p q hpq
      let m : ℝ := (u p + u q) / 2
      let U₁ : Set M := {y | u y < m}
      let U₂ : Set M := {y | m < u y}
      have hU1_open : IsOpen U₁ := isOpen_lt hu_cont continuous_const
      have hU2_open : IsOpen U₂ := isOpen_lt continuous_const hu_cont
      have hU1_inv : ∀ a : E k, ρ a ⁻¹' U₁ = U₁ := fun a ↦ by
        ext y; simp [U₁, hu_inv a y]
      have hU1_pos : 0 < μ U₁ := hsupp U₁ hU1_open ⟨p, by show u p < (u p + u q) / 2; linarith⟩
      have hU2_pos : 0 < μ U₂ := hsupp U₂ hU2_open ⟨q, by show (u p + u q) / 2 < u q; linarith⟩
      have hU2_sub : U₂ ⊆ U₁ᶜ := fun y hy hy1 ↦ by
        have h1 : u y < m := hy1
        have h2 : m < u y := hy
        linarith
      rcases herg U₁ hU1_open.measurableSet hU1_inv with h0 | h0c
      · exact hU1_pos.ne' h0
      · have hle : μ U₂ ≤ 0 := (measure_mono hU2_sub).trans_eq h0c
        exact (not_le_of_gt hU2_pos) hle
    rcases hlt_or with h | h
    · exact hsep x x₀ h
    · exact hsep x₀ x h
  have hc_nonneg : 0 ≤ c := hu_nonneg x₀
  let ν₂ : Measure M := ENNReal.ofReal c • μ
  have : IsFiniteMeasure ν₂ := by
    refine ⟨?_⟩
    simp [ν₂, hμ.measure_univ, ENNReal.ofReal_lt_top]
  have hν_eq : ν = ν₂ := by
    refine measure_eq_of_integral_testFunctions_eq (n := n) ν ν₂ fun φ ↦ ?_
    rw [hu_eq φ]
    have hfun : (fun x ↦ u x * φ.1 x) = fun x ↦ c * φ.1 x := funext fun x ↦ by rw [hu_const x]
    rw [hfun, integral_const_mul]
    simp [ν₂, integral_smul_measure, ENNReal.toReal_ofReal hc_nonneg]
  have hc1 : ENNReal.ofReal c = 1 := by
    have h1 : ν Set.univ = ν₂ Set.univ := congrArg (fun m : Measure M ↦ m Set.univ) hν_eq
    simpa [ν₂, hν.measure_univ, hμ.measure_univ] using h1.symm
  rw [hν_eq]
  simp [ν₂, hc1]

private lemma rho_no_fixed_points {k d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [MulAction G M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) {ρ : E k → M → M}
    (hatom : ∀ x : M, μ {x} = 0)
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (htransl : IsTranslationAction (d := d) (G := G) ρ)
    (hue : ∀ ν : Measure M, IsProbabilityMeasure ν →
      (∀ a : E k, MeasurePreserving (ρ a) ν ν) → ν = μ) :
    ∀ x : M, ∃ a : E k, ρ a x ≠ x := by
  intro x
  by_contra hfix
  push Not at hfix
  have hmp : ∀ a : E k, MeasurePreserving (ρ a) (Measure.dirac x) (Measure.dirac x) := by
    intro a
    refine ⟨(rho_continuous htrans htransl a).measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (rho_continuous htrans htransl a).measurable hs,
      Measure.dirac_apply' x ((rho_continuous htrans htransl a).measurable hs),
      Measure.dirac_apply' x hs]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem (show x ∈ ρ a ⁻¹' s by simpa [hfix a] using hx),
        Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (show x ∉ ρ a ⁻¹' s by simpa [hfix a] using hx),
        Set.indicator_of_notMem hx]
  have heq : Measure.dirac x = μ := hue (Measure.dirac x) inferInstance hmp
  have h1 : (Measure.dirac x) {x} = μ {x} := congrArg (fun m : Measure M ↦ m {x}) heq
  rw [Measure.dirac_apply' x (isClosed_singleton (x := x)).measurableSet,
    Set.indicator_of_mem (Set.mem_singleton x), hatom x] at h1
  exact one_ne_zero h1

private lemma ae_dense_orbits {k d n : ℕ} {G M : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (E n) M] [MulAction G M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) {ρ : E k → M → M}
    (hsupp : ∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U)
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (htransl : IsTranslationAction (d := d) (G := G) ρ)
    (herg : ∀ A : Set M, MeasurableSet A → (∀ a : E k, ρ a ⁻¹' A = A) → μ A = 0 ∨ μ Aᶜ = 0) :
    ∀ᵐ x ∂μ, Dense (Set.range fun a : E k ↦ ρ a x) := by
  obtain ⟨B, hB_count, hB_ne, hB_basis⟩ := TopologicalSpace.exists_countable_basis M
  let W : Set M → Set M := fun U ↦ ⋃ a : E k, ρ a ⁻¹' U
  have hW_compl_zero : ∀ U ∈ B, μ (W U)ᶜ = 0 := by
    intro U hUB
    have hU_open : IsOpen U := hB_basis.isOpen hUB
    have hU_ne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hB_ne (h ▸ hUB)
    have hW_open : IsOpen (W U) :=
      isOpen_iUnion fun a ↦ hU_open.preimage (rho_continuous htrans htransl a)
    have hU_sub_W : U ⊆ W U := fun x hx ↦
      Set.mem_iUnion.mpr ⟨0, by simpa [rho_zero htransl] using hx⟩
    have hW_pos : 0 < μ (W U) := hsupp (W U) hW_open (hU_ne.mono hU_sub_W)
    have hW_inv : ∀ b : E k, ρ b ⁻¹' W U = W U := by
      intro b
      ext x
      simp only [W, Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a + b, by simpa [rho_add htransl] using ha⟩
      · rintro ⟨a, ha⟩
        exact ⟨a - b, by
          have : ρ (a - b) (ρ b x) = ρ a x := by
            rw [← rho_add htransl, sub_add_cancel]
          simpa [this] using ha⟩
    rcases herg (W U) hW_open.measurableSet hW_inv with h0 | h0c
    · exact absurd h0 hW_pos.ne'
    · exact h0c
  have hbad_zero : μ (⋃ U ∈ B, (W U)ᶜ) = 0 := by
    have : Countable B := hB_count.to_subtype
    rw [Set.biUnion_eq_iUnion]
    exact measure_iUnion_null fun U ↦ hW_compl_zero U.1 U.2
  rw [ae_iff]
  refine measure_mono_null ?_ hbad_zero
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  by_contra hnot
  apply hx
  rw [hB_basis.dense_iff]
  intro U hUB _
  have hxW : x ∈ W U := by
    by_contra hnx
    exact hnot (Set.mem_biUnion hUB hnx)
  rcases Set.mem_iUnion.mp hxW with ⟨a, ha⟩
  exact ⟨ρ a x, ha, ⟨a, rfl⟩⟩

-- Complete unconditional discharge of full-rank transitive torus actions

private lemma lowerCentralSeries_eq_bot_of_comm {N : Type*} [CommGroup N] {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : Subgroup N).lowerCentralSeries k = ⊥ := by
  have h1 : (⊤ : Subgroup N).lowerCentralSeries 1 = ⊥ := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
    rw [eq_bot_iff]
    intro x hx
    refine Subgroup.commutator_le.mpr ?_ hx
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_def, mul_comm a b, mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have hsucc : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hsucc, Subgroup.lowerCentralSeries_succ, ih (by omega)]
    rw [eq_bot_iff]
    intro x hx
    refine Subgroup.commutator_le.mpr ?_ hx
    intro a ha b _
    rw [Subgroup.mem_bot] at ha
    subst ha
    simp [commutatorElement_def]

private lemma nilmanifold_of_transitive_rho_discrete_stab {k d n : ℕ} (hk : 2 ≤ k)
    {G M : Type} [Group G] [TopologicalSpace G] [ChartedSpace (E d) G]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [MulAction G M]
    {ρ : E k → M → M}
    (htrans : IsSmoothTransitiveAction (d := d) (n := n) (G := G) (M := M))
    (htransl : IsTranslationAction (d := d) (G := G) ρ)
    (hρ_trans : ∀ x y : M, ∃ a : E k, ρ a x = y)
    (hρ_disc : ∃ x₀ : M, DiscreteTopology {a : E k // ρ a x₀ = x₀}) :
    IsConjugateToNilmanifoldAction (n := n) ρ := by
  let N : Type := Multiplicative (E k)
  let topN : TopologicalSpace N :=
    TopologicalSpace.induced (Multiplicative.toAdd : N → E k) (inferInstance : TopologicalSpace (E k))
  let _ : TopologicalSpace N := topN
  let e : E k ≃ₜ N :=
    { toEquiv := Multiplicative.ofAdd
      continuous_toFun := continuous_induced_rng.mpr (show Continuous (fun a : E k ↦ a) from continuous_id)
      continuous_invFun := continuous_induced_dom }
  let chartN : ChartedSpace (E k) N :=
    { atlas := {e.symm.toOpenPartialHomeomorph}
      chartAt := fun _ ↦ e.symm.toOpenPartialHomeomorph
      mem_chart_source := fun _ ↦ Set.mem_univ _
      chart_mem_atlas := fun _ ↦ Set.mem_singleton _ }
  let _ : ChartedSpace (E k) N := chartN
  have hT2N : T2Space N := T2Space.of_injective_continuous e.symm.injective e.symm.continuous
  have hSCN : SecondCountableTopology N := e.symm.isInducing.secondCountableTopology
  have hgrpN : HasGroupoid N (contDiffGroupoid ∞ 𝓘(ℝ, E k)) :=
    ⟨fun h₁ h₂ ↦ by
      rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂]
      have htr : e.symm.toOpenPartialHomeomorph.symm.trans e.symm.toOpenPartialHomeomorph =
          OpenPartialHomeomorph.refl (E k) := by
        ext z <;> simp
      rw [htr]
      exact StructureGroupoid.id_mem _⟩
  have he_sm : ContMDiff 𝓘(ℝ, E k) 𝓘(ℝ, E k) ∞ e := by
    intro a
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hfun : (extChartAt 𝓘(ℝ, E k) (e a) ∘ e ∘ (extChartAt 𝓘(ℝ, E k) a).symm) = id := by
      funext z
      change e.symm (e z) = z
      exact e.symm_apply_apply z
    rw [hfun]
    exact contDiffWithinAt_id
  have hes_sm : ContMDiff 𝓘(ℝ, E k) 𝓘(ℝ, E k) ∞ e.symm := by
    intro g
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hfun : (extChartAt 𝓘(ℝ, E k) (e.symm g) ∘ e.symm ∘ (extChartAt 𝓘(ℝ, E k) g).symm) = id := by
      funext z
      change e.symm (e z) = z
      exact e.symm_apply_apply z
    rw [hfun]
    exact contDiffWithinAt_id
  have hLieN : LieGroup 𝓘(ℝ, E k) ∞ N :=
    { compatible := hgrpN.compatible
      contMDiff_mul := by
        have hmul_eq : (fun p : N × N ↦ p.1 * p.2) = fun p : N × N ↦ e (e.symm p.1 + e.symm p.2) :=
          funext fun _ ↦ rfl
        rw [hmul_eq]
        have h1 : ContMDiff (𝓘(ℝ, E k).prod 𝓘(ℝ, E k)) 𝓘(ℝ, E k) ∞
            (fun p : N × N ↦ e.symm p.1) := hes_sm.comp contMDiff_fst
        have h2 : ContMDiff (𝓘(ℝ, E k).prod 𝓘(ℝ, E k)) 𝓘(ℝ, E k) ∞
            (fun p : N × N ↦ e.symm p.2) := hes_sm.comp contMDiff_snd
        have hadd : ContMDiff (𝓘(ℝ, E k).prod 𝓘(ℝ, E k)) 𝓘(ℝ, E k) ∞
            (fun p : N × N ↦ e.symm p.1 + e.symm p.2) := h1.add h2
        exact he_sm.comp hadd
      contMDiff_inv := by
        have hinv_eq : (fun g : N ↦ g⁻¹) = fun g : N ↦ e (-(e.symm g)) := funext fun _ ↦ rfl
        rw [hinv_eq]
        exact he_sm.comp hes_sm.neg }
  have hSCN_sc : SimplyConnectedSpace N := by
    rw [simply_connected_iff_paths_homotopic]
    refine ⟨⟨⟨1⟩, fun x y ↦ ?_⟩, fun x y ↦ ⟨fun p q ↦ ?_⟩⟩
    · refine ⟨{ toFun := fun t ↦ e ((1 - (t : ℝ)) • e.symm x + (t : ℝ) • e.symm y)
                continuous_toFun := e.continuous.comp
                  (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
                    (continuous_subtype_val.smul continuous_const))
                source' := by simp
                target' := by simp }⟩
    · refine Quotient.inductionOn₂ p q fun p₀ q₀ ↦ ?_
      apply Quotient.sound
      exact ⟨{ toFun := fun st ↦
                  e ((1 - (st.1 : ℝ)) • e.symm (p₀ st.2) + (st.1 : ℝ) • e.symm (q₀ st.2))
               continuous_toFun := e.continuous.comp
                  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                    (e.symm.continuous.comp (p₀.continuous.comp continuous_snd))).add
                    ((continuous_subtype_val.comp continuous_fst).smul
                      (e.symm.continuous.comp (q₀.continuous.comp continuous_snd))))
               map_zero_left := fun t ↦ by simp
               map_one_left := fun t ↦ by simp
               prop' := fun s t ht ↦ by
                 rcases ht with rfl | rfl
                 · simp [p₀.source, q₀.source, ← add_smul]
                 · simp [p₀.target, q₀.target, ← add_smul] }⟩
  have hnil : (⊤ : Subgroup N).lowerCentralSeries k = ⊥ :=
    lowerCentralSeries_eq_bot_of_comm (by omega)
  let actN : MulAction N M :=
    { smul := fun g x ↦ ρ (Multiplicative.toAdd g) x
      one_smul := fun x ↦ rho_zero htransl x
      mul_smul := fun g h x ↦ rho_add htransl (Multiplicative.toAdd g) (Multiplicative.toAdd h) x }
  let _ : MulAction N M := actN
  refine ⟨k, N, inferInstance, topN, chartN, hT2N, hSCN, hLieN, hSCN_sc, hnil, actN, ?_, ?_, ?_⟩
  · refine ⟨?_, fun x y ↦ ?_⟩
    · obtain ⟨τ, hτ_sm, hρ_eq⟩ := htransl
      have hfun : (fun gx : N × M ↦ gx.1 • gx.2) =
          fun gx : N × M ↦ τ (Multiplicative.ofAdd (e.symm gx.1)) • gx.2 := by
        funext gx
        exact hρ_eq (Multiplicative.toAdd gx.1) gx.2
      rw [hfun]
      exact htrans.1.comp ((hτ_sm.comp (hes_sm.comp contMDiff_fst)).prodMk contMDiff_snd)
    · obtain ⟨a, ha⟩ := hρ_trans x y
      exact ⟨Multiplicative.ofAdd a, ha⟩
  · refine ⟨MonoidHom.id N, ?_, fun a x ↦ rfl⟩
    exact he_sm
  · rcases hρ_disc with ⟨x₀, hdisc⟩
    refine ⟨x₀, ?_⟩
    let φstab : {g : N // g • x₀ = x₀} → {a : E k // ρ a x₀ = x₀} :=
      fun g ↦ ⟨e.symm g.1, g.2⟩
    have hφ_cont : Continuous φstab :=
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
    have hφ_inj : Function.Injective φstab := fun g₁ g₂ h ↦
      Subtype.ext (e.symm.injective (congrArg Subtype.val h))
    rw [discreteTopology_iff_isOpen_singleton]
    intro g
    have hsing_open : IsOpen ({φstab g} : Set {a : E k // ρ a x₀ = x₀}) :=
      isOpen_discrete _
    have hpre : φstab ⁻¹' {φstab g} = {g} := by
      ext h
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun heq ↦ hφ_inj heq, fun heq ↦ congrArg φstab heq⟩
    rw [← hpre]
    exact hsing_open.preimage hφ_cont

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2007_00438_R1.H1 := by
  intro h1 h2 h3 k d n hk hd hn G _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ _ _ μ ρ
    hμ hinv htrans htransl hgh
  -- Discharge A: already simply connected <=k-step nilpotent Lie group with discrete stabilizer
  by_cases hsc_nil : SimplyConnectedSpace G ∧ (⊤ : Subgroup G).lowerCentralSeries k = ⊥ ∧
      ∃ x : M, DiscreteTopology {g : G // g • x = x}
  · rcases hsc_nil with ⟨hsc, hnil, hdisc⟩
    exact ⟨d, G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hsc, hnil, inferInstance, htrans, htransl, hdisc⟩
  -- Discharge B: full-rank transitive torus action (rho transitive with discrete stabilizer)
  by_cases htorus : (∀ x y : M, ∃ a : E k, ρ a x = y) ∧
      ∃ x : M, DiscreteTopology {a : E k // ρ a x = x}
  · exact nilmanifold_of_transitive_rho_discrete_stab hk htrans htransl htorus.1 htorus.2
  -- Prove all unconditional measure-theoretic and dynamical rigidity properties
  have hsupp : ∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U :=
    full_support_mu μ hμ hinv htrans
  have hatom : ∀ x : M, μ {x} = 0 :=
    singleton_measure_zero μ hn hμ hinv htrans
  have herg : ∀ A : Set M, MeasurableSet A → (∀ a : E k, ρ a ⁻¹' A = A) → μ A = 0 ∨ μ Aᶜ = 0 :=
    rho_ergodic μ hμ hinv hsupp htrans htransl hgh
  have hue : ∀ ν : Measure M, IsProbabilityMeasure ν →
      (∀ a : E k, MeasurePreserving (ρ a) ν ν) → ν = μ :=
    rho_uniquely_ergodic μ hμ hinv hsupp htrans htransl hgh herg
  have hnofix : ∀ x : M, ∃ a : E k, ρ a x ≠ x :=
    rho_no_fixed_points μ hatom htrans htransl hue
  have hdense : ∀ᵐ x ∂μ, Dense (Set.range fun a : E k ↦ ρ a x) :=
    ae_dense_orbits μ hsupp htrans htransl herg
  -- Orthogonal 3-way algebraic Levi-Malcev split
  by_cases hnil : Group.IsNilpotent G
  · exact h1 k d n hk hd hn G M μ ρ hnil hsc_nil htorus hμ hinv hsupp hatom htrans htransl
      hgh herg hue hnofix hdense
  · by_cases hsolv : Group.IsSolvable G
    · exact h2 k d n hk hd hn G M μ ρ hsolv hnil htorus hμ hinv hsupp hatom htrans htransl
        hgh herg hue hnofix hdense
    · exact h3 k d n hk hd hn G M μ ρ hsolv htorus hμ hinv hsupp hatom htrans htransl
        hgh herg hue hnofix hdense

end OMA.R_arxiv_2007_00438_R1_H1_R1
