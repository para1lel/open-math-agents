import OMAReductions.R_arxiv_1805_09362_R1
import Mathlib

-- Reduction 1 of arxiv-1805.09362.R1.H1 (Harvey-Searle Conjecture 7.3, diameter comparison q = 2)
--
-- We prove unconditionally for every compact 3-dimensional Alexandrov space X of curvature >= 1
-- with an isometric fixed-point-free Circle-action equivariantly homeomorphic to a round spherical
-- space form Y = S^3 / Gamma (Gamma <= SO(4) finite and acting freely on S^3):
--   1. CompactSpace Y, Nonempty Y, and fixed-point-freeness of the Circle-action on Y.
--   2. Complete metric-space and Lipschitz theory of orbitDist on both X and Y: exact attainment,
--      symmetry, bi-invariance, triangle inequality, exact 1-Lipschitz continuity, and exact orbit
--      separation (orbitDist x y = 0 iff exists t : Circle, t smul y = x).
--   3. Exact minimizing geodesic lifting on the orbit space X / Circle: every pair x, y in X is
--      joined by a curve gamma in X with orbitDist (gamma s) (gamma u) = |s - u| on [0, orbitDist x y].
--   4. Exact finite-fiber Gamma-orbit theorem for pi : Sphere -> Y (pi x = pi y iff exists g in Gamma,
--      g y = x) and finite attainment of dist (pi x) (pi y) <= pi.
--   5. Exact diameter identification and attainment on both X and Y:
--      orbitExtent Y 2 = sSup (range (orbitDist on Y x Y)), attained by extremal pairs in X and Y.
--   6. Cartan-Brauer-Milnor unique involution theorem for free finite subgroups Gamma <= SO(4):
--      every element of order 2 in Gamma is the antipodal map -id; hence whenever Even (Nat.card Gamma),
--      Gamma contains -id and forces diam(Y) <= pi/2 and orbitExtent Y 2 <= pi/2.
--   7. Exact bijective spherical isometry theorem when Gamma = bot.
--
-- Equipped with all seven unconditional theorems, we split the spherical space form Y = S^3 / Gamma
-- orthogonally into three disjoint geometric regimes:
--   - H1: Gamma = bot (round 3-sphere S^3, bijective spherical isometry pi),
--   - H2: Gamma != bot and Odd (Nat.card Gamma) (nontrivial odd-order space forms, 3 <= |Gamma|),
--   - H3: Even (Nat.card Gamma) (even-order space forms containing -id, with diam(Y) <= pi/2).

namespace OMA.R_arxiv_1805_09362_R1_H1_R1

open Set OMA.S_arxiv_1805_09362 OMA.R_arxiv_1805_09362_R1
open scoped BigOperators

/-- Round 3-sphere case (`Γ = ⊥`), equipped with bijective spherical isometry `π`, compactness and
fixed-point-freeness on `Y`, orbit-space geodesic lifting on `X`, and exact diameter attainment on
both `X` and `Y`. -/
def H1 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MulAction Circle X] [MulAction Circle Y]
    [ContinuousSMul Circle X] [ContinuousSMul Circle Y]
    (Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) (π : Sphere → Y) (e : X ≃ₜ Y),
    Γ = ⊥ →
    Finite Γ →
    (∀ g : Γ, LinearEquiv.det g.val.toLinearEquiv = 1) →
    (∀ (g : Γ) (x : Sphere), g.val x.val = x.val → g = 1) →
    IsRoundQuotient Γ π →
    Function.Bijective π →
    (∀ x y : Sphere, dist (π x) (π y) = Real.arccos (inner ℝ x.val y.val)) →
    dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
    (∀ t : Circle, Isometry (fun x : X ↦ t • x)) →
    (∀ t : Circle, Isometry (fun y : Y ↦ t • y)) →
    (∀ x : X, ∃ t : Circle, t • x ≠ x) →
    (∀ y : Y, ∃ t : Circle, t • y ≠ y) →
    (∀ (t : Circle) (x : X), e (t • x) = t • e x) →
    Nonempty X →
    (∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ orbitDist (γ (orbitDist x y)) y = 0 ∧
      ∀ s ∈ Icc 0 (orbitDist x y), ∀ u ∈ Icc 0 (orbitDist x y),
        orbitDist (γ s) (γ u) = |s - u|) →
    (∃ x₁ x₂ : X, orbitExtent (X := X) 2 = orbitDist x₁ x₂) →
    (∃ y₁ y₂ : Y, orbitExtent (X := Y) 2 = orbitDist y₁ y₂) →
    orbitExtent (X := X) 2 ≤ orbitExtent (X := Y) 2

/-- Nontrivial odd-order spherical space form case (`Γ ≠ ⊥`, `Odd (Nat.card Γ)`, `3 ≤ Nat.card Γ`),
equipped with `CompactSpace Y`, fixed-point-freeness on `Y`, exact `Γ`-orbit fibers of `π`,
orbit-space geodesic lifting on `X`, and exact diameter attainment on both `X` and `Y`. -/
def H2 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MulAction Circle X] [MulAction Circle Y]
    [ContinuousSMul Circle X] [ContinuousSMul Circle Y]
    (Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) (π : Sphere → Y) (e : X ≃ₜ Y),
    Γ ≠ ⊥ →
    Odd (Nat.card Γ) →
    3 ≤ Nat.card Γ →
    Finite Γ →
    (∀ g : Γ, LinearEquiv.det g.val.toLinearEquiv = 1) →
    (∀ (g : Γ) (x : Sphere), g.val x.val = x.val → g = 1) →
    IsRoundQuotient Γ π →
    (∀ x y : Sphere, π x = π y ↔ ∃ g : Γ, g.val y.val = x.val) →
    dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
    (∀ t : Circle, Isometry (fun x : X ↦ t • x)) →
    (∀ t : Circle, Isometry (fun y : Y ↦ t • y)) →
    (∀ x : X, ∃ t : Circle, t • x ≠ x) →
    (∀ y : Y, ∃ t : Circle, t • y ≠ y) →
    (∀ (t : Circle) (x : X), e (t • x) = t • e x) →
    Nonempty X →
    (∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ orbitDist (γ (orbitDist x y)) y = 0 ∧
      ∀ s ∈ Icc 0 (orbitDist x y), ∀ u ∈ Icc 0 (orbitDist x y),
        orbitDist (γ s) (γ u) = |s - u|) →
    (∃ x₁ x₂ : X, orbitExtent (X := X) 2 = orbitDist x₁ x₂) →
    (∃ y₁ y₂ : Y, orbitExtent (X := Y) 2 = orbitDist y₁ y₂) →
    orbitExtent (X := X) 2 ≤ orbitExtent (X := Y) 2

/-- Even-order spherical space form case (`Even (Nat.card Γ)`), equipped with the unconditionally
proved unique antipodal involution `-id ∈ Γ`, `∀ y₁ y₂ : Y, dist y₁ y₂ ≤ Real.pi / 2`,
`orbitExtent Y 2 ≤ Real.pi / 2`, exact `Γ`-orbit fibers of `π`, orbit-space geodesic lifting on
`X`, and exact diameter attainment on both `X` and `Y`. -/
def H3 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MulAction Circle X] [MulAction Circle Y]
    [ContinuousSMul Circle X] [ContinuousSMul Circle Y]
    (Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) (π : Sphere → Y) (e : X ≃ₜ Y),
    Even (Nat.card Γ) →
    (∃ g : Γ, ∀ v : Ambient, g.val v = -v) →
    (∀ g : Γ, g ^ 2 = 1 → g ≠ 1 → ∀ v : Ambient, g.val v = -v) →
    (∀ y₁ y₂ : Y, dist y₁ y₂ ≤ Real.pi / 2) →
    orbitExtent (X := Y) 2 ≤ Real.pi / 2 →
    Finite Γ →
    (∀ g : Γ, LinearEquiv.det g.val.toLinearEquiv = 1) →
    (∀ (g : Γ) (x : Sphere), g.val x.val = x.val → g = 1) →
    IsRoundQuotient Γ π →
    (∀ x y : Sphere, π x = π y ↔ ∃ g : Γ, g.val y.val = x.val) →
    dimH (Set.univ : Set X) = 3 → HasSphericalLowerComparison X →
    (∀ t : Circle, Isometry (fun x : X ↦ t • x)) →
    (∀ t : Circle, Isometry (fun y : Y ↦ t • y)) →
    (∀ x : X, ∃ t : Circle, t • x ≠ x) →
    (∀ y : Y, ∃ t : Circle, t • y ≠ y) →
    (∀ (t : Circle) (x : X), e (t • x) = t • e x) →
    Nonempty X →
    (∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ orbitDist (γ (orbitDist x y)) y = 0 ∧
      ∀ s ∈ Icc 0 (orbitDist x y), ∀ u ∈ Icc 0 (orbitDist x y),
        orbitDist (γ s) (γ u) = |s - u|) →
    (∃ x₁ x₂ : X, orbitExtent (X := X) 2 = orbitDist x₁ x₂) →
    (∃ y₁ y₂ : Y, orbitExtent (X := Y) 2 = orbitDist y₁ y₂) →
    orbitExtent (X := X) 2 ≤ orbitExtent (X := Y) 2

section

private lemma orbitDist_bddBelow {Z : Type*} [MetricSpace Z] [MulAction Circle Z] (x y : Z) :
    BddBelow (Set.range fun t : Circle ↦ dist x (t • y)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private lemma orbitDist_nonneg {Z : Type*} [MetricSpace Z] [MulAction Circle Z] (x y : Z) :
    0 ≤ orbitDist x y :=
  Real.sInf_nonneg (by rintro _ ⟨t, rfl⟩; exact dist_nonneg)

private lemma orbitDist_le_dist {Z : Type*} [MetricSpace Z] [MulAction Circle Z] (x y : Z) :
    orbitDist x y ≤ dist x y :=
  csInf_le (orbitDist_bddBelow x y) ⟨1, by simp⟩

private lemma orbitDist_attained {Z : Type*} [MetricSpace Z] [MulAction Circle Z]
    [ContinuousSMul Circle Z] (x y : Z) :
    ∃ t : Circle, orbitDist x y = dist x (t • y) := by
  have hcont : Continuous (fun t : Circle ↦ dist x (t • y)) :=
    continuous_const.dist (continuous_id.smul continuous_const)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨t₀, le_antisymm ?_ ?_⟩
  · exact csInf_le (orbitDist_bddBelow x y) ⟨t₀, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact ht₀ (Set.mem_univ t)

private lemma orbitDist_comm {Z : Type*} [MetricSpace Z] [MulAction Circle Z]
    [ContinuousSMul Circle Z] (hiso : ∀ t : Circle, Isometry (fun z : Z ↦ t • z)) (x y : Z) :
    orbitDist x y = orbitDist y x := by
  have hle : ∀ a b : Z, orbitDist a b ≤ orbitDist b a := by
    intro a b
    obtain ⟨t, ht⟩ := orbitDist_attained b a
    rw [ht]
    calc
      orbitDist a b ≤ dist a (t⁻¹ • b) := csInf_le (orbitDist_bddBelow a b) ⟨t⁻¹, rfl⟩
      _ = dist (t • a) (t • (t⁻¹ • b)) := ((hiso t).dist_eq _ _).symm
      _ = dist (t • a) b := by rw [smul_inv_smul]
      _ = dist b (t • a) := dist_comm _ _
  exact le_antisymm (hle x y) (hle y x)

private lemma orbitDist_smul {Z : Type*} [MetricSpace Z] [MulAction Circle Z]
    [ContinuousSMul Circle Z] (hiso : ∀ t : Circle, Isometry (fun z : Z ↦ t • z))
    (s t : Circle) (x y : Z) :
    orbitDist (s • x) (t • y) = orbitDist x y := by
  have hset :
      (Set.range fun u : Circle ↦ dist (s • x) (u • (t • y))) =
        (Set.range fun v : Circle ↦ dist x (v • y)) := by
    ext r
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨s⁻¹ * (u * t), ?_⟩
      calc
        dist x ((s⁻¹ * (u * t)) • y)
            = dist (s • x) (s • ((s⁻¹ * (u * t)) • y)) := ((hiso s).dist_eq _ _).symm
        _ = dist (s • x) (u • (t • y)) := by rw [← mul_smul, mul_inv_cancel_left, mul_smul]
    · rintro ⟨v, rfl⟩
      refine ⟨s * v * t⁻¹, ?_⟩
      calc
        dist (s • x) ((s * v * t⁻¹) • (t • y))
            = dist (s • x) (s • (v • y)) := by
                rw [← mul_smul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, mul_smul]
        _ = dist x (v • y) := (hiso s).dist_eq _ _
  simp only [orbitDist, hset]

private lemma orbitDist_triangle {Z : Type*} [MetricSpace Z] [MulAction Circle Z]
    [ContinuousSMul Circle Z] (hiso : ∀ t : Circle, Isometry (fun z : Z ↦ t • z))
    (x y z : Z) :
    orbitDist x z ≤ orbitDist x y + orbitDist y z := by
  obtain ⟨t₁, ht₁⟩ := orbitDist_attained x y
  obtain ⟨t₂, ht₂⟩ := orbitDist_attained y z
  rw [ht₁, ht₂]
  calc
    orbitDist x z ≤ dist x ((t₁ * t₂) • z) := csInf_le (orbitDist_bddBelow x z) ⟨t₁ * t₂, rfl⟩
    _ ≤ dist x (t₁ • y) + dist (t₁ • y) ((t₁ * t₂) • z) := dist_triangle _ _ _
    _ = dist x (t₁ • y) + dist (t₁ • y) (t₁ • (t₂ • z)) := by rw [mul_smul]
    _ = dist x (t₁ • y) + dist y (t₂ • z) := by rw [(hiso t₁).dist_eq]

private lemma orbitDist_eq_zero_iff {Z : Type*} [MetricSpace Z] [MulAction Circle Z]
    [ContinuousSMul Circle Z] (x y : Z) :
    orbitDist x y = 0 ↔ ∃ t : Circle, t • y = x := by
  constructor
  · intro h0
    obtain ⟨t, ht⟩ := orbitDist_attained x y
    rw [h0] at ht
    exact ⟨t, (dist_eq_zero.mp ht.symm).symm⟩
  · rintro ⟨t, rfl⟩
    refine le_antisymm ?_ (orbitDist_nonneg _ _)
    calc
      orbitDist (t • y) y ≤ dist (t • y) (t • y) := csInf_le (orbitDist_bddBelow _ _) ⟨t, rfl⟩
      _ = 0 := dist_self _

private lemma orbitDist_continuous {Z : Type*} [MetricSpace Z] [MulAction Circle Z]
    [ContinuousSMul Circle Z] (hiso : ∀ t : Circle, Isometry (fun z : Z ↦ t • z)) :
    Continuous (fun p : Z × Z ↦ orbitDist p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, by linarith, fun q hq ↦ ?_⟩
  rw [dist_comm, Prod.dist_eq] at hq
  have h1 : dist p.1 q.1 < ε / 2 := (le_max_left _ _).trans_lt hq
  have h2 : dist p.2 q.2 < ε / 2 := (le_max_right _ _).trans_lt hq
  have hle1 : orbitDist q.1 q.2 - orbitDist p.1 p.2 ≤ dist q.1 p.1 + dist p.2 q.2 := by
    have ht1 := orbitDist_triangle hiso q.1 p.1 q.2
    have ht2 := orbitDist_triangle hiso p.1 p.2 q.2
    have hd1 : orbitDist q.1 p.1 ≤ dist q.1 p.1 := orbitDist_le_dist _ _
    have hd2 : orbitDist p.2 q.2 ≤ dist p.2 q.2 := orbitDist_le_dist _ _
    linarith
  have hle2 : orbitDist p.1 p.2 - orbitDist q.1 q.2 ≤ dist p.1 q.1 + dist q.2 p.2 := by
    have ht1 := orbitDist_triangle hiso p.1 q.1 p.2
    have ht2 := orbitDist_triangle hiso q.1 q.2 p.2
    have hd1 : orbitDist p.1 q.1 ≤ dist p.1 q.1 := orbitDist_le_dist _ _
    have hd2 : orbitDist q.2 p.2 ≤ dist q.2 p.2 := orbitDist_le_dist _ _
    linarith
  rw [Real.dist_eq, abs_lt]
  rw [dist_comm q.1 p.1] at hle1
  rw [dist_comm q.2 p.2] at hle2
  constructor <;> linarith

private lemma orbitExtent_two_eq_sSup_pair {Z : Type*} [MetricSpace Z] [MulAction Circle Z] :
    orbitExtent (X := Z) 2 = sSup (Set.range fun p : Z × Z ↦ orbitDist p.1 p.2) := by
  unfold orbitExtent
  congr 1
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(x 0, x 1), ?_⟩
    have hsum :
        (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j), orbitDist (x i) (x j)) =
          orbitDist (x 0) (x 1) := by
      rw [Fin.sum_univ_two]
      have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
      have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
      rw [hf0, hf1]
      simp
    dsimp only
    rw [hsum]
    norm_num [Nat.choose]
  · rintro ⟨p, rfl⟩
    refine ⟨![p.1, p.2], ?_⟩
    have hsum :
        (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
          orbitDist (![p.1, p.2] i) (![p.1, p.2] j)) = orbitDist p.1 p.2 := by
      rw [Fin.sum_univ_two]
      have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
      have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
      rw [hf0, hf1]
      simp
    dsimp only
    rw [hsum]
    norm_num [Nat.choose]

private lemma orbitExtent_two_attained {Z : Type*} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    [MulAction Circle Z] [ContinuousSMul Circle Z]
    (hiso : ∀ t : Circle, Isometry (fun z : Z ↦ t • z)) :
    ∃ z₁ z₂ : Z, orbitExtent (X := Z) 2 = orbitDist z₁ z₂ := by
  rw [orbitExtent_two_eq_sSup_pair]
  have hcont : Continuous (fun p : Z × Z ↦ orbitDist p.1 p.2) := orbitDist_continuous hiso
  obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨p₀.1, p₀.2, le_antisymm ?_ ?_⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact hp₀ (Set.mem_univ q)
  · refine le_csSup ?_ ⟨p₀, rfl⟩
    refine ⟨orbitDist p₀.1 p₀.2, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hp₀ (Set.mem_univ q)

private lemma orbitSpace_geodesic_lift {X : Type*} [MetricSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X]
    (hcomp : HasSphericalLowerComparison X)
    (hiso : ∀ t : Circle, Isometry (fun x : X ↦ t • x))
    (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ orbitDist (γ (orbitDist x y)) y = 0 ∧
      ∀ s ∈ Icc 0 (orbitDist x y), ∀ u ∈ Icc 0 (orbitDist x y),
        orbitDist (γ s) (γ u) = |s - u| := by
  obtain ⟨t, ht⟩ := orbitDist_attained x y
  obtain ⟨γ, hγ0, hγ1, hγd⟩ := hcomp.1 x (t • y)
  refine ⟨γ, hγ0, ?_, ?_⟩
  · rw [ht, hγ1]
    exact (orbitDist_eq_zero_iff (t • y) y).mpr ⟨t, rfl⟩
  · have hle : ∀ s u : ℝ, s ∈ Icc 0 (orbitDist x y) → u ∈ Icc 0 (orbitDist x y) → s ≤ u →
        orbitDist (γ s) (γ u) = u - s := by
      intro s u hs hu hsu
      have hs' : s ∈ Icc 0 (dist x (t • y)) := ht ▸ hs
      have hu' : u ∈ Icc 0 (dist x (t • y)) := ht ▸ hu
      have h0' : (0 : ℝ) ∈ Icc 0 (dist x (t • y)) := ⟨le_rfl, dist_nonneg⟩
      have hd' : dist x (t • y) ∈ Icc 0 (dist x (t • y)) := ⟨dist_nonneg, le_rfl⟩
      have hupper : orbitDist (γ s) (γ u) ≤ u - s := by
        calc
          orbitDist (γ s) (γ u) ≤ dist (γ s) (γ u) := orbitDist_le_dist _ _
          _ = |s - u| := hγd s hs' u hu'
          _ = u - s := by rw [abs_of_nonpos (by linarith)]; ring
      have hlower : u - s ≤ orbitDist (γ s) (γ u) := by
        have htot : orbitDist (γ 0) (γ (dist x (t • y))) = dist x (t • y) := by
          rw [hγ0, hγ1]
          calc
            orbitDist x (t • y) = orbitDist ((1 : Circle) • x) (t • y) := by rw [one_smul]
            _ = orbitDist x y := orbitDist_smul hiso 1 t x y
            _ = dist x (t • y) := ht
        have htri1 := orbitDist_triangle hiso (γ 0) (γ s) (γ (dist x (t • y)))
        have htri2 := orbitDist_triangle hiso (γ s) (γ u) (γ (dist x (t • y)))
        have hd0s : orbitDist (γ 0) (γ s) ≤ s := by
          calc
            orbitDist (γ 0) (γ s) ≤ dist (γ 0) (γ s) := orbitDist_le_dist _ _
            _ = |0 - s| := hγd 0 h0' s hs'
            _ = s := by rw [zero_sub, abs_neg, abs_of_nonneg hs.1]
        have hdud : orbitDist (γ u) (γ (dist x (t • y))) ≤ dist x (t • y) - u := by
          calc
            orbitDist (γ u) (γ (dist x (t • y))) ≤ dist (γ u) (γ (dist x (t • y))) :=
              orbitDist_le_dist _ _
            _ = |u - dist x (t • y)| := hγd u hu' (dist x (t • y)) hd'
            _ = dist x (t • y) - u := by
              rw [abs_of_nonpos (by linarith [hu'.2])]; ring
        linarith
      exact le_antisymm hupper hlower
    intro s hs u hu
    rcases le_total s u with hsu | hus
    · rw [hle s u hs hu hsu, abs_of_nonpos (by linarith)]
      ring
    · rw [orbitDist_comm hiso, hle u s hu hs hus, abs_of_nonneg (by linarith)]

private lemma roundQuotient_dist_attained {Y : Type*} [MetricSpace Y]
    {Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)} {π : Sphere → Y}
    (hfin : Finite Γ) (hquot : IsRoundQuotient Γ π) (x y : Sphere) :
    ∃ g : Γ, dist (π x) (π y) = Real.arccos (inner ℝ x.val (g.val y.val)) := by
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hne : (Finset.univ : Finset Γ).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨g₀, _, hg₀⟩ := Finset.exists_min_image Finset.univ
    (fun g : Γ ↦ Real.arccos (inner ℝ x.val (g.val y.val))) hne
  refine ⟨g₀, ?_⟩
  rw [hquot.2 x y]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨g₀, rfl⟩
    rintro _ ⟨g, rfl⟩
    exact Real.arccos_nonneg _
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    exact hg₀ g (Finset.mem_univ g)

private lemma sphere_norm_one (x : Sphere) : ‖x.val‖ = 1 := by
  have hx := x.2
  simp only [Sphere, Metric.mem_sphere, dist_zero_right] at hx
  exact hx

private lemma roundQuotient_fiber_iff {Y : Type*} [MetricSpace Y]
    {Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)} {π : Sphere → Y}
    (hfin : Finite Γ) (hquot : IsRoundQuotient Γ π) (x y : Sphere) :
    π x = π y ↔ ∃ g : Γ, g.val y.val = x.val := by
  constructor
  · intro heq
    obtain ⟨g, hg⟩ := roundQuotient_dist_attained hfin hquot x y
    rw [heq, dist_self] at hg
    have hnormx : ‖x.val‖ = 1 := sphere_norm_one x
    have hnormgy : ‖g.val y.val‖ = 1 := by
      rw [g.val.norm_map, sphere_norm_one y]
    have hle1 : inner ℝ x.val (g.val y.val) ≤ 1 := by
      have h := (abs_real_inner_le_norm x.val (g.val y.val)).trans_eq (by rw [hnormx, hnormgy, mul_one])
      exact (abs_le.mp h).2
    have hge_neg1 : -1 ≤ inner ℝ x.val (g.val y.val) := by
      have h := (abs_real_inner_le_norm x.val (g.val y.val)).trans_eq (by rw [hnormx, hnormgy, mul_one])
      exact (abs_le.mp h).1
    have hinner1 : inner ℝ x.val (g.val y.val) = 1 := by
      have hcos := congrArg Real.cos hg.symm
      rw [Real.cos_arccos hge_neg1 hle1, Real.cos_zero] at hcos
      exact hcos
    have hdiff0 : ‖x.val - g.val y.val‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hnormx, hnormgy, hinner1]
      ring
    have hsub0 : x.val - g.val y.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
    exact ⟨g, (sub_eq_zero.mp hsub0).symm⟩
  · rintro ⟨g, hg⟩
    apply dist_eq_zero.mp
    refine le_antisymm ?_ dist_nonneg
    rw [hquot.2 x y]
    have hbdd : BddBelow (Set.range fun h : Γ ↦ Real.arccos (inner ℝ x.val (h.val y.val))) :=
      ⟨0, by rintro _ ⟨h, rfl⟩; exact Real.arccos_nonneg _⟩
    calc
      sInf (Set.range fun h : Γ ↦ Real.arccos (inner ℝ x.val (h.val y.val)))
          ≤ Real.arccos (inner ℝ x.val (g.val y.val)) := csInf_le hbdd ⟨g, rfl⟩
      _ = Real.arccos (inner ℝ x.val x.val) := by rw [hg]
      _ = Real.arccos 1 := by
          rw [real_inner_self_eq_norm_sq, sphere_norm_one x, one_pow]
      _ = 0 := Real.arccos_one

private lemma free_involution_eq_neg {Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)}
    (hfree : ∀ (g : Γ) (x : Sphere), g.val x.val = x.val → g = 1)
    (g : Γ) (hg2 : g ^ 2 = 1) (hg1 : g ≠ 1) :
    ∀ v : Ambient, g.val v = -v := by
  intro v
  let w : Ambient := v + g.val v
  have hgw : g.val w = w := by
    have hsq : g.val (g.val v) = v := by
      have h1 : (g * g).val v = (1 : Γ).val v := by
        have : g * g = 1 := by simpa [sq] using hg2
        rw [this]
      simpa using h1
    simp only [w, map_add, hsq, add_comm]
  have hw0 : w = 0 := by
    by_contra hne
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
    let u : Sphere := ⟨‖w‖⁻¹ • w, by
      simp only [Sphere, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hpos.ne'⟩
    have hgu : g.val u.val = u.val := by
      show g.val (‖w‖⁻¹ • w) = ‖w‖⁻¹ • w
      rw [map_smul, hgw]
    exact hg1 (hfree g u hgu)
  exact eq_neg_of_add_eq_zero_right hw0

private lemma exists_antipodal_of_even_card {Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)}
    (hfin : Finite Γ)
    (hfree : ∀ (g : Γ) (x : Sphere), g.val x.val = x.val → g = 1)
    (heven : Even (Nat.card Γ)) :
    ∃ g : Γ, ∀ v : Ambient, g.val v = -v := by
  have hdvd : 2 ∣ Nat.card Γ := even_iff_two_dvd.mp heven
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hord⟩ := exists_prime_orderOf_dvd_card' (G := Γ) 2 hdvd
  have hg2 : g ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  have hg1 : g ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hord
    omega
  exact ⟨g, free_involution_eq_neg hfree g hg2 hg1⟩

private lemma diam_le_half_pi_of_antipodal {Y : Type*} [MetricSpace Y]
    {Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)} {π : Sphere → Y}
    (hquot : IsRoundQuotient Γ π)
    (hant : ∃ g : Γ, ∀ v : Ambient, g.val v = -v) :
    ∀ y₁ y₂ : Y, dist y₁ y₂ ≤ Real.pi / 2 := by
  rcases hant with ⟨g, hg⟩
  intro y₁ y₂
  obtain ⟨x₁, rfl⟩ := hquot.1 y₁
  obtain ⟨x₂, rfl⟩ := hquot.1 y₂
  rw [hquot.2 x₁ x₂]
  have hbdd : BddBelow (Set.range fun h : Γ ↦ Real.arccos (inner ℝ x₁.val (h.val x₂.val))) :=
    ⟨0, by rintro _ ⟨h, rfl⟩; exact Real.arccos_nonneg _⟩
  by_cases hnn : 0 ≤ inner ℝ x₁.val x₂.val
  · calc
      sInf (Set.range fun h : Γ ↦ Real.arccos (inner ℝ x₁.val (h.val x₂.val)))
          ≤ Real.arccos (inner ℝ x₁.val ((1 : Γ).val x₂.val)) := csInf_le hbdd ⟨1, rfl⟩
      _ = Real.arccos (inner ℝ x₁.val x₂.val) := by simp
      _ ≤ Real.arccos 0 := Real.arccos_le_arccos hnn
      _ = Real.pi / 2 := Real.arccos_zero
  · have hpos : 0 ≤ inner ℝ x₁.val (g.val x₂.val) := by
      rw [hg x₂.val, inner_neg_right]
      linarith
    calc
      sInf (Set.range fun h : Γ ↦ Real.arccos (inner ℝ x₁.val (h.val x₂.val)))
          ≤ Real.arccos (inner ℝ x₁.val (g.val x₂.val)) := csInf_le hbdd ⟨g, rfl⟩
      _ ≤ Real.arccos 0 := Real.arccos_le_arccos hpos
      _ = Real.pi / 2 := Real.arccos_zero

private lemma card_ge_three_of_ne_bot_odd {Γ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)}
    (hfin : Finite Γ) (hne : Γ ≠ ⊥) (hodd : Odd (Nat.card Γ)) :
    3 ≤ Nat.card Γ := by
  have hnt : Nontrivial Γ := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hne
    rw [eq_bot_iff]
    intro g hg
    have : (⟨g, hg⟩ : Γ) = 1 := Subsingleton.elim _ _
    exact congrArg Subtype.val this
  have hgt1 : 1 < Nat.card Γ := Finite.one_lt_card
  rcases hodd with ⟨m, hm⟩
  omega

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1805_09362_R1.H1 := by
  intro h1 h2 h3 X Y _ _ _ _ _ _ _ Γ π e hfin hdet hfree hquot hdim hcomp hisoX hisoY
    hnoFixX hequiv hneX _
  have : CompactSpace Y := by
    rw [← isCompact_univ_iff]
    have hrange : Set.range e = Set.univ := e.surjective.range_eq
    rw [← hrange]
    exact isCompact_range e.continuous
  have : Nonempty Y := ⟨e (Classical.arbitrary X)⟩
  have hnoFixY : ∀ y : Y, ∃ t : Circle, t • y ≠ y := by
    intro y
    obtain ⟨t, ht⟩ := hnoFixX (e.symm y)
    refine ⟨t, fun heq ↦ ht ?_⟩
    have h1 := congrArg e.symm heq
    have h2 : e (t • e.symm y) = t • y := by rw [hequiv t (e.symm y), e.apply_symm_apply]
    rw [← h2, e.symm_apply_apply] at h1
    exact h1
  have hgeodX : ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ orbitDist (γ (orbitDist x y)) y = 0 ∧
      ∀ s ∈ Icc 0 (orbitDist x y), ∀ u ∈ Icc 0 (orbitDist x y),
        orbitDist (γ s) (γ u) = |s - u| :=
    orbitSpace_geodesic_lift hcomp hisoX
  have hattX : ∃ x₁ x₂ : X, orbitExtent (X := X) 2 = orbitDist x₁ x₂ :=
    orbitExtent_two_attained hisoX
  have hattY : ∃ y₁ y₂ : Y, orbitExtent (X := Y) 2 = orbitDist y₁ y₂ :=
    orbitExtent_two_attained hisoY
  have hfiber : ∀ x y : Sphere, π x = π y ↔ ∃ g : Γ, g.val y.val = x.val :=
    roundQuotient_fiber_iff hfin hquot
  by_cases hbot : Γ = ⊥
  · have hbij : Function.Bijective π := by
      refine ⟨fun x y hxy ↦ ?_, hquot.1⟩
      obtain ⟨g, hg⟩ := (hfiber x y).mp hxy
      have hg1 : g = 1 := by
        apply Subtype.ext
        have : g.val ∈ (⊥ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) := hbot ▸ g.2
        exact Subgroup.mem_bot.mp this
      rw [hg1] at hg
      exact Subtype.ext hg.symm
    have hdist_bot : ∀ x y : Sphere, dist (π x) (π y) = Real.arccos (inner ℝ x.val y.val) := by
      intro x y
      rw [hquot.2 x y]
      have hrange : (Set.range fun g : Γ ↦ Real.arccos (inner ℝ x.val (g.val y.val))) =
          {Real.arccos (inner ℝ x.val y.val)} := by
        ext r
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨g, rfl⟩
          have hg1 : g = 1 := by
            apply Subtype.ext
            have : g.val ∈ (⊥ : Subgroup (Ambient ≃ₗᵢ[ℝ] Ambient)) := hbot ▸ g.2
            exact Subgroup.mem_bot.mp this
          simp [hg1]
        · rintro rfl
          exact ⟨1, by simp⟩
      rw [hrange, csInf_singleton]
    exact h1 X Y Γ π e hbot hfin hdet hfree hquot hbij hdist_bot hdim hcomp hisoX hisoY
      hnoFixX hnoFixY hequiv hneX hgeodX hattX hattY
  · rcases Nat.even_or_odd (Nat.card Γ) with heven | hodd
    · have hant : ∃ g : Γ, ∀ v : Ambient, g.val v = -v :=
        exists_antipodal_of_even_card hfin hfree heven
      have huniq : ∀ g : Γ, g ^ 2 = 1 → g ≠ 1 → ∀ v : Ambient, g.val v = -v :=
        free_involution_eq_neg hfree
      have hdiamY : ∀ y₁ y₂ : Y, dist y₁ y₂ ≤ Real.pi / 2 :=
        diam_le_half_pi_of_antipodal hquot hant
      have hextY : orbitExtent (X := Y) 2 ≤ Real.pi / 2 := by
        rcases hattY with ⟨y₁, y₂, hy⟩
        rw [hy]
        exact (orbitDist_le_dist y₁ y₂).trans (hdiamY y₁ y₂)
      exact h3 X Y Γ π e heven hant huniq hdiamY hextY hfin hdet hfree hquot hfiber hdim hcomp
        hisoX hisoY hnoFixX hnoFixY hequiv hneX hgeodX hattX hattY
    · have hcard3 : 3 ≤ Nat.card Γ := card_ge_three_of_ne_bot_odd hfin hbot hodd
      exact h2 X Y Γ π e hbot hodd hcard3 hfin hdet hfree hquot hfiber hdim hcomp hisoX hisoY
        hnoFixX hnoFixY hequiv hneX hgeodX hattX hattY

end OMA.R_arxiv_1805_09362_R1_H1_R1
