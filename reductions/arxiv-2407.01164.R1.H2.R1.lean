import OMAReductions.R_arxiv_2407_01164_R1
import Mathlib

/-!
# Reduction 1 of `arxiv-2407.01164.R1.H2` (André-Paolini Conjecture 1.3 on Coxeter Groups)

`OMA.R_arxiv_2407_01164_R1.H2` asks whether every finitely torsion-generated group `G`
elementarily equivalent (in the first-order language of groups) to an infinite,
non-commutative, finitely generated Coxeter group `W` not isomorphic to `DihedralGroup 0`
is itself a Coxeter group.

We prove unconditionally:
1. **Tits Geometric Reflection Representation & Finite-Rank Extraction**:
   For every Coxeter system `cs : CoxeterSystem M W` on an arbitrary index type `B`, we build
   the Tits reflection representation `titsRep cs : W →* ((B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ))` via the
   bilinear form `b(i, j) = -cos(π / M i j)` (or `-1` if `M i j = 0`, `1` if `i = j`),
   proving `(r_i ∘ r_j)^(M i j) = id` by exact closed-form `Real.sin` induction.
   As corollaries we prove `s_j ∉ ⟨s_i : i ∈ I⟩` for `j ∉ I`, extract a **finite-rank**
   Coxeter system `(Fin n, M)` from `Group.FG W ∧ IsCoxeterGroup W`, and prove
   `M i j ≠ 2 → s_i * s_j ≠ s_j * s_i`.
2. **Block-Diagonal Products, Elementary-Abelian-2 Coxeter Groups, and Rank `≤ 2`**:
   We prove that Coxeter groups are closed under direct products (`isCoxeterGroup_prod`),
   that every finite group of exponent dividing `2` is a Coxeter group
   (`isCoxeterGroup_of_finite_exponent_two`), and that every rank-2 Coxeter group with
   finite off-diagonal entry is finite while `M 0 1 = 0` gives `DihedralGroup 0`.
3. **First-Order Center & Central-Quotient Interpretation**:
   For any groups `W ≡ G` in `groupLanguage`, we construct a full structural formula
   translation proving `W ⧸ Subgroup.center W ≡ G ⧸ Subgroup.center G`, prove
   `Subgroup.center W ≃* Subgroup.center G` whenever `Subgroup.center W` is finite, and
   preserve `FinitelyTorsionGenerated` to `G ⧸ Subgroup.center G`.
4. **Complete Discharge of All Central-Product Infinite Dihedral Coxeter Groups `C₂^k × D_∞`**:
   Splitting `Fin n` into isolated vertices `Iso(M)` and non-isolated vertices `NonIso(M)`
   yields `W ≃* M_iso.Group × M_non.Group`. Every case with `|NonIso(M)| ≤ 1` is finite.
   When `|NonIso(M)| = 2`, finite `M_non` makes `W` finite, while `M_non 0 1 = 0` yields
   `W ≃* C₂^k × D_∞`. Transferring the first-order sentence `∀ x, x^2 ∈ Z → x^2 = 1` to `G`,
   applying `D_∞` rigidity to `G ⧸ Z(G)`, and lifting the two generating involutions splits
   `1 → Z(G) → G → D_∞ → 1` into `G ≃* Z(G) × D_∞`, discharging `IsCoxeterGroup G`
   unconditionally for all `k ≥ 1` and forcing `3 ≤ |NonIso(M)|` (hence `3 ≤ n`).

This eliminates `Group.FG W`, arbitrary infinite index types `B`, all ranks `n ≤ 2`, and the
entire infinite family `C₂^k × D_∞`, splitting the genuinely open finite-rank core (`3 ≤ |NonIso(M)|`)
orthogonally into:
- `H1`: Irreducible right-angled Coxeter groups (`3 ≤ n`),
- `H2`: Irreducible non-right-angled infinite Coxeter groups (`3 ≤ n`),
- `H3`: Reducible infinite non-commutative Coxeter groups with `3 ≤ |NonIso(M)|`.
-/

namespace OMA.R_arxiv_2407_01164_R1_H2_R1

/-- Irreducible right-angled Coxeter groups of rank at least 3. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)) (W G : Type) [Group W] [Group G],
    3 ≤ n →
    (∀ i j : Fin n, Relation.ReflTransGen (fun a b => M a b ≠ 2) i j) →
    (∀ i j : Fin n, i ≠ j → M i j = 0 ∨ M i j = 2) →
    Nonempty (CoxeterSystem M W) →
    Infinite W →
    IsEmpty (W ≃* DihedralGroup 0) →
    OMA.S_arxiv_2407_01164.FinitelyTorsionGenerated G →
    @FirstOrder.Language.ElementarilyEquivalent
      OMA.S_arxiv_2407_01164.groupLanguage W G
      (OMA.S_arxiv_2407_01164.groupStructure W)
      (OMA.S_arxiv_2407_01164.groupStructure G) →
    IsCoxeterGroup G

/-- Irreducible non-right-angled infinite Coxeter groups of rank at least 3. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)) (W G : Type) [Group W] [Group G],
    3 ≤ n →
    (∀ i j : Fin n, Relation.ReflTransGen (fun a b => M a b ≠ 2) i j) →
    (∃ i j : Fin n, 3 ≤ M i j) →
    Nonempty (CoxeterSystem M W) →
    Infinite W →
    IsEmpty (W ≃* DihedralGroup 0) →
    OMA.S_arxiv_2407_01164.FinitelyTorsionGenerated G →
    @FirstOrder.Language.ElementarilyEquivalent
      OMA.S_arxiv_2407_01164.groupLanguage W G
      (OMA.S_arxiv_2407_01164.groupStructure W)
      (OMA.S_arxiv_2407_01164.groupStructure G) →
    IsCoxeterGroup G

/-- Reducible infinite non-commutative Coxeter groups with at least 3 non-isolated vertices. -/
def H3 : Prop :=
  ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)) (W G : Type) [Group W] [Group G],
    (∃ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
      (∃ j : Fin n, j ≠ i₁ ∧ M i₁ j ≠ 2) ∧
      (∃ j : Fin n, j ≠ i₂ ∧ M i₂ j ≠ 2) ∧
      (∃ j : Fin n, j ≠ i₃ ∧ M i₃ j ≠ 2)) →
    (∃ i j : Fin n, ¬ Relation.ReflTransGen (fun a b => M a b ≠ 2) i j) →
    Nonempty (CoxeterSystem M W) →
    Infinite W →
    ¬ IsMulCommutative W →
    IsEmpty (W ≃* DihedralGroup 0) →
    OMA.S_arxiv_2407_01164.FinitelyTorsionGenerated G →
    @FirstOrder.Language.ElementarilyEquivalent
      OMA.S_arxiv_2407_01164.groupLanguage W G
      (OMA.S_arxiv_2407_01164.groupStructure W)
      (OMA.S_arxiv_2407_01164.groupStructure G) →
    IsCoxeterGroup G

section

private abbrev L : FirstOrder.Language := OMA.S_arxiv_2407_01164.groupLanguage

/-! ### Part 1: Tits Geometric Reflection Representation & Finite-Rank Extraction -/

private noncomputable def titsBilin {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if i = j then 1
  else if M i j = 0 then -1
  else -Real.cos (Real.pi / (M i j : ℝ))

private lemma titsBilin_diag {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i : B) :
    titsBilin M i i = 1 := by
  simp [titsBilin]

private lemma titsBilin_symm {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i j : B) :
    titsBilin M i j = titsBilin M j i := by
  unfold titsBilin
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, M.symmetric i j]

private noncomputable def titsLam {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i : B) :
    (B →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun v := v.sum (fun k c => c * titsBilin M k i)
  map_add' u v := Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' a v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

private lemma titsLam_single {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (k i : B) (c : ℝ) :
    titsLam M i (Finsupp.single k c) = c * titsBilin M k i := by
  change (Finsupp.single k c).sum (fun t a => a * titsBilin M t i) = c * titsBilin M k i
  exact Finsupp.sum_single_index (zero_mul _)

private noncomputable def titsReflMap {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i : B) :
    (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  LinearMap.id - (2 : ℝ) • (titsLam M i).smulRight (Finsupp.single i (1 : ℝ))

private lemma titsReflMap_apply {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i : B)
    (v : B →₀ ℝ) :
    titsReflMap M i v = v - (2 * titsLam M i v) • Finsupp.single i (1 : ℝ) := by
  simp only [titsReflMap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, smul_smul]

private lemma titsLam_reflMap {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i : B)
    (v : B →₀ ℝ) :
    titsLam M i (titsReflMap M i v) = -titsLam M i v := by
  rw [titsReflMap_apply, map_sub, map_smul, titsLam_single, titsBilin_diag]
  simp only [smul_eq_mul]
  ring

private lemma titsReflMap_invol {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i : B)
    (v : B →₀ ℝ) :
    titsReflMap M i (titsReflMap M i v) = v := by
  rw [titsReflMap_apply, titsLam_reflMap, titsReflMap_apply]
  have h : (2 * -titsLam M i v) • Finsupp.single i (1 : ℝ) =
      -((2 * titsLam M i v) • Finsupp.single i (1 : ℝ)) := by
    rw [← neg_smul]
    congr 1
    ring
  rw [h, sub_neg_eq_add, sub_add_cancel]

private noncomputable def titsReflEquiv {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (i : B) :
    (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  LinearEquiv.ofLinearMap (titsReflMap M i) (titsReflMap M i)
    (LinearMap.ext (titsReflMap_invol M i)) (LinearMap.ext (titsReflMap_invol M i))

private lemma two_cos_mul_sin (a θ : ℝ) :
    2 * Real.cos θ * Real.sin a = Real.sin (a + θ) + Real.sin (a - θ) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

private lemma titsReflMap_pow_pair {B : Type} [DecidableEq B] (M : CoxeterMatrix B)
    {i j : B} (hij : i ≠ j) (hm : 2 ≤ M i j) :
    ((titsReflEquiv M i * titsReflEquiv M j) ^ M i j) = 1 := by
  set m : ℕ := M i j
  set θ : ℝ := Real.pi / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hm_pos
  have hθ_lt : θ < Real.pi := by
    have hm_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    exact div_lt_self Real.pi_pos hm_gt
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have hbij : titsBilin M i j = -Real.cos θ := by
    have hm0 : M i j ≠ 0 := by omega
    simp [titsBilin, hij, hm0, θ, m]
  have hbji : titsBilin M j i = -Real.cos θ := by
    rw [titsBilin_symm, hbij]
  set T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := titsReflMap M i ∘ₗ titsReflMap M j
  set ei : B →₀ ℝ := Finsupp.single i (1 : ℝ)
  set ej : B →₀ ℝ := Finsupp.single j (1 : ℝ)
  have hTei : T ei = (4 * Real.cos θ ^ 2 - 1) • ei + (2 * Real.cos θ) • ej := by
    simp only [T, LinearMap.comp_apply, titsReflMap_apply, map_sub, map_smul,
      titsLam_single, titsBilin_diag, hbij, hbji, one_mul, ei, ej]
    ext k
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hTej : T ej = (-2 * Real.cos θ) • ei + (-1 : ℝ) • ej := by
    simp only [T, LinearMap.comp_apply, titsReflMap_apply, map_sub, map_smul,
      titsLam_single, titsBilin_diag, hbji, one_mul, ei, ej]
    ext k
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hpow_basis : ∀ k : ℕ,
      (T ^ k) ei = (Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • ei +
          (Real.sin (((2 * k : ℕ) : ℝ) * θ) / Real.sin θ) • ej ∧
      (T ^ k) ej = (-(Real.sin (((2 * k : ℕ) : ℝ) * θ) / Real.sin θ)) • ei +
          (-(Real.sin (((2 * (k : ℤ) - 1 : ℤ) : ℝ) * θ) / Real.sin θ)) • ej := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [hsin_ne]
      · simp [Real.sin_neg, hsin_ne]
    | succ k ih =>
      rcases ih with ⟨ihi, ihj⟩
      have hstep : ∀ v, (T ^ (k + 1)) v = T ((T ^ k) v) := by
        intro v
        rw [pow_succ']
        rfl
      have htrig1 :
          (4 * Real.cos θ ^ 2 - 1) * Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) -
            2 * Real.cos θ * Real.sin (((2 * k : ℕ) : ℝ) * θ) =
          Real.sin (((2 * (k + 1) + 1 : ℕ) : ℝ) * θ) := by
        have h1 := two_cos_mul_sin (((2 * k + 1 : ℕ) : ℝ) * θ) θ
        have h2 := two_cos_mul_sin (((2 * k + 2 : ℕ) : ℝ) * θ) θ
        have ha1 : ((2 * k + 1 : ℕ) : ℝ) * θ + θ = ((2 * k + 2 : ℕ) : ℝ) * θ := by push_cast; ring
        have ha2 : ((2 * k + 1 : ℕ) : ℝ) * θ - θ = ((2 * k : ℕ) : ℝ) * θ := by push_cast; ring
        have ha3 : ((2 * k + 2 : ℕ) : ℝ) * θ + θ = ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ := by
          push_cast; ring
        have ha4 : ((2 * k + 2 : ℕ) : ℝ) * θ - θ = ((2 * k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
        rw [ha1, ha2] at h1
        rw [ha3, ha4] at h2
        linear_combination (2 * Real.cos θ) * h1 + h2
      have htrig2 :
          2 * Real.cos θ * Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) -
            Real.sin (((2 * k : ℕ) : ℝ) * θ) =
          Real.sin (((2 * (k + 1) : ℕ) : ℝ) * θ) := by
        have h1 := two_cos_mul_sin (((2 * k + 1 : ℕ) : ℝ) * θ) θ
        have ha1 : ((2 * k + 1 : ℕ) : ℝ) * θ + θ = ((2 * (k + 1) : ℕ) : ℝ) * θ := by
          push_cast; ring
        have ha2 : ((2 * k + 1 : ℕ) : ℝ) * θ - θ = ((2 * k : ℕ) : ℝ) * θ := by push_cast; ring
        rw [ha1, ha2] at h1
        linarith
      have htrig3 :
          -(4 * Real.cos θ ^ 2 - 1) * Real.sin (((2 * k : ℕ) : ℝ) * θ) +
            2 * Real.cos θ * Real.sin (((2 * (k : ℤ) - 1 : ℤ) : ℝ) * θ) =
          -Real.sin (((2 * (k + 1) : ℕ) : ℝ) * θ) := by
        have h1 := two_cos_mul_sin (((2 * k : ℕ) : ℝ) * θ) θ
        have h2 := two_cos_mul_sin (((2 * k + 1 : ℕ) : ℝ) * θ) θ
        have ha1 : ((2 * k : ℕ) : ℝ) * θ + θ = ((2 * k + 1 : ℕ) : ℝ) * θ := by push_cast; ring
        have ha2 : ((2 * k : ℕ) : ℝ) * θ - θ = ((2 * (k : ℤ) - 1 : ℤ) : ℝ) * θ := by
          push_cast; ring
        have ha3 : ((2 * k + 1 : ℕ) : ℝ) * θ + θ = ((2 * (k + 1) : ℕ) : ℝ) * θ := by
          push_cast; ring
        have ha4 : ((2 * k + 1 : ℕ) : ℝ) * θ - θ = ((2 * k : ℕ) : ℝ) * θ := by push_cast; ring
        rw [ha1, ha2] at h1
        rw [ha3, ha4] at h2
        linear_combination -(2 * Real.cos θ) * h1 - h2
      have htrig4 :
          -2 * Real.cos θ * Real.sin (((2 * k : ℕ) : ℝ) * θ) +
            Real.sin (((2 * (k : ℤ) - 1 : ℤ) : ℝ) * θ) =
          -Real.sin (((2 * ((k + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * θ) := by
        have h1 := two_cos_mul_sin (((2 * k : ℕ) : ℝ) * θ) θ
        have ha1 : ((2 * k : ℕ) : ℝ) * θ + θ =
            ((2 * ((k + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * θ := by push_cast; ring
        have ha2 : ((2 * k : ℕ) : ℝ) * θ - θ = ((2 * (k : ℤ) - 1 : ℤ) : ℝ) * θ := by
          push_cast; ring
        rw [ha1, ha2] at h1
        linarith
      constructor
      · rw [hstep, ihi, map_add, map_smul, map_smul, hTei, hTej]
        ext t
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (htrig1 * ei t + htrig2 * ej t) / Real.sin θ
      · rw [hstep, ihj, map_add, map_smul, map_smul, hTei, hTej]
        ext t
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (htrig3 * ei t + htrig4 * ej t) / Real.sin θ
  have hmθ : (m : ℝ) * θ = Real.pi := mul_div_cancel₀ Real.pi (ne_of_gt hm_pos)
  have hTmei : (T ^ m) ei = ei := by
    have h := (hpow_basis m).1
    have h1 : ((2 * m + 1 : ℕ) : ℝ) * θ = θ + 2 * Real.pi := by
      push_cast; linear_combination 2 * hmθ
    have h2 : ((2 * m : ℕ) : ℝ) * θ = 2 * Real.pi := by
      push_cast; linear_combination 2 * hmθ
    rw [h1, h2, Real.sin_add_two_pi, Real.sin_two_pi, div_self hsin_ne, zero_div, one_smul,
      zero_smul, add_zero] at h
    exact h
  have hTmej : (T ^ m) ej = ej := by
    have h := (hpow_basis m).2
    have h1 : ((2 * m : ℕ) : ℝ) * θ = 2 * Real.pi := by
      push_cast; linear_combination 2 * hmθ
    have h2 : ((2 * (m : ℤ) - 1 : ℤ) : ℝ) * θ = (-θ) + 2 * Real.pi := by
      push_cast; linear_combination 2 * hmθ
    rw [h1, h2, Real.sin_two_pi, Real.sin_add_two_pi, Real.sin_neg, zero_div, neg_zero, zero_smul,
      zero_add, neg_div, neg_neg, div_self hsin_ne, one_smul] at h
    exact h
  have hTm_all : ∀ v : B →₀ ℝ, (T ^ m) v = v := by
    intro v
    have hsin2 : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hsin_ne
    set α : ℝ := (titsLam M i v + Real.cos θ * titsLam M j v) / Real.sin θ ^ 2
    set β : ℝ := (titsLam M j v + Real.cos θ * titsLam M i v) / Real.sin θ ^ 2
    set w : B →₀ ℝ := v - α • ei - β • ej
    have hli : titsLam M i w = 0 := by
      simp only [w, α, β, map_sub, map_smul, titsLam_single, titsBilin_diag, hbji, one_mul, ei, ej,
        smul_eq_mul]
      have hsc := Real.sin_sq_add_cos_sq θ
      field_simp [hsin2]
      linear_combination (titsLam M i v) * hsc
    have hlj : titsLam M j w = 0 := by
      simp only [w, α, β, map_sub, map_smul, titsLam_single, titsBilin_diag, hbij, one_mul, ei, ej,
        smul_eq_mul]
      have hsc := Real.sin_sq_add_cos_sq θ
      field_simp [hsin2]
      linear_combination (titsLam M j v) * hsc
    have hTw : T w = w := by
      simp only [T, LinearMap.comp_apply, titsReflMap_apply, hlj, mul_zero, zero_smul, sub_zero, hli]
    have hTmw : ∀ k : ℕ, (T ^ k) w = w := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ']; exact (congrArg T ih).trans hTw
    have hv : v = w + α • ei + β • ej := by
      simp only [w]
      abel
    rw [hv, map_add, map_add, map_smul, map_smul, hTmw m, hTmei, hTmej]
  have hpow_coe : ∀ (k : ℕ) (v : B →₀ ℝ),
      (((titsReflEquiv M i * titsReflEquiv M j) ^ k) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) v = (T ^ k) v := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', pow_succ']
      exact congrArg T (ih v)
  exact LinearEquiv.ext fun v => (hpow_coe m v).trans (hTm_all v)

private noncomputable def titsRep {B W : Type} [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    W →* ((B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) :=
  cs.lift ⟨fun i => titsReflEquiv M i, by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [M.diagonal i, pow_one]
      exact LinearEquiv.ext fun v => titsReflMap_invol M i v
    · by_cases hm0 : M i j = 0
      · rw [hm0, pow_zero]
      · have hm1 : M i j ≠ 1 := M.off_diagonal i j hij
        exact titsReflMap_pow_pair M hij (by omega)⟩

private lemma titsRep_simple {B W : Type} [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    titsRep cs (cs.simple i) = titsReflEquiv M i :=
  cs.lift_apply_simple _ i

private lemma simple_not_mem_closure_of_not_mem {B W : Type} [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (I : Set B) {j : B} (hj : j ∉ I) :
    cs.simple j ∉ Subgroup.closure (cs.simple '' I) := by
  intro hmem
  have hfix : ∀ w ∈ Subgroup.closure (cs.simple '' I),
      (titsRep cs w (Finsupp.single j (1 : ℝ))) j = 1 := by
    intro w hw
    refine Subgroup.closure_induction
      (p := fun x _ => ∀ v : B →₀ ℝ, (titsRep cs x v) j = v j) ?_ ?_ ?_ ?_ hw
      (Finsupp.single j (1 : ℝ)) |>.trans (by simp)
    · rintro _ ⟨i, hi, rfl⟩ v
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [titsRep_simple]
      change (titsReflMap M i v) j = v j
      rw [titsReflMap_apply]
      simp [hij]
    · intro v; rw [map_one]; rfl
    · intro x y _ _ hx hy v
      rw [map_mul]
      exact (hx _).trans (hy v)
    · intro x _ hx v
      have h1 := hx ((titsRep cs x)⁻¹ v)
      simpa [map_inv] using h1.symm
  have h1 : (titsRep cs (cs.simple j) (Finsupp.single j (1 : ℝ))) j = 1 := hfix _ hmem
  have h2 : (titsRep cs (cs.simple j) (Finsupp.single j (1 : ℝ))) j = -1 := by
    rw [titsRep_simple]
    change (titsReflMap M j (Finsupp.single j (1 : ℝ))) j = -1
    rw [titsReflMap_apply, titsLam_single, titsBilin_diag]
    simp
    norm_num
  linarith

private lemma exists_fin_coxeterSystem {W : Type} [Group W]
    (hfg : Group.FG W) (hcox : IsCoxeterGroup W) :
    ∃ (n : ℕ) (M : CoxeterMatrix (Fin n)), Nonempty (CoxeterSystem M W) := by
  classical
  rcases hcox.nonempty_system with ⟨B, M, ⟨cs⟩⟩
  rcases hfg with ⟨S, hS⟩
  have hword : ∀ w : W, ∃ ω : List B, cs.wordProd ω = w := cs.wordProd_surjective
  choose ω hω using hword
  let I : Finset B := S.biUnion (fun w => (ω w).toFinset)
  have hI_gen : Subgroup.closure (cs.simple '' (I : Set B)) = ⊤ := by
    rw [eq_top_iff, ← hS, Subgroup.closure_le]
    intro w hw
    have hsub : ∀ l : List B, (∀ b ∈ l, b ∈ I) → cs.wordProd l ∈ Subgroup.closure (cs.simple '' (I : Set B)) := by
      intro l hl
      induction l with
      | nil =>
        rw [cs.wordProd_nil]
        exact Subgroup.one_mem _
      | cons b bs ih =>
        rw [cs.wordProd_cons]
        refine Subgroup.mul_mem _ (Subgroup.subset_closure ⟨b, hl b (by simp), rfl⟩)
          (ih fun x hx => hl x (by simp [hx]))
    rw [← hω w]
    exact hsub (ω w) fun b hb => Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hb⟩
  have hB_mem : ∀ j : B, j ∈ I := by
    intro j
    by_contra hj
    have hmem : cs.simple j ∈ Subgroup.closure (cs.simple '' (I : Set B)) :=
      hI_gen.symm ▸ Subgroup.mem_top _
    exact simple_not_mem_closure_of_not_mem cs (I : Set B) hj hmem
  have _ : Finite B := Set.finite_univ_iff.mp (I.finite_toSet.subset fun j _ => hB_mem j)
  let _ : Fintype B := Fintype.ofFinite B
  let e : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  exact ⟨Fintype.card B, M.reindex e, ⟨cs.reindex e⟩⟩

/-! ### Part 2: Block-Diagonal Direct Products, Elementary-Abelian-2, and Rank-2 Systems -/

private def prodCoxeterMatrix {B₁ B₂ : Type} (M₁ : CoxeterMatrix B₁) (M₂ : CoxeterMatrix B₂) :
    CoxeterMatrix (B₁ ⊕ B₂) where
  M := Matrix.of fun x y =>
    match x, y with
    | Sum.inl i, Sum.inl i' => M₁ i i'
    | Sum.inr j, Sum.inr j' => M₂ j j'
    | Sum.inl _, Sum.inr _ => 2
    | Sum.inr _, Sum.inl _ => 2
  isSymm := by
    ext x y
    cases x <;> cases y
    · exact M₁.symmetric _ _
    · rfl
    · rfl
    · exact M₂.symmetric _ _
  diagonal x := by
    cases x
    · exact M₁.diagonal _
    · exact M₂.diagonal _
  off_diagonal x y := by
    cases x <;> cases y
    · simpa using M₁.off_diagonal _ _
    · simp
    · simp
    · simpa using M₂.off_diagonal _ _

private def prodCoxeterGroupEquiv {B₁ B₂ : Type} (M₁ : CoxeterMatrix B₁) (M₂ : CoxeterMatrix B₂) :
    (prodCoxeterMatrix M₁ M₂).Group ≃* M₁.Group × M₂.Group := by
  let MP := prodCoxeterMatrix M₁ M₂
  let csP : CoxeterSystem MP MP.Group := MP.toCoxeterSystem
  let cs₁ : CoxeterSystem M₁ M₁.Group := M₁.toCoxeterSystem
  let cs₂ : CoxeterSystem M₂ M₂.Group := M₂.toCoxeterSystem
  let f : B₁ ⊕ B₂ → M₁.Group × M₂.Group
    | Sum.inl i => (cs₁.simple i, 1)
    | Sum.inr j => (1, cs₂.simple j)
  have hf : MP.IsLiftable f := by
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        change ((cs₁.simple i, (1 : M₂.Group)) * (cs₁.simple i', 1)) ^ M₁ i i' = 1
        ext
        · simp [cs₁.simple_mul_simple_pow i i']
        · simp
      | inr j =>
        change ((cs₁.simple i, (1 : M₂.Group)) * (1, cs₂.simple j)) ^ 2 = 1
        ext
        · simp [pow_two, cs₁.simple_mul_simple_self i]
        · simp [pow_two, cs₂.simple_mul_simple_self j]
    | inr j =>
      cases y with
      | inl i =>
        change (((1 : M₁.Group), cs₂.simple j) * (cs₁.simple i, 1)) ^ 2 = 1
        ext
        · simp [pow_two, cs₁.simple_mul_simple_self i]
        · simp [pow_two, cs₂.simple_mul_simple_self j]
      | inr j' =>
        change (((1 : M₁.Group), cs₂.simple j) * (1, cs₂.simple j')) ^ M₂ j j' = 1
        ext
        · simp
        · simp [cs₂.simple_mul_simple_pow j j']
  let φ : MP.Group →* M₁.Group × M₂.Group := csP.lift ⟨f, hf⟩
  let g₁ : M₁.Group →* MP.Group := cs₁.lift ⟨fun i => csP.simple (Sum.inl i), by
    intro i i'
    exact csP.simple_mul_simple_pow (Sum.inl i) (Sum.inl i')⟩
  let g₂ : M₂.Group →* MP.Group := cs₂.lift ⟨fun j => csP.simple (Sum.inr j), by
    intro j j'
    exact csP.simple_mul_simple_pow (Sum.inr j) (Sum.inr j')⟩
  have hg₁_s : ∀ i : B₁, g₁ (cs₁.simple i) = csP.simple (Sum.inl i) := fun i =>
    cs₁.lift_apply_simple _ i
  have hg₂_s : ∀ j : B₂, g₂ (cs₂.simple j) = csP.simple (Sum.inr j) := fun j =>
    cs₂.lift_apply_simple _ j
  have hφ_inl : ∀ i : B₁, φ (csP.simple (Sum.inl i)) = (cs₁.simple i, 1) := fun i =>
    csP.lift_apply_simple _ (Sum.inl i)
  have hφ_inr : ∀ j : B₂, φ (csP.simple (Sum.inr j)) = (1, cs₂.simple j) := fun j =>
    csP.lift_apply_simple _ (Sum.inr j)
  have hcomm_simple : ∀ (i : B₁) (j : B₂),
      csP.simple (Sum.inl i) * csP.simple (Sum.inr j) =
      csP.simple (Sum.inr j) * csP.simple (Sum.inl i) := by
    intro i j
    have h2 : (csP.simple (Sum.inl i) * csP.simple (Sum.inr j)) ^ 2 = 1 :=
      csP.simple_mul_simple_pow (Sum.inl i) (Sum.inr j)
    rw [pow_two] at h2
    have h3 : csP.simple (Sum.inl i) * csP.simple (Sum.inr j) =
        (csP.simple (Sum.inl i) * csP.simple (Sum.inr j))⁻¹ :=
      (inv_eq_of_mul_eq_one_right h2).symm
    rw [h3, mul_inv_rev, csP.inv_simple, csP.inv_simple]
  have hcomm : ∀ (w₁ : M₁.Group) (w₂ : M₂.Group), g₁ w₁ * g₂ w₂ = g₂ w₂ * g₁ w₁ := by
    intro w₁ w₂
    refine cs₁.simple_induction (p := fun u => g₁ u * g₂ w₂ = g₂ w₂ * g₁ u) w₁ ?_
      (by simp) (fun u v hu hv => by
        rw [map_mul, mul_assoc, hv, ← mul_assoc, hu, mul_assoc])
    intro i
    refine cs₂.simple_induction (p := fun v => g₁ (cs₁.simple i) * g₂ v = g₂ v * g₁ (cs₁.simple i))
      w₂ ?_ (by simp) (fun u v hu hv => by
        rw [map_mul, ← mul_assoc, hu, mul_assoc, hv, ← mul_assoc])
    intro j
    rw [hg₁_s, hg₂_s]
    exact hcomm_simple i j
  let ψ : M₁.Group × M₂.Group →* MP.Group :=
    MonoidHom.mk' (fun p => g₁ p.1 * g₂ p.2) (fun p q => by
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
      calc g₁ p.1 * g₁ q.1 * (g₂ p.2 * g₂ q.2)
          = g₁ p.1 * (g₁ q.1 * g₂ p.2) * g₂ q.2 := by simp only [mul_assoc]
        _ = g₁ p.1 * (g₂ p.2 * g₁ q.1) * g₂ q.2 := by rw [hcomm]
        _ = (g₁ p.1 * g₂ p.2) * (g₁ q.1 * g₂ q.2) := by simp only [mul_assoc])
  have hψφ : ψ.comp φ = MonoidHom.id MP.Group := by
    apply csP.ext_simple
    intro x
    cases x with
    | inl i =>
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hφ_inl, ψ, MonoidHom.mk'_apply,
        map_one, mul_one, hg₁_s]
    | inr j =>
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hφ_inr, ψ, MonoidHom.mk'_apply,
        map_one, one_mul, hg₂_s]
  have hφψ : φ.comp ψ = MonoidHom.id (M₁.Group × M₂.Group) := by
    have h1 : ∀ u : M₁.Group, (φ (g₁ u)).1 = u ∧ (φ (g₁ u)).2 = 1 := fun u =>
      cs₁.simple_induction (p := fun x => (φ (g₁ x)).1 = x ∧ (φ (g₁ x)).2 = 1) u
        (fun i => by rw [hg₁_s, hφ_inl]; exact ⟨rfl, rfl⟩) (by simp) (fun a b ha hb => by
          simp [map_mul, ha.1, ha.2, hb.1, hb.2])
    have h2 : ∀ v : M₂.Group, (φ (g₂ v)).1 = 1 ∧ (φ (g₂ v)).2 = v := fun v =>
      cs₂.simple_induction (p := fun x => (φ (g₂ x)).1 = 1 ∧ (φ (g₂ x)).2 = x) v
        (fun j => by rw [hg₂_s, hφ_inr]; exact ⟨rfl, rfl⟩) (by simp) (fun a b ha hb => by
          simp [map_mul, ha.1, ha.2, hb.1, hb.2])
    ext p
    · rcases p with ⟨w₁, w₂⟩
      simp [ψ, (h1 w₁).1, (h2 w₂).1]
    · rcases p with ⟨w₁, w₂⟩
      simp [ψ, (h1 w₁).2, (h2 w₂).2]
  exact
    { toFun := φ
      invFun := ψ
      left_inv := fun x => DFunLike.congr_fun hψφ x
      right_inv := fun y => DFunLike.congr_fun hφψ y
      map_mul' := φ.map_mul' }

private lemma isCoxeterGroup_of_mulEquiv {W G : Type} [Group W] [Group G]
    (e : W ≃* G) (hW : IsCoxeterGroup W) : IsCoxeterGroup G := by
  rcases hW.nonempty_system with ⟨B, M, ⟨cs⟩⟩
  exact ⟨⟨B, M, ⟨cs.map e⟩⟩⟩

private lemma isCoxeterGroup_prod {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (h₁ : IsCoxeterGroup H₁) (h₂ : IsCoxeterGroup H₂) : IsCoxeterGroup (H₁ × H₂) := by
  rcases h₁.nonempty_system with ⟨B₁, M₁, ⟨cs₁⟩⟩
  rcases h₂.nonempty_system with ⟨B₂, M₂, ⟨cs₂⟩⟩
  let e : (H₁ × H₂) ≃* (prodCoxeterMatrix M₁ M₂).Group :=
    (MulEquiv.prodCongr cs₁.mulEquiv cs₂.mulEquiv).trans (prodCoxeterGroupEquiv M₁ M₂).symm
  exact ⟨⟨B₁ ⊕ B₂, prodCoxeterMatrix M₁ M₂, ⟨⟨e⟩⟩⟩⟩

private def commCoxeterMatrix (k : ℕ) : CoxeterMatrix (Fin k) where
  M := Matrix.of fun i j => if i = j then 1 else 2
  isSymm := by
    ext i j
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  diagonal i := by simp
  off_diagonal i j := by
    by_cases h : i = j
    · simp [h]
    · simp [h]

private lemma isCoxeterGroup_fin_zmod2 (k : ℕ) :
    IsCoxeterGroup (Fin k → Multiplicative (ZMod 2)) := by
  classical
  let M := commCoxeterMatrix k
  let cs : CoxeterSystem M M.Group := M.toCoxeterSystem
  let f : Fin k → (Fin k → Multiplicative (ZMod 2)) :=
    fun i j => if j = i then Multiplicative.ofAdd 1 else 1
  have hf : M.IsLiftable f := by
    intro i j
    ext t
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [M.diagonal i, pow_one]
      by_cases ht : t = i
      · subst ht
        simp only [f, ↓reduceIte, ← ofAdd_add]
        exact congrArg Multiplicative.ofAdd (by decide : (1 + 1 : ZMod 2) = 0)
      · simp [f, ht]
    · have hM : M i j = 2 := by simp [M, commCoxeterMatrix, hij]
      rw [hM, pow_two]
      by_cases hti : t = i
      · subst hti
        have htj : t ≠ j := hij
        simp only [f, ↓reduceIte, htj, mul_one, ← ofAdd_add]
        exact congrArg Multiplicative.ofAdd (by decide : (1 + 1 : ZMod 2) = 0)
      · by_cases htj : t = j
        · subst htj
          simp only [f, hti, ↓reduceIte, one_mul, ← ofAdd_add]
          exact congrArg Multiplicative.ofAdd (by decide : (1 + 1 : ZMod 2) = 0)
        · simp [f, hti, htj]
  let φ : M.Group →* (Fin k → Multiplicative (ZMod 2)) := cs.lift ⟨f, hf⟩
  have hcomm_s : ∀ i j : Fin k, cs.simple i * cs.simple j = cs.simple j * cs.simple i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
        simpa [M, commCoxeterMatrix, hij] using cs.simple_mul_simple_pow i j
      rw [pow_two] at h2
      have h3 : cs.simple i * cs.simple j = (cs.simple i * cs.simple j)⁻¹ :=
        (inv_eq_of_mul_eq_one_right h2).symm
      rw [h3, mul_inv_rev, cs.inv_simple, cs.inv_simple]
  have hcomm : ∀ u v : M.Group, u * v = v * u := by
    intro u v
    refine cs.simple_induction (p := fun a => a * v = v * a) u ?_ (by simp)
      (fun a b ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
    intro i
    refine cs.simple_induction (p := fun b => cs.simple i * b = b * cs.simple i) v ?_ (by simp)
      (fun a b ha hb => by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc])
    intro j
    exact hcomm_s i j
  let _ : CommGroup M.Group := { (inferInstance : Group M.Group) with mul_comm := hcomm }
  let ψFun : (Fin k → Multiplicative (ZMod 2)) → M.Group :=
    fun v => ∏ i : Fin k, if v i = 1 then 1 else cs.simple i
  have hψ_mul : ∀ u v : Fin k → Multiplicative (ZMod 2), ψFun (u * v) = ψFun u * ψFun v := by
    intro u v
    dsimp only [ψFun]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hz : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by
      intro z
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd z) with h0 | h1
      · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h0))
      · exact Or.inr (Multiplicative.toAdd.injective (by simpa using h1))
    rcases hz (u i) with hu | hu <;> rcases hz (v i) with hv | hv
    · simp [hu, hv]
    · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      simp [hu, hv, hne]
    · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      simp [hu, hv, hne]
    · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        decide
      simp only [Pi.mul_apply, hu, hv, hmul, ↓reduceIte, hne]
      exact (cs.simple_mul_simple_self i).symm
  let ψ : (Fin k → Multiplicative (ZMod 2)) →* M.Group := MonoidHom.mk' ψFun hψ_mul
  have hψφ : ψ.comp φ = MonoidHom.id M.Group := by
    apply cs.ext_simple
    intro i
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ψ, MonoidHom.mk'_apply, ψFun]
    have hφi : φ (cs.simple i) = f i := cs.lift_apply_simple _ i
    rw [hφi]
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have hterm : ∀ j : Fin k,
        (if f i j = 1 then (1 : M.Group) else cs.simple j) =
          if j = i then cs.simple i else 1 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [f, hne]
      · simp [f, hji]
    simp_rw [hterm]
    simp
  have hφψ : ∀ v : Fin k → Multiplicative (ZMod 2), φ (ψ v) = v := by
    intro v
    ext j
    simp only [ψ, MonoidHom.mk'_apply, ψFun, map_prod, Finset.prod_apply]
    have hterm : ∀ i : Fin k,
        φ (if v i = 1 then 1 else cs.simple i) j = if i = j then v j else 1 := by
      intro i
      by_cases hij : i = j
      · subst hij
        by_cases hv : v i = 1
        · simp [hv]
        · have hv1 : v i = Multiplicative.ofAdd 1 := by
            rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd (v i)) with h0 | h1
            · exact absurd (Multiplicative.toAdd.injective (by simpa using h0)) hv
            · exact Multiplicative.toAdd.injective (by simpa using h1)
          simp [hv1, φ, f]
      · by_cases hv : v i = 1
        · simp [hv, hij]
        · simp [hv, φ, f, hij, Ne.symm hij]
    simp_rw [hterm]
    simp
  let e : (Fin k → Multiplicative (ZMod 2)) ≃* M.Group :=
    { toFun := ψ
      invFun := φ
      left_inv := hφψ
      right_inv := fun w => DFunLike.congr_fun hψφ w
      map_mul' := ψ.map_mul' }
  exact ⟨⟨Fin k, M, ⟨⟨e⟩⟩⟩⟩

private lemma isCoxeterGroup_of_finite_exponent_two {A : Type} [Group A]
    (hfin : Finite A) (hsq : ∀ a : A, a * a = 1) : IsCoxeterGroup A := by
  classical
  have hinv : ∀ a : A, a⁻¹ = a := fun a => inv_eq_of_mul_eq_one_right (hsq a)
  have hcomm : ∀ a b : A, a * b = b * a := fun a b => by
    calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv, hinv]
  let _ : CommGroup A := { ‹Group A› with mul_comm := hcomm }
  let V := Additive A
  have hadd_self : ∀ v : V, v + v = 0 := fun v => hsq (Additive.toMul v)
  have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let _ : Module (ZMod 2) V :=
    { smul := fun c v => if c = 0 then 0 else v
      one_smul := fun v => by
        change (if (1 : ZMod 2) = 0 then (0 : V) else v) = v
        simp [h10]
      mul_smul := fun c d v => by
        change (if c * d = 0 then (0 : V) else v) =
          if c = 0 then 0 else if d = 0 then 0 else v
        rcases hz2 c with rfl | rfl <;> rcases hz2 d with rfl | rfl <;> simp [h10]
      smul_zero := fun c => by
        change (if c = 0 then (0 : V) else 0) = 0
        simp
      smul_add := fun c u v => by
        change (if c = 0 then (0 : V) else u + v) =
          (if c = 0 then 0 else u) + (if c = 0 then 0 else v)
        by_cases hc : c = 0 <;> simp [hc]
      add_smul := fun c d v => by
        change (if c + d = 0 then (0 : V) else v) =
          (if c = 0 then 0 else v) + (if d = 0 then 0 else v)
        rcases hz2 c with rfl | rfl <;> rcases hz2 d with rfl | rfl
        · simp
        · simp [h10]
        · simp [h10]
        · simp [h10, h11, hadd_self]
      zero_smul := fun v => by
        change (if (0 : ZMod 2) = 0 then (0 : V) else v) = 0
        simp }
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Module.Finite (ZMod 2) V :=
    ⟨⟨Finset.univ, by rw [eq_top_iff]; intro v _; exact Submodule.subset_span (Finset.mem_univ v)⟩⟩
  let b := Module.finBasis (ZMod 2) V
  let k := Module.finrank (ZMod 2) V
  let eV : V ≃ₗ[ZMod 2] (Fin k → ZMod 2) := b.equivFun
  let e : A ≃* (Fin k → Multiplicative (ZMod 2)) :=
    { toFun := fun a i => Multiplicative.ofAdd (eV (Additive.ofMul a) i)
      invFun := fun f => Additive.toMul (eV.symm (fun i => Multiplicative.toAdd (f i)))
      left_inv := fun a => by
        change Additive.toMul (eV.symm (eV (Additive.ofMul a))) = a
        rw [LinearEquiv.symm_apply_apply]
        rfl
      right_inv := fun f => by
        ext i
        change Multiplicative.ofAdd (eV (eV.symm (fun j => Multiplicative.toAdd (f j))) i) = f i
        rw [LinearEquiv.apply_symm_apply]
        rfl
      map_mul' := fun a b => by
        ext i
        change Multiplicative.ofAdd (eV (Additive.ofMul a + Additive.ofMul b) i) =
          Multiplicative.ofAdd (eV (Additive.ofMul a) i) *
            Multiplicative.ofAdd (eV (Additive.ofMul b) i)
        rw [map_add, Pi.add_apply, ofAdd_add] }
  exact isCoxeterGroup_of_mulEquiv e.symm (isCoxeterGroup_fin_zmod2 k)

private lemma finite_of_all_two {B : Type} [Finite B] (M : CoxeterMatrix B)
    (h2 : ∀ i j : B, i ≠ j → M i j = 2) :
    Finite M.Group ∧ ∀ x : M.Group, x * x = 1 := by
  classical
  let cs := M.toCoxeterSystem
  have hcomm_s : ∀ i j : B, cs.simple i * cs.simple j = cs.simple j * cs.simple i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hp : (cs.simple i * cs.simple j) ^ 2 = 1 := by
        simpa [h2 i j hij] using cs.simple_mul_simple_pow i j
      rw [pow_two] at hp
      have hinv := (inv_eq_of_mul_eq_one_right hp).symm
      rw [hinv, mul_inv_rev, cs.inv_simple, cs.inv_simple]
  have hcomm : ∀ u v : M.Group, u * v = v * u := by
    intro u v
    refine cs.simple_induction (p := fun a => a * v = v * a) u ?_ (by simp)
      (fun a b ha hb => by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
    intro i
    refine cs.simple_induction (p := fun b => cs.simple i * b = b * cs.simple i) v ?_ (by simp)
      (fun a b ha hb => by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc])
    intro j
    exact hcomm_s i j
  have hsq : ∀ x : M.Group, x * x = 1 := fun x =>
    cs.simple_induction (p := fun u => u * u = 1) x (fun i => cs.simple_mul_simple_self i)
      (mul_one 1) (fun u v hu hv => by
        calc (u * v) * (u * v) = u * (v * u) * v := by simp only [mul_assoc]
          _ = u * (u * v) * v := by rw [hcomm v u]
          _ = (u * u) * (v * v) := by simp only [mul_assoc]
          _ = 1 := by rw [hu, hv, mul_one])
  let _ : CommGroup M.Group := { (inferInstance : Group M.Group) with mul_comm := hcomm }
  let _ : Fintype B := Fintype.ofFinite B
  let P : Finset M.Group := (Finset.univ : Finset B).powerset.image (fun T => ∏ i ∈ T, cs.simple i)
  have hprod_mul : ∀ T₁ T₂ : Finset B,
      (∏ i ∈ T₁, cs.simple i) * (∏ i ∈ T₂, cs.simple i) = ∏ i ∈ symmDiff T₁ T₂, cs.simple i := by
    intro T₁ T₂
    have hd1 : Disjoint (T₁ \ T₂) (T₁ ∩ T₂) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hd2 : Disjoint (T₁ ∩ T₂) (T₂ \ T₁) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hd3 : Disjoint (T₁ \ T₂) (T₂ \ T₁) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hp1 : ∏ i ∈ T₁, cs.simple i = (∏ i ∈ T₁ \ T₂, cs.simple i) * (∏ i ∈ T₁ ∩ T₂, cs.simple i) := by
      rw [← Finset.prod_union hd1, Finset.sdiff_union_inter]
    have hp2 : ∏ i ∈ T₂, cs.simple i = (∏ i ∈ T₁ ∩ T₂, cs.simple i) * (∏ i ∈ T₂ \ T₁, cs.simple i) := by
      rw [← Finset.prod_union hd2, Finset.inter_comm, Finset.union_comm, Finset.sdiff_union_inter]
    have h3 : symmDiff T₁ T₂ = (T₁ \ T₂) ∪ (T₂ \ T₁) := rfl
    rw [h3, Finset.prod_union hd3, hp1, hp2]
    calc ((∏ i ∈ T₁ \ T₂, cs.simple i) * (∏ i ∈ T₁ ∩ T₂, cs.simple i)) *
            ((∏ i ∈ T₁ ∩ T₂, cs.simple i) * (∏ i ∈ T₂ \ T₁, cs.simple i))
        = (∏ i ∈ T₁ \ T₂, cs.simple i) *
            ((∏ i ∈ T₁ ∩ T₂, cs.simple i) * (∏ i ∈ T₁ ∩ T₂, cs.simple i)) *
            (∏ i ∈ T₂ \ T₁, cs.simple i) := by simp only [mul_assoc]
      _ = (∏ i ∈ T₁ \ T₂, cs.simple i) * (∏ i ∈ T₂ \ T₁, cs.simple i) := by rw [hsq, mul_one]
  have hmem : ∀ w : M.Group, w ∈ P := fun w =>
    cs.simple_induction (p := fun u => u ∈ P) w
      (fun i => Finset.mem_image.mpr ⟨{i}, Finset.mem_powerset.mpr (Finset.subset_univ _), by simp⟩)
      (Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset _, by simp⟩)
      (fun u v hu hv => by
        rcases Finset.mem_image.mp hu with ⟨T₁, _, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨T₂, _, rfl⟩
        exact Finset.mem_image.mpr ⟨symmDiff T₁ T₂, Finset.mem_powerset.mpr (Finset.subset_univ _),
          (hprod_mul T₁ T₂).symm⟩)
  exact ⟨Set.finite_univ_iff.mp (P.finite_toSet.subset fun w _ => hmem w), hsq⟩

private lemma finite_of_fin2_pos (M : CoxeterMatrix (Fin 2)) (hm : M 0 1 ≠ 0) :
    Finite M.Group := by
  classical
  let cs := M.toCoxeterSystem
  let s0 : M.Group := cs.simple 0
  let s1 : M.Group := cs.simple 1
  let t : M.Group := s0 * s1
  let m : ℕ := M 0 1
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hs0_sq : s0 * s0 = 1 := cs.simple_mul_simple_self 0
  have hs1_sq : s1 * s1 = 1 := cs.simple_mul_simple_self 1
  have ht_pow : t ^ m = 1 := cs.simple_mul_simple_pow 0 1
  have ht_inv : s0 * t * s0 = t⁻¹ := by
    calc s0 * t * s0 = (s0 * s0) * (s1 * s0) := by simp only [t, mul_assoc]
      _ = s1 * s0 := by rw [hs0_sq, one_mul]
      _ = s1⁻¹ * s0⁻¹ := by rw [cs.inv_simple 0, cs.inv_simple 1]
      _ = (s0 * s1)⁻¹ := (mul_inv_rev s0 s1).symm
  have ht_pow_mod : ∀ n : ℕ, t ^ n = t ^ (n % m) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n m]
    rw [pow_add, pow_mul, ht_pow, one_pow, one_mul]
  have hs0_tpow : ∀ a : ℕ, s0 * t ^ a * s0 = t ^ ((m - a % m) % m) := by
    intro a
    have h1 : s0 * t ^ a * s0 = (t ^ a)⁻¹ := by
      have hma := map_pow (MulAut.conj s0) t a
      have hs0_inv : s0⁻¹ = s0 := cs.inv_simple 0
      simp only [MulAut.conj_apply, hs0_inv] at hma
      rw [hma, ht_inv, inv_pow]
    rw [h1, ht_pow_mod a]
    have hlt : a % m < m := Nat.mod_lt a hm_pos
    have hmul : t ^ (a % m) * t ^ (m - a % m) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), ht_pow]
    rw [inv_eq_of_mul_eq_one_right hmul, ht_pow_mod]
  let P : Set M.Group := Set.range (fun p : Bool × Fin m => if p.1 then s0 * t ^ p.2.1 else t ^ p.2.1)
  have hP_fin : P.Finite := Set.finite_range _
  have hmem : ∀ w : M.Group, w ∈ P := by
    have hmul_s0 : ∀ w ∈ P, s0 * w ∈ P := by
      rintro w ⟨⟨b, a⟩, rfl⟩
      cases b
      · exact ⟨(true, a), rfl⟩
      · refine ⟨(false, a), ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc, hs0_sq, one_mul]
    have hmul_s1 : ∀ w ∈ P, s1 * w ∈ P := by
      intro w hw
      have hs1_eq : s1 = s0 * t := by rw [← mul_assoc, hs0_sq, one_mul]
      rw [hs1_eq, mul_assoc]
      apply hmul_s0
      rcases hw with ⟨⟨b, a⟩, rfl⟩
      cases b
      · refine ⟨(false, ⟨(a.1 + 1) % m, Nat.mod_lt _ hm_pos⟩), ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← ht_pow_mod (a.1 + 1), pow_succ']
      · refine ⟨(true, ⟨((m - 1 % m) % m + a.1) % m, Nat.mod_lt _ hm_pos⟩), ?_⟩
        simp only [↓reduceIte]
        have hstep : t * (s0 * t ^ a.1) = s0 * (s0 * t * s0) * t ^ a.1 := by
          simp only [mul_assoc, ← mul_assoc s0 s0, hs0_sq, one_mul]
        have h2 : t * (s0 * t ^ a.1) = s0 * (t ^ ((m - 1 % m) % m) * t ^ a.1) := by
          have h1 : s0 * t ^ 1 * s0 = t ^ ((m - 1 % m) % m) := hs0_tpow 1
          rw [pow_one] at h1
          rw [hstep, h1, mul_assoc]
        have h3 : t ^ ((m - 1 % m) % m) * t ^ a.1 =
            t ^ (((m - 1 % m) % m + a.1) % m) := by
          rw [← pow_add, ht_pow_mod]
        rw [h2, h3]
    intro w
    rcases cs.wordProd_surjective w with ⟨ω, rfl⟩
    induction ω with
    | nil =>
      rw [cs.wordProd_nil]
      exact ⟨(false, ⟨0, hm_pos⟩), by simp⟩
    | cons i ω ih =>
      rw [cs.wordProd_cons]
      fin_cases i
      · exact hmul_s0 _ ih
      · exact hmul_s1 _ ih
  exact Set.finite_univ_iff.mp (hP_fin.subset fun w _ => hmem w)

private lemma subsingleton_of_isEmpty_coxeter {B : Type} [IsEmpty B] (M : CoxeterMatrix B) :
    Finite M.Group := by
  have hsub : Subsingleton M.Group := by
    refine ⟨fun x y => ?_⟩
    have hx : x = 1 := M.toCoxeterSystem.simple_induction (p := fun u => u = 1) x
      (fun i => IsEmpty.elim ‹IsEmpty B› i) rfl (fun _ _ ha hb => by rw [ha, hb, mul_one])
    have hy : y = 1 := M.toCoxeterSystem.simple_induction (p := fun u => u = 1) y
      (fun i => IsEmpty.elim ‹IsEmpty B› i) rfl (fun _ _ ha hb => by rw [ha, hb, mul_one])
    rw [hx, hy]
  exact Finite.of_subsingleton

/-! ### Part 3: First-Order Center & Central-Quotient Interpretation -/

private def mulEquivToLEquiv {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) :
    @FirstOrder.Language.Equiv L H₁ H₂
      (OMA.S_arxiv_2407_01164.groupStructure H₁)
      (OMA.S_arxiv_2407_01164.groupStructure H₂) := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure H₁
  let _ := OMA.S_arxiv_2407_01164.groupStructure H₂
  exact
    { toEquiv := e.toEquiv
      map_fun' := fun {n} s x => by
        cases s with
        | one => exact map_one e
        | inv => exact map_inv e (x 0)
        | mul => exact map_mul e (x 0) (x 1)
      map_rel' := fun r _ => nomatch r }

private lemma elementarilyEquivalent_of_mulEquiv {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) :
    @FirstOrder.Language.ElementarilyEquivalent L H₁ H₂
      (OMA.S_arxiv_2407_01164.groupStructure H₁)
      (OMA.S_arxiv_2407_01164.groupStructure H₂) := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure H₁
  let _ := OMA.S_arxiv_2407_01164.groupStructure H₂
  exact FirstOrder.Language.StrongHomClass.elementarilyEquivalent (mulEquivToLEquiv e)

private def tOne {n : ℕ} : L.Term (Empty ⊕ Fin n) :=
  FirstOrder.Language.Term.func (L := L) OMA.S_arxiv_2407_01164.GroupSymbol.one Fin.elim0

private def tVar {n : ℕ} (i : Fin n) : L.Term (Empty ⊕ Fin n) :=
  FirstOrder.Language.Term.var (Sum.inr i)

private def tInv {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : L.Term (Empty ⊕ Fin n) :=
  FirstOrder.Language.Functions.apply₁ (L := L) OMA.S_arxiv_2407_01164.GroupSymbol.inv t

private def tMul {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) : L.Term (Empty ⊕ Fin n) :=
  FirstOrder.Language.Functions.apply₂ (L := L) OMA.S_arxiv_2407_01164.GroupSymbol.mul t₁ t₂

private def tPow {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : ℕ → L.Term (Empty ⊕ Fin n)
  | 0 => tOne
  | k + 1 => tMul (tPow t k) t

private def tLift {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : L.Term (Empty ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

private def fInCenter {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : L.BoundedFormula Empty n :=
  FirstOrder.Language.BoundedFormula.all <|
    (tMul (tLift t) (tVar (Fin.last n))).bdEqual (tMul (tVar (Fin.last n)) (tLift t))

private lemma realize_tOne {M : Type} [Group M] {n : ℕ} (xs : Fin n → M) :
    @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      (Empty ⊕ Fin n) (Sum.elim default xs) (tOne : L.Term (Empty ⊕ Fin n)) = 1 :=
  rfl

private lemma realize_tVar {M : Type} [Group M] {n : ℕ} (xs : Fin n → M) (i : Fin n) :
    @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      (Empty ⊕ Fin n) (Sum.elim default xs) (tVar i) = xs i :=
  rfl

private lemma realize_tInv {M : Type} [Group M] {n : ℕ} (xs : Fin n → M)
    (t : L.Term (Empty ⊕ Fin n)) :
    @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      (Empty ⊕ Fin n) (Sum.elim default xs) (tInv t) =
      (@FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t)⁻¹ :=
  rfl

private lemma realize_tMul {M : Type} [Group M] {n : ℕ} (xs : Fin n → M)
    (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      (Empty ⊕ Fin n) (Sum.elim default xs) (tMul t₁ t₂) =
      @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t₁ *
      @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t₂ :=
  rfl

private lemma realize_tPow {M : Type} [Group M] {n : ℕ} (xs : Fin n → M)
    (t : L.Term (Empty ⊕ Fin n)) (k : ℕ) :
    @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      (Empty ⊕ Fin n) (Sum.elim default xs) (tPow t k) =
      (@FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t) ^ k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [tPow, realize_tMul, ih, pow_succ]

private lemma realize_tLift {M : Type} [Group M] {n : ℕ} (xs : Fin n → M) (y : M)
    (t : L.Term (Empty ⊕ Fin n)) :
    @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      (Empty ⊕ Fin (n + 1)) (Sum.elim default (Fin.snoc xs y)) (tLift t) =
      @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure M
  unfold tLift
  rw [FirstOrder.Language.Term.realize_relabel]
  congr 1
  funext s
  cases s with
  | inl e => exact Empty.elim e
  | inr i => simp [Fin.snoc_castSucc]

private lemma realize_fInCenter {M : Type} [Group M] {n : ℕ} (xs : Fin n → M)
    (t : L.Term (Empty ⊕ Fin n)) :
    @FirstOrder.Language.BoundedFormula.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      Empty n (fInCenter t) default xs ↔
      @FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t ∈ Subgroup.center M := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure M
  simp only [fInCenter, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_bdEqual, realize_tMul, realize_tLift,
    realize_tVar, Fin.snoc_last, Subgroup.mem_center_iff]
  constructor
  · intro h y; exact (h y).symm
  · intro h y; exact (h y).symm

private def trQuot : ∀ {n : ℕ}, L.BoundedFormula Empty n → L.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => fInCenter (tMul t₁ (tInv t₂))
  | _, .rel r _ => nomatch r
  | _, .imp φ₁ φ₂ => (trQuot φ₁).imp (trQuot φ₂)
  | _, .all φ => (trQuot φ).all

private lemma realize_term_quot {H : Type} [Group H] {n : ℕ} (xs : Fin n → H)
    (t : L.Term (Empty ⊕ Fin n)) :
    @FirstOrder.Language.Term.realize L (H ⧸ Subgroup.center H)
      (OMA.S_arxiv_2407_01164.groupStructure (H ⧸ Subgroup.center H))
      (Empty ⊕ Fin n) (Sum.elim default (fun i => (xs i : H ⧸ Subgroup.center H))) t =
      (@FirstOrder.Language.Term.realize L H (OMA.S_arxiv_2407_01164.groupStructure H)
        (Empty ⊕ Fin n) (Sum.elim default xs) t : H ⧸ Subgroup.center H) := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure H
  let _ := OMA.S_arxiv_2407_01164.groupStructure (H ⧸ Subgroup.center H)
  induction t with
  | var s =>
    cases s with
    | inl e => exact Empty.elim e
    | inr i => rfl
  | func f ts ih =>
    cases f with
    | one => exact (QuotientGroup.mk_one (N := Subgroup.center H)).symm
    | inv =>
      change (FirstOrder.Language.Term.realize _ (ts 0))⁻¹ = _
      rw [ih 0]
      exact (QuotientGroup.mk_inv (N := Subgroup.center H) _).symm
    | mul =>
      change FirstOrder.Language.Term.realize _ (ts 0) * FirstOrder.Language.Term.realize _ (ts 1) = _
      rw [ih 0, ih 1]
      exact (QuotientGroup.mk_mul (N := Subgroup.center H) _ _).symm

private lemma realize_trQuot {H : Type} [Group H] {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∀ xs : Fin n → H,
      @FirstOrder.Language.BoundedFormula.Realize L (H ⧸ Subgroup.center H)
        (OMA.S_arxiv_2407_01164.groupStructure (H ⧸ Subgroup.center H))
        Empty n φ default (fun i => (xs i : H ⧸ Subgroup.center H)) ↔
      @FirstOrder.Language.BoundedFormula.Realize L H
        (OMA.S_arxiv_2407_01164.groupStructure H)
        Empty n (trQuot φ) default xs := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure H
  let _ := OMA.S_arxiv_2407_01164.groupStructure (H ⧸ Subgroup.center H)
  induction φ with
  | falsum => intro _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs
    change FirstOrder.Language.Term.realize (Sum.elim default (fun i => (xs i : H ⧸ Subgroup.center H))) t₁ =
        FirstOrder.Language.Term.realize (Sum.elim default (fun i => (xs i : H ⧸ Subgroup.center H))) t₂ ↔ _
    simp only [trQuot, realize_fInCenter, realize_tMul, realize_tInv, realize_term_quot]
    rw [QuotientGroup.eq]
    set a := FirstOrder.Language.Term.realize (Sum.elim default xs) t₁
    set b := FirstOrder.Language.Term.realize (Sum.elim default xs) t₂
    constructor
    · intro h
      have hinv : (a⁻¹ * b)⁻¹ ∈ Subgroup.center H := (Subgroup.center H).inv_mem h
      have heq : a * b⁻¹ = (a⁻¹ * b)⁻¹ := by
        have hc := (Subgroup.mem_center_iff.mp hinv) a
        calc a * b⁻¹ = a * (b⁻¹ * a) * a⁻¹ := by simp [mul_assoc]
          _ = a * (a⁻¹ * b)⁻¹ * a⁻¹ := by rw [mul_inv_rev, inv_inv]
          _ = (a⁻¹ * b)⁻¹ * a * a⁻¹ := by rw [← hc]
          _ = (a⁻¹ * b)⁻¹ := by simp [mul_assoc]
      rwa [heq]
    · intro h
      have hinv : (a * b⁻¹)⁻¹ ∈ Subgroup.center H := (Subgroup.center H).inv_mem h
      have heq : a⁻¹ * b = (a * b⁻¹)⁻¹ := by
        have hc := (Subgroup.mem_center_iff.mp hinv) a⁻¹
        calc a⁻¹ * b = a⁻¹ * (b * a⁻¹) * a := by simp [mul_assoc]
          _ = a⁻¹ * (a * b⁻¹)⁻¹ * a := by rw [mul_inv_rev, inv_inv]
          _ = (a * b⁻¹)⁻¹ * a⁻¹ * a := by rw [← hc]
          _ = (a * b⁻¹)⁻¹ := by simp [mul_assoc]
      rwa [heq]
  | rel r _ => exact nomatch r
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    simp only [trQuot, FirstOrder.Language.BoundedFormula.realize_imp]
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | all φ ih =>
    intro xs
    simp only [trQuot, FirstOrder.Language.BoundedFormula.realize_all]
    constructor
    · intro h x
      have hx := h (x : H ⧸ Subgroup.center H)
      have hsnoc : Fin.snoc (α := fun _ => H ⧸ Subgroup.center H)
            (fun i => (xs i : H ⧸ Subgroup.center H)) (x : H ⧸ Subgroup.center H) =
          fun i => ((Fin.snoc (α := fun _ => H) xs x i : H) : H ⧸ Subgroup.center H) := by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      rw [hsnoc] at hx
      exact (ih (Fin.snoc (α := fun _ => H) xs x)).mp hx
    · intro h q
      rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
      have hsnoc : Fin.snoc (α := fun _ => H ⧸ Subgroup.center H)
            (fun i => (xs i : H ⧸ Subgroup.center H)) (x : H ⧸ Subgroup.center H) =
          fun i => ((Fin.snoc (α := fun _ => H) xs x i : H) : H ⧸ Subgroup.center H) := by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      rw [hsnoc]
      exact (ih (Fin.snoc (α := fun _ => H) xs x)).mpr (h x)

private lemma elementarilyEquivalent_quotient_center {W G : Type} [Group W] [Group G]
    (heq : @FirstOrder.Language.ElementarilyEquivalent L W G
      (OMA.S_arxiv_2407_01164.groupStructure W)
      (OMA.S_arxiv_2407_01164.groupStructure G)) :
    @FirstOrder.Language.ElementarilyEquivalent L (W ⧸ Subgroup.center W) (G ⧸ Subgroup.center G)
      (OMA.S_arxiv_2407_01164.groupStructure (W ⧸ Subgroup.center W))
      (OMA.S_arxiv_2407_01164.groupStructure (G ⧸ Subgroup.center G)) := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure W
  let _ := OMA.S_arxiv_2407_01164.groupStructure G
  let _ := OMA.S_arxiv_2407_01164.groupStructure (W ⧸ Subgroup.center W)
  let _ := OMA.S_arxiv_2407_01164.groupStructure (G ⧸ Subgroup.center G)
  rw [FirstOrder.Language.elementarilyEquivalent_iff]
  intro φ
  have hW : (W ⧸ Subgroup.center W) ⊨ φ ↔ W ⊨ trQuot φ := by
    simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
    have h := realize_trQuot (H := W) φ (default : Fin 0 → W)
    have h0 : (fun i : Fin 0 => ((default : Fin 0 → W) i : W ⧸ Subgroup.center W)) =
        (default : Fin 0 → (W ⧸ Subgroup.center W)) := funext fun i => Fin.elim0 i
    rw [h0] at h
    convert h using 2
  have hG : (G ⧸ Subgroup.center G) ⊨ φ ↔ G ⊨ trQuot φ := by
    simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
    have h := realize_trQuot (H := G) φ (default : Fin 0 → G)
    have h0 : (fun i : Fin 0 => ((default : Fin 0 → G) i : G ⧸ Subgroup.center G)) =
        (default : Fin 0 → (G ⧸ Subgroup.center G)) := funext fun i => Fin.elim0 i
    rw [h0] at h
    convert h using 2
  exact hW.trans ((heq.realize_sentence (trQuot φ)).trans hG.symm)

private lemma mulEquiv_center_of_finite {W G : Type} [Group W] [Group G]
    (hfin : Finite (Subgroup.center W))
    (heq : @FirstOrder.Language.ElementarilyEquivalent L W G
      (OMA.S_arxiv_2407_01164.groupStructure W)
      (OMA.S_arxiv_2407_01164.groupStructure G)) :
    Nonempty (Subgroup.center W ≃* Subgroup.center G) := by
  let _ : Fintype (Subgroup.center W) := Fintype.ofFinite (Subgroup.center W)
  let _ : DecidableEq (Subgroup.center W) := Classical.decEq (Subgroup.center W)
  let _ := OMA.S_arxiv_2407_01164.groupStructure W
  let _ := OMA.S_arxiv_2407_01164.groupStructure G
  let m : ℕ := Fintype.card (Subgroup.center W)
  let e : Fin m ≃ Subgroup.center W := (Fintype.equivFin (Subgroup.center W)).symm
  let φ_mem : L.BoundedFormula Empty m :=
    FirstOrder.Language.BoundedFormula.iInf fun i : Fin m => fInCenter (tVar i)
  let φ_inj : L.BoundedFormula Empty m :=
    FirstOrder.Language.BoundedFormula.iInf fun p : Fin m × Fin m =>
      if p.1 = p.2 then ⊤ else ((tVar p.1).bdEqual (tVar p.2)).not
  let φ_surj : L.BoundedFormula Empty m :=
    FirstOrder.Language.BoundedFormula.all <|
      (fInCenter (tVar (Fin.last m))).imp <|
        FirstOrder.Language.BoundedFormula.iSup fun i : Fin m =>
          (tVar (Fin.last m)).bdEqual (tVar (Fin.castSucc i))
  let φ_mul : L.BoundedFormula Empty m :=
    FirstOrder.Language.BoundedFormula.iInf fun p : Fin m × Fin m =>
      (tMul (tVar p.1) (tVar p.2)).bdEqual (tVar (e.symm (e p.1 * e p.2)))
  let ψ : L.Sentence := (φ_mem ⊓ φ_inj ⊓ φ_surj ⊓ φ_mul).exs
  have hreal : ∀ (H : Type) [Group H],
      @FirstOrder.Language.Sentence.Realize L H (OMA.S_arxiv_2407_01164.groupStructure H) ψ ↔
      ∃ xs : Fin m → H,
        (∀ i : Fin m, xs i ∈ Subgroup.center H) ∧
        (∀ i j : Fin m, i ≠ j → xs i ≠ xs j) ∧
        (∀ y : H, y ∈ Subgroup.center H → ∃ i : Fin m, y = xs i) ∧
        (∀ i j : Fin m, xs i * xs j = xs (e.symm (e i * e j))) := by
    intro H _
    let _ := OMA.S_arxiv_2407_01164.groupStructure H
    simp only [ψ, φ_mem, φ_inj, φ_surj, φ_mul,
      FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.BoundedFormula.realize_exs,
      FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_iInf,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_iSup,
      FirstOrder.Language.BoundedFormula.realize_bdEqual,
      realize_fInCenter, realize_tMul, realize_tVar, Fin.snoc_last, Fin.snoc_castSucc]
    refine exists_congr fun xs => ?_
    constructor
    · rintro ⟨⟨⟨hmem, hinj⟩, hsurj⟩, hmul⟩
      refine ⟨hmem, fun i j hij => ?_, hsurj, fun i j => hmul (i, j)⟩
      have h := hinj (i, j)
      simp only [hij, ↓reduceIte, FirstOrder.Language.BoundedFormula.realize_not,
        FirstOrder.Language.BoundedFormula.realize_bdEqual, realize_tVar] at h
      exact h
    · rintro ⟨hmem, hinj, hsurj, hmul⟩
      refine ⟨⟨⟨hmem, fun p => ?_⟩, hsurj⟩, fun p => hmul p.1 p.2⟩
      by_cases hp : p.1 = p.2
      · simp [hp]
      · simp only [hp, ↓reduceIte, FirstOrder.Language.BoundedFormula.realize_not,
          FirstOrder.Language.BoundedFormula.realize_bdEqual, realize_tVar]
        exact hinj p.1 p.2 hp
  have hW : W ⊨ ψ := by
    rw [hreal W]
    refine ⟨fun i => (e i).1, fun i => (e i).2,
      fun i j hij h => hij (e.injective (Subtype.ext h)),
      fun y hy => ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩).symm⟩,
      fun i j => congrArg Subtype.val (e.apply_symm_apply (e i * e j)).symm⟩
  have hG : G ⊨ ψ := (heq.realize_sentence ψ).mp hW
  rw [hreal G] at hG
  rcases hG with ⟨xs, hmem, hinj, hsurj, hmul⟩
  let f : Subgroup.center W → Subgroup.center G :=
    fun z => ⟨xs (e.symm z), hmem (e.symm z)⟩
  have hf_mul : ∀ z₁ z₂ : Subgroup.center W, f (z₁ * z₂) = f z₁ * f z₂ := by
    intro z₁ z₂
    apply Subtype.ext
    have h := hmul (e.symm z₁) (e.symm z₂)
    rw [e.apply_symm_apply z₁, e.apply_symm_apply z₂] at h
    exact h.symm
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ hz
    have hv : xs (e.symm z₁) = xs (e.symm z₂) := congrArg Subtype.val hz
    have hi : e.symm z₁ = e.symm z₂ := by
      by_contra hne
      exact hinj _ _ hne hv
    exact e.symm.injective hi
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rcases hsurj y hy with ⟨i, rfl⟩
    refine ⟨e i, Subtype.ext ?_⟩
    simp [f]
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f hf_mul) ⟨hf_inj, hf_surj⟩⟩

private def sentSqInCenter : L.Sentence :=
  FirstOrder.Language.BoundedFormula.all <|
    (fInCenter (tMul (tVar (0 : Fin 1)) (tVar (0 : Fin 1)))).imp <|
      (tMul (tVar (0 : Fin 1)) (tVar (0 : Fin 1))).bdEqual tOne

private lemma realize_sentSqInCenter (M : Type) [Group M] :
    @FirstOrder.Language.Sentence.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      sentSqInCenter ↔ ∀ x : M, x * x ∈ Subgroup.center M → x * x = 1 := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure M
  simp only [sentSqInCenter, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_bdEqual,
    realize_fInCenter, realize_tMul, realize_tOne, realize_tVar]
  rfl

private lemma finitelyTorsionGenerated_quotient_center {G : Type} [Group G]
    (hftg : OMA.S_arxiv_2407_01164.FinitelyTorsionGenerated G) :
    OMA.S_arxiv_2407_01164.FinitelyTorsionGenerated (G ⧸ Subgroup.center G) := by
  classical
  rcases hftg with ⟨s, hs_gen, hs_tor⟩
  let q : G →* (G ⧸ Subgroup.center G) := QuotientGroup.mk' (Subgroup.center G)
  refine ⟨s.image q, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    rcases QuotientGroup.mk_surjective x with ⟨g, rfl⟩
    have hg : g ∈ Subgroup.closure (s : Set G) := hs_gen.symm ▸ Subgroup.mem_top g
    have hmap : Subgroup.map q (Subgroup.closure (s : Set G)) =
        Subgroup.closure (q '' (s : Set G)) := MonoidHom.map_closure q (s : Set G)
    have hmem : q g ∈ Subgroup.closure ((s.image q : Finset (G ⧸ Subgroup.center G)) : Set (G ⧸ Subgroup.center G)) := by
      rw [Finset.coe_image, ← hmap]
      exact ⟨g, hg, rfl⟩
    exact hmem
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨g, hg, rfl⟩
    rcases isOfFinOrder_iff_pow_eq_one.mp (hs_tor g hg) with ⟨n, hn, hpow⟩
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩

/-! ### Part 4: `DihedralGroup 0` Rigidity & Central-Product Splitting (`C₂^k × D_∞`) -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2407.01164.R1.H1.lean (via LTS Wiki)
private def InA {M : Type} [Group M] (g : M) : Prop :=
  g = 1 ∨ g * g ≠ 1

private def fInA {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : L.BoundedFormula Empty n :=
  (t.bdEqual tOne) ⊔ ((tMul t t).bdEqual tOne).not

private lemma realize_fInA {M : Type} [Group M] {n : ℕ} (xs : Fin n → M)
    (t : L.Term (Empty ⊕ Fin n)) :
    @FirstOrder.Language.BoundedFormula.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
      Empty n (fInA t) default xs ↔
      InA (@FirstOrder.Language.Term.realize L M (OMA.S_arxiv_2407_01164.groupStructure M)
        (Empty ⊕ Fin n) (Sum.elim default xs) t) := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure M
  simp only [fInA, InA, FirstOrder.Language.BoundedFormula.realize_sup,
    FirstOrder.Language.BoundedFormula.realize_not,
    FirstOrder.Language.BoundedFormula.realize_bdEqual,
    realize_tOne, realize_tMul]

private def z0 (k : ZMod 0) : ℤ := k
private def iz0 (k : ℤ) : ZMod 0 := k

private lemma inA_dihedral_iff (g : DihedralGroup 0) :
    InA g ↔ ∃ i : ZMod 0, g = DihedralGroup.r i := by
  cases g with
  | r i =>
    refine ⟨fun _ => ⟨i, rfl⟩, fun _ => ?_⟩
    by_cases hi : z0 i = 0
    · left; have hi0 : i = 0 := hi; subst hi0; rfl
    · right
      intro h
      rw [DihedralGroup.r_mul_r, DihedralGroup.one_def, DihedralGroup.r.injEq] at h
      have h0 : z0 i + z0 i = 0 := h
      omega
  | sr i =>
    constructor
    · rintro (h | h)
      · cases h
      · exact absurd (DihedralGroup.sr_mul_self i) h
    · rintro ⟨_, hi'⟩; cases hi'

private def sentD1 : L.Sentence :=
  FirstOrder.Language.BoundedFormula.all <|
    FirstOrder.Language.BoundedFormula.all <|
      (fInA (tVar (0 : Fin 2))).imp <|
        (fInA (tVar (1 : Fin 2))).imp <|
          fInA (tMul (tVar (0 : Fin 2)) (tVar (1 : Fin 2))) ⊓
            (tMul (tVar (0 : Fin 2)) (tVar (1 : Fin 2))).bdEqual
              (tMul (tVar (1 : Fin 2)) (tVar (0 : Fin 2)))

private def sentD2a : L.Sentence :=
  FirstOrder.Language.BoundedFormula.ex <|
    (fInA (tVar (0 : Fin 1))).not ⊓
      FirstOrder.Language.BoundedFormula.all
        (fInA (tVar (1 : Fin 2)) ⊔ fInA (tMul (tVar (0 : Fin 2)) (tVar (1 : Fin 2))))

private def sentD2b : L.Sentence :=
  FirstOrder.Language.BoundedFormula.all <|
    FirstOrder.Language.BoundedFormula.all <|
      (fInA (tVar (0 : Fin 2))).not.imp <|
        (fInA (tVar (1 : Fin 2))).imp <|
          (tMul (tMul (tVar (0 : Fin 2)) (tVar (1 : Fin 2))) (tVar (0 : Fin 2))).bdEqual
            (tInv (tVar (1 : Fin 2)))

private def sentD3 (k : ℕ) : L.Sentence :=
  FirstOrder.Language.BoundedFormula.all <|
    (fInA (tVar (0 : Fin 1))).imp <|
      ((tPow (tVar (0 : Fin 1)) (k + 1)).bdEqual tOne).imp <|
        (tVar (0 : Fin 1)).bdEqual tOne

private def sentD4 : L.Sentence :=
  FirstOrder.Language.BoundedFormula.ex <|
    fInA (tVar (0 : Fin 1)) ⊓
      (FirstOrder.Language.BoundedFormula.all <|
        (fInA (tVar (1 : Fin 2))).imp <|
          ((tMul (tVar (1 : Fin 2)) (tVar (1 : Fin 2))).bdEqual (tVar (0 : Fin 2))).not) ⊓
      (FirstOrder.Language.BoundedFormula.all <|
        (fInA (tVar (1 : Fin 2))).imp <|
          (FirstOrder.Language.BoundedFormula.ex <|
            fInA (tVar (2 : Fin 3)) ⊓
              (tMul (tVar (2 : Fin 3)) (tVar (2 : Fin 3))).bdEqual (tVar (1 : Fin 3))) ⊔
          (FirstOrder.Language.BoundedFormula.ex <|
            fInA (tVar (2 : Fin 3)) ⊓
              (tMul (tMul (tVar (2 : Fin 3)) (tVar (2 : Fin 3))) (tVar (0 : Fin 3))).bdEqual
                (tVar (1 : Fin 3))))

private lemma mulEquiv_dihedralGroup_zero_of_equiv {H : Type} [Group H]
    (hftg : OMA.S_arxiv_2407_01164.FinitelyTorsionGenerated H)
    (heqDH : @FirstOrder.Language.ElementarilyEquivalent L (DihedralGroup 0) H
      (OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0))
      (OMA.S_arxiv_2407_01164.groupStructure H)) :
    Nonempty (DihedralGroup 0 ≃* H) := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0)
  let _ := OMA.S_arxiv_2407_01164.groupStructure H
  have hrealD1 : ∀ (M : Type) [Group M],
      @FirstOrder.Language.Sentence.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M) sentD1 ↔
        ∀ x y : M, InA x → InA y → InA (x * y) ∧ x * y = y * x := by
    intro M _
    let _ := OMA.S_arxiv_2407_01164.groupStructure M
    simp only [sentD1, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_all, FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_inf, FirstOrder.Language.BoundedFormula.realize_bdEqual,
      realize_fInA, realize_tMul, realize_tVar]
    rfl
  have hrealD2a : ∀ (M : Type) [Group M],
      @FirstOrder.Language.Sentence.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M) sentD2a ↔
        ∃ s : M, ¬ InA s ∧ ∀ g : M, InA g ∨ InA (s * g) := by
    intro M _
    let _ := OMA.S_arxiv_2407_01164.groupStructure M
    simp only [sentD2a, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_ex, FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_not, FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_sup, realize_fInA, realize_tMul, realize_tVar]
    rfl
  have hrealD2b : ∀ (M : Type) [Group M],
      @FirstOrder.Language.Sentence.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M) sentD2b ↔
        ∀ t a : M, ¬ InA t → InA a → t * a * t = a⁻¹ := by
    intro M _
    let _ := OMA.S_arxiv_2407_01164.groupStructure M
    simp only [sentD2b, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_all, FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_not, FirstOrder.Language.BoundedFormula.realize_bdEqual,
      realize_fInA, realize_tMul, realize_tInv, realize_tVar]
    rfl
  have hrealD3 : ∀ (M : Type) [Group M] (k : ℕ),
      @FirstOrder.Language.Sentence.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M) (sentD3 k) ↔
        ∀ a : M, InA a → a ^ (k + 1) = 1 → a = 1 := by
    intro M _ k
    let _ := OMA.S_arxiv_2407_01164.groupStructure M
    simp only [sentD3, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_all, FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_bdEqual, realize_fInA, realize_tPow, realize_tOne,
      realize_tVar]
    rfl
  have hrealD4 : ∀ (M : Type) [Group M],
      @FirstOrder.Language.Sentence.Realize L M (OMA.S_arxiv_2407_01164.groupStructure M) sentD4 ↔
        ∃ u : M, InA u ∧ (∀ x : M, InA x → x * x ≠ u) ∧
          (∀ a : M, InA a → (∃ x : M, InA x ∧ x * x = a) ∨ (∃ x : M, InA x ∧ x * x * u = a)) := by
    intro M _
    let _ := OMA.S_arxiv_2407_01164.groupStructure M
    simp only [sentD4, FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_ex, FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_all, FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_not, FirstOrder.Language.BoundedFormula.realize_sup,
      FirstOrder.Language.BoundedFormula.realize_bdEqual, realize_fInA, realize_tMul, realize_tVar]
    refine exists_congr fun u => ?_
    simp only [and_assoc]
    rfl
  have hS1 : ∀ x y : H, InA x → InA y → InA (x * y) ∧ x * y = y * x := by
    refine (hrealD1 H).mp ((heqDH.realize_sentence sentD1).mp ((hrealD1 (DihedralGroup 0)).mpr ?_))
    intro x y hx hy
    rcases (inA_dihedral_iff x).mp hx with ⟨i, rfl⟩
    rcases (inA_dihedral_iff y).mp hy with ⟨j, rfl⟩
    exact ⟨(inA_dihedral_iff _).mpr ⟨i + j, rfl⟩, by rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]⟩
  have hS2a : ∃ s : H, ¬ InA s ∧ ∀ g : H, InA g ∨ InA (s * g) := by
    refine (hrealD2a H).mp ((heqDH.realize_sentence sentD2a).mp ((hrealD2a (DihedralGroup 0)).mpr ?_))
    refine ⟨DihedralGroup.sr 0, (fun h => by
        rcases (inA_dihedral_iff _).mp h with ⟨_, h'⟩
        cases h'),
      fun g => ?_⟩
    cases g with
    | r i => exact Or.inl ((inA_dihedral_iff _).mpr ⟨i, rfl⟩)
    | sr i => exact Or.inr ((inA_dihedral_iff _).mpr ⟨i - 0, rfl⟩)
  have hS2b : ∀ t a : H, ¬ InA t → InA a → t * a * t = a⁻¹ := by
    refine (hrealD2b H).mp ((heqDH.realize_sentence sentD2b).mp ((hrealD2b (DihedralGroup 0)).mpr ?_))
    intro t a ht ha
    rcases (inA_dihedral_iff a).mp ha with ⟨j, rfl⟩
    cases t with
    | r i => exact absurd ((inA_dihedral_iff _).mpr ⟨i, rfl⟩) ht
    | sr i => rw [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.inv_r, DihedralGroup.r.injEq]; ring
  have hS3 : ∀ (k : ℕ) (a : H), InA a → a ^ (k + 1) = 1 → a = 1 := fun k => by
    refine (hrealD3 H k).mp ((heqDH.realize_sentence (sentD3 k)).mp ((hrealD3 (DihedralGroup 0) k).mpr ?_))
    intro a ha hpow
    rcases (inA_dihedral_iff a).mp ha with ⟨i, rfl⟩
    rw [DihedralGroup.r_pow, DihedralGroup.one_def, DihedralGroup.r.injEq] at hpow
    have hi : z0 i * ((k + 1 : ℕ) : ℤ) = 0 := hpow
    have hi0 : i = 0 := (mul_eq_zero.mp hi).resolve_right (by positivity)
    subst hi0; rfl
  have hS4 : ∃ u : H, InA u ∧ (∀ x : H, InA x → x * x ≠ u) ∧
      (∀ a : H, InA a → (∃ x : H, InA x ∧ x * x = a) ∨ (∃ x : H, InA x ∧ x * x * u = a)) := by
    refine (hrealD4 H).mp ((heqDH.realize_sentence sentD4).mp ((hrealD4 (DihedralGroup 0)).mpr ?_))
    refine ⟨DihedralGroup.r 1, (inA_dihedral_iff _).mpr ⟨1, rfl⟩, ?_, ?_⟩
    · intro x hx hsq
      rcases (inA_dihedral_iff x).mp hx with ⟨i, rfl⟩
      rw [DihedralGroup.r_mul_r, DihedralGroup.r.injEq] at hsq
      have h : z0 i + z0 i = 1 := hsq
      omega
    · intro a ha
      rcases (inA_dihedral_iff a).mp ha with ⟨j, rfl⟩
      rcases Int.even_or_odd (z0 j) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨DihedralGroup.r (iz0 k), (inA_dihedral_iff _).mpr ⟨iz0 k, rfl⟩,
          by rw [DihedralGroup.r_mul_r, DihedralGroup.r.injEq]; exact hk.symm⟩
      · exact Or.inr ⟨DihedralGroup.r (iz0 k), (inA_dihedral_iff _).mpr ⟨iz0 k, rfl⟩,
          by rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, DihedralGroup.r.injEq]; change k + k + 1 = z0 j; omega⟩
  let A : Subgroup H :=
    { carrier := {g : H | InA g}
      one_mem' := Or.inl rfl
      mul_mem' := fun hx hy => (hS1 _ _ hx hy).1
      inv_mem' := fun {x} hx => by
        rcases hx with rfl | hx2
        · exact Or.inl inv_one
        · right
          intro hinv
          apply hx2
          simpa [mul_inv_rev] using congrArg Inv.inv hinv }
  have hnotA_sq : ∀ t : H, t ∉ A → t * t = 1 := fun t ht => by
    by_contra hne; exact ht (Or.inr hne)
  have hnotA_inv : ∀ t : H, t ∉ A → t⁻¹ = t := fun t ht =>
    inv_eq_of_mul_eq_one_right (hnotA_sq t ht)
  have hnotA_mul : ∀ x y : H, x ∉ A → y ∉ A → x * y ∈ A := by
    rcases hS2a with ⟨s1, hs1, hcov⟩
    intro x y hx hy
    have hprod := A.mul_mem (A.inv_mem ((hcov x).resolve_left hx)) ((hcov y).resolve_left hy)
    have heq : (s1 * x)⁻¹ * (s1 * y) = x * y := by
      rw [mul_inv_rev, hnotA_inv x hx, mul_assoc, ← mul_assoc s1⁻¹ s1 y, inv_mul_cancel, one_mul]
    rwa [heq] at hprod
  classical
  rcases hftg with ⟨S, hS_gen, hS_tor⟩
  have hS_notA : ∀ s ∈ S, s ≠ 1 → s ∉ A := by
    intro s hs hne hsA
    rcases isOfFinOrder_iff_pow_eq_one.mp (hS_tor s hs) with ⟨n, hn, hpow⟩
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ k => exact hne (hS3 k s hsA hpow)
  have hex_s0 : ∃ s0 ∈ S, s0 ∉ A := by
    by_contra hall
    push Not at hall
    have hle : Subgroup.closure (S : Set H) ≤ A := (Subgroup.closure_le A).mpr hall
    rw [hS_gen] at hle
    rcases hS2a with ⟨s1, hs1, _⟩
    exact hs1 (hle (Subgroup.mem_top s1))
  rcases hex_s0 with ⟨s0, _, hs0_notA⟩
  have hs0_sq : s0 * s0 = 1 := hnotA_sq s0 hs0_notA
  have hs0_inv : s0⁻¹ = s0 := hnotA_inv s0 hs0_notA
  let T : Finset H := S.image (fun s => if s = 1 then 1 else s0 * s)
  have hT_sub : (T : Set H) ⊆ A := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨s, hs, rfl⟩
    by_cases hs1 : s = 1
    · simp [hs1]
    · simp only [hs1, ↓reduceIte]
      exact hnotA_mul s0 s hs0_notA (hS_notA s hs hs1)
  let K : Subgroup H := Subgroup.closure (T : Set H)
  have hK_le_A : K ≤ A := (Subgroup.closure_le A).mpr hT_sub
  have hK_conj : ∀ k ∈ K, s0 * k * s0 = k⁻¹ := fun k hk => hS2b s0 k hs0_notA (hK_le_A hk)
  have hK_cov : ∀ g : H, g ∈ K ∨ s0 * g ∈ K := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set H) := hS_gen.symm ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction (p := fun x _ => x ∈ K ∨ s0 * x ∈ K) ?_ ?_ ?_ ?_ hg
    · intro s hs
      by_cases hs1 : s = 1
      · exact Or.inl (hs1 ▸ K.one_mem)
      · exact Or.inr (Subgroup.subset_closure (Finset.mem_image.mpr ⟨s, hs, by simp [hs1]⟩))
    · exact Or.inl K.one_mem
    · intro x y _ _ hx hy
      rcases hx with hxK | hxK <;> rcases hy with hyK | hyK
      · exact Or.inl (K.mul_mem hxK hyK)
      · right
        have hstep : s0 * (x * y) = x⁻¹ * (s0 * y) := by
          calc s0 * (x * y) = (s0 * x) * ((s0 * s0) * y) := by rw [hs0_sq, one_mul, mul_assoc]
            _ = (s0 * x * s0) * (s0 * y) := by simp only [mul_assoc]
            _ = x⁻¹ * (s0 * y) := by rw [hK_conj x hxK]
        rw [hstep]; exact K.mul_mem (K.inv_mem hxK) hyK
      · right; rw [← mul_assoc]; exact K.mul_mem hxK hyK
      · left
        have hstep : x * y = (s0 * x)⁻¹ * (s0 * y) := by
          calc x * y = (s0 * s0) * x * ((s0 * s0) * y) := by rw [hs0_sq, one_mul, one_mul]
            _ = (s0 * (s0 * x) * s0) * (s0 * y) := by simp only [mul_assoc]
            _ = (s0 * x)⁻¹ * (s0 * y) := by rw [hK_conj (s0 * x) hxK]
        rw [hstep]; exact K.mul_mem (K.inv_mem hxK) hyK
    · intro x _ hx
      rcases hx with hxK | hxK
      · exact Or.inl (K.inv_mem hxK)
      · right
        have hk : s0 * (s0 * x)⁻¹ * s0 = s0 * x := by
          rw [hK_conj (s0 * x)⁻¹ (K.inv_mem hxK), inv_inv]
        have h1 : s0 * (s0 * x)⁻¹ * s0 = s0 * x⁻¹ := by
          rw [mul_inv_rev, hs0_inv]
          calc s0 * (x⁻¹ * s0) * s0 = s0 * x⁻¹ * (s0 * s0) := by simp only [mul_assoc]
            _ = s0 * x⁻¹ := by rw [hs0_sq, mul_one]
        rwa [← h1, hk]
  have hA_eq_K : A = K := le_antisymm (fun h hh => (hK_cov h).resolve_right fun hs0hK =>
    hs0_notA (by simpa [mul_assoc] using A.mul_mem (hK_le_A hs0hK) (A.inv_mem hh))) hK_le_A
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := fun a b => Subtype.ext (hS1 a.1 b.1 a.2 b.2).2 }
  let M := Additive A
  let TA : Finset M := T.attach.image fun t => Additive.ofMul (⟨t.1, hT_sub t.2⟩ : A)
  have hM_span : Submodule.span ℤ (TA : Set M) = ⊤ := by
    rw [eq_top_iff]
    intro m _
    have hmK : (Additive.toMul m : A).1 ∈ K := hA_eq_K ▸ (Additive.toMul m : A).2
    have hmem_span : ∀ g : H, g ∈ K →
        ∀ hg : g ∈ A, Additive.ofMul (⟨g, hg⟩ : A) ∈ Submodule.span ℤ (TA : Set M) := by
      intro g hgK
      refine Subgroup.closure_induction
        (p := fun x _ => ∀ hx : x ∈ A, Additive.ofMul (⟨x, hx⟩ : A) ∈ Submodule.span ℤ (TA : Set M))
        ?_ ?_ ?_ ?_ hgK
      · intro x hxT _
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨⟨x, hxT⟩, Finset.mem_attach _ _, rfl⟩)
      · intro _; exact Submodule.zero_mem _
      · intro x y hxK hyK ihx ihy _
        exact Submodule.add_mem _ (ihx (hK_le_A hxK)) (ihy (hK_le_A hyK))
      · intro x hxK ihx _
        exact Submodule.neg_mem _ (ihx (hK_le_A hxK))
    exact hmem_span _ hmK (Additive.toMul m : A).2
  have _ : Module.Finite ℤ M := ⟨⟨TA, hM_span⟩⟩
  have _ : Module.IsTorsionFree ℤ M := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro c m hcm
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have hpow : (Additive.toMul m : A).1 ^ c = 1 :=
        congrArg Subtype.val (congrArg Additive.toMul hcm)
      have hnat : (Additive.toMul m : A).1 ^ c.natAbs = 1 := by
        rcases Int.natAbs_eq c with hpos | hneg
        · rwa [hpos, zpow_natCast] at hpow
        · have hneg' : c = -((c.natAbs : ℕ) : ℤ) := by omega
          rwa [hneg', zpow_neg, zpow_natCast, inv_eq_one] at hpow
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Int.natAbs_pos.mpr hc))
      rw [hk] at hnat
      exact Additive.toMul.injective (Subtype.ext (hS3 k _ (Additive.toMul m : A).2 hnat))
  obtain ⟨r, b⟩ : Σ r : ℕ, Module.Basis (Fin r) ℤ M := Module.basisOfFiniteTypeTorsionFree'
  let eM : M ≃ₗ[ℤ] (Fin r → ℤ) := b.equivFun
  rcases hS4 with ⟨uH, huA, hu_nonsq, hu_cov⟩
  let uM : M := Additive.ofMul (⟨uH, huA⟩ : A)
  let v : Fin r → ℤ := eM uM
  have hv_nonsq : ∀ x : Fin r → ℤ, x + x ≠ v := by
    intro x hxx
    let xM : M := eM.symm x
    have hxM : xM + xM = uM := eM.injective (by rw [map_add, LinearEquiv.apply_symm_apply]; exact hxx)
    exact hu_nonsq _ (Additive.toMul xM : A).2 (congrArg (fun z : M => (Additive.toMul z : A).1) hxM)
  have hv_cov : ∀ a : Fin r → ℤ, (∃ x : Fin r → ℤ, x + x = a) ∨
      (∃ x : Fin r → ℤ, x + x + v = a) := by
    intro a
    let aM : M := eM.symm a
    rcases hu_cov (Additive.toMul aM : A).1 (Additive.toMul aM : A).2 with
      ⟨xH, hxA, hxsq⟩ | ⟨xH, hxA, hxsq⟩
    · let xM : M := Additive.ofMul (⟨xH, hxA⟩ : A)
      refine Or.inl ⟨eM xM, ?_⟩
      rw [← map_add, show xM + xM = aM from Additive.toMul.injective (Subtype.ext hxsq),
        LinearEquiv.apply_symm_apply]
    · let xM : M := Additive.ofMul (⟨xH, hxA⟩ : A)
      refine Or.inr ⟨eM xM, ?_⟩
      rw [← map_add, ← map_add, show xM + xM + uM = aM from Additive.toMul.injective (Subtype.ext hxsq),
        LinearEquiv.apply_symm_apply]
  have hr_ne_zero : r ≠ 0 := fun hr0 => by
    subst hr0; exact hv_nonsq 0 (funext fun i => Fin.elim0 i)
  have hr_le_one : r ≤ 1 := by
    by_contra hgt
    have hr2 : 2 ≤ r := by omega
    have hex_odd : ∃ i0 : Fin r, v i0 % 2 ≠ 0 := by
      by_contra hall_even
      push Not at hall_even
      exact hv_nonsq (fun i => v i / 2) (funext fun i => by have hi := hall_even i; dsimp; omega)
    rcases hex_odd with ⟨i0, hi0⟩
    let i1 : Fin r := if i0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi1_ne : i1 ≠ i0 := by
      dsimp only [i1]
      split_ifs with h0
      · rw [h0]; intro h; have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega
      · exact Ne.symm h0
    let a : Fin r → ℤ := fun i => if i = i1 then 1 else 0
    rcases hv_cov a with ⟨x, hx⟩ | ⟨x, hx⟩
    · have h1 := congrFun hx i1; dsimp [a] at h1; omega
    · have h0 := congrFun hx i0; dsimp [a] at h0; rw [if_neg (Ne.symm hi1_ne)] at h0; omega
  have hr_eq_one : r = 1 := by omega
  subst hr_eq_one
  let eZ : M ≃ₗ[ℤ] ℤ := eM.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  let f : ℤ → H := fun k => (Additive.toMul (eZ.symm k) : A).1
  have hf_mem : ∀ k : ℤ, f k ∈ A := fun k => (Additive.toMul (eZ.symm k) : A).2
  have hf_add : ∀ i j : ℤ, f (i + j) = f i * f j := fun i j => by dsimp [f]; rw [map_add]; rfl
  have hf_neg : ∀ i : ℤ, f (-i) = (f i)⁻¹ := fun i => by dsimp [f]; rw [map_neg]; rfl
  have hf_inj : Function.Injective f := fun i j hij =>
    eZ.symm.injective (Additive.toMul.injective (Subtype.ext hij))
  have hf_conj : ∀ k : ℤ, s0 * f k * s0 = f (-k) := fun k => by
    rw [hf_neg]; exact hS2b s0 (f k) hs0_notA (hf_mem k)
  have hf_mul_s0 : ∀ k : ℤ, f k * s0 = s0 * f (-k) := fun k => by
    calc f k * s0 = (s0 * s0) * (f k * s0) := by rw [hs0_sq, one_mul]
      _ = s0 * (s0 * f k * s0) := by simp only [mul_assoc]
      _ = s0 * f (-k) := by rw [hf_conj k]
  let φFun : DihedralGroup 0 → H
    | DihedralGroup.r k => f (z0 k)
    | DihedralGroup.sr k => s0 * f (z0 k)
  have hφ_mul : ∀ x y : DihedralGroup 0, φFun (x * y) = φFun x * φFun y := by
    rintro (i | i) (j | j)
    · exact hf_add (z0 i) (z0 j)
    · show s0 * f (z0 j - z0 i) = f (z0 i) * (s0 * f (z0 j))
      calc s0 * f (z0 j - z0 i) = s0 * f (-z0 i + z0 j) := by rw [sub_eq_neg_add]
        _ = (s0 * f (-z0 i)) * f (z0 j) := by rw [hf_add, mul_assoc]
        _ = (f (z0 i) * s0) * f (z0 j) := by rw [hf_mul_s0]
        _ = f (z0 i) * (s0 * f (z0 j)) := by rw [mul_assoc]
    · show s0 * f (z0 i + z0 j) = (s0 * f (z0 i)) * f (z0 j)
      rw [hf_add, mul_assoc]
    · show f (z0 j - z0 i) = (s0 * f (z0 i)) * (s0 * f (z0 j))
      calc f (z0 j - z0 i) = f (-z0 i + z0 j) := by rw [sub_eq_neg_add]
        _ = f (-z0 i) * f (z0 j) := hf_add (-z0 i) (z0 j)
        _ = (s0 * f (z0 i) * s0) * f (z0 j) := by rw [hf_conj]
        _ = (s0 * f (z0 i)) * (s0 * f (z0 j)) := by simp only [mul_assoc]
  have hφ_inj : Function.Injective φFun := by
    rintro (i | i) (j | j) hij
    · exact congrArg DihedralGroup.r (hf_inj hij)
    · exfalso; change f (z0 i) = s0 * f (z0 j) at hij
      exact hs0_notA (by
        have h1 : s0 = f (z0 i) * (f (z0 j))⁻¹ := by
          calc s0 = (s0 * f (z0 j)) * (f (z0 j))⁻¹ := by simp [mul_assoc]
            _ = f (z0 i) * (f (z0 j))⁻¹ := by rw [← hij]
        rw [h1]; exact A.mul_mem (hf_mem _) (A.inv_mem (hf_mem _)))
    · exfalso; change s0 * f (z0 i) = f (z0 j) at hij
      exact hs0_notA (by
        have h1 : s0 = f (z0 j) * (f (z0 i))⁻¹ := by
          calc s0 = (s0 * f (z0 i)) * (f (z0 i))⁻¹ := by simp [mul_assoc]
            _ = f (z0 j) * (f (z0 i))⁻¹ := by rw [hij]
        rw [h1]; exact A.mul_mem (hf_mem _) (A.inv_mem (hf_mem _)))
    · exact congrArg DihedralGroup.sr (hf_inj (mul_left_cancel hij))
  have hφ_surj : Function.Surjective φFun := by
    intro g
    by_cases hg : g ∈ A
    · refine ⟨DihedralGroup.r (iz0 (eZ (Additive.ofMul ⟨g, hg⟩))), ?_⟩
      change (Additive.toMul (eZ.symm (eZ (Additive.ofMul ⟨g, hg⟩))) : A).1 = g
      rw [LinearEquiv.symm_apply_apply]; rfl
    · have hs0g : s0 * g ∈ A := hnotA_mul s0 g hs0_notA hg
      refine ⟨DihedralGroup.sr (iz0 (eZ (Additive.ofMul ⟨s0 * g, hs0g⟩))), ?_⟩
      change s0 * (Additive.toMul (eZ.symm (eZ (Additive.ofMul ⟨s0 * g, hs0g⟩))) : A).1 = g
      rw [LinearEquiv.symm_apply_apply]
      calc s0 * (s0 * g) = (s0 * s0) * g := (mul_assoc s0 s0 g).symm
        _ = g := by rw [hs0_sq, one_mul]
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' φFun hφ_mul) ⟨hφ_inj, hφ_surj⟩⟩

private def dihedralCoxeterMatrix : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by simp
  off_diagonal i j h := by simp [h]

private def dihedralZeroMulEquiv : DihedralGroup 0 ≃* dihedralCoxeterMatrix.Group := by
  let M := dihedralCoxeterMatrix
  let W := M.Group
  let cs : CoxeterSystem M W := M.toCoxeterSystem
  let s0 : W := cs.simple 0
  let s1 : W := cs.simple 1
  have hs0_sq : s0 * s0 = 1 := cs.simple_mul_simple_self 0
  let f : Fin 2 → DihedralGroup 0 := fun i =>
    if i = 0 then DihedralGroup.sr 0 else DihedralGroup.sr 1
  have hf : M.IsLiftable f := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [M.diagonal i, pow_one]
      fin_cases i <;> simp [f]
    · have hoff : M i j = 0 := by simp [M, dihedralCoxeterMatrix, hij]
      rw [hoff, pow_zero]
  let φ : W →* DihedralGroup 0 := cs.lift ⟨f, hf⟩
  have hφ0 : φ s0 = DihedralGroup.sr 0 := by simp [φ, s0, f]
  have hφ1 : φ s1 = DihedralGroup.sr 1 := by simp [φ, s1, f]
  let t : W := s0 * s1
  have hconj : ∀ k : ℤ, s0 * t ^ k * s0 = t ^ (-k) := by
    have hconj1 : s0 * t * s0 = t⁻¹ := by
      calc s0 * t * s0 = (s0 * s0) * (s1 * s0) := by simp only [t, mul_assoc]
        _ = s1 * s0 := by rw [hs0_sq, one_mul]
        _ = s1⁻¹ * s0⁻¹ := by rw [cs.inv_simple 0, cs.inv_simple 1]
        _ = (s0 * s1)⁻¹ := (mul_inv_rev s0 s1).symm
    intro k
    have hmulaut := map_zpow (MulAut.conj s0) t k
    have hs0_inv : s0⁻¹ = s0 := cs.inv_simple 0
    simp only [MulAut.conj_apply, hs0_inv] at hmulaut
    rw [hmulaut, hconj1, inv_zpow, zpow_neg]
  have hmul_s0 : ∀ k : ℤ, t ^ k * s0 = s0 * t ^ (-k) := fun k => by
    calc t ^ k * s0 = (s0 * s0) * (t ^ k * s0) := by rw [hs0_sq, one_mul]
      _ = s0 * (s0 * t ^ k * s0) := by simp only [mul_assoc]
      _ = s0 * t ^ (-k) := by rw [hconj k]
  let ψFun : DihedralGroup 0 → W
    | DihedralGroup.r k => t ^ (z0 k)
    | DihedralGroup.sr k => s0 * t ^ (z0 k)
  have hψ_mul : ∀ x y : DihedralGroup 0, ψFun (x * y) = ψFun x * ψFun y := by
    rintro (i | i) (j | j)
    · exact zpow_add t (z0 i) (z0 j)
    · show s0 * t ^ (z0 j - z0 i) = t ^ (z0 i) * (s0 * t ^ (z0 j))
      calc s0 * t ^ (z0 j - z0 i) = s0 * t ^ (-z0 i + z0 j) := by rw [sub_eq_neg_add]
        _ = (s0 * t ^ (-z0 i)) * t ^ (z0 j) := by rw [zpow_add, mul_assoc]
        _ = (t ^ (z0 i) * s0) * t ^ (z0 j) := by rw [hmul_s0]
        _ = t ^ (z0 i) * (s0 * t ^ (z0 j)) := by rw [mul_assoc]
    · show s0 * t ^ (z0 i + z0 j) = (s0 * t ^ (z0 i)) * t ^ (z0 j)
      rw [zpow_add, mul_assoc]
    · show t ^ (z0 j - z0 i) = (s0 * t ^ (z0 i)) * (s0 * t ^ (z0 j))
      calc t ^ (z0 j - z0 i) = t ^ (-z0 i + z0 j) := by rw [sub_eq_neg_add]
        _ = t ^ (-z0 i) * t ^ (z0 j) := zpow_add t (-z0 i) (z0 j)
        _ = (s0 * t ^ (z0 i) * s0) * t ^ (z0 j) := by rw [hconj]
        _ = (s0 * t ^ (z0 i)) * (s0 * t ^ (z0 j)) := by simp only [mul_assoc]
  let ψ : DihedralGroup 0 →* W := MonoidHom.mk' ψFun hψ_mul
  have hψφ : ψ.comp φ = MonoidHom.id W := by
    apply cs.ext_simple
    intro i
    fin_cases i
    · change ψ (φ s0) = s0; rw [hφ0]; change s0 * t ^ (0 : ℤ) = s0; rw [zpow_zero, mul_one]
    · change ψ (φ s1) = s1; rw [hφ1]; change s0 * t ^ (1 : ℤ) = s1; rw [zpow_one]
      calc s0 * (s0 * s1) = (s0 * s0) * s1 := (mul_assoc s0 s0 s1).symm
        _ = s1 := by rw [hs0_sq, one_mul]
  have hφt : φ t = DihedralGroup.r 1 := by
    change φ (s0 * s1) = DihedralGroup.r 1
    rw [map_mul, hφ0, hφ1, DihedralGroup.sr_mul_sr]; simp
  have hφψ : ∀ x : DihedralGroup 0, φ (ψ x) = x := by
    rintro (k | k)
    · change φ (t ^ (z0 k)) = DihedralGroup.r k
      rw [map_zpow, hφt, DihedralGroup.r_one_zpow]; rfl
    · change φ (s0 * t ^ (z0 k)) = DihedralGroup.sr k
      rw [map_mul, hφ0, map_zpow, hφt, DihedralGroup.r_one_zpow, DihedralGroup.sr_mul_r, zero_add]; rfl
  exact
    { toFun := ψ
      invFun := φ
      left_inv := hφψ
      right_inv := fun w => DFunLike.congr_fun hψφ w
      map_mul' := ψ.map_mul' }

private lemma dihedralZeroMulEquiv_sr_zero :
    dihedralZeroMulEquiv (DihedralGroup.sr 0) = dihedralCoxeterMatrix.toCoxeterSystem.simple 0 := by
  change dihedralCoxeterMatrix.toCoxeterSystem.simple 0 *
      (dihedralCoxeterMatrix.toCoxeterSystem.simple 0 *
        dihedralCoxeterMatrix.toCoxeterSystem.simple 1) ^ (0 : ℤ) =
    dihedralCoxeterMatrix.toCoxeterSystem.simple 0
  rw [zpow_zero, mul_one]

private lemma dihedralZeroMulEquiv_sr_one :
    dihedralZeroMulEquiv (DihedralGroup.sr 1) = dihedralCoxeterMatrix.toCoxeterSystem.simple 1 := by
  change dihedralCoxeterMatrix.toCoxeterSystem.simple 0 *
      (dihedralCoxeterMatrix.toCoxeterSystem.simple 0 *
        dihedralCoxeterMatrix.toCoxeterSystem.simple 1) ^ (1 : ℤ) =
    dihedralCoxeterMatrix.toCoxeterSystem.simple 1
  rw [zpow_one, ← mul_assoc, dihedralCoxeterMatrix.toCoxeterSystem.simple_mul_simple_self, one_mul]

private lemma isCoxeterGroup_dihedralGroup_zero : IsCoxeterGroup (DihedralGroup 0) :=
  ⟨⟨Fin 2, dihedralCoxeterMatrix, ⟨⟨dihedralZeroMulEquiv⟩⟩⟩⟩

private lemma dihedralGroup_zero_center_eq_bot (d : DihedralGroup 0)
    (hd : d ∈ Subgroup.center (DihedralGroup 0)) : d = 1 := by
  rw [Subgroup.mem_center_iff] at hd
  cases d with
  | r k =>
    have h := hd (DihedralGroup.sr 0)
    rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at h
    have hk : z0 k + z0 k = 0 := by
      have h' : (0 : ℤ) + z0 k = 0 - z0 k := h
      omega
    have hk0 : k = 0 := by change z0 k = 0; omega
    subst hk0; rfl
  | sr k =>
    have h := hd (DihedralGroup.r 1)
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at h
    have h' : z0 k - 1 = z0 k + 1 := h
    omega

private lemma case_prod_elem2_dihedral {A W G : Type} [Group A] [Group W] [Group G]
    (hAfin : Finite A) (hAsq : ∀ a : A, a * a = 1)
    (eW : W ≃* A × DihedralGroup 0)
    (hftg : OMA.S_arxiv_2407_01164.FinitelyTorsionGenerated G)
    (heqWG : @FirstOrder.Language.ElementarilyEquivalent L W G
      (OMA.S_arxiv_2407_01164.groupStructure W)
      (OMA.S_arxiv_2407_01164.groupStructure G)) :
    IsCoxeterGroup G := by
  let _ := OMA.S_arxiv_2407_01164.groupStructure (A × DihedralGroup 0)
  let _ := OMA.S_arxiv_2407_01164.groupStructure W
  let _ := OMA.S_arxiv_2407_01164.groupStructure G
  have hAcomm : ∀ a b : A, a * b = b * a := fun a b => by
    have hinv : ∀ x : A, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (hAsq x)
    calc a * b = (a * b)⁻¹ := (hinv _).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv, hinv]
  let P := A × DihedralGroup 0
  have heqPG : @FirstOrder.Language.ElementarilyEquivalent L P G
      (OMA.S_arxiv_2407_01164.groupStructure P)
      (OMA.S_arxiv_2407_01164.groupStructure G) :=
    (elementarilyEquivalent_of_mulEquiv eW.symm).trans heqWG
  -- Step 1: Characterize `Subgroup.center P` as `A × {1}`.
  have hcentP : ∀ p : P, p ∈ Subgroup.center P ↔ p.2 = 1 := by
    intro p
    constructor
    · intro hp
      apply dihedralGroup_zero_center_eq_bot p.2
      rw [Subgroup.mem_center_iff] at hp ⊢
      intro d
      exact congrArg Prod.snd (hp (1, d))
    · intro hp2
      rw [Subgroup.mem_center_iff]
      intro q
      exact Prod.ext (hAcomm q.1 p.1) (by show q.2 * p.2 = p.2 * q.2; rw [hp2, mul_one, one_mul])
  let eZP : A ≃* Subgroup.center P :=
    { toFun := fun a => ⟨(a, 1), (hcentP (a, 1)).mpr rfl⟩
      invFun := fun z => z.1.1
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext rfl ((hcentP z.1).mp z.2).symm)
      map_mul' := fun _ _ => Subtype.ext (Prod.ext rfl (mul_one 1).symm) }
  have hZP_fin : Finite (Subgroup.center P) := Finite.of_equiv A eZP.toEquiv
  -- Step 2: Transfer `Subgroup.center P ≃* Subgroup.center G`, so `Subgroup.center G` is a Coxeter group.
  rcases mulEquiv_center_of_finite hZP_fin heqPG with ⟨eZPG⟩
  have hZG_fin : Finite (Subgroup.center G) := Finite.of_equiv _ eZPG.toEquiv
  have hZG_sq : ∀ z : Subgroup.center G, z * z = 1 := by
    intro z
    have h1 : eZPG.symm z * eZPG.symm z = 1 := by
      have h2 := hAsq (eZP.symm (eZPG.symm z))
      have h3 := congrArg eZP h2
      rw [map_mul, map_one, MulEquiv.apply_symm_apply] at h3
      exact h3
    simpa using congrArg eZPG h1
  have hZG_cox : IsCoxeterGroup (Subgroup.center G) :=
    isCoxeterGroup_of_finite_exponent_two hZG_fin hZG_sq
  -- Step 3: Show `P ⧸ Subgroup.center P ≃* DihedralGroup 0` and apply `D_∞` rigidity to `G ⧸ Subgroup.center G`.
  have hker : (MonoidHom.snd A (DihedralGroup 0)).ker = Subgroup.center P := by
    ext p
    change p.2 = 1 ↔ p ∈ Subgroup.center P
    exact (hcentP p).symm
  let eQP : (P ⧸ Subgroup.center P) ≃* DihedralGroup 0 :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd A (DihedralGroup 0))
        (fun d => ⟨(1, d), rfl⟩))
  let _ := OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0)
  let _ := OMA.S_arxiv_2407_01164.groupStructure (P ⧸ Subgroup.center P)
  let _ := OMA.S_arxiv_2407_01164.groupStructure (G ⧸ Subgroup.center G)
  have heqDQG : @FirstOrder.Language.ElementarilyEquivalent L (DihedralGroup 0) (G ⧸ Subgroup.center G)
      (OMA.S_arxiv_2407_01164.groupStructure (DihedralGroup 0))
      (OMA.S_arxiv_2407_01164.groupStructure (G ⧸ Subgroup.center G)) :=
    (elementarilyEquivalent_of_mulEquiv eQP.symm).trans (elementarilyEquivalent_quotient_center heqPG)
  rcases mulEquiv_dihedralGroup_zero_of_equiv (finitelyTorsionGenerated_quotient_center hftg) heqDQG
    with ⟨eQ⟩
  -- Step 4: Transfer `∀ x, x * x ∈ Z → x * x = 1` from `P` to `G` and lift involutions to split `G`.
  have hP_sq_cent : ∀ p : P, p * p ∈ Subgroup.center P → p * p = 1 := by
    intro p hp
    have hp2 : p.2 * p.2 = 1 := (hcentP (p * p)).mp hp
    exact Prod.ext (hAsq p.1) hp2
  have hG_sq_cent : ∀ g : G, g * g ∈ Subgroup.center G → g * g = 1 :=
    (realize_sentSqInCenter G).mp
      ((heqPG.realize_sentence sentSqInCenter).mp ((realize_sentSqInCenter P).mpr hP_sq_cent))
  rcases QuotientGroup.mk_surjective (eQ (DihedralGroup.sr 0)) with ⟨a, ha⟩
  rcases QuotientGroup.mk_surjective (eQ (DihedralGroup.sr 1)) with ⟨b, hb⟩
  have ha_sq : a * a = 1 := by
    apply hG_sq_cent a
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ha, ← map_mul,
      DihedralGroup.sr_mul_self, map_one]
  have hb_sq : b * b = 1 := by
    apply hG_sq_cent b
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hb, ← map_mul,
      DihedralGroup.sr_mul_self, map_one]
  let fLift : Fin 2 → G := fun i => if i = 0 then a else b
  have hfLift : dihedralCoxeterMatrix.IsLiftable fLift := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [dihedralCoxeterMatrix.diagonal i, pow_one]
      fin_cases i
      · exact ha_sq
      · exact hb_sq
    · have hoff : dihedralCoxeterMatrix i j = 0 := by simp [dihedralCoxeterMatrix, hij]
      rw [hoff, pow_zero]
  let σ : DihedralGroup 0 →* G :=
    (dihedralCoxeterMatrix.toCoxeterSystem.lift ⟨fLift, hfLift⟩).comp dihedralZeroMulEquiv.toMonoidHom
  have hσ_sec : ∀ d : DihedralGroup 0, (σ d : G ⧸ Subgroup.center G) = eQ d := by
    let q : G →* (G ⧸ Subgroup.center G) := QuotientGroup.mk' (Subgroup.center G)
    have hcomp : (q.comp σ).comp dihedralZeroMulEquiv.symm.toMonoidHom =
        eQ.toMonoidHom.comp dihedralZeroMulEquiv.symm.toMonoidHom := by
      apply dihedralCoxeterMatrix.toCoxeterSystem.ext_simple
      intro i
      fin_cases i
      · have h0 : dihedralZeroMulEquiv.symm (dihedralCoxeterMatrix.toCoxeterSystem.simple 0) =
            DihedralGroup.sr 0 := by
          rw [← dihedralZeroMulEquiv_sr_zero, MulEquiv.symm_apply_apply]
        change q (σ (dihedralZeroMulEquiv.symm (dihedralCoxeterMatrix.toCoxeterSystem.simple 0))) =
          eQ (dihedralZeroMulEquiv.symm (dihedralCoxeterMatrix.toCoxeterSystem.simple 0))
        rw [h0]
        simp only [σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, dihedralZeroMulEquiv_sr_zero]
        rw [dihedralCoxeterMatrix.toCoxeterSystem.lift_apply_simple]
        exact ha
      · have h1 : dihedralZeroMulEquiv.symm (dihedralCoxeterMatrix.toCoxeterSystem.simple 1) =
            DihedralGroup.sr 1 := by
          rw [← dihedralZeroMulEquiv_sr_one, MulEquiv.symm_apply_apply]
        change q (σ (dihedralZeroMulEquiv.symm (dihedralCoxeterMatrix.toCoxeterSystem.simple 1))) =
          eQ (dihedralZeroMulEquiv.symm (dihedralCoxeterMatrix.toCoxeterSystem.simple 1))
        rw [h1]
        simp only [σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, dihedralZeroMulEquiv_sr_one]
        rw [dihedralCoxeterMatrix.toCoxeterSystem.lift_apply_simple]
        exact hb
    intro d
    have := DFunLike.congr_fun hcomp (dihedralZeroMulEquiv d)
    simpa [q] using this
  -- Step 5: Assemble the explicit splitting `Subgroup.center G × DihedralGroup 0 ≃* G`.
  let φFun : Subgroup.center G × DihedralGroup 0 → G := fun p => (p.1 : G) * σ p.2
  have hφ_mul : ∀ p q : Subgroup.center G × DihedralGroup 0, φFun (p * q) = φFun p * φFun q := by
    rintro ⟨z₁, d₁⟩ ⟨z₂, d₂⟩
    simp only [φFun, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
    have hcomm : σ d₁ * (z₂ : G) = (z₂ : G) * σ d₁ := (Subgroup.mem_center_iff.mp z₂.2) (σ d₁)
    calc ((z₁ : G) * (z₂ : G)) * (σ d₁ * σ d₂)
        = (z₁ : G) * ((z₂ : G) * σ d₁) * σ d₂ := by simp only [mul_assoc]
      _ = (z₁ : G) * (σ d₁ * (z₂ : G)) * σ d₂ := by rw [← hcomm]
      _ = ((z₁ : G) * σ d₁) * ((z₂ : G) * σ d₂) := by simp only [mul_assoc]
  have hφ_inj : Function.Injective φFun := by
    rintro ⟨z₁, d₁⟩ ⟨z₂, d₂⟩ h
    have hq : (φFun (z₁, d₁) : G ⧸ Subgroup.center G) = (φFun (z₂, d₂) : G ⧸ Subgroup.center G) :=
      congrArg (QuotientGroup.mk' (Subgroup.center G)) h
    have hz1 : ((z₁ : G) : G ⧸ Subgroup.center G) = 1 := (QuotientGroup.eq_one_iff _).mpr z₁.2
    have hz2 : ((z₂ : G) : G ⧸ Subgroup.center G) = 1 := (QuotientGroup.eq_one_iff _).mpr z₂.2
    simp only [φFun] at hq
    change ((z₁ : G) : G ⧸ Subgroup.center G) * (σ d₁ : G ⧸ Subgroup.center G) =
      ((z₂ : G) : G ⧸ Subgroup.center G) * (σ d₂ : G ⧸ Subgroup.center G) at hq
    rw [hz1, hz2, one_mul, one_mul, hσ_sec d₁, hσ_sec d₂] at hq
    have hd : d₁ = d₂ := eQ.injective hq
    subst hd
    have hz : z₁ = z₂ := Subtype.ext (mul_right_cancel h)
    subst hz
    rfl
  have hφ_surj : Function.Surjective φFun := by
    intro g
    let d : DihedralGroup 0 := eQ.symm (g : G ⧸ Subgroup.center G)
    let zval : G := g * (σ d)⁻¹
    have hzmem : zval ∈ Subgroup.center G := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hσ_sec d]
      simp [d]
    refine ⟨(⟨zval, hzmem⟩, d), ?_⟩
    simp [φFun, zval]
  let eSplit : Subgroup.center G × DihedralGroup 0 ≃* G :=
    MulEquiv.ofBijective (MonoidHom.mk' φFun hφ_mul) ⟨hφ_inj, hφ_surj⟩
  exact isCoxeterGroup_of_mulEquiv eSplit
    (isCoxeterGroup_prod hZG_cox isCoxeterGroup_dihedralGroup_zero)

private def coxeterGroupEquivOfEq {B : Type} {M₁ M₂ : CoxeterMatrix B} (h : M₁ = M₂) :
    M₁.Group ≃* M₂.Group := by
  subst h
  exact MulEquiv.refl _

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2407_01164_R1.H2 := by
  classical
  intro hH1 hH2 hH3 W G _ _ hinf hnodih hnc hfg hcox hftg heqWG
  -- Step 1: Extract a finite-rank Coxeter system `(Fin n, M)` via the Tits representation.
  rcases exists_fin_coxeterSystem hfg hcox with ⟨n, M, ⟨cs⟩⟩
  -- Step 2: Split `Fin n` into isolated vertices `Iso` and non-isolated vertices `NonIso`.
  let NonIso : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j ≠ i ∧ M i j ≠ 2)
  let Iso : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ∀ j : Fin n, j ≠ i → M i j = 2)
  have hdisj : ∀ i : Fin n, (i ∈ Iso ↔ i ∉ NonIso) := by
    intro i
    simp only [Iso, NonIso, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
      not_not]
  -- Build the block-diagonal splitting `W ≃* M_iso.Group × M_non.Group`.
  let eSplit : Fin n ≃ {i // i ∈ Iso} ⊕ {i // i ∈ NonIso} :=
    { toFun := fun i => if hi : i ∈ Iso then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, not_not.mp ((hdisj i).not.mp hi)⟩
      invFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr b => b.1
      left_inv := fun i => by by_cases hi : i ∈ Iso <;> simp [hi]
      right_inv := fun s => by
        cases s with
        | inl a => simp [a.2]
        | inr b =>
          have hni : b.1 ∉ Iso := fun hi => ((hdisj b.1).mp hi) b.2
          simp [hni] }
  let M_iso : CoxeterMatrix {i // i ∈ Iso} :=
    { M := Matrix.of fun a b => M a.1 b.1
      isSymm := by ext a b; exact M.symmetric b.1 a.1
      diagonal := fun a => M.diagonal a.1
      off_diagonal := fun a b hab => M.off_diagonal a.1 b.1 (fun h => hab (Subtype.ext h)) }
  let M_non : CoxeterMatrix {i // i ∈ NonIso} :=
    { M := Matrix.of fun a b => M a.1 b.1
      isSymm := by ext a b; exact M.symmetric b.1 a.1
      diagonal := fun a => M.diagonal a.1
      off_diagonal := fun a b hab => M.off_diagonal a.1 b.1 (fun h => hab (Subtype.ext h)) }
  have hM_reindex : M.reindex eSplit = prodCoxeterMatrix M_iso M_non := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl a' => rfl
      | inr b =>
        have hne : b.1 ≠ a.1 := fun h => ((hdisj a.1).mp a.2) (h ▸ b.2)
        have ha : ∀ j : Fin n, j ≠ a.1 → M a.1 j = 2 := (Finset.mem_filter.mp a.2).2
        exact ha b.1 hne
    | inr b =>
      cases y with
      | inl a =>
        have hne : b.1 ≠ a.1 := fun h => ((hdisj a.1).mp a.2) (h ▸ b.2)
        have ha : ∀ j : Fin n, j ≠ a.1 → M a.1 j = 2 := (Finset.mem_filter.mp a.2).2
        rw [CoxeterMatrix.reindex_apply]
        change M b.1 a.1 = 2
        rw [M.symmetric]
        exact ha b.1 hne
      | inr b' => rfl
  let eW_prod : W ≃* M_iso.Group × M_non.Group :=
    (cs.reindex eSplit).mulEquiv.trans
      ((coxeterGroupEquivOfEq hM_reindex).trans
        (prodCoxeterGroupEquiv M_iso M_non))
  have hIso_all2 : ∀ a b : {i // i ∈ Iso}, a ≠ b → M_iso a b = 2 := by
    intro a b hab
    have hne : b.1 ≠ a.1 := fun h => hab (Subtype.ext h.symm)
    exact (Finset.mem_filter.mp a.2).2 b.1 hne
  have hIso_props := finite_of_all_two M_iso hIso_all2
  -- Step 3: Case split on `NonIso.card`.
  by_cases hcard : 3 ≤ NonIso.card
  · -- Remaining finite-rank core: `3 ≤ NonIso.card`, hence `3 ≤ n`.
    have hn3 : 3 ≤ n := le_trans hcard (by simpa using Finset.card_le_univ NonIso)
    by_cases hconn : ∀ i j : Fin n, Relation.ReflTransGen (fun a b => M a b ≠ 2) i j
    · by_cases hra : ∀ i j : Fin n, i ≠ j → M i j = 0 ∨ M i j = 2
      · exact hH1 n M W G hn3 hconn hra ⟨cs⟩ hinf hnodih hftg heqWG
      · push Not at hra
        rcases hra with ⟨i, j, hij, hne0, hne2⟩
        have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
        have hge3 : 3 ≤ M i j := by omega
        exact hH2 n M W G hn3 hconn ⟨i, j, hge3⟩ ⟨cs⟩ hinf hnodih hftg heqWG
    · push Not at hconn
      rcases Finset.two_lt_card.mp (by omega : 2 < NonIso.card) with
        ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩
      exact hH3 n M W G
        ⟨i₁, i₂, i₃, h12, h23, h13, (Finset.mem_filter.mp hi₁).2,
          (Finset.mem_filter.mp hi₂).2, (Finset.mem_filter.mp hi₃).2⟩
        hconn ⟨cs⟩ hinf hnc hnodih hftg heqWG
  · -- `NonIso.card ≤ 2`: every case is either finite (contradicting `Infinite W`) or `C₂^k × D_∞`.
    have hcard_le2 : NonIso.card ≤ 2 := by omega
    by_cases h0 : NonIso.card = 0
    · have _ : IsEmpty {i // i ∈ NonIso} := by
        refine ⟨fun b => ?_⟩
        have hpos : 0 < NonIso.card := Finset.card_pos.mpr ⟨b.1, b.2⟩
        omega
      have _ : Finite M_iso.Group := hIso_props.1
      have _ : Finite M_non.Group := subsingleton_of_isEmpty_coxeter M_non
      have _ : Finite W := Finite.of_equiv _ eW_prod.symm.toEquiv
      exact False.elim (not_finite W)
    · by_cases h1 : NonIso.card = 1
      · exfalso
        rcases Finset.card_pos.mp (by omega : 0 < NonIso.card) with ⟨i, hi⟩
        rcases (Finset.mem_filter.mp hi).2 with ⟨j, hji, hMij⟩
        have hj : j ∈ NonIso := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, ⟨i, Ne.symm hji, by rwa [M.symmetric]⟩⟩
        have h2le : 2 ≤ NonIso.card := Finset.one_lt_card.mpr ⟨i, hi, j, hj, Ne.symm hji⟩
        omega
      · have h2 : NonIso.card = 2 := by omega
        have hcard_sub : Fintype.card {i // i ∈ NonIso} = 2 := by
          rw [Fintype.card_coe, h2]
        let e2 : {i // i ∈ NonIso} ≃ Fin 2 :=
          (Fintype.equivFin {i // i ∈ NonIso}).trans (finCongr hcard_sub)
        let M2 : CoxeterMatrix (Fin 2) := M_non.reindex e2
        let eNon : M_non.Group ≃* M2.Group := (M_non.reindexGroupEquiv e2).symm
        by_cases hM20 : M2 0 1 = 0
        · have hM2_eq : M2 = dihedralCoxeterMatrix := by
            ext a b
            fin_cases a <;> fin_cases b
            · exact M2.diagonal 0
            · exact hM20
            · rw [M2.symmetric]; exact hM20
            · exact M2.diagonal 1
          let eD : M_non.Group ≃* DihedralGroup 0 :=
            eNon.trans ((coxeterGroupEquivOfEq hM2_eq).trans dihedralZeroMulEquiv.symm)
          let eW_CD : W ≃* M_iso.Group × DihedralGroup 0 :=
            eW_prod.trans (MulEquiv.prodCongr (MulEquiv.refl _) eD)
          exact case_prod_elem2_dihedral hIso_props.1 hIso_props.2 eW_CD hftg heqWG
        · have _ : Finite M_iso.Group := hIso_props.1
          have _ : Finite M2.Group := finite_of_fin2_pos M2 hM20
          have _ : Finite M_non.Group := Finite.of_equiv _ eNon.symm.toEquiv
          have _ : Finite W := Finite.of_equiv _ eW_prod.symm.toEquiv
          exact False.elim (not_finite W)

end OMA.R_arxiv_2407_01164_R1_H2_R1
