import OMAReductions.R_mo_332387_R1

/-!
Reduction mo-332387.R1.H3.R1 of step mo-332387.R1.H3
Credit: @para1lel

This reduction proves unconditionally that the set `integratedNumbers` of
integrated algebraic numbers is countable (Kaiser, Math. Ann. 2024,
Proposition 2.28 / Corollary 3.3), solving the entire first conjunct of
`mo-332387.R1.H3`. It also establishes additive and ring closure of
`integratedNumbers`, expresses every real period as the difference of the
Lebesgue volumes of the positive and negative subgraphs (both `Defines false`
in one higher dimension with finite measure), proves that every nonzero
rational multivariate polynomial vanishes on a Lebesgue null set, and uses
a finite sign-cell partition to reduce the volume of any finite-measure
quantifier-free semialgebraic set to a finite sum of volumes of open basic
strict-inequality semialgebraic sets.

The remaining content splits into two orthogonal hypotheses:
- `H1`: Tarski-Seidenberg quantifier elimination over the rationals for
  `Defines false`.
- `H2`: Kaiser's period theorem for open basic strict-inequality semialgebraic
  sets of finite Lebesgue measure.
-/

namespace OMA.R_mo_332387_R1_H3_R1

open Filter Topology MeasureTheory OMA.S_mo_332387

/-! Part 1: Countability and continuity helpers for multivariate polynomials -/

private abbrev germ0 {n : ℕ} (f : Vec n → ℝ) : Filter.Germ (𝓝 (0 : Vec n)) ℝ :=
  (f : Filter.Germ (𝓝 (0 : Vec n)) ℝ)

private lemma countable_mvPoly {σ : Type*} [Countable σ] : Countable (MvPolynomial σ ℚ) := by
  let f : MvPolynomial σ ℚ → ((σ →₀ ℕ) →₀ ℚ) := fun p =>
    ⟨p.support, fun d => MvPolynomial.coeff d p, fun d => MvPolynomial.mem_support_iff⟩
  refine Function.Injective.countable (f := f) fun p q hpq => ?_
  ext d
  exact DFunLike.congr_fun hpq d

private lemma continuous_aeval_rat {ι : Type*} (P : MvPolynomial ι ℚ) :
    Continuous (fun x : ι → ℝ => MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    simpa using (continuous_const : Continuous (fun _ : ι → ℝ => (q : ℝ)))
  | add p₁ p₂ ih₁ ih₂ =>
    have h : (fun x : ι → ℝ => MvPolynomial.aeval x (p₁ + p₂)) =
        (fun x : ι → ℝ => MvPolynomial.aeval x p₁) +
        (fun x : ι → ℝ => MvPolynomial.aeval x p₂) := by
      funext x; simp [map_add]
    rw [h]
    exact ih₁.add ih₂
  | mul_X p i ih =>
    have h : (fun x : ι → ℝ => MvPolynomial.aeval x (p * MvPolynomial.X i)) =
        (fun x : ι → ℝ => MvPolynomial.aeval x p) * (fun x : ι → ℝ => x i) := by
      funext x; simp [map_mul]
    rw [h]
    exact ih.mul (continuous_apply i)

private lemma eval₂_finSuccEquiv {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ)
    (t : ℝ) (y : Vec n) :
    Polynomial.eval₂ (MvPolynomial.aeval y).toRingHom t (MvPolynomial.finSuccEquiv ℝ n P) =
      MvPolynomial.aeval (Fin.cons t y) P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, Polynomial.eval₂_add]
    rw [ih₁, ih₂]
  | mul_X p i ih =>
    simp only [map_mul, Polynomial.eval₂_mul, ih]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j; simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma eval_finSuccEquiv_rat {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℚ)
    (t : ℝ) (y : Vec n) :
    Polynomial.eval t ((MvPolynomial.finSuccEquiv ℚ n p).map (MvPolynomial.aeval y).toRingHom) =
      MvPolynomial.aeval (Fin.cons t y) p := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add]
    rw [ih₁, ih₂]
  | mul_X p i ih =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j; simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma mvPoly_eq_zero_of_eq_zero_on_box :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℝ) {δ : ℝ}, 0 < δ →
      (∀ x : Vec n, (∀ i, |x i| < δ) → MvPolynomial.aeval x P = 0) → P = 0
  | 0, P, _, _, hP => by
    have h0 := hP 0 (fun i => Fin.elim0 i)
    have hPconst : P = MvPolynomial.C (MvPolynomial.coeff 0 P) := by
      ext d
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd
      simp [MvPolynomial.coeff_C]
    rw [hPconst] at h0
    have hc0 : MvPolynomial.coeff 0 P = 0 := by simpa using h0
    rw [hPconst, hc0, map_zero]
  | n + 1, P, δ, hδ, hP => by
    let e := MvPolynomial.finSuccEquiv ℝ n
    let Q : Polynomial (MvPolynomial (Fin n) ℝ) := e P
    suffices hQ : Q = 0 by
      exact e.injective (by simpa [Q] using hQ)
    rw [Polynomial.ext_iff]
    intro k
    rw [Polynomial.coeff_zero]
    refine mvPoly_eq_zero_of_eq_zero_on_box (Q.coeff k) hδ fun y hy => ?_
    let q : Polynomial ℝ := Q.map (MvPolynomial.aeval y).toRingHom
    have hq_roots : ∀ t : ℝ, |t| < δ → q.IsRoot t := by
      intro t ht
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      let x : Vec (n + 1) := Fin.cons t y
      have hx : ∀ i : Fin (n + 1), |x i| < δ := by
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa [x] using ht
        · intro j; simpa [x] using hy j
      have hval := hP x hx
      rw [show Polynomial.eval₂ (MvPolynomial.aeval y).toRingHom t Q = MvPolynomial.aeval x P from
        eval₂_finSuccEquiv P t y]
      exact hval
    have hinf : (Set.Ioo (-δ) δ).Infinite := Set.Ioo_infinite (by linarith)
    have hsub : Set.Ioo (-δ) δ ⊆ {t : ℝ | q.IsRoot t} := fun t ht =>
      hq_roots t (abs_lt.mpr ht)
    have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q (hinf.mono hsub)
    have hc : q.coeff k = 0 := by rw [hq0, Polynomial.coeff_zero]
    simpa [q, Polynomial.coeff_map] using hc

private lemma mvPoly_rat_eq_zero_of_eq_zero_on_box {n : ℕ} (P : MvPolynomial (Fin n) ℚ)
    {δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ x : Vec n, (∀ i, |x i| < δ) → MvPolynomial.aeval x P = 0) : P = 0 := by
  let Pr : MvPolynomial (Fin n) ℝ := MvPolynomial.map (algebraMap ℚ ℝ) P
  have hPr : Pr = 0 := by
    refine mvPoly_eq_zero_of_eq_zero_on_box Pr hδ fun x hx => ?_
    have h1 := hP x hx
    simpa [Pr, MvPolynomial.aeval_map_algebraMap] using h1
  exact MvPolynomial.map_injective (algebraMap ℚ ℝ) Rat.cast_injective (by simpa [Pr] using hPr)

/-! Part 2: Power series uniqueness and `Recenter` germ uniqueness -/

private lemma powerSeries_coeff_eq_zero_of_hasSum_zero {a : ℕ → ℝ}
    (ha : ∀ t : ℝ, |t| < 1 → HasSum (fun k => a k * t ^ k) 0) :
    ∀ k : ℕ, a k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hshift : ∀ t : ℝ, |t| < 1 → t ≠ 0 → HasSum (fun m => a (k + m) * t ^ m) 0 := by
      intro t ht ht0
      have h0 : HasSum (fun n => a n * t ^ n) 0 := ha t ht
      have hzero_lt : ∀ n < k, a n * t ^ n = 0 := fun n hn => by rw [ih n hn, zero_mul]
      have htail : HasSum (fun m => a (k + m) * t ^ (k + m)) 0 := by
        have hcomp := (hasSum_nat_add_iff' k (f := fun n => a n * t ^ n)).mpr h0
        have hsum0 : (∑ i ∈ Finset.range k, a i * t ^ i) = 0 :=
          Finset.sum_eq_zero fun i hi => hzero_lt i (Finset.mem_range.mp hi)
        simpa [hsum0, add_comm] using hcomp
      have hmul : HasSum (fun m => (t ^ k)⁻¹ * (a (k + m) * t ^ (k + m))) ((t ^ k)⁻¹ * 0) :=
        htail.mul_left (t ^ k)⁻¹
      rw [mul_zero] at hmul
      refine hmul.congr_fun fun m => ?_
      rw [pow_add]
      have htk : t ^ k ≠ 0 := pow_ne_zero k ht0
      field_simp [htk]
    have hhalf_sum : Summable (fun m => ‖a (k + m) * ((1 / 2 : ℝ) ^ m)‖) := by
      have hs := (hshift (1 / 2) (by norm_num) (by norm_num)).summable
      simpa only [Real.norm_eq_abs] using hs.abs
    have hpt : ∀ m : ℕ, Tendsto (fun t : ℝ => a (k + m) * t ^ m) (𝓝[≠] 0)
        (𝓝 (if m = 0 then a k else 0)) := by
      intro m
      cases m with
      | zero => simp
      | succ m =>
        have hc : Continuous (fun t : ℝ => a (k + (m + 1)) * t ^ (m + 1)) := by fun_prop
        have hlim : Tendsto (fun t : ℝ => a (k + (m + 1)) * t ^ (m + 1)) (𝓝[≠] (0 : ℝ))
            (𝓝 (a (k + (m + 1)) * (0 : ℝ) ^ (m + 1))) :=
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using hlim
    have hbound : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ m : ℕ,
        ‖a (k + m) * t ^ m‖ ≤ ‖a (k + m) * ((1 / 2 : ℝ) ^ m)‖ := by
      have hball : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
        Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hball] with t ht m
      have habs : |t| ≤ 1 / 2 := (abs_lt.mpr ht).le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) habs m) (abs_nonneg _)
    have htend : Tendsto (fun t : ℝ => ∑' m, a (k + m) * t ^ m) (𝓝[≠] 0)
        (𝓝 (∑' m, if m = 0 then a k else 0)) :=
      tendsto_tsum_of_dominated_convergence hhalf_sum hpt hbound
    have htend0 : Tendsto (fun t : ℝ => ∑' m, a (k + m) * t ^ m) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      have h1 : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht ht0
      exact ((hshift t (abs_lt.mpr ht) ht0).tsum_eq).symm
    have huniq := tendsto_nhds_unique htend htend0
    simpa [tsum_ite_eq] using huniq

private lemma mvPowerSeries_coeff_eq_zero {n : ℕ} {c : (Fin n → ℕ) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ x : Vec n, (∀ i, |x i| < δ) → HasSum (fun d => c d * ∏ i, x i ^ d i) 0) :
    ∀ d : Fin n → ℕ, c d = 0 := by
  intro d₀
  let k₀ : ℕ := ∑ i : Fin n, d₀ i
  let deg (d : Fin n → ℕ) : ℕ := ∑ i : Fin n, d i
  let fiber (k : ℕ) : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).filter (fun d => deg d = k)
  have hmem_fiber : ∀ (k : ℕ) (d : Fin n → ℕ), d ∈ fiber k ↔ deg d = k := by
    intro k d
    simp only [fiber, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      and_iff_right_iff_imp]
    intro hdeg i
    dsimp [deg] at hdeg
    have hle : d i ≤ ∑ j : Fin n, d j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
    omega
  have hP_zero : ∀ (k : ℕ) (x : Vec n), (∀ i, |x i| < δ) →
      (∑ d ∈ fiber k, c d * ∏ i, x i ^ d i) = 0 := by
    intro k x hx
    refine powerSeries_coeff_eq_zero_of_hasSum_zero
      (a := fun m => ∑ d ∈ fiber m, c d * ∏ i, x i ^ d i) ?_ k
    intro t ht
    have htx : ∀ i, |t * x i| < δ := by
      intro i
      rw [abs_mul]
      have h1 : |t| * |x i| ≤ 1 * |x i| := mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)
      linarith [hx i]
    have hsum0 : HasSum (fun d : Fin n → ℕ => c d * ∏ i, (t * x i) ^ d i) 0 :=
      hc (fun i => t * x i) htx
    have hrew : (fun d : Fin n → ℕ => c d * ∏ i, (t * x i) ^ d i) =
        fun d : Fin n → ℕ => (c d * ∏ i, x i ^ d i) * t ^ deg d := by
      funext d
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, deg]
      ring
    rw [hrew] at hsum0
    have hfib := hsum0.tsum_fiberwise deg
    have htsum_eq : ∀ m : ℕ,
        (∑' d : ↑(deg ⁻¹' {m}), (c d.1 * ∏ i, x i ^ d.1 i) * t ^ deg d.1) =
        (∑ d ∈ fiber m, c d * ∏ i, x i ^ d i) * t ^ m := by
      intro m
      let e : {d // d ∈ fiber m} ≃ ↑(deg ⁻¹' {m}) :=
        { toFun := fun d => ⟨d.1, (hmem_fiber m d.1).mp d.2⟩
          invFun := fun d => ⟨d.1, (hmem_fiber m d.1).mpr d.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← e.tsum_eq, tsum_fintype]
      simp only [e, Equiv.coe_fn_mk]
      rw [Finset.sum_coe_sort (fiber m) (fun d => (c d * ∏ i, x i ^ d i) * t ^ deg d),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [(hmem_fiber m d).mp hd]
    exact hfib.congr_fun fun m => (htsum_eq m).symm
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ d ∈ fiber k₀, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d) (c d)
  have hP_eval : ∀ x : Vec n, MvPolynomial.aeval x P = ∑ d ∈ fiber k₀, c d * ∏ i, x i ^ d i := by
    intro x
    simp only [P, map_sum, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hP0 : P = 0 :=
    mvPoly_eq_zero_of_eq_zero_on_box P hδ fun x hx => (hP_eval x).trans (hP_zero k₀ x hx)
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d₀)) hP0
  rw [MvPolynomial.coeff_zero] at hcoeff
  have hcoeff_lhs : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d₀) P = c d₀ := by
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single d₀]
    · simp
    · intro d _ hne
      rw [if_neg]
      intro heq
      exact hne (Finsupp.equivFunOnFinite.symm.injective heq)
    · intro hnot
      exact absurd ((hmem_fiber k₀ d₀).mpr rfl) hnot
  rw [hcoeff_lhs] at hcoeff
  exact hcoeff

private lemma recenter_unique_germ :
    ∀ {n : ℕ} {f g₁ g₂ : Vec n → ℝ} {a : Vec n},
      Recenter f a g₁ → Recenter f a g₂ → g₁ =ᶠ[𝓝 0] g₂
  | 0, f, g₁, g₂, a, h₁, h₂ => by
    obtain ⟨c₁, r₁, s₁, _, _, hf₁, hg₁⟩ := h₁
    obtain ⟨c₂, r₂, s₂, _, _, hf₂, hg₂⟩ := h₂
    have hs0 : s₁ 0 = s₂ 0 := (hf₁.symm.trans hf₂).eq_of_nhds
    filter_upwards [hg₁, hg₂] with x hx₁ hx₂
    rw [hx₁, hx₂]
    have hxa : x + a = 0 := Subsingleton.elim (x + a) 0
    rw [hxa, hs0]
  | n + 1, f, g₁, g₂, a, h₁, h₂ => by
    obtain ⟨c₁, r₁, s₁, ha₁, hs₁, hf₁, hg₁⟩ := h₁
    obtain ⟨c₂, r₂, s₂, ha₂, hs₂, hf₂, hg₂⟩ := h₂
    have hs12 : s₁ =ᶠ[𝓝 0] s₂ := hf₁.symm.trans hf₂
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hs12
    let r : Vec (n + 1) := fun i => min (r₁ i) (r₂ i)
    have har : ∀ i, |a i| < r i := fun i => lt_min (ha₁ i) (ha₂ i)
    have hr_pos : ∀ i, 0 < r i := fun i => lt_of_le_of_lt (abs_nonneg _) (har i)
    have hne : (Finset.univ.image r).Nonempty := Finset.univ_nonempty.image r
    let rmin : ℝ := (Finset.univ.image r).inf' hne id
    have hrmin_pos : 0 < rmin := by
      rw [Finset.lt_inf'_iff]
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hr_pos i
    have hrmin_le : ∀ i, rmin ≤ r i := fun i =>
      Finset.inf'_le id (Finset.mem_image_of_mem r (Finset.mem_univ i))
    let δ : ℝ := min ε rmin / 2
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_ε : δ < ε := by
      have h1 : min ε rmin ≤ ε := min_le_left _ _
      dsimp only [δ]
      linarith
    have hδ_lt_r : ∀ i, δ < r i := fun i => by
      have h1 : min ε rmin ≤ rmin := min_le_right _ _
      dsimp only [δ]
      linarith [hrmin_le i]
    have hc_eq : ∀ d : Fin (n + 1) → ℕ, c₁ d = c₂ d := by
      have hdiff : ∀ d : Fin (n + 1) → ℕ, c₁ d - c₂ d = 0 := by
        refine mvPowerSeries_coeff_eq_zero hδ_pos fun x hx => ?_
        have hx1 : ∀ i, |x i| < r₁ i := fun i =>
          lt_of_lt_of_le (lt_trans (hx i) (hδ_lt_r i)) (min_le_left _ _)
        have hx2 : ∀ i, |x i| < r₂ i := fun i =>
          lt_of_lt_of_le (lt_trans (hx i) (hδ_lt_r i)) (min_le_right _ _)
        have hdist : dist x 0 < ε := by
          rw [dist_pi_lt_iff hε]
          intro i
          simpa [Real.dist_eq] using lt_trans (hx i) hδ_lt_ε
        have hsx : s₁ x = s₂ x := hball hdist
        have hsub := (hs₁ x hx1).sub (hs₂ x hx2)
        rw [hsx, sub_self] at hsub
        refine hsub.congr_fun fun d => ?_
        ring
      intro d
      linarith [hdiff d]
    have hs_eq_on : ∀ y : Vec (n + 1), (∀ i, |y i| < r i) → s₁ y = s₂ y := by
      intro y hy
      have hy1 : ∀ i, |y i| < r₁ i := fun i => lt_of_lt_of_le (hy i) (min_le_left _ _)
      have hy2 : ∀ i, |y i| < r₂ i := fun i => lt_of_lt_of_le (hy i) (min_le_right _ _)
      have h1 := hs₁ y hy1
      have h2 := hs₂ y hy2
      have h2' : HasSum (fun d => c₁ d * ∏ i, y i ^ d i) (s₂ y) :=
        h2.congr_fun fun d => by rw [hc_eq d]
      exact h1.unique h2'
    have hnear : ∀ᶠ x : Vec (n + 1) in 𝓝 0, ∀ i, |x i + a i| < r i := by
      rw [Filter.eventually_all]
      intro i
      have hc : Continuous (fun x : Vec (n + 1) => |x i + a i|) := by fun_prop
      have h0 : |((0 : Vec (n + 1)) i) + a i| < r i := by simpa using har i
      exact hc.continuousAt.eventually (Iio_mem_nhds h0)
    filter_upwards [hg₁, hg₂, hnear] with x hx₁ hx₂ hxa
    rw [hx₁, hx₂]
    exact hs_eq_on (x + a) hxa

/-! Part 3: Finiteness of algebraic germs for each nonzero polynomial -/

private lemma aeval_option_eq_eval_optionEquivLeft {n : ℕ}
    (p : MvPolynomial (Option (Fin n)) ℚ) (x : Vec n) (y : ℝ) :
    MvPolynomial.aeval (fun i => Option.elim i y x) p =
      Polynomial.eval y ((MvPolynomial.optionEquivLeft ℚ (Fin n) p).map
        (MvPolynomial.aeval x).toRingHom) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    simp [MvPolynomial.optionEquivLeft]
  | add p₁ p₂ ih₁ ih₂ =>
    simp [ih₁, ih₂, Polynomial.map_add, Polynomial.eval_add]
  | mul_X p i ih =>
    cases i with
    | none =>
      simp [ih, MvPolynomial.optionEquivLeft, Polynomial.map_mul, Polynomial.eval_mul]
    | some j =>
      simp [ih, MvPolynomial.optionEquivLeft, Polynomial.map_mul, Polynomial.eval_mul]

private def AlgGerms {n : ℕ} (p : MvPolynomial (Option (Fin n)) ℚ) :
    Set (Filter.Germ (𝓝 (0 : Vec n)) ℝ) :=
  {γ | ∃ f : Vec n → ℝ, germ0 f = γ ∧
    AnalyticAt ℝ f 0 ∧
    ∀ᶠ x in 𝓝 (0 : Vec n), MvPolynomial.aeval (fun i => Option.elim i (f x) x) p = 0}

private lemma exists_mem_open_subset_ne {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {U : Set (Vec n)} (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hUsub : U ⊆ Metric.ball (0 : Vec n) δ)
    {f g : Vec n → ℝ}
    (hf : AnalyticOnNhd ℝ f (Metric.ball 0 δ))
    (hg : AnalyticOnNhd ℝ g (Metric.ball 0 δ))
    (hne : germ0 f ≠ germ0 g) :
    ∃ V : Set (Vec n), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ x ∈ V, f x ≠ g x := by
  have hdiff : AnalyticOnNhd ℝ (fun x => f x - g x) (Metric.ball 0 δ) := hf.sub hg
  have hex : ∃ x ∈ U, f x ≠ g x := by
    by_contra hall
    push Not at hall
    obtain ⟨u, hu⟩ := hUne
    have hev : (fun x => f x - g x) =ᶠ[𝓝 u] 0 := by
      filter_upwards [hUopen.mem_nhds hu] with x hx
      simp [hall x hx]
    have hzero := hdiff.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : Vec n) δ).isPreconnected (hUsub hu) hev
    have hfg : f =ᶠ[𝓝 0] g := by
      filter_upwards [Metric.ball_mem_nhds (0 : Vec n) hδ] with x hx
      have h0 : f x - g x = 0 := hzero hx
      linarith
    exact hne (Filter.Germ.coe_eq.mpr hfg)
  obtain ⟨x₀, hx₀U, hx₀ne⟩ := hex
  let V : Set (Vec n) := U ∩ {x | f x ≠ g x}
  refine ⟨V, ?_, ⟨x₀, hx₀U, hx₀ne⟩, Set.inter_subset_left, fun x hx => hx.2⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hfc : ContinuousAt f x := (hf x (hUsub hx.1)).continuousAt
  have hgc : ContinuousAt g x := (hg x (hUsub hx.1)).continuousAt
  have hdiffc : ContinuousAt (fun y => f y - g y) x := hfc.sub hgc
  have hne0 : f x - g x ≠ 0 := sub_ne_zero.mpr hx.2
  have hopen_ne : ∀ᶠ y in 𝓝 x, f y - g y ≠ 0 :=
    hdiffc.eventually (isOpen_ne.mem_nhds hne0)
  filter_upwards [hUopen.mem_nhds hx.1, hopen_ne] with y hyU hyne
  exact ⟨hyU, sub_ne_zero.mp hyne⟩

private lemma finite_algGerms {n : ℕ} (p : MvPolynomial (Option (Fin n)) ℚ) (hp : p ≠ 0) :
    (AlgGerms p).Finite := by
  classical
  let P : Polynomial (MvPolynomial (Fin n) ℚ) := MvPolynomial.optionEquivLeft ℚ (Fin n) p
  have hPne : P ≠ 0 := by
    intro h0
    exact hp ((MvPolynomial.optionEquivLeft ℚ (Fin n)).injective (by simpa [P] using h0))
  by_contra hinf
  have hInf : (AlgGerms p).Infinite := hinf
  obtain ⟨S, hSsub, hScard⟩ := hInf.exists_subset_card_eq (P.natDegree + 1)
  have hchoose : ∀ γ : S, ∃ f : Vec n → ℝ,
      germ0 f = γ.1 ∧
      AnalyticAt ℝ f 0 ∧
      ∀ᶠ x in 𝓝 (0 : Vec n), MvPolynomial.aeval (fun i => Option.elim i (f x) x) p = 0 :=
    fun γ => hSsub γ.2
  choose rep hrep_germ hrep_an hrep_eq using hchoose
  have hall_ev : ∀ᶠ x in 𝓝 (0 : Vec n),
      ∀ γ : S, AnalyticAt ℝ (rep γ) x ∧
        MvPolynomial.aeval (fun i => Option.elim i (rep γ x) x) p = 0 := by
    rw [Filter.eventually_all]
    intro γ
    exact (hrep_an γ).eventually_analyticAt.and (hrep_eq γ)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hall_ev
  have han_ball : ∀ γ : S, AnalyticOnNhd ℝ (rep γ) (Metric.ball 0 δ) := fun γ x hx =>
    (hball hx γ).1
  have heq_ball : ∀ γ : S, ∀ x ∈ Metric.ball (0 : Vec n) δ,
      MvPolynomial.aeval (fun i => Option.elim i (rep γ x) x) p = 0 := fun γ x hx =>
    (hball hx γ).2
  have hex_coeff : ∃ k : ℕ, P.coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact hPne (Polynomial.ext fun k => by simp [h k])
  obtain ⟨k₀, hk₀⟩ := hex_coeff
  let c₀ : MvPolynomial (Fin n) ℚ := P.coeff k₀
  have hex_c0 : ∃ x ∈ Metric.ball (0 : Vec n) δ, MvPolynomial.aeval x c₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hc0 : c₀ = 0 := by
      refine mvPoly_rat_eq_zero_of_eq_zero_on_box c₀ hδ fun x hx => ?_
      have hmem : x ∈ Metric.ball (0 : Vec n) δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]
        intro i
        simpa [Real.dist_eq] using hx i
      exact hall x hmem
    exact hk₀ hc0
  obtain ⟨x₁, hx₁_ball, hx₁_ne⟩ := hex_c0
  let U₀ : Set (Vec n) := Metric.ball (0 : Vec n) δ ∩ {x | MvPolynomial.aeval x c₀ ≠ 0}
  have hU₀_open : IsOpen U₀ :=
    Metric.isOpen_ball.inter (isOpen_ne.preimage (continuous_aeval_rat c₀))
  have hU₀_ne : U₀.Nonempty := ⟨x₁, hx₁_ball, hx₁_ne⟩
  have hU₀_sub : U₀ ⊆ Metric.ball 0 δ := Set.inter_subset_left
  let pairs : List (S × S) := (Finset.univ.filter fun ab : S × S => ab.1 ≠ ab.2).toList
  have hshrink : ∀ (L : List (S × S)), (∀ ab ∈ L, ab.1 ≠ ab.2) →
      ∃ V : Set (Vec n), IsOpen V ∧ V.Nonempty ∧ V ⊆ U₀ ∧
        ∀ ab ∈ L, ∀ x ∈ V, rep ab.1 x ≠ rep ab.2 x := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨U₀, hU₀_open, hU₀_ne, Set.Subset.rfl, fun _ h => by simp at h⟩
    | cons ab rest ih =>
      intro hL
      have hab : ab.1 ≠ ab.2 := hL ab (by simp)
      obtain ⟨V, hVopen, hVne, hVsub, hVrest⟩ :=
        ih (fun pq hpq => hL pq (List.mem_cons_of_mem ab hpq))
      have hgne : germ0 (rep ab.1) ≠ germ0 (rep ab.2) := by
        rw [hrep_germ ab.1, hrep_germ ab.2]
        exact fun h => hab (Subtype.ext h)
      obtain ⟨V', hV'open, hV'ne, hV'sub, hV'ab⟩ :=
        exists_mem_open_subset_ne hδ hVopen hVne (hVsub.trans hU₀_sub)
          (han_ball ab.1) (han_ball ab.2) hgne
      refine ⟨V', hV'open, hV'ne, hV'sub.trans hVsub, ?_⟩
      intro pq hpq x hx
      rcases List.mem_cons.mp hpq with rfl | hmem
      · exact hV'ab x hx
      · exact hVrest pq hmem x (hV'sub hx)
  have hpairs_ne : ∀ ab ∈ pairs, ab.1 ≠ ab.2 := by
    intro ab hab
    simpa [pairs] using hab
  obtain ⟨V, _, ⟨x₀, hx₀V⟩, hVsub, hVpairs⟩ := hshrink pairs hpairs_ne
  have hx₀_ball : x₀ ∈ Metric.ball (0 : Vec n) δ := (hVsub hx₀V).1
  have hx₀_c0 : MvPolynomial.aeval x₀ c₀ ≠ 0 := (hVsub hx₀V).2
  let q : Polynomial ℝ := P.map (MvPolynomial.aeval x₀).toRingHom
  have hq_ne : q ≠ 0 := by
    intro h0
    have hc : q.coeff k₀ = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map] at hc
    exact hx₀_c0 hc
  have hroots : ∀ γ : S, rep γ x₀ ∈ q.roots.toFinset := by
    intro γ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
    rw [← aeval_option_eq_eval_optionEquivLeft]
    exact heq_ball γ x₀ hx₀_ball
  have hinj : Function.Injective (fun γ : S => rep γ x₀) := by
    intro γ₁ γ₂ heq
    by_contra hne
    have hmem : (γ₁, γ₂) ∈ pairs := by
      simp [pairs, hne]
    exact hVpairs (γ₁, γ₂) hmem x₀ hx₀V heq
  have hcard1 : Fintype.card S ≤ q.roots.toFinset.card := by
    calc Fintype.card S
        = (Finset.univ.image (fun γ : S => rep γ x₀)).card :=
          (Finset.card_image_of_injective Finset.univ hinj).symm
      _ ≤ q.roots.toFinset.card := by
          refine Finset.card_le_card ?_
          intro y hy
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hy
          exact hroots γ
  have hcard2 : q.roots.toFinset.card ≤ P.natDegree := by
    calc q.roots.toFinset.card
        ≤ q.roots.card := Multiset.toFinset_card_le q.roots
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ P.natDegree := Polynomial.natDegree_map_le
  have hcardS : Fintype.card S = P.natDegree + 1 := by
    simpa [Fintype.card_coe] using hScard
  omega

/-! Part 4: Countability of IA germs and `integratedNumbers` -/

private abbrev GermSig := Σ n : ℕ, Filter.Germ (𝓝 (0 : Vec n)) ℝ

private lemma recenter_congr_left {n : ℕ} {f₁ f₂ g : Vec n → ℝ} {a : Vec n}
    (hf : f₁ =ᶠ[𝓝 0] f₂) (h : Recenter f₁ a g) : Recenter f₂ a g := by
  obtain ⟨c, r, s, ha, hs, hf₁, hg⟩ := h
  exact ⟨c, r, s, ha, hs, hf.symm.trans hf₁, hg⟩

private lemma primitive_congr_germ {n : ℕ} (i : Fin n) {f₁ f₂ : Vec n → ℝ}
    (hf : f₁ =ᶠ[𝓝 0] f₂) :
    (fun x : Vec n => ∫ t in (0 : ℝ)..x i, f₁ (Function.update x i t)) =ᶠ[𝓝 0]
    (fun x : Vec n => ∫ t in (0 : ℝ)..x i, f₂ (Function.update x i t)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hf
  filter_upwards [Metric.ball_mem_nhds (0 : Vec n) hε] with x hx
  have hx_coord : ∀ j, |x j| < ε := by
    have h1 := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hx)
    intro j
    simpa [Real.dist_eq] using h1 j
  refine intervalIntegral.integral_congr fun t ht => ?_
  apply hball
  rw [dist_pi_lt_iff hε]
  intro j
  simp only [Real.dist_eq, Pi.zero_apply, sub_zero]
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    have hle : |t| ≤ |x j| := by
      rcases le_total 0 (x j) with h0 | h0
      · rw [Set.uIcc_of_le h0] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h0]
        exact ht.2
      · rw [Set.uIcc_of_ge h0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos h0]
        linarith [ht.1]
    exact lt_of_le_of_lt hle (hx_coord j)
  · rw [Function.update_of_ne hj]
    exact hx_coord j

private def SubstSet {m n : ℕ} (p : Fin n → MvPolynomial (Fin m) ℚ)
    (_hp : ∀ i, MvPolynomial.aeval (0 : Vec m) (p i) = 0)
    (γ : Filter.Germ (𝓝 (0 : Vec n)) ℝ) : Set GermSig :=
  {x | ∃ f : Vec n → ℝ, germ0 f = γ ∧
    x = ⟨m, germ0 (fun y : Vec m => f (fun i => MvPolynomial.aeval y (p i)))⟩}

private lemma substSet_subsingleton {m n : ℕ} (p : Fin n → MvPolynomial (Fin m) ℚ)
    (hp : ∀ i, MvPolynomial.aeval (0 : Vec m) (p i) = 0)
    (γ : Filter.Germ (𝓝 (0 : Vec n)) ℝ) : (SubstSet p hp γ).Subsingleton := by
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
  congr 1
  have h12 : f₁ =ᶠ[𝓝 0] f₂ := Filter.Germ.coe_eq.mp (hf₁.trans hf₂.symm)
  let φ : Vec m → Vec n := fun y i => MvPolynomial.aeval y (p i)
  have hφc : Continuous φ := continuous_pi fun i => continuous_aeval_rat (p i)
  have hφ0 : φ 0 = 0 := funext hp
  have hφt : Tendsto φ (𝓝 0) (𝓝 0) := by
    simpa [hφ0] using (hφc.continuousAt (x := (0 : Vec m))).tendsto
  exact Filter.Germ.coe_eq.mpr (h12.comp_tendsto hφt)

private def TransSet {n : ℕ} (a : Fin n → ℚ)
    (γ : Filter.Germ (𝓝 (0 : Vec n)) ℝ) : Set GermSig :=
  {x | ∃ f g : Vec n → ℝ, germ0 f = γ ∧
    Recenter f (fun i => (a i : ℝ)) g ∧ x = ⟨n, germ0 g⟩}

private lemma transSet_subsingleton {n : ℕ} (a : Fin n → ℚ)
    (γ : Filter.Germ (𝓝 (0 : Vec n)) ℝ) : (TransSet a γ).Subsingleton := by
  rintro _ ⟨f₁, g₁, hf₁, hr₁, rfl⟩ _ ⟨f₂, g₂, hf₂, hr₂, rfl⟩
  congr 1
  have h12 : f₁ =ᶠ[𝓝 0] f₂ := Filter.Germ.coe_eq.mp (hf₁.trans hf₂.symm)
  have hr₁' : Recenter f₂ (fun i => (a i : ℝ)) g₁ := recenter_congr_left h12 hr₁
  exact Filter.Germ.coe_eq.mpr (recenter_unique_germ hr₁' hr₂)

private def PrimSet {n : ℕ} (i : Fin n)
    (γ : Filter.Germ (𝓝 (0 : Vec n)) ℝ) : Set GermSig :=
  {x | ∃ f : Vec n → ℝ, germ0 f = γ ∧
    x = ⟨n, germ0 (fun y : Vec n => ∫ t in (0 : ℝ)..y i, f (Function.update y i t))⟩}

private lemma primSet_subsingleton {n : ℕ} (i : Fin n)
    (γ : Filter.Germ (𝓝 (0 : Vec n)) ℝ) : (PrimSet i γ).Subsingleton := by
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
  congr 1
  have h12 : f₁ =ᶠ[𝓝 0] f₂ := Filter.Germ.coe_eq.mp (hf₁.trans hf₂.symm)
  exact Filter.Germ.coe_eq.mpr (primitive_congr_germ i h12)

private def sliceAt (S : Set GermSig) (n : ℕ) : Set (Filter.Germ (𝓝 (0 : Vec n)) ℝ) :=
  {γ | ⟨n, γ⟩ ∈ S}

private lemma sliceAt_countable {S : Set GermSig} (hS : S.Countable) (n : ℕ) :
    (sliceAt S n).Countable :=
  hS.preimage (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)

private def Stage : ℕ → Set GermSig
  | 0 =>
    ⋃ (n : ℕ) (p : {p : MvPolynomial (Option (Fin n)) ℚ // p ≠ 0}),
      (fun γ => (⟨n, γ⟩ : GermSig)) '' AlgGerms p.1
  | k + 1 =>
    let S := Stage k
    S
    ∪ (⋃ n : ℕ, (fun pq : Filter.Germ (𝓝 (0 : Vec n)) ℝ × Filter.Germ (𝓝 (0 : Vec n)) ℝ =>
        (⟨n, pq.1 + pq.2⟩ : GermSig)) '' (sliceAt S n ×ˢ sliceAt S n))
    ∪ (⋃ n : ℕ, (fun pq : Filter.Germ (𝓝 (0 : Vec n)) ℝ × Filter.Germ (𝓝 (0 : Vec n)) ℝ =>
        (⟨n, pq.1 * pq.2⟩ : GermSig)) '' (sliceAt S n ×ˢ sliceAt S n))
    ∪ (⋃ n : ℕ, (fun γ : Filter.Germ (𝓝 (0 : Vec n)) ℝ =>
        (⟨n, γ⁻¹⟩ : GermSig)) '' sliceAt S n)
    ∪ (⋃ (m : ℕ) (n : ℕ)
        (p : {p : Fin n → MvPolynomial (Fin m) ℚ // ∀ i, MvPolynomial.aeval (0 : Vec m) (p i) = 0})
        (γ : sliceAt S n), SubstSet p.1 p.2 γ.1)
    ∪ (⋃ (n : ℕ) (a : Fin n → ℚ) (γ : sliceAt S n), TransSet a γ.1)
    ∪ (⋃ (n : ℕ) (i : Fin n) (γ : sliceAt S n), PrimSet i γ.1)

private lemma stage_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : Stage k₁ ⊆ Stage k₂ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro x hx
    have hx' := ih hx
    simp only [Stage]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx')))))

private lemma stage_countable : ∀ k : ℕ, (Stage k).Countable
  | 0 => by
    refine Set.countable_iUnion fun n => ?_
    have : Countable (MvPolynomial (Option (Fin n)) ℚ) := countable_mvPoly
    refine Set.countable_iUnion fun p => ?_
    exact ((finite_algGerms p.1 p.2).countable).image _
  | k + 1 => by
    have hS : (Stage k).Countable := stage_countable k
    have hSn : ∀ n, (sliceAt (Stage k) n).Countable := sliceAt_countable hS
    have : ∀ n, Countable (sliceAt (Stage k) n) := fun n => Set.countable_coe_iff.mpr (hSn n)
    refine (((((hS.union ?_).union ?_).union ?_).union ?_).union ?_).union ?_
    · exact Set.countable_iUnion fun n => ((hSn n).prod (hSn n)).image _
    · exact Set.countable_iUnion fun n => ((hSn n).prod (hSn n)).image _
    · exact Set.countable_iUnion fun n => (hSn n).image _
    · refine Set.countable_iUnion fun m => Set.countable_iUnion fun n => ?_
      have : Countable (MvPolynomial (Fin m) ℚ) := countable_mvPoly
      exact Set.countable_iUnion fun p => Set.countable_iUnion fun γ =>
        (substSet_subsingleton p.1 p.2 γ.1).countable
    · exact Set.countable_iUnion fun n => Set.countable_iUnion fun a =>
        Set.countable_iUnion fun γ => (transSet_subsingleton a γ.1).countable
    · exact Set.countable_iUnion fun n => Set.countable_iUnion fun i =>
        Set.countable_iUnion fun γ => (primSet_subsingleton i γ.1).countable

private lemma ia_mem_exists_stage {n : ℕ} {f : Vec n → ℝ} (hf : IA f) :
    ∃ k : ℕ, (⟨n, germ0 f⟩ : GermSig) ∈ Stage k := by
  induction hf with
  | @algebraic n f hfan p hp heqn =>
    refine ⟨0, ?_⟩
    simp only [Stage, Set.mem_iUnion, Set.mem_image]
    exact ⟨n, ⟨p, hp⟩, germ0 f, ⟨f, rfl, hfan, heqn⟩, rfl⟩
  | @germ n f g _ hfg ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k, ?_⟩
    rwa [show germ0 g = germ0 f from (Filter.Germ.coe_eq.mpr hfg).symm]
  | @add n f g _ _ ihf ihg =>
    obtain ⟨k₁, hk₁⟩ := ihf
    obtain ⟨k₂, hk₂⟩ := ihg
    let k := max k₁ k₂
    have hf' : germ0 f ∈ sliceAt (Stage k) n :=
      stage_mono (le_max_left k₁ k₂) hk₁
    have hg' : germ0 g ∈ sliceAt (Stage k) n :=
      stage_mono (le_max_right k₁ k₂) hk₂
    refine ⟨k + 1, ?_⟩
    have hmem : (⟨n, germ0 (f + g)⟩ : GermSig) ∈
        ⋃ m : ℕ, (fun pq : Filter.Germ (𝓝 (0 : Vec m)) ℝ × Filter.Germ (𝓝 (0 : Vec m)) ℝ =>
          (⟨m, pq.1 + pq.2⟩ : GermSig)) '' (sliceAt (Stage k) m ×ˢ sliceAt (Stage k) m) := by
      refine Set.mem_iUnion.mpr ⟨n, (germ0 f, germ0 g), ⟨hf', hg'⟩, rfl⟩
    simp only [Stage]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem)))))
  | @mul n f g _ _ ihf ihg =>
    obtain ⟨k₁, hk₁⟩ := ihf
    obtain ⟨k₂, hk₂⟩ := ihg
    let k := max k₁ k₂
    have hf' : germ0 f ∈ sliceAt (Stage k) n :=
      stage_mono (le_max_left k₁ k₂) hk₁
    have hg' : germ0 g ∈ sliceAt (Stage k) n :=
      stage_mono (le_max_right k₁ k₂) hk₂
    refine ⟨k + 1, ?_⟩
    have hmem : (⟨n, germ0 (f * g)⟩ : GermSig) ∈
        ⋃ m : ℕ, (fun pq : Filter.Germ (𝓝 (0 : Vec m)) ℝ × Filter.Germ (𝓝 (0 : Vec m)) ℝ =>
          (⟨m, pq.1 * pq.2⟩ : GermSig)) '' (sliceAt (Stage k) m ×ˢ sliceAt (Stage k) m) := by
      refine Set.mem_iUnion.mpr ⟨n, (germ0 f, germ0 g), ⟨hf', hg'⟩, rfl⟩
    simp only [Stage]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem))))
  | @inv n f _ _ ihf =>
    obtain ⟨k, hk⟩ := ihf
    refine ⟨k + 1, ?_⟩
    have hmem : (⟨n, germ0 (fun x => (f x)⁻¹)⟩ : GermSig) ∈
        ⋃ m : ℕ, (fun γ : Filter.Germ (𝓝 (0 : Vec m)) ℝ =>
          (⟨m, γ⁻¹⟩ : GermSig)) '' sliceAt (Stage k) m := by
      refine Set.mem_iUnion.mpr ⟨n, germ0 f, hk, rfl⟩
    simp only [Stage]
    exact Or.inl (Or.inl (Or.inl (Or.inr hmem)))
  | @subst m n f p hp _ ihf =>
    obtain ⟨k, hk⟩ := ihf
    refine ⟨k + 1, ?_⟩
    have hmem : (⟨m, germ0 (fun x : Vec m => f (fun i => MvPolynomial.aeval x (p i)))⟩ : GermSig) ∈
        ⋃ (m' : ℕ) (n' : ℕ)
          (p' : {p' : Fin n' → MvPolynomial (Fin m') ℚ //
            ∀ i, MvPolynomial.aeval (0 : Vec m') (p' i) = 0})
          (γ : sliceAt (Stage k) n'), SubstSet p'.1 p'.2 γ.1 := by
      simp only [Set.mem_iUnion]
      exact ⟨m, n, ⟨p, hp⟩, ⟨germ0 f, hk⟩, f, rfl, rfl⟩
    simp only [Stage]
    exact Or.inl (Or.inl (Or.inr hmem))
  | @translate n f g a _ hrec ihf =>
    obtain ⟨k, hk⟩ := ihf
    refine ⟨k + 1, ?_⟩
    have hmem : (⟨n, germ0 g⟩ : GermSig) ∈
        ⋃ (n' : ℕ) (a' : Fin n' → ℚ) (γ : sliceAt (Stage k) n'), TransSet a' γ.1 := by
      simp only [Set.mem_iUnion]
      exact ⟨n, a, ⟨germ0 f, hk⟩, f, g, rfl, hrec, rfl⟩
    simp only [Stage]
    exact Or.inl (Or.inr hmem)
  | @primitive n f i _ ihf =>
    obtain ⟨k, hk⟩ := ihf
    refine ⟨k + 1, ?_⟩
    have hmem : (⟨n, germ0 (fun x : Vec n => ∫ t in (0 : ℝ)..x i, f (Function.update x i t))⟩ :
        GermSig) ∈
        ⋃ (n' : ℕ) (i' : Fin n') (γ : sliceAt (Stage k) n'), PrimSet i' γ.1 := by
      simp only [Set.mem_iUnion]
      exact ⟨n, i, ⟨germ0 f, hk⟩, f, rfl, rfl⟩
    simp only [Stage]
    exact Or.inr hmem

private lemma integratedNumbers_countable : integratedNumbers.Countable := by
  let AllStages : Set GermSig := ⋃ k : ℕ, Stage k
  have hAll : AllStages.Countable := Set.countable_iUnion stage_countable
  let emb : ℝ → GermSig := fun a => ⟨0, germ0 (fun _ : Vec 0 => a)⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    have hg : germ0 (fun _ : Vec 0 => a) = germ0 (fun _ : Vec 0 => b) :=
      eq_of_heq (Sigma.mk.inj hab).2
    have hev : (fun _ : Vec 0 => a) =ᶠ[𝓝 (0 : Vec 0)] (fun _ : Vec 0 => b) :=
      Filter.Germ.coe_eq.mp hg
    exact hev.eq_of_nhds
  have hsub : integratedNumbers ⊆ emb ⁻¹' AllStages := by
    intro a ha
    obtain ⟨k, hk⟩ := ia_mem_exists_stage ha
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  exact (hAll.preimage hemb_inj).mono hsub

/-! Part 5: Ring and additive closure of `integratedNumbers` -/

private lemma rat_mem_integratedNumbers (q : ℚ) : (q : ℝ) ∈ integratedNumbers := by
  let p : MvPolynomial (Option (Fin 0)) ℚ := MvPolynomial.X none - MvPolynomial.C q
  have hp : p ≠ 0 := by
    intro h0
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (none : Option (Fin 0)) 1)) h0
    have h1 : (Finsupp.single (none : Option (Fin 0)) 1) ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    simp [p, MvPolynomial.coeff_X, MvPolynomial.coeff_C, h1.symm] at hc
  refine IA.algebraic analyticAt_const p hp ?_
  filter_upwards with x
  simp [p]

private lemma zero_mem_integratedNumbers : (0 : ℝ) ∈ integratedNumbers := by
  simpa using rat_mem_integratedNumbers 0

private lemma add_mem_integratedNumbers {a b : ℝ}
    (ha : a ∈ integratedNumbers) (hb : b ∈ integratedNumbers) :
    a + b ∈ integratedNumbers :=
  IA.add ha hb

private lemma mul_mem_integratedNumbers {a b : ℝ}
    (ha : a ∈ integratedNumbers) (hb : b ∈ integratedNumbers) :
    a * b ∈ integratedNumbers :=
  IA.mul ha hb

private lemma neg_mem_integratedNumbers {a : ℝ} (ha : a ∈ integratedNumbers) :
    -a ∈ integratedNumbers := by
  have h1 : (-1 : ℝ) ∈ integratedNumbers := by
    simpa using rat_mem_integratedNumbers (-1)
  have hm := mul_mem_integratedNumbers h1 ha
  simpa using hm

private lemma sub_mem_integratedNumbers {a b : ℝ}
    (ha : a ∈ integratedNumbers) (hb : b ∈ integratedNumbers) :
    a - b ∈ integratedNumbers := by
  rw [sub_eq_add_neg]
  exact add_mem_integratedNumbers ha (neg_mem_integratedNumbers hb)

/-! Part 6: Subgraph definability and integral-volume decomposition -/

private lemma defines_preimage_comp {b : Bool} {ι : Type} {s : Set (ι → ℝ)}
    (hs : Defines b s) (hb : b = false) :
    ∀ {κ : Type} (φ : ι → κ), Defines false {y : κ → ℝ | (y ∘ φ) ∈ s} := by
  induction hs with
  | @poly ι' p =>
    intro κ φ
    have heq : {y : κ → ℝ | (y ∘ φ) ∈ {x : ι' → ℝ | 0 < MvPolynomial.aeval x p}} =
        {y : κ → ℝ | 0 < MvPolynomial.aeval y (MvPolynomial.rename φ p)} := by
      ext y
      simp [MvPolynomial.aeval_rename]
    rw [heq]
    exact Defines.poly (MvPolynomial.rename φ p)
  | restricted _ _ _ h _ =>
    rw [hb] at h
    exact Bool.noConfusion h
  | inter _ _ ih₁ ih₂ =>
    intro κ φ
    exact (ih₁ φ).inter (ih₂ φ)
  | compl _ ih =>
    intro κ φ
    exact (ih φ).compl
  | @proj ι' s _ ih =>
    intro κ φ
    let s' : Set (Option κ → ℝ) := {w : Option κ → ℝ | (w ∘ Option.map φ) ∈ s}
    have hs' : Defines false s' := ih (Option.map φ)
    have heq : {y : κ → ℝ | (y ∘ φ) ∈ {x : ι' → ℝ | ∃ t : ℝ, (fun i => Option.elim i t x) ∈ s}} =
        {y : κ → ℝ | ∃ t : ℝ, (fun j => Option.elim j t y) ∈ s'} := by
      ext y
      simp only [Set.mem_ofPred_eq, s']
      refine exists_congr fun t => ?_
      have hfun : (fun i => Option.elim i t (y ∘ φ)) =
          (fun j => Option.elim j t y) ∘ Option.map φ := by
        funext i
        cases i <;> rfl
      rw [hfun]
    rw [heq]
    exact Defines.proj hs'

private lemma defines_false_preimage_comp {ι κ : Type} {s : Set (ι → ℝ)}
    (hs : Defines false s) (φ : ι → κ) :
    Defines false {y : κ → ℝ | (y ∘ φ) ∈ s} :=
  defines_preimage_comp hs rfl φ

private lemma subgraph_pos_defines_false {n : ℕ} {f : Vec n → ℝ} (hf : HasGraph false f) :
    Defines false {z : Vec (n + 1) | 0 < z (Fin.last n) ∧ z (Fin.last n) < f (z ∘ Fin.castSucc)} := by
  let G : Set (Option (Fin n) → ℝ) := {w | w none = f (w ∘ some)}
  have hG : Defines false G := hf
  let G' : Set (Option (Fin (n + 1)) → ℝ) := {w | (w ∘ Option.map Fin.castSucc) ∈ G}
  have hG' : Defines false G' := defines_false_preimage_comp hG (Option.map Fin.castSucc)
  let Pdiff : MvPolynomial (Option (Fin (n + 1))) ℚ :=
    MvPolynomial.X none - MvPolynomial.X (some (Fin.last n))
  have hPdiff : Defines false {w : Option (Fin (n + 1)) → ℝ | 0 < MvPolynomial.aeval w Pdiff} :=
    Defines.poly Pdiff
  have hproj : Defines false
      {z : Vec (n + 1) | ∃ t : ℝ, (fun i => Option.elim i t z) ∈
        (G' ∩ {w : Option (Fin (n + 1)) → ℝ | 0 < MvPolynomial.aeval w Pdiff})} :=
    Defines.proj (hG'.inter hPdiff)
  have hpos : Defines false
      {z : Vec (n + 1) | 0 < MvPolynomial.aeval z (MvPolynomial.X (Fin.last n) :
        MvPolynomial (Fin (n + 1)) ℚ)} :=
    Defines.poly (MvPolynomial.X (Fin.last n))
  have hset : {z : Vec (n + 1) | 0 < z (Fin.last n) ∧ z (Fin.last n) < f (z ∘ Fin.castSucc)} =
      {z : Vec (n + 1) | 0 < MvPolynomial.aeval z (MvPolynomial.X (Fin.last n) :
        MvPolynomial (Fin (n + 1)) ℚ)} ∩
      {z : Vec (n + 1) | ∃ t : ℝ, (fun i => Option.elim i t z) ∈
        (G' ∩ {w : Option (Fin (n + 1)) → ℝ | 0 < MvPolynomial.aeval w Pdiff})} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, G', G, Pdiff, map_sub, MvPolynomial.aeval_X,
      Function.comp_apply, Option.map_none, Option.elim_none, Option.elim_some, sub_pos]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, f (z ∘ Fin.castSucc), ?_, h2⟩
      have hcomp : ((fun i => Option.elim i (f (z ∘ Fin.castSucc)) z) ∘
          Option.map Fin.castSucc) ∘ some = z ∘ Fin.castSucc := by
        funext j; rfl
      rw [hcomp]
    · rintro ⟨h1, t, ht, hlt⟩
      have hcomp : ((fun i => Option.elim i t z) ∘ Option.map Fin.castSucc) ∘ some =
          z ∘ Fin.castSucc := by
        funext j; rfl
      rw [hcomp] at ht
      exact ⟨h1, ht ▸ hlt⟩
  rw [hset]
  exact hpos.inter hproj

private lemma subgraph_neg_defines_false {n : ℕ} {f : Vec n → ℝ} (hf : HasGraph false f) :
    Defines false {z : Vec (n + 1) | 0 < z (Fin.last n) ∧ z (Fin.last n) < -f (z ∘ Fin.castSucc)} := by
  let G : Set (Option (Fin n) → ℝ) := {w | w none = f (w ∘ some)}
  have hG : Defines false G := hf
  let G' : Set (Option (Fin (n + 1)) → ℝ) := {w | (w ∘ Option.map Fin.castSucc) ∈ G}
  have hG' : Defines false G' := defines_false_preimage_comp hG (Option.map Fin.castSucc)
  let Pdiff : MvPolynomial (Option (Fin (n + 1))) ℚ :=
    -MvPolynomial.X none - MvPolynomial.X (some (Fin.last n))
  have hPdiff : Defines false {w : Option (Fin (n + 1)) → ℝ | 0 < MvPolynomial.aeval w Pdiff} :=
    Defines.poly Pdiff
  have hproj : Defines false
      {z : Vec (n + 1) | ∃ t : ℝ, (fun i => Option.elim i t z) ∈
        (G' ∩ {w : Option (Fin (n + 1)) → ℝ | 0 < MvPolynomial.aeval w Pdiff})} :=
    Defines.proj (hG'.inter hPdiff)
  have hpos : Defines false
      {z : Vec (n + 1) | 0 < MvPolynomial.aeval z (MvPolynomial.X (Fin.last n) :
        MvPolynomial (Fin (n + 1)) ℚ)} :=
    Defines.poly (MvPolynomial.X (Fin.last n))
  have hset : {z : Vec (n + 1) | 0 < z (Fin.last n) ∧ z (Fin.last n) < -f (z ∘ Fin.castSucc)} =
      {z : Vec (n + 1) | 0 < MvPolynomial.aeval z (MvPolynomial.X (Fin.last n) :
        MvPolynomial (Fin (n + 1)) ℚ)} ∩
      {z : Vec (n + 1) | ∃ t : ℝ, (fun i => Option.elim i t z) ∈
        (G' ∩ {w : Option (Fin (n + 1)) → ℝ | 0 < MvPolynomial.aeval w Pdiff})} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, G', G, Pdiff, map_sub, map_neg,
      MvPolynomial.aeval_X, Function.comp_apply, Option.map_none, Option.elim_none,
      Option.elim_some, sub_pos]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, f (z ∘ Fin.castSucc), ?_, h2⟩
      have hcomp : ((fun i => Option.elim i (f (z ∘ Fin.castSucc)) z) ∘
          Option.map Fin.castSucc) ∘ some = z ∘ Fin.castSucc := by
        funext j; rfl
      rw [hcomp]
    · rintro ⟨h1, t, ht, hlt⟩
      have hcomp : ((fun i => Option.elim i t z) ∘ Option.map Fin.castSucc) ∘ some =
          z ∘ Fin.castSucc := by
        funext j; rfl
      rw [hcomp] at ht
      exact ⟨h1, ht ▸ hlt⟩
  rw [hset]
  exact hpos.inter hproj

private lemma volume_subgraph_eq_lintegral {n : ℕ} {g : Vec n → ℝ} (hg : Integrable g) :
    volume {z : Vec (n + 1) | 0 < z (Fin.last n) ∧ z (Fin.last n) < g (z ∘ Fin.castSucc)} =
      ∫⁻ x : Vec n, ENNReal.ofReal (g x) ∂volume := by
  let e1 : Vec (n + 1) ≃ᵐ ℝ × Vec n :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  let e : Vec (n + 1) ≃ᵐ Vec n × ℝ := e1.trans MeasurableEquiv.prodComm
  have he1 : MeasurePreserving e1 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have he : MeasurePreserving e volume (volume.prod volume) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Vec n)))).comp he1
  have hpre : e ⁻¹' regionBetween (fun _ : Vec n => (0 : ℝ)) g Set.univ =
      {z : Vec (n + 1) | 0 < z (Fin.last n) ∧ z (Fin.last n) < g (z ∘ Fin.castSucc)} := by
    ext z
    have hez : e z = (z ∘ Fin.castSucc, z (Fin.last n)) := by
      ext
      · change (Fin.last n).removeNth z _ = z (Fin.castSucc _)
        simp [Fin.removeNth, Fin.succAbove_last]
      · rfl
    simp [regionBetween, hez]
  rw [← hpre, he.measure_preimage_equiv]
  have hreg := volume_regionBetween_eq_lintegral (μ := (volume : Measure (Vec n)))
    (f := fun _ : Vec n => (0 : ℝ)) (g := g) (s := Set.univ)
    aemeasurable_const (by simpa using hg.aemeasurable) MeasurableSet.univ
  simpa using hreg

private lemma lintegral_ofReal_lt_top_of_integrable {n : ℕ} {g : Vec n → ℝ} (hg : Integrable g) :
    (∫⁻ x : Vec n, ENNReal.ofReal (g x) ∂volume) < ⊤ := by
  refine lt_of_le_of_lt ?_ hg.2
  refine lintegral_mono fun x => ?_
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self (g x))

private lemma integral_eq_volume_subgraph_sub {n : ℕ} {f : Vec n → ℝ} (hf : Integrable f) :
    let Spos : Set (Vec (n + 1)) :=
      {z | 0 < z (Fin.last n) ∧ z (Fin.last n) < f (z ∘ Fin.castSucc)}
    let Sneg : Set (Vec (n + 1)) :=
      {z | 0 < z (Fin.last n) ∧ z (Fin.last n) < -f (z ∘ Fin.castSucc)}
    volume Spos < ⊤ ∧ volume Sneg < ⊤ ∧
      (∫ x, f x) = (volume Spos).toReal - (volume Sneg).toReal := by
  intro Spos Sneg
  have hpos : volume Spos = ∫⁻ x : Vec n, ENNReal.ofReal (f x) ∂volume :=
    volume_subgraph_eq_lintegral hf
  have hneg : volume Sneg = ∫⁻ x : Vec n, ENNReal.ofReal (-f x) ∂volume :=
    volume_subgraph_eq_lintegral hf.neg
  refine ⟨?_, ?_, ?_⟩
  · rw [hpos]; exact lintegral_ofReal_lt_top_of_integrable hf
  · rw [hneg]; exact lintegral_ofReal_lt_top_of_integrable hf.neg
  · rw [hpos, hneg]
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf

/-! Part 7: Lebesgue nullity of algebraic hypersurfaces and sign-cell reduction -/

private lemma volume_mvPoly_zero_eq_zero :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℚ), p ≠ 0 →
      volume {x : Vec n | MvPolynomial.aeval x p = 0} = 0
  | 0, p, hp => by
    have hpconst : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
      ext d
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd
      simp [MvPolynomial.coeff_C]
    have hc0 : MvPolynomial.coeff 0 p ≠ 0 := by
      intro h
      apply hp
      rw [hpconst, h, map_zero]
    have hempty : {x : Vec 0 | MvPolynomial.aeval x p = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hpconst, MvPolynomial.aeval_C, eq_ratCast]
      exact Rat.cast_ne_zero.mpr hc0
    rw [hempty, measure_empty]
  | n + 1, p, hp => by
    let Q : Polynomial (MvPolynomial (Fin n) ℚ) := MvPolynomial.finSuccEquiv ℚ n p
    have hQne : Q ≠ 0 := by
      intro h0
      exact hp ((MvPolynomial.finSuccEquiv ℚ n).injective (by simpa [Q] using h0))
    have hex_coeff : ∃ k : ℕ, Q.coeff k ≠ 0 := by
      by_contra h
      push Not at h
      exact hQne (Polynomial.ext fun k => by simp [h k])
    obtain ⟨k₀, hk₀⟩ := hex_coeff
    let c₀ : MvPolynomial (Fin n) ℚ := Q.coeff k₀
    have hbad : volume {y : Vec n | MvPolynomial.aeval y c₀ = 0} = 0 :=
      volume_mvPoly_zero_eq_zero c₀ hk₀
    let Z : Set (Vec (n + 1)) := {x : Vec (n + 1) | MvPolynomial.aeval x p = 0}
    have hZmeas : MeasurableSet Z :=
      (isClosed_eq (continuous_aeval_rat p) continuous_const).measurableSet
    let e : Vec (n + 1) ≃ᵐ ℝ × Vec n :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let S : Set (ℝ × Vec n) := e.symm ⁻¹' Z
    have hSmeas : MeasurableSet S := hZmeas.preimage e.symm.measurable
    have hvol : volume Z = (volume.prod volume) S := by
      have hpre : e ⁻¹' S = Z := by
        ext x; simp [S]
      rw [← hpre, he.measure_preimage_equiv]
    rw [hvol, Measure.prod_apply_symm hSmeas]
    have hae : (fun y : Vec n => volume ((fun t : ℝ => (t, y)) ⁻¹' S)) =ᵐ[volume] fun _ => 0 := by
      have hgood : ∀ᵐ y : Vec n ∂volume, MvPolynomial.aeval y c₀ ≠ 0 :=
        ae_iff.mpr (by simpa using hbad)
      filter_upwards [hgood] with y hy
      let q : Polynomial ℝ := Q.map (MvPolynomial.aeval y).toRingHom
      have hq_ne : q ≠ 0 := by
        intro h0
        have hc : q.coeff k₀ = 0 := by rw [h0, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map] at hc
        exact hy hc
      have hsub : ((fun t : ℝ => (t, y)) ⁻¹' S) ⊆ (q.roots.toFinset : Set ℝ) := by
        intro t ht
        have hcons : e.symm (t, y) = Fin.cons t y := by
          ext j
          refine Fin.cases ?_ ?_ j
          · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          · intro k; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have htz : MvPolynomial.aeval (Fin.cons t y) p = 0 := by
          have ht' : e.symm (t, y) ∈ Z := ht
          rw [hcons] at ht'
          exact ht'
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
        rw [show Polynomial.eval t q = MvPolynomial.aeval (Fin.cons t y) p from
          eval_finSuccEquiv_rat p t y]
        exact htz
      exact measure_mono_null hsub (q.roots.toFinset.finite_toSet.measure_zero volume)
    rw [lintegral_congr_ae hae, lintegral_zero]

private noncomputable def realSign (r : ℝ) : Fin 3 :=
  if r < 0 then 0 else if r = 0 then 1 else 2

private lemma realSign_eq_zero_iff {r : ℝ} : realSign r = 0 ↔ r < 0 := by
  unfold realSign
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

private lemma realSign_eq_one_iff {r : ℝ} : realSign r = 1 ↔ r = 0 := by
  unfold realSign
  split_ifs with h1 h2
  · have hne : r ≠ 0 := ne_of_lt h1
    simp [hne]
  · simp [h2]
  · simp [h2]

private lemma realSign_eq_two_iff {r : ℝ} : realSign r = 2 ↔ 0 < r := by
  unfold realSign
  split_ifs with h1 h2
  · have hnot : ¬ 0 < r := not_lt.mpr h1.le
    simp [hnot]
  · simp [h2]
  · have hpos : 0 < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    simp [hpos]

private lemma qf_volume_mem_integratedNumbers
    (hH2 : ∀ (n : ℕ) (L : List (MvPolynomial (Fin n) ℚ)), 1 ≤ n →
      volume {x : Vec n | ∀ g ∈ L, 0 < MvPolynomial.aeval x g} < ⊤ →
      (volume {x : Vec n | ∀ g ∈ L, 0 < MvPolynomial.aeval x g}).toReal ∈ integratedNumbers)
    {n : ℕ} (hn : 1 ≤ n)
    (L : List (List (MvPolynomial (Fin n) ℚ) × List (MvPolynomial (Fin n) ℚ)))
    (hfin : volume {x : Vec n | ∃ p ∈ L,
      (∀ f ∈ p.1, MvPolynomial.aeval x f = 0) ∧
      (∀ g ∈ p.2, 0 < MvPolynomial.aeval x g)} < ⊤) :
    (volume {x : Vec n | ∃ p ∈ L,
      (∀ f ∈ p.1, MvPolynomial.aeval x f = 0) ∧
      (∀ g ∈ p.2, 0 < MvPolynomial.aeval x g)}).toReal ∈ integratedNumbers := by
  classical
  let S : Set (Vec n) := {x : Vec n | ∃ p ∈ L,
    (∀ f ∈ p.1, MvPolynomial.aeval x f = 0) ∧ (∀ g ∈ p.2, 0 < MvPolynomial.aeval x g)}
  let Ps : List (MvPolynomial (Fin n) ℚ) := L.flatMap (fun p => p.1 ++ p.2)
  let Cell (σ : Fin Ps.length → Fin 3) : Set (Vec n) :=
    {x : Vec n | ∀ i : Fin Ps.length, realSign (MvPolynomial.aeval x (Ps.get i)) = σ i}
  have hCell_meas : ∀ σ, MeasurableSet (Cell σ) := by
    intro σ
    have heq : Cell σ = ⋂ i : Fin Ps.length,
        {x : Vec n | realSign (MvPolynomial.aeval x (Ps.get i)) = σ i} := by
      ext x; simp [Cell]
    rw [heq]
    refine MeasurableSet.iInter fun i => ?_
    match σ i with
    | ⟨0, _⟩ =>
      have hset : {x : Vec n | realSign (MvPolynomial.aeval x (Ps.get i)) = ⟨0, by omega⟩} =
          {x : Vec n | MvPolynomial.aeval x (Ps.get i) < 0} := by
        ext x; exact realSign_eq_zero_iff
      rw [hset]
      exact (isOpen_lt (continuous_aeval_rat (Ps.get i)) continuous_const).measurableSet
    | ⟨1, _⟩ =>
      have hset : {x : Vec n | realSign (MvPolynomial.aeval x (Ps.get i)) = ⟨1, by omega⟩} =
          {x : Vec n | MvPolynomial.aeval x (Ps.get i) = 0} := by
        ext x; exact realSign_eq_one_iff
      rw [hset]
      exact (isClosed_eq (continuous_aeval_rat (Ps.get i)) continuous_const).measurableSet
    | ⟨2, _⟩ =>
      have hset : {x : Vec n | realSign (MvPolynomial.aeval x (Ps.get i)) = ⟨2, by omega⟩} =
          {x : Vec n | 0 < MvPolynomial.aeval x (Ps.get i)} := by
        ext x; exact realSign_eq_two_iff
      rw [hset]
      exact (isOpen_lt continuous_const (continuous_aeval_rat (Ps.get i))).measurableSet
  have hCell_disj : Pairwise (fun σ₁ σ₂ => Disjoint (Cell σ₁) (Cell σ₂)) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    exact (hx₁ i).symm.trans (hx₂ i)
  have hCell_inv : ∀ σ {x y : Vec n}, x ∈ Cell σ → y ∈ Cell σ → (x ∈ S ↔ y ∈ S) := by
    intro σ x y hx hy
    have hq_sign : ∀ q ∈ Ps,
        realSign (MvPolynomial.aeval x q) = realSign (MvPolynomial.aeval y q) := by
      intro q hq
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
      exact (hx i).trans (hy i).symm
    have hq_zero : ∀ q ∈ Ps, MvPolynomial.aeval x q = 0 ↔ MvPolynomial.aeval y q = 0 := by
      intro q hq
      rw [← realSign_eq_one_iff, ← realSign_eq_one_iff, hq_sign q hq]
    have hq_pos : ∀ q ∈ Ps, 0 < MvPolynomial.aeval x q ↔ 0 < MvPolynomial.aeval y q := by
      intro q hq
      rw [← realSign_eq_two_iff, ← realSign_eq_two_iff, hq_sign q hq]
    simp only [S, Set.mem_ofPred_eq]
    refine exists_congr fun p => and_congr_right fun hp => and_congr ?_ ?_
    · refine forall₂_congr fun f hf => hq_zero f ?_
      exact List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ hf⟩
    · refine forall₂_congr fun g hg => hq_pos g ?_
      exact List.mem_flatMap.mpr ⟨p, hp, List.mem_append_right _ hg⟩
  let Good : Finset (Fin Ps.length → Fin 3) :=
    Finset.univ.filter (fun σ => (Cell σ ∩ S).Nonempty)
  have hS_eq : S = ⋃ σ ∈ Good, Cell σ := by
    ext x
    constructor
    · intro hx
      let σ : Fin Ps.length → Fin 3 := fun i => realSign (MvPolynomial.aeval x (Ps.get i))
      have hxσ : x ∈ Cell σ := fun _ => rfl
      have hσG : σ ∈ Good := by
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x, hxσ, hx⟩
      exact Set.mem_biUnion hσG hxσ
    · intro hx
      obtain ⟨σ, hσG, hxσ⟩ := Set.mem_iUnion₂.mp hx
      have hne : (Cell σ ∩ S).Nonempty := (Finset.mem_filter.mp hσG).2
      obtain ⟨y, hyσ, hyS⟩ := hne
      exact (hCell_inv σ hxσ hyσ).mpr hyS
  have hvol_sum : volume S = ∑ σ ∈ Good, volume (Cell σ) := by
    rw [hS_eq]
    exact measure_biUnion_finset (fun σ₁ _ σ₂ _ hne => hCell_disj hne) (fun σ _ => hCell_meas σ)
  have hcell_ne_top : ∀ σ ∈ Good, volume (Cell σ) ≠ ⊤ := by
    intro σ hσ
    have hle : volume (Cell σ) ≤ volume S := by
      rw [hvol_sum]
      exact Finset.single_le_sum (f := fun τ => volume (Cell τ)) (fun _ _ => zero_le) hσ
    exact (lt_of_le_of_lt hle hfin).ne
  have htoReal : (volume S).toReal = ∑ σ ∈ Good, (volume (Cell σ)).toReal := by
    rw [hvol_sum, ENNReal.toReal_sum hcell_ne_top]
  rw [show {x : Vec n | ∃ p ∈ L, (∀ f ∈ p.1, MvPolynomial.aeval x f = 0) ∧
      (∀ g ∈ p.2, 0 < MvPolynomial.aeval x g)} = S from rfl, htoReal]
  have hsum_mem : ∀ (T : Finset (Fin Ps.length → Fin 3)),
      (∀ σ ∈ T, (volume (Cell σ)).toReal ∈ integratedNumbers) →
      (∑ σ ∈ T, (volume (Cell σ)).toReal) ∈ integratedNumbers := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using zero_mem_integratedNumbers
    | @insert a s ha ih =>
      intro hT
      rw [Finset.sum_insert ha]
      exact add_mem_integratedNumbers (hT a (Finset.mem_insert_self a s))
        (ih fun σ hσ => hT σ (Finset.mem_insert_of_mem hσ))
  refine hsum_mem Good fun σ hσ => ?_
  by_cases hzero : ∃ i : Fin Ps.length, σ i = 1 ∧ Ps.get i ≠ 0
  · obtain ⟨i, hσi, hpi⟩ := hzero
    have hsub : Cell σ ⊆ {x : Vec n | MvPolynomial.aeval x (Ps.get i) = 0} := by
      intro x hx
      exact realSign_eq_one_iff.mp ((hx i).trans hσi)
    have hvol0 : volume (Cell σ) = 0 :=
      measure_mono_null hsub (volume_mvPoly_zero_eq_zero (Ps.get i) hpi)
    simpa [hvol0] using zero_mem_integratedNumbers
  · push Not at hzero
    let Gs : List (MvPolynomial (Fin n) ℚ) :=
      (List.finRange Ps.length).flatMap fun i =>
        if σ i = 2 then [Ps.get i]
        else if σ i = 0 then [-Ps.get i]
        else []
    have hCell_eq : Cell σ = {x : Vec n | ∀ g ∈ Gs, 0 < MvPolynomial.aeval x g} := by
      ext x
      constructor
      · intro hx g hg
        simp only [Gs, List.mem_flatMap, List.mem_finRange, true_and] at hg
        obtain ⟨i, hgi⟩ := hg
        split_ifs at hgi with h2 h0
        · simp only [List.mem_singleton] at hgi
          subst hgi
          exact realSign_eq_two_iff.mp ((hx i).trans h2)
        · simp only [List.mem_singleton] at hgi
          subst hgi
          have hlt : MvPolynomial.aeval x (Ps.get i) < 0 :=
            realSign_eq_zero_iff.mp ((hx i).trans h0)
          simp only [map_neg, neg_pos]
          exact hlt
        · simp at hgi
      · intro hx i
        match hsi : σ i with
        | ⟨0, _⟩ =>
          have hsi' : σ i = 0 := hsi
          have hmem : -Ps.get i ∈ Gs := by
            simp only [Gs, List.mem_flatMap, List.mem_finRange, true_and]
            refine ⟨i, ?_⟩
            simp [hsi']
          have hpos : 0 < MvPolynomial.aeval x (-Ps.get i) := hx (-Ps.get i) hmem
          simp only [map_neg, neg_pos] at hpos
          exact realSign_eq_zero_iff.mpr hpos
        | ⟨1, _⟩ =>
          have hsi' : σ i = 1 := hsi
          have hp0 : Ps.get i = 0 := hzero i hsi'
          rw [hp0, map_zero]
          exact realSign_eq_one_iff.mpr rfl
        | ⟨2, _⟩ =>
          have hsi' : σ i = 2 := hsi
          have hmem : Ps.get i ∈ Gs := by
            simp only [Gs, List.mem_flatMap, List.mem_finRange, true_and]
            refine ⟨i, ?_⟩
            simp [hsi']
          have hpos : 0 < MvPolynomial.aeval x (Ps.get i) := hx (Ps.get i) hmem
          exact realSign_eq_two_iff.mpr hpos
    rw [hCell_eq]
    have hfin_cell : volume {x : Vec n | ∀ g ∈ Gs, 0 < MvPolynomial.aeval x g} < ⊤ := by
      rw [← hCell_eq]
      exact lt_top_iff_ne_top.mpr (hcell_ne_top σ hσ)
    exact hH2 n Gs hn hfin_cell

/-! Part 8: Hypotheses and main reduction theorem -/

def H1 : Prop :=
  ∀ (n : ℕ) (S : Set (Vec n)), Defines false S →
    ∃ L : List (List (MvPolynomial (Fin n) ℚ) × List (MvPolynomial (Fin n) ℚ)),
      S = {x : Vec n | ∃ p ∈ L,
        (∀ f ∈ p.1, MvPolynomial.aeval x f = 0) ∧
        (∀ g ∈ p.2, 0 < MvPolynomial.aeval x g)}

def H2 : Prop :=
  ∀ (n : ℕ) (L : List (MvPolynomial (Fin n) ℚ)), 1 ≤ n →
    volume {x : Vec n | ∀ g ∈ L, 0 < MvPolynomial.aeval x g} < ⊤ →
    (volume {x : Vec n | ∀ g ∈ L, 0 < MvPolynomial.aeval x g}).toReal ∈ integratedNumbers

theorem main : H1 → H2 → OMA.R_mo_332387_R1.H3 := by
  intro hH1 hH2
  refine ⟨integratedNumbers_countable, ?_⟩
  intro a ha
  obtain ⟨n, f, hf_graph, hf_int, hfa⟩ := ha
  let Spos : Set (Vec (n + 1)) :=
    {z | 0 < z (Fin.last n) ∧ z (Fin.last n) < f (z ∘ Fin.castSucc)}
  let Sneg : Set (Vec (n + 1)) :=
    {z | 0 < z (Fin.last n) ∧ z (Fin.last n) < -f (z ∘ Fin.castSucc)}
  have hpos_def : Defines false Spos := subgraph_pos_defines_false hf_graph
  have hneg_def : Defines false Sneg := subgraph_neg_defines_false hf_graph
  obtain ⟨hpos_fin, hneg_fin, hint_eq⟩ := integral_eq_volume_subgraph_sub hf_int
  obtain ⟨Lpos, hLpos⟩ := hH1 (n + 1) Spos hpos_def
  obtain ⟨Lneg, hLneg⟩ := hH1 (n + 1) Sneg hneg_def
  have hpos_fin' : volume Spos < ⊤ := hpos_fin
  have hneg_fin' : volume Sneg < ⊤ := hneg_fin
  have hpos_mem : (volume Spos).toReal ∈ integratedNumbers := by
    rw [hLpos] at hpos_fin' ⊢
    exact qf_volume_mem_integratedNumbers hH2 (Nat.succ_pos n) Lpos hpos_fin'
  have hneg_mem : (volume Sneg).toReal ∈ integratedNumbers := by
    rw [hLneg] at hneg_fin' ⊢
    exact qf_volume_mem_integratedNumbers hH2 (Nat.succ_pos n) Lneg hneg_fin'
  rw [← hfa, hint_eq]
  exact sub_mem_integratedNumbers hpos_mem hneg_mem

end OMA.R_mo_332387_R1_H3_R1
