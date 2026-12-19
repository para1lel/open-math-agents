import OMAReductions.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1
import Mathlib

-- Reduction wp-mlc-conjecture-is-the-mandelbrot-set-locally-connected.R1.H1.R2
-- Credit: @para1lel

/-!
# Real-Slice Dynamical Reduction of Real MLC (`wp-mlc-...R1.H1`)

Proves unconditionally in `main`:
1. Exact real-slice characterization: `mandelbrot ∩ ℝ = [-2, 1/4]` (discharging `(1/4, 2]`).
2. General complex attracting-cycle basin openness theorem: whenever `(quadratic c₀)^[p] z₀ = z₀`
   with `p ≥ 1`, multiplier `‖iterDeriv p c₀ z₀‖ < 1`, and the critical orbit `(quadratic c₀)^[n] 0`
   comes arbitrarily close to `z₀`, a fixed trapping ball `Metric.closedBall z₀ r` is mapped into
   itself by `(quadratic c)^[p]` for all `c` near `c₀` (by the complex MVT without implicit-function
   tracking), proving `c₀ ∈ interior mandelbrot`.
3. Complete superattracting hyperbolic center discharge: every `c₀ : ℂ` with
   `(quadratic c₀)^[p] 0 = 0` (`1 ≤ p`) satisfies `c₀ ∈ interior mandelbrot`.
4. Complete main-cardioid real interior discharge: `(-3/4, 1/4) ⊆ interior mandelbrot`, via
   monotone convergence of `(realQuad t)^[n] 0` (`t ≥ 0`) and `(realQuad t)^[2*n] 0` (`t < 0`).
5. Complete period-2 bulb real interior discharge: `(-5/4, -3/4) ⊆ interior mandelbrot`, via
   monotone convergence of `(realQuad t)^[2*n] 0` on `(-1, -3/4)`, superattracting `t = -1`, and
   an explicit global geometric contraction `(realQuad t)^[4*n] 0 → p₂` with ratio `(4(-t-1))^2 < 1`
   on `(-5/4, -1)`.

Splits the remaining real frontier orthogonally into:
* `H1`: The four explicit algebraic root/tip points `re ∈ {1/4, -3/4, -5/4, -2}`.
* `H2`: Strictly preperiodic real Misiurewicz parameters in `(-2, -5/4)`.
* `H3`: Non-preperiodic real parameters in `(-2, -5/4)` (Feigenbaum / Lyubich-Graczyk-Swiatek core).
-/

namespace OMA.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1_H1_R2

open Topology Filter Metric OMA.S_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected

/- ### Section 1: Real-Axis Iterates and Exact Real Slice `[-2, 1/4]` -/

private def realQuad (t x : ℝ) : ℝ := x ^ 2 + t

private lemma quadratic_iter_ofReal (t : ℝ) :
    ∀ n : ℕ, (quadratic (t : ℂ))^[n] 0 = ((realQuad t)^[n] 0 : ℂ)
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', quadratic_iter_ofReal t n]
    simp [quadratic, realQuad]

private lemma realQuad_ge_linear_of_gt_quarter {t : ℝ} (ht : 1 / 4 < t) :
    ∀ n : ℕ, (n : ℝ) * (t - 1 / 4) ≤ (realQuad t)^[n] 0
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := realQuad_ge_linear_of_gt_quarter ht n
    set x := (realQuad t)^[n] 0
    have hstep : x + (t - 1 / 4) ≤ realQuad t x := by
      dsimp [realQuad]
      nlinarith [sq_nonneg (x - 1 / 2)]
    rw [Nat.cast_add, Nat.cast_one]
    linarith

private lemma not_mem_mandelbrot_of_real_gt_quarter {t : ℝ} (ht : 1 / 4 < t) :
    (t : ℂ) ∉ mandelbrot := by
  rintro ⟨R, hR⟩
  have hpos : 0 < t - 1 / 4 := sub_pos.mpr ht
  obtain ⟨n, hn⟩ := exists_nat_gt (R / (t - 1 / 4))
  have hmul : R < (n : ℝ) * (t - 1 / 4) := (div_lt_iff₀ hpos).mp hn
  have hlin := realQuad_ge_linear_of_gt_quarter ht n
  have hbd := hR n
  rw [quadratic_iter_ofReal, Complex.norm_real, Real.norm_eq_abs] at hbd
  have habs : (realQuad t)^[n] 0 ≤ |(realQuad t)^[n] 0| := le_abs_self _
  linarith

private lemma mem_mandelbrot_of_real_Icc {t : ℝ} (hlo : -2 ≤ t) (hhi : t ≤ 1 / 4) :
    (t : ℂ) ∈ mandelbrot := by
  have hdisc : 0 ≤ 1 - 4 * t := by linarith
  set s := Real.sqrt (1 - 4 * t)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - 4 * t := Real.sq_sqrt hdisc
  have hs_le3 : s ≤ 3 := by
    have h1 : s ^ 2 ≤ 3 ^ 2 := by linarith
    nlinarith
  set α := (1 + s) / 2
  have hα_lo : 1 / 2 ≤ α := by dsimp [α]; linarith
  have hα_hi : α ≤ 2 := by dsimp [α]; linarith
  have hα_fix : α ^ 2 + t = α := by
    dsimp [α]; nlinarith [hs_sq]
  have hneg_α_le_t : -α ≤ t := by nlinarith [hα_fix, hα_hi, hα_lo]
  have hinv : ∀ n : ℕ, |(realQuad t)^[n] 0| ≤ α := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, abs_zero]
      linarith
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set x := (realQuad t)^[n] 0
      rw [abs_le] at ih ⊢
      have hx2_le : x ^ 2 ≤ α ^ 2 := by nlinarith
      dsimp [realQuad]
      constructor
      · nlinarith [sq_nonneg x, hneg_α_le_t]
      · linarith
  refine ⟨α, fun n => ?_⟩
  rw [quadratic_iter_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact hinv n

private lemma real_mem_mandelbrot_iff {t : ℝ} :
    (t : ℂ) ∈ mandelbrot ↔ -2 ≤ t ∧ t ≤ 1 / 4 := by
  constructor
  · intro hm
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hgt : 2 < ‖(t : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith
      have hstep : ∀ k : ℕ, ‖(t : ℂ)‖ + (2 : ℝ) ^ k * (‖(t : ℂ)‖ * (‖(t : ℂ)‖ - 2)) ≤
          ‖(quadratic (t : ℂ))^[2 + k] 0‖ := by
        intro k
        induction k with
        | zero =>
          simp only [Nat.add_zero, pow_zero, one_mul]
          have hit2 : (quadratic (t : ℂ))^[2] 0 = (t : ℂ) ^ 2 + (t : ℂ) := by
            simp [quadratic]
          rw [hit2]
          have htri : ‖((t : ℂ) ^ 2 + (t : ℂ)) + (-(t : ℂ))‖ ≤
              ‖(t : ℂ) ^ 2 + (t : ℂ)‖ + ‖-(t : ℂ)‖ := norm_add_le _ _
          rw [add_neg_cancel_right, norm_pow, norm_neg] at htri
          nlinarith
        | succ k ih =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
          set w := (quadratic (t : ℂ))^[2 + k] 0
          have htri : ‖(w ^ 2 + (t : ℂ)) + (-(t : ℂ))‖ ≤ ‖w ^ 2 + (t : ℂ)‖ + ‖-(t : ℂ)‖ :=
            norm_add_le _ _
          rw [add_neg_cancel_right, norm_pow, norm_neg] at htri
          have hδ_pos : 0 < ‖(t : ℂ)‖ * (‖(t : ℂ)‖ - 2) := mul_pos (by linarith) (by linarith)
          have hpow_nn : 0 ≤ (2 : ℝ) ^ k * (‖(t : ℂ)‖ * (‖(t : ℂ)‖ - 2)) := by positivity
          have hsq : (‖(t : ℂ)‖ + (2 : ℝ) ^ k * (‖(t : ℂ)‖ * (‖(t : ℂ)‖ - 2))) ^ 2 ≤ ‖w‖ ^ 2 := by
            nlinarith
          change ‖(t : ℂ)‖ + (2 : ℝ) ^ (k + 1) * (‖(t : ℂ)‖ * (‖(t : ℂ)‖ - 2)) ≤ ‖w ^ 2 + (t : ℂ)‖
          rw [pow_succ']
          nlinarith
      obtain ⟨R, hR⟩ := hm
      have hδ_pos : 0 < ‖(t : ℂ)‖ * (‖(t : ℂ)‖ - 2) := mul_pos (by linarith) (by linarith)
      obtain ⟨k, hk⟩ := exists_nat_gt ((R - ‖(t : ℂ)‖) / (‖(t : ℂ)‖ * (‖(t : ℂ)‖ - 2)))
      have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
        clear hk hR hstep
        induction k with
        | zero => norm_num
        | succ k ih =>
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          rw [Nat.cast_add, Nat.cast_one, pow_succ]
          linarith
      have hmul : R - ‖(t : ℂ)‖ < (2 : ℝ) ^ k * (‖(t : ℂ)‖ * (‖(t : ℂ)‖ - 2)) :=
        (div_lt_iff₀ hδ_pos).mp (lt_of_lt_of_le hk hk_pow)
      have hb := hR (2 + k)
      have hs := hstep k
      linarith
    · by_contra hgt
      push Not at hgt
      exact not_mem_mandelbrot_of_real_gt_quarter hgt hm
  · rintro ⟨hlo, hhi⟩
    exact mem_mandelbrot_of_real_Icc hlo hhi

/- ### Section 2: General Complex Attracting-Cycle Basin Openness Theorem -/

private def iterDeriv : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | p + 1, c, z => (2 * (quadratic c)^[p] z) * iterDeriv p c z

private lemma hasDerivAt_iter (p : ℕ) (c z : ℂ) :
    HasDerivAt (fun w => (quadratic c)^[p] w) (iterDeriv p c z) z := by
  induction p with
  | zero =>
    simpa [iterDeriv] using hasDerivAt_id' z
  | succ p ih =>
    have hfun : (fun w => (quadratic c)^[p + 1] w) =
        (fun u => u ^ 2 + c) ∘ (fun w => (quadratic c)^[p] w) := by
      ext w
      rw [Function.iterate_succ_apply']
      rfl
    rw [hfun]
    have houter : HasDerivAt (fun u : ℂ => u ^ 2 + c) (2 * (quadratic c)^[p] z)
        ((quadratic c)^[p] z) := by
      have hpow := hasDerivAt_pow 2 ((quadratic c)^[p] z)
      simpa using hpow.add_const c
    exact houter.comp z ih

private lemma continuous_iter :
    ∀ p : ℕ, Continuous (fun q : ℂ × ℂ => (quadratic q.1)^[p] q.2)
  | 0 => continuous_snd
  | p + 1 => by
    have heq : (fun q : ℂ × ℂ => (quadratic q.1)^[p + 1] q.2) =
        fun q : ℂ × ℂ => ((quadratic q.1)^[p] q.2) ^ 2 + q.1 := by
      ext q
      rw [Function.iterate_succ_apply']
      rfl
    rw [heq]
    exact ((continuous_iter p).pow 2).add continuous_fst

private lemma continuous_iterDeriv :
    ∀ p : ℕ, Continuous (fun q : ℂ × ℂ => iterDeriv p q.1 q.2)
  | 0 => continuous_const
  | p + 1 => by
    unfold iterDeriv
    exact (continuous_const.mul (continuous_iter p)).mul (continuous_iterDeriv p)

private lemma iterDeriv_zero_eq_zero {p : ℕ} (hp : 1 ≤ p) (c : ℂ) :
    iterDeriv p c 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction k with
  | zero => simp [iterDeriv]
  | succ k ih =>
    change (2 * (quadratic c)^[k + 1] 0) * iterDeriv (k + 1) c 0 = 0
    rw [ih (by omega), mul_zero]

private def stepBound (C R : ℝ) : ℕ → ℝ
  | 0 => R
  | j + 1 => (stepBound C R j) ^ 2 + C

private lemma stepBound_mono_step {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) :
    ∀ j : ℕ, 1 ≤ stepBound C R j ∧ stepBound C R j ≤ stepBound C R (j + 1)
  | 0 => by
    dsimp [stepBound]
    exact ⟨hR, by nlinarith⟩
  | j + 1 => by
    have ih := stepBound_mono_step hC hR j
    have hge1 : 1 ≤ stepBound C R (j + 1) := le_trans ih.1 ih.2
    refine ⟨hge1, ?_⟩
    change stepBound C R (j + 1) ≤ (stepBound C R (j + 1)) ^ 2 + C
    nlinarith

private lemma stepBound_mono {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) {j m : ℕ} (hjm : j ≤ m) :
    stepBound C R j ≤ stepBound C R m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (stepBound_mono_step hC hR _).2

private lemma norm_iter_le_stepBound (c z : ℂ) {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ∀ j : ℕ, ‖(quadratic c)^[j] z‖ ≤ stepBound ‖c‖ R j
  | 0 => by simpa [stepBound] using hz
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := norm_iter_le_stepBound c z hR hz j
    have hnn : 0 ≤ ‖(quadratic c)^[j] z‖ := norm_nonneg _
    have htri : ‖((quadratic c)^[j] z) ^ 2 + c‖ ≤ ‖(quadratic c)^[j] z‖ ^ 2 + ‖c‖ := by
      rw [← norm_pow]
      exact norm_add_le _ c
    change ‖((quadratic c)^[j] z) ^ 2 + c‖ ≤ (stepBound ‖c‖ R j) ^ 2 + ‖c‖
    nlinarith

private lemma orbit_bounded_of_periodic_bound {c : ℂ} {N p : ℕ} (hp : 1 ≤ p) {R₀ : ℝ}
    (hper : ∀ q : ℕ, ‖(quadratic c)^[N + q * p] 0‖ ≤ R₀) :
    c ∈ mandelbrot := by
  let R₁ : ℝ := max R₀ 1
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  let B_init : ℝ := ∑ i ∈ Finset.range N, ‖(quadratic c)^[i] 0‖
  let B_tail : ℝ := stepBound ‖c‖ R₁ p
  refine ⟨max B_init B_tail, fun n => ?_⟩
  by_cases hn : n < N
  · refine le_trans ?_ (le_max_left _ _)
    exact Finset.single_le_sum (f := fun i => ‖(quadratic c)^[i] 0‖)
      (fun i _ => norm_nonneg _) (Finset.mem_range.mpr hn)
  · refine le_trans ?_ (le_max_right _ _)
    have hge : N ≤ n := Nat.le_of_not_lt hn
    let q : ℕ := (n - N) / p
    let j : ℕ := (n - N) % p
    have hj_lt : j < p := Nat.mod_lt (n - N) (by omega)
    have hdecomp : n = j + (N + q * p) := by
      have hdm := Nat.div_add_mod (n - N) p
      have hmul : p * q + j = n - N := hdm
      have hmul' : q * p + j = n - N := by linarith [Nat.mul_comm p q]
      omega
    rw [hdecomp, Function.iterate_add_apply]
    have hstart : ‖(quadratic c)^[N + q * p] 0‖ ≤ R₁ := le_trans (hper q) (le_max_left _ _)
    exact le_trans (norm_iter_le_stepBound c _ hR₁ hstart j)
      (stepBound_mono (norm_nonneg c) hR₁ (le_of_lt hj_lt))

private lemma mem_interior_mandelbrot_of_attracting_cycle {c₀ z₀ : ℂ} {p : ℕ} (hp : 1 ≤ p)
    (hfix : (quadratic c₀)^[p] z₀ = z₀)
    (hmult : ‖iterDeriv p c₀ z₀‖ < 1)
    (hreach : ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ‖(quadratic c₀)^[N] 0 - z₀‖ < ρ) :
    c₀ ∈ interior mandelbrot := by
  let θ : ℝ := (1 + ‖iterDeriv p c₀ z₀‖) / 2
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  have hmult_lt_θ : ‖iterDeriv p c₀ z₀‖ < θ := by dsimp [θ]; linarith
  have hcontD : Continuous (fun q : ℂ × ℂ => ‖iterDeriv p q.1 q.2‖) :=
    (continuous_iterDeriv p).norm
  have hopenD : IsOpen ((fun q : ℂ × ℂ => ‖iterDeriv p q.1 q.2‖) ⁻¹' Set.Iio θ) :=
    isOpen_Iio.preimage hcontD
  have hmemD : (c₀, z₀) ∈ (fun q : ℂ × ℂ => ‖iterDeriv p q.1 q.2‖) ⁻¹' Set.Iio θ := hmult_lt_θ
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopenD (c₀, z₀) hmemD
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_pos
  have hD_bound : ∀ c ∈ closedBall c₀ r₀, ∀ z ∈ closedBall z₀ r₀, ‖iterDeriv p c z‖ ≤ θ := by
    intro c hc z hz
    have hpair : (c, z) ∈ ball (c₀, z₀) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      rw [Metric.mem_closedBall] at hc hz
      exact max_lt (lt_of_le_of_lt hc (by dsimp [r₀]; linarith))
        (lt_of_le_of_lt hz (by dsimp [r₀]; linarith))
    exact le_of_lt (hr_sub hpair)
  have hcontF0 : Continuous (fun c : ℂ => (quadratic c)^[p] z₀) :=
    (continuous_iter p).comp (continuous_id.prodMk continuous_const)
  have hgap_pos : 0 < (1 - θ) * r₀ := mul_pos (sub_pos.mpr hθ_lt) hr₀_pos
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.mp hcontF0.continuousAt ((1 - θ) * r₀) hgap_pos
  obtain ⟨N, hN⟩ := hreach r₀ hr₀_pos
  have hcontN : Continuous (fun c : ℂ => (quadratic c)^[N] 0) :=
    (continuous_iter N).comp (continuous_id.prodMk continuous_const)
  have hNgap_pos : 0 < r₀ - ‖(quadratic c₀)^[N] 0 - z₀‖ := sub_pos.mpr hN
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ :=
    Metric.continuousAt_iff.mp hcontN.continuousAt (r₀ - ‖(quadratic c₀)^[N] 0 - z₀‖) hNgap_pos
  let ε : ℝ := min r₀ (min ε₁ ε₂)
  have hε_pos : 0 < ε := lt_min hr₀_pos (lt_min hε₁_pos hε₂_pos)
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds c₀ hε_pos) ?_
  intro c hc
  rw [Metric.mem_ball] at hc
  have hc_r₀ : c ∈ closedBall c₀ r₀ := by
    rw [Metric.mem_closedBall]
    exact le_of_lt (lt_of_lt_of_le hc (min_le_left _ _))
  have hc_ε₁ : dist c c₀ < ε₁ := lt_of_lt_of_le hc (le_trans (min_le_right _ _) (min_le_left _ _))
  have hc_ε₂ : dist c c₀ < ε₂ := lt_of_lt_of_le hc (le_trans (min_le_right _ _) (min_le_right _ _))
  have hF0_close : ‖(quadratic c)^[p] z₀ - z₀‖ ≤ (1 - θ) * r₀ := by
    have h := hε₁ hc_ε₁
    rw [hfix, dist_eq_norm] at h
    exact le_of_lt h
  have hN_close : (quadratic c)^[N] 0 ∈ closedBall z₀ r₀ := by
    have h := hε₂ hc_ε₂
    rw [dist_eq_norm] at h
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖(quadratic c)^[N] 0 - z₀‖ ≤
        ‖(quadratic c)^[N] 0 - (quadratic c₀)^[N] 0‖ + ‖(quadratic c₀)^[N] 0 - z₀‖ := by
      have : (quadratic c)^[N] 0 - z₀ =
          ((quadratic c)^[N] 0 - (quadratic c₀)^[N] 0) + ((quadratic c₀)^[N] 0 - z₀) := by ring
      rw [this]
      exact norm_add_le _ _
    linarith
  have htrap : ∀ z ∈ closedBall z₀ r₀, (quadratic c)^[p] z ∈ closedBall z₀ r₀ := by
    intro z hz
    have hmvt : ‖(quadratic c)^[p] z - (quadratic c)^[p] z₀‖ ≤ θ * ‖z - z₀‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w _ => (hasDerivAt_iter p c w).hasDerivWithinAt)
        (fun w hw => hD_bound c hc_r₀ w hw)
        (convex_closedBall z₀ r₀)
        (Metric.mem_closedBall_self hr₀_pos.le) hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have htri : ‖(quadratic c)^[p] z - z₀‖ ≤
        ‖(quadratic c)^[p] z - (quadratic c)^[p] z₀‖ + ‖(quadratic c)^[p] z₀ - z₀‖ := by
      have : (quadratic c)^[p] z - z₀ =
          ((quadratic c)^[p] z - (quadratic c)^[p] z₀) + ((quadratic c)^[p] z₀ - z₀) := by ring
      rw [this]
      exact norm_add_le _ _
    have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
    have hmul_le : θ * ‖z - z₀‖ ≤ θ * r₀ := mul_le_mul_of_nonneg_left hz hθ_nn
    linarith
  have hper_ball : ∀ q : ℕ, (quadratic c)^[N + q * p] 0 ∈ closedBall z₀ r₀ := by
    intro q
    induction q with
    | zero => simpa using hN_close
    | succ q ih =>
      have hidx : N + (q + 1) * p = p + (N + q * p) := by ring
      rw [hidx, Function.iterate_add_apply]
      exact htrap _ ih
  refine orbit_bounded_of_periodic_bound (N := N) hp (R₀ := ‖z₀‖ + r₀) fun q => ?_
  have hq := hper_ball q
  rw [Metric.mem_closedBall, dist_eq_norm] at hq
  have htri := norm_add_le ((quadratic c)^[N + q * p] 0 - z₀) z₀
  rw [sub_add_cancel] at htri
  linarith

private lemma superattracting_mem_interior_mandelbrot {c₀ : ℂ} {p : ℕ} (hp : 1 ≤ p)
    (hper : (quadratic c₀)^[p] 0 = 0) :
    c₀ ∈ interior mandelbrot := by
  refine mem_interior_mandelbrot_of_attracting_cycle hp hper ?_ (fun ρ hρ => ⟨0, by simpa using hρ⟩)
  rw [iterDeriv_zero_eq_zero hp, norm_zero]
  norm_num

/- ### Section 3: Complete Main-Cardioid Real Interior Discharge `(-3/4, 1/4)` -/

private lemma mainCardioid_mem_interior_mandelbrot {t : ℝ} (hlo : -3 / 4 < t) (hhi : t < 1 / 4) :
    (t : ℂ) ∈ interior mandelbrot := by
  have hdisc : 0 < 1 - 4 * t := by linarith
  set s := Real.sqrt (1 - 4 * t)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = 1 - 4 * t := Real.sq_sqrt hdisc.le
  have hs_lt2 : s < 2 := by
    have : s ^ 2 < 2 ^ 2 := by linarith
    nlinarith
  set z₀ : ℝ := (1 - s) / 2
  have hz₀_fix : z₀ ^ 2 + t = z₀ := by dsimp [z₀]; nlinarith [hs_sq]
  have hz₀_abs : |2 * z₀| < 1 := by
    dsimp [z₀]
    rw [abs_lt]
    constructor <;> linarith
  have hfixC : (quadratic (t : ℂ))^[1] (z₀ : ℂ) = (z₀ : ℂ) := by
    simp only [Function.iterate_one, quadratic]
    exact_mod_cast hz₀_fix
  have hmultC : ‖iterDeriv 1 (t : ℂ) (z₀ : ℂ)‖ < 1 := by
    simp only [iterDeriv, Function.iterate_zero, id_eq, mul_one]
    have hnorm : ‖(2 : ℂ) * (z₀ : ℂ)‖ = |2 * z₀| := by
      rw [show (2 : ℂ) * (z₀ : ℂ) = ((2 * z₀ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact hz₀_abs
  refine mem_interior_mandelbrot_of_attracting_cycle (p := 1) le_rfl hfixC hmultC ?_
  by_cases ht0 : 0 ≤ t
  · -- Case t ∈ [0, 1/4): x_n = (realQuad t)^[n] 0 is monotone increasing and bounded above by z₀
    have hz₀_nn : 0 ≤ z₀ := by
      have hs_le1 : s ≤ 1 := by
        have : s ^ 2 ≤ 1 ^ 2 := by linarith
        nlinarith
      dsimp [z₀]; linarith
    let a : ℕ → ℝ := fun n => (realQuad t)^[n] 0
    have ha_succ : ∀ n, a (n + 1) = (a n) ^ 2 + t := by
      intro n
      change (realQuad t)^[n + 1] 0 = ((realQuad t)^[n] 0) ^ 2 + t
      rw [Function.iterate_succ_apply']
      rfl
    have ha_bd : ∀ n, 0 ≤ a n ∧ a n ≤ z₀ := by
      intro n
      induction n with
      | zero => exact ⟨le_rfl, hz₀_nn⟩
      | succ n ih =>
        rw [ha_succ]
        exact ⟨by nlinarith only [ih.1, ht0], by nlinarith only [ih.1, ih.2, hz₀_fix]⟩
    have ha_mono : Monotone a := monotone_nat_of_le_succ fun n => by
      rw [ha_succ]
      have h1 := ha_bd n
      have hfac : (a n) ^ 2 + t - a n = (a n - z₀) * (a n - (1 - z₀)) := by
        nlinarith only [hz₀_fix]
      have hz₀_lt_half : z₀ < 1 / 2 := by dsimp [z₀]; linarith only [hs_pos]
      have : 0 ≤ (a n - z₀) * (a n - (1 - z₀)) := by nlinarith only [h1.2, hz₀_lt_half]
      linarith only [hfac, this]
    have hbdd : BddAbove (Set.range a) := ⟨z₀, by rintro _ ⟨n, rfl⟩; exact (ha_bd n).2⟩
    have htend : Tendsto a atTop (𝓝 (⨆ n, a n)) := tendsto_atTop_ciSup ha_mono hbdd
    set L := ⨆ n, a n
    have hL_le : L ≤ z₀ := ciSup_le fun n => (ha_bd n).2
    have hL_ge : 0 ≤ L := le_ciSup_of_le hbdd 0 le_rfl
    have htend_succ : Tendsto (fun n => a (n + 1)) atTop (𝓝 L) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have htend_quad : Tendsto (fun n => (a n) ^ 2 + t) atTop (𝓝 (L ^ 2 + t)) :=
      (htend.pow 2).add tendsto_const_nhds
    have hL_fix : L ^ 2 + t = L := by
      have heq : (fun n => a (n + 1)) = fun n => (a n) ^ 2 + t := funext ha_succ
      rw [heq] at htend_succ
      exact tendsto_nhds_unique htend_quad htend_succ
    have hL_eq : L = z₀ := by
      have hfac : (L - z₀) * (L - (1 - z₀)) = 0 := by nlinarith [hL_fix, hz₀_fix]
      have hz₀_lt_half : z₀ < 1 / 2 := by dsimp [z₀]; linarith
      rcases mul_eq_zero.mp hfac with h | h <;> linarith
    rw [hL_eq] at htend
    intro ρ hρ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ρ hρ
    refine ⟨N, ?_⟩
    rw [quadratic_iter_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa [a, Real.dist_eq] using hN N le_rfl
  · -- Case t ∈ (-3/4, 0): even subsequence a n = (realQuad t)^[2*n] 0 is antitone in [z₀, 0]
    push Not at ht0
    have hz₀_neg : z₀ < 0 := by
      have hs_gt1 : 1 < s := by
        have : 1 ^ 2 < s ^ 2 := by linarith
        nlinarith
      dsimp [z₀]; linarith
    have hz₀_gt_neg_half : -1 / 2 < z₀ := by dsimp [z₀]; linarith
    let f2 : ℝ → ℝ := fun x => (x ^ 2 + t) ^ 2 + t
    have hf2_step : ∀ x : ℝ, z₀ ≤ x → x ≤ 0 → z₀ ≤ f2 x ∧ f2 x ≤ x := by
      intro x hx_lo hx_hi
      have h1 : x ^ 2 + t ≤ z₀ ^ 2 + t := by nlinarith
      have h1_neg : x ^ 2 + t ≤ 0 := by linarith [hz₀_fix, hz₀_neg]
      have h2_ge : t ≤ x ^ 2 + t := by nlinarith [sq_nonneg x]
      have hlo_f2 : z₀ ≤ f2 x := by
        have hstep1 : z₀ ^ 2 ≤ (x ^ 2 + t) ^ 2 := by nlinarith [hz₀_fix, h1, h1_neg]
        dsimp [f2]
        linarith [hz₀_fix]
      have hhi_f2 : f2 x ≤ x := by
        have hfac : f2 x - x = (x ^ 2 - x + t) * ((x + 1 / 2) ^ 2 + (t + 3 / 4)) := by
          dsimp [f2]; ring
        have hpos2 : 0 < (x + 1 / 2) ^ 2 + (t + 3 / 4) := by
          nlinarith [sq_nonneg (x + 1 / 2), hlo]
        have hneg1 : x ^ 2 - x + t ≤ 0 := by
          have : x ^ 2 - x + t = (x - z₀) * (x - (1 - z₀)) := by nlinarith [hz₀_fix]
          rw [this]
          nlinarith [hz₀_gt_neg_half]
        have : f2 x - x ≤ 0 := by rw [hfac]; exact mul_nonpos_of_nonpos_of_nonneg hneg1 hpos2.le
        linarith
      exact ⟨hlo_f2, hhi_f2⟩
    let a : ℕ → ℝ := fun n => (realQuad t)^[2 * n] 0
    have ha_succ : ∀ n, a (n + 1) = f2 (a n) := by
      intro n
      dsimp [a, f2]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
      rfl
    have ha_bd : ∀ n, z₀ ≤ a n ∧ a n ≤ 0 := by
      intro n
      induction n with
      | zero => exact ⟨hz₀_neg.le, le_rfl⟩
      | succ n ih =>
        rw [ha_succ]
        have hs := hf2_step (a n) ih.1 ih.2
        exact ⟨hs.1, le_trans hs.2 ih.2⟩
    have ha_anti : Antitone a := antitone_nat_of_succ_le fun n => by
      rw [ha_succ]
      exact (hf2_step (a n) (ha_bd n).1 (ha_bd n).2).2
    have hbdd : BddBelow (Set.range a) := ⟨z₀, by rintro _ ⟨n, rfl⟩; exact (ha_bd n).1⟩
    have htend : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf ha_anti hbdd
    set L := ⨅ n, a n
    have hL_ge : z₀ ≤ L := le_ciInf fun n => (ha_bd n).1
    have hL_le : L ≤ 0 := ciInf_le hbdd 0
    have htend_succ : Tendsto (fun n => a (n + 1)) atTop (𝓝 L) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have htend_f2 : Tendsto (fun n => f2 (a n)) atTop (𝓝 (f2 L)) :=
      (((htend.pow 2).add tendsto_const_nhds).pow 2).add tendsto_const_nhds
    have hL_fix : f2 L = L := by
      have heq : (fun n => a (n + 1)) = fun n => f2 (a n) := funext ha_succ
      rw [heq] at htend_succ
      exact tendsto_nhds_unique htend_f2 htend_succ
    have hL_eq : L = z₀ := by
      have hfac : (L ^ 2 - L + t) * ((L + 1 / 2) ^ 2 + (t + 3 / 4)) = 0 := by
        have : f2 L - L = (L ^ 2 - L + t) * ((L + 1 / 2) ^ 2 + (t + 3 / 4)) := by dsimp [f2]; ring
        linarith
      have hpos2 : 0 < (L + 1 / 2) ^ 2 + (t + 3 / 4) := by
        nlinarith [sq_nonneg (L + 1 / 2), hlo]
      have hq : L ^ 2 - L + t = 0 := (mul_eq_zero.mp hfac).resolve_right hpos2.ne'
      have hfac2 : (L - z₀) * (L - (1 - z₀)) = 0 := by nlinarith [hq, hz₀_fix]
      rcases mul_eq_zero.mp hfac2 with h | h <;> linarith
    rw [hL_eq] at htend
    intro ρ hρ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ρ hρ
    refine ⟨2 * N, ?_⟩
    rw [quadratic_iter_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa [a, Real.dist_eq] using hN N le_rfl

/- ### Section 4: Complete Period-2 Bulb Real Interior Discharge `(-5/4, -3/4)` -/

private lemma periodTwoBulb_mem_interior_mandelbrot {t : ℝ} (hlo : -5 / 4 < t) (hhi : t < -3 / 4) :
    (t : ℂ) ∈ interior mandelbrot := by
  by_cases ht1 : t = -1
  · subst ht1
    refine superattracting_mem_interior_mandelbrot (p := 2) (by decide) ?_
    simp [quadratic]
  have hdisc : 0 < -4 * t - 3 := by linarith
  set r := Real.sqrt (-4 * t - 3)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdisc
  have hr_sq : r ^ 2 = -4 * t - 3 := Real.sq_sqrt hdisc.le
  set p₂ : ℝ := (-1 + r) / 2
  have hp₂_eq : p₂ ^ 2 + p₂ + t + 1 = 0 := by dsimp [p₂]; nlinarith [hr_sq]
  have hp₂_fix : (p₂ ^ 2 + t) ^ 2 + t = p₂ := by nlinarith [hp₂_eq]
  have hfixC : (quadratic (t : ℂ))^[2] (p₂ : ℂ) = (p₂ : ℂ) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, quadratic]
    exact_mod_cast hp₂_fix
  have hmultC : ‖iterDeriv 2 (t : ℂ) (p₂ : ℂ)‖ < 1 := by
    have hval : iterDeriv 2 (t : ℂ) (p₂ : ℂ) = ((4 * (t + 1) : ℝ) : ℂ) := by
      simp only [iterDeriv, Function.iterate_one, Function.iterate_zero, id_eq, mul_one, quadratic]
      have hreal : 2 * (p₂ ^ 2 + t) * (2 * p₂) = 4 * (t + 1) := by
        linear_combination (4 * p₂ - 4) * hp₂_eq
      exact_mod_cast hreal
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  refine mem_interior_mandelbrot_of_attracting_cycle (p := 2) (by decide) hfixC hmultC ?_
  let f2 : ℝ → ℝ := fun x => (x ^ 2 + t) ^ 2 + t
  rcases lt_or_gt_of_ne ht1 with ht_lt | ht_gt
  · -- Subcase t ∈ (-5/4, -1): global geometric contraction 0 ≤ p₂ - (realQuad t)^[4*n] 0 ≤ (A^2)^n * p₂
    set u : ℝ := -t
    have hu_lo : 1 < u := by dsimp [u]; linarith only [ht_lt]
    have hu_hi : u < 5 / 4 := by dsimp [u]; linarith only [hlo]
    have hr_gt1 : 1 < r := by
      have : 1 ^ 2 < r ^ 2 := by linarith only [hr_sq, ht_lt]
      nlinarith only [this, hr_pos]
    have hr_lt2 : r < 2 := by
      have : r ^ 2 < 2 ^ 2 := by linarith only [hr_sq, hlo]
      nlinarith only [this, hr_pos]
    have hp₂_pos : 0 < p₂ := by dsimp [p₂]; linarith only [hr_gt1]
    have hp₂_u : p₂ ^ 2 + p₂ + 1 = u := by dsimp [u]; linarith only [hp₂_eq]
    have hp₂_lt_quarter : p₂ < 1 / 4 := by nlinarith only [hp₂_u, hu_hi, hp₂_pos]
    set A : ℝ := 4 * (u - 1)
    have hA_pos : 0 < A := by dsimp [A]; linarith only [hu_lo]
    have hA_lt1 : A < 1 := by dsimp [A]; linarith only [hu_hi]
    have hA_eq : A = 4 * p₂ * (p₂ + 1) := by dsimp [A]; nlinarith only [hp₂_u]
    set B : ℝ := 2 + 2 * p₂ - 4 * p₂ ^ 2
    have hB_pos : 0 < B := by dsimp [B]; nlinarith only [hp₂_pos, hp₂_lt_quarter]
    let Q : ℝ → ℝ := fun x => (x + p₂) * (2 * u - p₂ ^ 2 - x ^ 2)
    have hf2_factor : ∀ x : ℝ, f2 x - p₂ = (p₂ - x) * Q x := by
      intro x
      dsimp [f2, Q]
      have ht_eq : t = -u := by dsimp [u]; ring
      rw [ht_eq, ← hp₂_u]
      ring
    have hQ_expand : ∀ h : ℝ, Q (p₂ + h) = A + B * h - 4 * p₂ * h ^ 2 - h ^ 3 := by
      intro h
      dsimp [Q, B]
      rw [hA_eq, ← hp₂_u]
      ring
    have hcontract : ∀ x : ℝ, 0 ≤ x → x ≤ p₂ →
        0 ≤ f2 (f2 x) ∧ f2 (f2 x) ≤ p₂ ∧ p₂ - f2 (f2 x) ≤ A ^ 2 * (p₂ - x) := by
      intro x hx0 hxp
      set δ : ℝ := p₂ - x
      have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith only [hxp]
      have hδ_le : δ ≤ p₂ := by dsimp [δ]; linarith only [hx0]
      have hQx_nn : 0 ≤ Q x := by
        dsimp [Q]
        have h1 : 0 ≤ x + p₂ := by linarith only [hx0, hp₂_pos]
        have h2 : 0 ≤ 2 * u - p₂ ^ 2 - x ^ 2 := by
          nlinarith only [hu_lo, hp₂_pos, hp₂_lt_quarter, hx0, hxp]
        exact mul_nonneg h1 h2
      have hQx_le : Q x ≤ A - B * δ := by
        have hx_eq : x = p₂ + (-δ) := by dsimp [δ]; ring
        rw [hx_eq, hQ_expand (-δ)]
        have hcube : δ ^ 3 ≤ p₂ * δ ^ 2 := by
          have : δ * δ ^ 2 ≤ p₂ * δ ^ 2 := mul_le_mul_of_nonneg_right hδ_le (sq_nonneg δ)
          linarith only [this, show δ * δ ^ 2 = δ ^ 3 by ring]
        have hnn : 0 ≤ p₂ * δ ^ 2 := mul_nonneg hp₂_pos.le (sq_nonneg δ)
        linarith only [hcube, hnn, show (-δ) ^ 2 = δ ^ 2 by ring, show (-δ) ^ 3 = -(δ ^ 3) by ring]
      have hQx_leA : Q x ≤ A := by
        have : 0 ≤ B * δ := mul_nonneg hB_pos.le hδ0
        linarith only [hQx_le, this]
      set η : ℝ := f2 x - p₂
      have hη_eq : η = δ * Q x := by dsimp [η, δ]; exact hf2_factor x
      have hη0 : 0 ≤ η := by rw [hη_eq]; exact mul_nonneg hδ0 hQx_nn
      have hη_le : η ≤ A * δ := by
        rw [hη_eq]
        calc δ * Q x ≤ δ * A := mul_le_mul_of_nonneg_left hQx_leA hδ0
          _ = A * δ := by ring
      have hQfx_nn : 0 ≤ Q (f2 x) := by
        dsimp [Q]
        have hfx_pos : 0 < f2 x := by dsimp [η] at hη0; linarith only [hη0, hp₂_pos]
        have hfx_lt_half : f2 x < 1 / 2 := by
          have h1 : η ≤ p₂ := by nlinarith only [hη_le, hA_lt1, hδ_le, hδ0]
          dsimp [η] at h1
          linarith only [h1, hp₂_lt_quarter]
        have h1 : 0 ≤ f2 x + p₂ := by linarith only [hfx_pos, hp₂_pos]
        have h2 : 0 ≤ 2 * u - p₂ ^ 2 - (f2 x) ^ 2 := by
          nlinarith only [hu_lo, hp₂_pos, hp₂_lt_quarter, hfx_pos, hfx_lt_half]
        exact mul_nonneg h1 h2
      have hQfx_le : Q (f2 x) ≤ A + A * B * δ := by
        have hfx_eq : f2 x = p₂ + η := by dsimp [η]; ring
        rw [hfx_eq, hQ_expand η]
        have h1 : B * η ≤ B * (A * δ) := mul_le_mul_of_nonneg_left hη_le hB_pos.le
        have h2 : 0 ≤ p₂ * η ^ 2 := mul_nonneg hp₂_pos.le (sq_nonneg η)
        have h3 : 0 ≤ η ^ 3 := pow_nonneg hη0 3
        linarith only [h1, h2, h3]
      have hprod_le : Q x * Q (f2 x) ≤ A ^ 2 := by
        have h1 : Q x * Q (f2 x) ≤ (A - B * δ) * (A + A * B * δ) := by
          have hA_sub_nn : 0 ≤ A - B * δ := le_trans hQx_nn hQx_le
          exact mul_le_mul hQx_le hQfx_le hQfx_nn hA_sub_nn
        have h2 : (A - B * δ) * (A + A * B * δ) =
            A ^ 2 - A * B * (1 - A) * δ - A * B ^ 2 * δ ^ 2 := by ring
        have hterm1 : 0 ≤ A * B * (1 - A) * δ := by
          have : 0 ≤ 1 - A := by linarith only [hA_lt1]
          positivity
        have hterm2 : 0 ≤ A * B ^ 2 * δ ^ 2 := by positivity
        linarith only [h1, h2, hterm1, hterm2]
      have hdiff_eq : p₂ - f2 (f2 x) = δ * (Q x * Q (f2 x)) := by
        have h1 := hf2_factor (f2 x)
        have h2 : p₂ - f2 x = -η := by dsimp [η]; ring
        rw [h2, hη_eq] at h1
        linarith only [h1]
      have hdiff_nn : 0 ≤ p₂ - f2 (f2 x) := by
        rw [hdiff_eq]
        exact mul_nonneg hδ0 (mul_nonneg hQx_nn hQfx_nn)
      have hdiff_le : p₂ - f2 (f2 x) ≤ A ^ 2 * δ := by
        rw [hdiff_eq]
        calc δ * (Q x * Q (f2 x)) ≤ δ * A ^ 2 := mul_le_mul_of_nonneg_left hprod_le hδ0
          _ = A ^ 2 * δ := by ring
      have hffx_nn : 0 ≤ f2 (f2 x) := by
        have hA2_le1 : A ^ 2 ≤ 1 := by nlinarith only [hA_pos, hA_lt1]
        have : A ^ 2 * δ ≤ p₂ := by nlinarith only [hA2_le1, hδ_le, hδ0]
        linarith only [hdiff_le, this]
      exact ⟨hffx_nn, by linarith only [hdiff_nn], hdiff_le⟩
    let b : ℕ → ℝ := fun n => (realQuad t)^[4 * n] 0
    have hb_succ : ∀ n, b (n + 1) = f2 (f2 (b n)) := by
      intro n
      dsimp [b, f2]
      rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring,
        Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', Function.iterate_succ_apply']
      rfl
    have hb_bound : ∀ n, 0 ≤ b n ∧ b n ≤ p₂ ∧ p₂ - b n ≤ (A ^ 2) ^ n * p₂ := by
      intro n
      induction n with
      | zero =>
        simp only [b, Nat.mul_zero, Function.iterate_zero, id_eq, pow_zero, one_mul, sub_zero]
        exact ⟨le_rfl, hp₂_pos.le, le_rfl⟩
      | succ n ih =>
        rw [hb_succ]
        obtain ⟨h1, h2, h3⟩ := hcontract (b n) ih.1 ih.2.1
        refine ⟨h1, h2, ?_⟩
        rw [pow_succ']
        calc p₂ - f2 (f2 (b n)) ≤ A ^ 2 * (p₂ - b n) := h3
          _ ≤ A ^ 2 * ((A ^ 2) ^ n * p₂) := mul_le_mul_of_nonneg_left ih.2.2 (sq_nonneg A)
          _ = A ^ 2 * (A ^ 2) ^ n * p₂ := by ring
    have hA2_lt1 : A ^ 2 < 1 := by nlinarith only [hA_pos, hA_lt1]
    have hpow_zero : Tendsto (fun n : ℕ => (A ^ 2) ^ n * p₂) atTop (𝓝 (0 * p₂)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg A) hA2_lt1).mul tendsto_const_nhds
    rw [zero_mul] at hpow_zero
    intro ρ hρ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow_zero ρ hρ
    refine ⟨4 * N, ?_⟩
    rw [quadratic_iter_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hbn := hb_bound N
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    have habs : |b N - p₂| = p₂ - b N := by
      rw [abs_of_nonpos (by linarith only [hbn.2.1])]; ring
    change |b N - p₂| < ρ
    linarith only [habs, hbn.2.2, hN']
  · -- Subcase t ∈ (-1, -3/4): even subsequence a n = (realQuad t)^[2*n] 0 is antitone in [p₂, 0]
    have hr_lt1 : r < 1 := by
      have : r ^ 2 < 1 ^ 2 := by linarith only [hr_sq, ht_gt]
      nlinarith only [this, hr_pos]
    have hp₂_neg : p₂ < 0 := by dsimp [p₂]; linarith only [hr_lt1]
    have hp₂_gt_half : -1 / 2 < p₂ := by dsimp [p₂]; linarith only [hr_pos]
    have hf2_step : ∀ x : ℝ, p₂ ≤ x → x ≤ 0 → p₂ ≤ f2 x ∧ f2 x ≤ x := by
      intro x hx_lo hx_hi
      have hx2_lt : x ^ 2 + t ≤ 0 := by nlinarith only [hp₂_gt_half, hx_lo, hx_hi, hhi]
      have h1 : x ^ 2 + t ≤ p₂ ^ 2 + t := by nlinarith only [hx_lo, hx_hi]
      have hlo_f2 : p₂ ≤ f2 x := by
        have hp₂2_lt : p₂ ^ 2 + t ≤ 0 := by nlinarith only [hp₂_gt_half, hp₂_neg, hhi]
        have : (p₂ ^ 2 + t) ^ 2 ≤ (x ^ 2 + t) ^ 2 := by nlinarith only [h1, hx2_lt, hp₂2_lt]
        dsimp [f2]
        linarith only [this, hp₂_fix]
      have hhi_f2 : f2 x ≤ x := by
        have hfac : f2 x - x = (x ^ 2 - x + t) * (x ^ 2 + x + t + 1) := by dsimp [f2]; ring
        have hneg1 : x ^ 2 - x + t ≤ 0 := by
          nlinarith only [hx_lo, hx_hi, hp₂_gt_half, hhi]
        have hpos2 : 0 ≤ x ^ 2 + x + t + 1 := by
          have : x ^ 2 + x + t + 1 = (x - p₂) * (x - (-1 - p₂)) := by nlinarith only [hp₂_eq]
          rw [this]
          have : -1 - p₂ < p₂ := by linarith only [hp₂_gt_half]
          nlinarith only [hx_lo, this]
        have : f2 x - x ≤ 0 := by rw [hfac]; exact mul_nonpos_of_nonpos_of_nonneg hneg1 hpos2
        linarith only [this]
      exact ⟨hlo_f2, hhi_f2⟩
    let a : ℕ → ℝ := fun n => (realQuad t)^[2 * n] 0
    have ha_succ : ∀ n, a (n + 1) = f2 (a n) := by
      intro n
      dsimp [a, f2]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
      rfl
    have ha_bd : ∀ n, p₂ ≤ a n ∧ a n ≤ 0 := by
      intro n
      induction n with
      | zero => exact ⟨hp₂_neg.le, le_rfl⟩
      | succ n ih =>
        rw [ha_succ]
        have hs := hf2_step (a n) ih.1 ih.2
        exact ⟨hs.1, le_trans hs.2 ih.2⟩
    have ha_anti : Antitone a := antitone_nat_of_succ_le fun n => by
      rw [ha_succ]
      exact (hf2_step (a n) (ha_bd n).1 (ha_bd n).2).2
    have hbdd : BddBelow (Set.range a) := ⟨p₂, by rintro _ ⟨n, rfl⟩; exact (ha_bd n).1⟩
    have htend : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf ha_anti hbdd
    set L := ⨅ n, a n
    have hL_ge : p₂ ≤ L := le_ciInf fun n => (ha_bd n).1
    have hL_le : L ≤ 0 := ciInf_le hbdd 0
    have htend_succ : Tendsto (fun n => a (n + 1)) atTop (𝓝 L) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have htend_f2 : Tendsto (fun n => f2 (a n)) atTop (𝓝 (f2 L)) :=
      (((htend.pow 2).add tendsto_const_nhds).pow 2).add tendsto_const_nhds
    have hL_fix : f2 L = L := by
      have heq : (fun n => a (n + 1)) = fun n => f2 (a n) := funext ha_succ
      rw [heq] at htend_succ
      exact tendsto_nhds_unique htend_f2 htend_succ
    have hL_eq : L = p₂ := by
      have hfac : (L ^ 2 - L + t) * (L ^ 2 + L + t + 1) = 0 := by
        have : f2 L - L = (L ^ 2 - L + t) * (L ^ 2 + L + t + 1) := by dsimp [f2]; ring
        linarith only [this, hL_fix]
      have hneg1 : L ^ 2 - L + t < 0 := by
        have h1 : L ^ 2 < 1 / 4 := by nlinarith only [hp₂_gt_half, hL_ge, hL_le]
        have h2 : -L < 1 / 2 := by linarith only [hp₂_gt_half, hL_ge]
        linarith only [h1, h2, hhi]
      have hq : L ^ 2 + L + t + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hneg1.ne
      have hfac2 : (L - p₂) * (L - (-1 - p₂)) = 0 := by nlinarith only [hq, hp₂_eq]
      rcases mul_eq_zero.mp hfac2 with h | h <;> linarith only [h, hp₂_gt_half, hL_ge]
    rw [hL_eq] at htend
    intro ρ hρ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ρ hρ
    refine ⟨2 * N, ?_⟩
    rw [quadratic_iter_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa [a, Real.dist_eq] using hN N le_rfl

/- ### Section 5: Orthogonal 3-Way Decomposition of Real Frontier Parameters -/

/-- Local connectivity at the four explicit algebraic boundary/bifurcation/tip parameters
`re ∈ {1/4, -3/4, -5/4, -2}`. -/
def H1 : Prop :=
  IsCompact mandelbrot →
  ∀ x : ↥mandelbrot, x.1 ∈ frontier mandelbrot →
    1 / 4 ≤ ‖x.1‖ → ‖x.1‖ ≤ 2 → (x.1).im = 0 →
    ((x.1).re = 1 / 4 ∨ (x.1).re = -3 / 4 ∨ (x.1).re = -5 / 4 ∨ (x.1).re = -2) →
    ∀ U ∈ 𝓝 x, ∃ V : Set ↥mandelbrot, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

/-- Local connectivity at strictly preperiodic (Misiurewicz) real frontier parameters in
`(-2, -5/4)`: no periodic critical orbit (`(quadratic x.1)^[p] 0 ≠ 0` for `p ≥ 1`), and
the critical orbit eventually repeats. -/
def H2 : Prop :=
  IsCompact mandelbrot →
  ∀ x : ↥mandelbrot, x.1 ∈ frontier mandelbrot →
    1 / 4 ≤ ‖x.1‖ → ‖x.1‖ ≤ 2 → (x.1).im = 0 →
    -2 < (x.1).re → (x.1).re < -5 / 4 →
    (∀ p : ℕ, 1 ≤ p → (quadratic x.1)^[p] 0 ≠ 0) →
    (∃ m n : ℕ, m < n ∧ (quadratic x.1)^[m] 0 = (quadratic x.1)^[n] 0) →
    ∀ U ∈ 𝓝 x, ∃ V : Set ↥mandelbrot, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

/-- Local connectivity at non-preperiodic real frontier parameters in `(-2, -5/4)`
(injective critical orbit; includes Feigenbaum and infinitely renormalizable parameters). -/
def H3 : Prop :=
  IsCompact mandelbrot →
  ∀ x : ↥mandelbrot, x.1 ∈ frontier mandelbrot →
    1 / 4 ≤ ‖x.1‖ → ‖x.1‖ ≤ 2 → (x.1).im = 0 →
    -2 < (x.1).re → (x.1).re < -5 / 4 →
    (∀ m n : ℕ, m < n → (quadratic x.1)^[m] 0 ≠ (quadratic x.1)^[n] 0) →
    ∀ U ∈ 𝓝 x, ∃ V : Set ↥mandelbrot, V ⊆ U ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V

theorem main : H1 → H2 → H3 →
    OMA.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1.H1 := by
  intro h1 h2 h3 hcomp x hfr hge hle him U hU
  have hx_eq : x.1 = ((x.1).re : ℂ) := Complex.ext rfl (by simpa using him)
  have hnot_int : x.1 ∉ interior mandelbrot := hfr.2
  have hreal_mem : ((x.1).re : ℂ) ∈ mandelbrot := hx_eq ▸ x.2
  obtain ⟨hre_lo, hre_hi⟩ := real_mem_mandelbrot_iff.mp hreal_mem
  have hnot_card : ¬ (-3 / 4 < (x.1).re ∧ (x.1).re < 1 / 4) := by
    rintro ⟨h1', h2'⟩
    exact hnot_int (hx_eq ▸ mainCardioid_mem_interior_mandelbrot h1' h2')
  have hnot_bulb : ¬ (-5 / 4 < (x.1).re ∧ (x.1).re < -3 / 4) := by
    rintro ⟨h1', h2'⟩
    exact hnot_int (hx_eq ▸ periodTwoBulb_mem_interior_mandelbrot h1' h2')
  by_cases hspec : (x.1).re = 1 / 4 ∨ (x.1).re = -3 / 4 ∨ (x.1).re = -5 / 4 ∨ (x.1).re = -2
  · exact h1 hcomp x hfr hge hle him hspec U hU
  · push Not at hspec
    obtain ⟨hne1, hne2, hne3, hne4⟩ := hspec
    have hre_gt_m2 : -2 < (x.1).re := lt_of_le_of_ne hre_lo (Ne.symm hne4)
    have hre_lt_m54 : (x.1).re < -5 / 4 := by
      by_contra hge_m54
      push Not at hge_m54
      have hgt_m54 : -5 / 4 < (x.1).re := lt_of_le_of_ne hge_m54 (Ne.symm hne3)
      rcases lt_or_gt_of_ne hne2 with hlt_m34 | hgt_m34
      · exact hnot_bulb ⟨hgt_m54, hlt_m34⟩
      · have hlt_14 : (x.1).re < 1 / 4 := lt_of_le_of_ne hre_hi hne1
        exact hnot_card ⟨hgt_m34, hlt_14⟩
    have hno_super : ∀ p : ℕ, 1 ≤ p → (quadratic x.1)^[p] 0 ≠ 0 := by
      intro p hp hper
      exact hnot_int (superattracting_mem_interior_mandelbrot hp hper)
    by_cases hpre : ∃ m n : ℕ, m < n ∧ (quadratic x.1)^[m] 0 = (quadratic x.1)^[n] 0
    · exact h2 hcomp x hfr hge hle him hre_gt_m2 hre_lt_m54 hno_super hpre U hU
    · push Not at hpre
      exact h3 hcomp x hfr hge hle him hre_gt_m2 hre_lt_m54 hpre U hU

end OMA.R_wp_mlc_conjecture_is_the_mandelbrot_set_locally_connected_R1_H1_R2
