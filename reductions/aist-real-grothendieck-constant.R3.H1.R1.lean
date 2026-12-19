import OMAReductions.R_aist_real_grothendieck_constant_R3

-- Reduction aist-real-grothendieck-constant.R3.H1.R1 of step aist-real-grothendieck-constant.R3.H1
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Dimension-hierarchy reduction for the real Grothendieck constant upper bound

Reduces `aist-real-grothendieck-constant.R3.H1` (`∃ K < 1.77987164` working for `3 ≤ m ≤ n`, `2 ≤ d`)
to the normalized, non-sign-consistent core with `4 ≤ m ≤ n` split orthogonally across the
classical Hilbert-dimension hierarchy:
* `H1`: 3D real Grothendieck constant `d = 3`;
* `H2`: 4D real Grothendieck constant `d = 4`;
* `H3`: high-dimensional compressed core `5 ≤ d ≤ m + 1`.

Proves unconditionally:
1. Exact `m = 3` discharge with `K = √3 < 1.77987164` via the 4-vector Walsh-Hadamard
   Parseval decomposition and Cauchy-Schwarz.
2. Exact 2D closed-unit-ball discharge with `K = π / 2 < √3` via the 1D trigonometric
   interval integral of `⟨x_i, e_θ⟩ · ‖y_j‖ · sgn(⟨ŷ_j, e_θ⟩)` on `[0, 2π]`, unconditionally
   discharging `d = 2` and every instance with `finrank ℝ (span x) ≤ 2` in arbitrary dimension `d`.
3. Exact Hilbert dimension compression from arbitrary `d` to `r + 1 ≤ m + 1` (where
   `r = finrank ℝ (span x)`) via an orthonormal basis of `span(x)`, Bessel's inequality,
   and an orthogonal slack coordinate for `y`.
4. Unconditional `K = 1` discharge of all cut-signed (sign-consistent) matrices
   (`∃ σ τ ∈ {±1}, ∀ i j, 0 ≤ a i j * σ i * τ j`, including zero and nonnegative matrices).
5. Exact cut-norm positivity (`M_sign(a) = 0 → a = 0`) and rescaling to the canonical
   cut-norm ball `∀ s t ∈ {±1}, |∑ a_ij s_i t_j| ≤ 1`.
-/

namespace OMA.R_aist_real_grothendieck_constant_R3_H1_R1

open scoped BigOperators
open MeasureTheory

private lemma inner_abs_le_sqrt {d : ℕ} (w y : Fin d → ℝ)
    (hy : ∑ k, y k ^ 2 ≤ 1) :
    |∑ k, w k * y k| ≤ Real.sqrt (∑ k, w k ^ 2) := by
  have hsum_nn : 0 ≤ ∑ k, w k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  by_cases hz : ∑ k, w k ^ 2 = 0
  · rw [hz, Real.sqrt_zero]
    have hall : ∀ k : Fin d, w k = 0 := by
      intro k
      have hk : w k ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (w j)).mp hz k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hk
    simp [hall]
  · have hsum_pos : 0 < ∑ k, w k ^ 2 := lt_of_le_of_ne hsum_nn (Ne.symm hz)
    let W : ℝ := Real.sqrt (∑ k, w k ^ 2)
    have hW_pos : 0 < W := Real.sqrt_pos.mpr hsum_pos
    have hW_sq : W ^ 2 = ∑ k, w k ^ 2 := Real.sq_sqrt hsum_nn
    have h2 : 2 * |∑ k, w k * y k| / W ≤ 2 := by
      calc
        2 * |∑ k, w k * y k| / W
            ≤ 2 * (∑ k, |w k * y k|) / W := by
              gcongr
              exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, (2 * (|w k| / W) * |y k|) := by
              rw [Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [abs_mul]
              ring
        _ ≤ ∑ k, ((|w k| / W) ^ 2 + |y k| ^ 2) := by
              refine Finset.sum_le_sum fun k _ => ?_
              nlinarith [sq_nonneg (|w k| / W - |y k|)]
        _ = (∑ k, w k ^ 2) / W ^ 2 + ∑ k, y k ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_div]
              congr 1
              · refine Finset.sum_congr rfl fun k _ => ?_
                rw [div_pow, sq_abs]
              · refine Finset.sum_congr rfl fun k _ => sq_abs _
        _ ≤ 1 + 1 := by
              rw [hW_sq, div_self hsum_pos.ne']
              linarith
        _ = 2 := by norm_num
    have hmul : 2 * |∑ k, w k * y k| ≤ 2 * W := (div_le_iff₀ hW_pos).mp h2
    linarith

private lemma exists_sign_abs_sum {n : ℕ} (c : Fin n → ℝ) :
    ∃ t : Fin n → ℝ, (∀ j, t j = 1 ∨ t j = -1) ∧
      ∑ j, |c j| = |∑ j, c j * t j| := by
  let t : Fin n → ℝ := fun j => if 0 ≤ c j then 1 else -1
  refine ⟨t, fun j => by dsimp [t]; split_ifs <;> simp, ?_⟩
  have hterm : ∀ j, c j * t j = |c j| := by
    intro j
    dsimp [t]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  simp_rw [hterm]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]

private lemma exists_signs_ge_linear {m : ℕ} (c u : Fin m → ℝ)
    (hu : ∀ i, |u i| ≤ 1) :
    ∃ s : Fin m → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      |∑ i, c i * u i| ≤ |∑ i, c i * s i| := by
  obtain ⟨s, hs, hsum⟩ := exists_sign_abs_sum c
  refine ⟨s, hs, ?_⟩
  rw [← hsum]
  calc
    |∑ i, c i * u i| ≤ ∑ i, |c i * u i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |u i| := by simp_rw [abs_mul]
    _ ≤ ∑ i, |c i| * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
    _ = ∑ i, |c i| := by simp

private lemma exists_signs_ge_box {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ j, |v j| ≤ 1) :
    ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ,
      (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      |∑ i, ∑ j, a i j * u i * v j| ≤ |∑ i, ∑ j, a i j * s i * t j| := by
  obtain ⟨s, hs, h1⟩ := exists_signs_ge_linear (fun i => ∑ j, a i j * v j) u hu
  obtain ⟨t, ht, h2⟩ := exists_signs_ge_linear (fun j => ∑ i, a i j * s i) v hv
  refine ⟨s, t, hs, ht, ?_⟩
  have hlhs : ∑ i, ∑ j, a i j * u i * v j = ∑ i, (∑ j, a i j * v j) * u i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hmid : ∑ i, (∑ j, a i j * v j) * s i = ∑ j, (∑ i, a i j * s i) * v j := by
    calc
      ∑ i, (∑ j, a i j * v j) * s i = ∑ i, ∑ j, a i j * s i * v j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, a i j * s i * v j := Finset.sum_comm
      _ = ∑ j, (∑ i, a i j * s i) * v j :=
        Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  have hrhs : ∑ j, (∑ i, a i j * s i) * t j = ∑ i, ∑ j, a i j * s i * t j := by
    calc
      ∑ j, (∑ i, a i j * s i) * t j = ∑ j, ∑ i, a i j * s i * t j :=
        Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, a i j * s i * t j := Finset.sum_comm
  rw [hlhs, ← hrhs]
  exact h1.trans (by rw [hmid]; exact h2)

private lemma exists_max_sign_bilinear {m n : ℕ} (a : Fin m → Fin n → ℝ) :
    ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ,
      (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      ∀ s' : Fin m → ℝ, ∀ t' : Fin n → ℝ,
        (∀ i, s' i = 1 ∨ s' i = -1) → (∀ j, t' j = 1 ∨ t' j = -1) →
        |∑ i, ∑ j, a i j * s' i * t' j| ≤ |∑ i, ∑ j, a i j * s i * t j| := by
  let enc : Bool → ℝ := fun b => if b then 1 else -1
  let obj : (Fin m → Bool) × (Fin n → Bool) → ℝ :=
    fun p => |∑ i, ∑ j, a i j * enc (p.1 i) * enc (p.2 j)|
  have hne : (Finset.univ : Finset ((Fin m → Bool) × (Fin n → Bool))).Nonempty :=
    ⟨(fun _ => true, fun _ => true), Finset.mem_univ _⟩
  obtain ⟨p0, _, hp0⟩ := Finset.exists_max_image Finset.univ obj hne
  refine ⟨fun i => enc (p0.1 i), fun j => enc (p0.2 j), ?_, ?_, ?_⟩
  · intro i; cases h : p0.1 i <;> simp [enc, h]
  · intro j; cases h : p0.2 j <;> simp [enc, h]
  · intro s' t' hs' ht'
    let sb : Fin m → Bool := fun i => decide (s' i = 1)
    let tb : Fin n → Bool := fun j => decide (t' j = 1)
    have hsb : ∀ i, enc (sb i) = s' i := fun i => by
      rcases hs' i with h | h
      · simp [enc, sb, h]
      · dsimp only [enc, sb]; rw [h]; norm_num
    have htb : ∀ j, enc (tb j) = t' j := fun j => by
      rcases ht' j with h | h
      · simp [enc, tb, h]
      · dsimp only [enc, tb]; rw [h]; norm_num
    have heq : obj (sb, tb) = |∑ i, ∑ j, a i j * s' i * t' j| := by simp [obj, hsb, htb]
    rw [← heq]
    exact hp0 (sb, tb) (Finset.mem_univ _)

-- ============================================================================
-- Theorem 1: Unconditional `m = 3` discharge with `K = √3 < 1.77987164`
-- ============================================================================

private lemma cauchy_four_sqrt_three {U0 U1 U2 U3 A0 A1 A2 A3 M : ℝ}
    (hUsq : U0 ^ 2 + U1 ^ 2 + U2 ^ 2 + U3 ^ 2 = 3 / 4)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (h0M : A0 ≤ M) (h1M : A1 ≤ M) (h2M : A2 ≤ M) (h3M : A3 ≤ M) :
    U0 * A0 + U1 * A1 + U2 * A2 + U3 * A3 ≤ Real.sqrt 3 * M := by
  have hM_nn : 0 ≤ M := hA0.trans h0M
  have hlag :
      (U0 ^ 2 + U1 ^ 2 + U2 ^ 2 + U3 ^ 2) * (A0 ^ 2 + A1 ^ 2 + A2 ^ 2 + A3 ^ 2) -
      (U0 * A0 + U1 * A1 + U2 * A2 + U3 * A3) ^ 2 =
      (U0 * A1 - U1 * A0) ^ 2 + (U0 * A2 - U2 * A0) ^ 2 + (U0 * A3 - U3 * A0) ^ 2 +
      (U1 * A2 - U2 * A1) ^ 2 + (U1 * A3 - U3 * A1) ^ 2 + (U2 * A3 - U3 * A2) ^ 2 := by ring
  have hcs :
      (U0 * A0 + U1 * A1 + U2 * A2 + U3 * A3) ^ 2 ≤
        (U0 ^ 2 + U1 ^ 2 + U2 ^ 2 + U3 ^ 2) * (A0 ^ 2 + A1 ^ 2 + A2 ^ 2 + A3 ^ 2) := by
    linarith [sq_nonneg (U0 * A1 - U1 * A0), sq_nonneg (U0 * A2 - U2 * A0),
      sq_nonneg (U0 * A3 - U3 * A0), sq_nonneg (U1 * A2 - U2 * A1),
      sq_nonneg (U1 * A3 - U3 * A1), sq_nonneg (U2 * A3 - U3 * A2)]
  have h0s : A0 ^ 2 ≤ M ^ 2 := by nlinarith
  have h1s : A1 ^ 2 ≤ M ^ 2 := by nlinarith
  have h2s : A2 ^ 2 ≤ M ^ 2 := by nlinarith
  have h3s : A3 ^ 2 ≤ M ^ 2 := by nlinarith
  have hAsq : A0 ^ 2 + A1 ^ 2 + A2 ^ 2 + A3 ^ 2 ≤ 4 * M ^ 2 := by linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq_le : (U0 * A0 + U1 * A1 + U2 * A2 + U3 * A3) ^ 2 ≤ (Real.sqrt 3 * M) ^ 2 := by
    rw [hUsq] at hcs
    calc
      (U0 * A0 + U1 * A1 + U2 * A2 + U3 * A3) ^ 2
          ≤ (3 / 4) * (A0 ^ 2 + A1 ^ 2 + A2 ^ 2 + A3 ^ 2) := hcs
      _ ≤ (3 / 4) * (4 * M ^ 2) := by linarith
      _ = (Real.sqrt 3 * M) ^ 2 := by rw [mul_pow, hsq3]; ring
  have hR_nn : 0 ≤ Real.sqrt 3 * M := mul_nonneg (Real.sqrt_nonneg _) hM_nn
  nlinarith [hsq_le, hR_nn]

private lemma abs_add4_le {w0 w1 w2 w3 b0 b1 b2 b3 : ℝ}
    (h0 : |w0| ≤ b0) (h1 : |w1| ≤ b1) (h2 : |w2| ≤ b2) (h3 : |w3| ≤ b3) :
    |w0 + w1 + w2 + w3| ≤ b0 + b1 + b2 + b3 := by
  have hab1 := abs_add_le (w0 + w1 + w2) w3
  have hab2 := abs_add_le (w0 + w1) w2
  have hab3 := abs_add_le w0 w1
  linarith

private lemma works_three_rows {n d : ℕ} {K : ℝ} (hK : Real.sqrt 3 ≤ K)
    (a : Fin 3 → Fin n → ℝ) (x : Fin 3 → Fin d → ℝ) (y : Fin n → Fin d → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 = 1) (hy : ∀ j, ∑ k, y j k ^ 2 = 1) :
    ∃ s : Fin 3 → ℝ, ∃ t : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j| := by
  let u0 : Fin d → ℝ := fun k => (x 0 k + x 1 k + x 2 k) / 4
  let u1 : Fin d → ℝ := fun k => (x 0 k + x 1 k - x 2 k) / 4
  let u2 : Fin d → ℝ := fun k => (x 0 k - x 1 k + x 2 k) / 4
  let u3 : Fin d → ℝ := fun k => (-x 0 k + x 1 k + x 2 k) / 4
  have hparseval :
      (∑ k, u0 k ^ 2) + (∑ k, u1 k ^ 2) + (∑ k, u2 k ^ 2) + (∑ k, u3 k ^ 2) = 3 / 4 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ k : Fin d,
        u0 k ^ 2 + u1 k ^ 2 + u2 k ^ 2 + u3 k ^ 2 =
          (x 0 k ^ 2 + x 1 k ^ 2 + x 2 k ^ 2) / 4 := fun k => by
      dsimp only [u0, u1, u2, u3]
      ring
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, hx 0, hx 1, hx 2]
    norm_num
  set U0 : ℝ := Real.sqrt (∑ k, u0 k ^ 2)
  set U1 : ℝ := Real.sqrt (∑ k, u1 k ^ 2)
  set U2 : ℝ := Real.sqrt (∑ k, u2 k ^ 2)
  set U3 : ℝ := Real.sqrt (∑ k, u3 k ^ 2)
  have hUsq : U0 ^ 2 + U1 ^ 2 + U2 ^ 2 + U3 ^ 2 = 3 / 4 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), hparseval]
  set A0 : ℝ := ∑ j, |a 0 j + a 1 j + a 2 j|
  set A1 : ℝ := ∑ j, |a 0 j + a 1 j - a 2 j|
  set A2 : ℝ := ∑ j, |a 0 j - a 1 j + a 2 j|
  set A3 : ℝ := ∑ j, |-a 0 j + a 1 j + a 2 j|
  have hA0_nn : 0 ≤ A0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA1_nn : 0 ≤ A1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA3_nn : 0 ≤ A3 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdecomp :
      (∑ i : Fin 3, ∑ j, a i j * ∑ k, x i k * y j k) =
        (∑ j, (a 0 j + a 1 j + a 2 j) * ∑ k, u0 k * y j k) +
        (∑ j, (a 0 j + a 1 j - a 2 j) * ∑ k, u1 k * y j k) +
        (∑ j, (a 0 j - a 1 j + a 2 j) * ∑ k, u2 k * y j k) +
        (∑ j, (-a 0 j + a 1 j + a 2 j) * ∑ k, u3 k * y j k) := by
    rw [Fin.sum_univ_three]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [u0, u1, u2, u3]
    ring
  have hterm_le : ∀ (c : Fin n → ℝ) (u : Fin d → ℝ),
      |∑ j, c j * ∑ k, u k * y j k| ≤ Real.sqrt (∑ k, u k ^ 2) * ∑ j, |c j| := by
    intro c u
    calc
      |∑ j, c j * ∑ k, u k * y j k|
          ≤ ∑ j, |c j * ∑ k, u k * y j k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |c j| * |∑ k, u k * y j k| := by simp_rw [abs_mul]
      _ ≤ ∑ j, |c j| * Real.sqrt (∑ k, u k ^ 2) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (inner_abs_le_sqrt u (y j) (le_of_eq (hy j))) (abs_nonneg _)
      _ = Real.sqrt (∑ k, u k ^ 2) * ∑ j, |c j| := by rw [← Finset.sum_mul, mul_comm]
  have hbound :
      |∑ i : Fin 3, ∑ j, a i j * ∑ k, x i k * y j k| ≤
        U0 * A0 + U1 * A1 + U2 * A2 + U3 * A3 := by
    rw [hdecomp]
    exact abs_add4_le
      (hterm_le (fun j => a 0 j + a 1 j + a 2 j) u0)
      (hterm_le (fun j => a 0 j + a 1 j - a 2 j) u1)
      (hterm_le (fun j => a 0 j - a 1 j + a 2 j) u2)
      (hterm_le (fun j => -a 0 j + a 1 j + a 2 j) u3)
  set M : ℝ := max (max A0 A1) (max A2 A3)
  have hA0M : A0 ≤ M := (le_max_left A0 A1).trans (le_max_left _ _)
  have hA1M : A1 ≤ M := (le_max_right A0 A1).trans (le_max_left _ _)
  have hA2M : A2 ≤ M := (le_max_left A2 A3).trans (le_max_right _ _)
  have hA3M : A3 ≤ M := (le_max_right A2 A3).trans (le_max_right _ _)
  have hM_nn : 0 ≤ M := hA0_nn.trans hA0M
  have hsqrt3 : U0 * A0 + U1 * A1 + U2 * A2 + U3 * A3 ≤ Real.sqrt 3 * M :=
    cauchy_four_sqrt_three hUsq hA0_nn hA1_nn hA2_nn hA3_nn hA0M hA1M hA2M hA3M
  have hmain : |∑ i : Fin 3, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * M :=
    (hbound.trans hsqrt3).trans (mul_le_mul_of_nonneg_right hK hM_nn)
  obtain ⟨s0, t0, hs0, ht0, hmax⟩ := exists_max_sign_bilinear a
  have hM_le : M ≤ |∑ i, ∑ j, a i j * s0 i * t0 j| := by
    have hcheck : ∀ (s : Fin 3 → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
        ∑ j, |a 0 j * s 0 + a 1 j * s 1 + a 2 j * s 2| ≤ |∑ i, ∑ j, a i j * s0 i * t0 j| := by
      intro s hs
      obtain ⟨t, ht, hsum⟩ := exists_sign_abs_sum (fun j => a 0 j * s 0 + a 1 j * s 1 + a 2 j * s 2)
      rw [hsum]
      have hEq : (∑ j, (a 0 j * s 0 + a 1 j * s 1 + a 2 j * s 2) * t j) =
          ∑ i : Fin 3, ∑ j, a i j * s i * t j := by
        rw [Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hEq]
      exact hmax s t hs ht
    have h0' : A0 ≤ |∑ i, ∑ j, a i j * s0 i * t0 j| := by
      have h := hcheck (fun _ => 1) (fun _ => Or.inl rfl)
      have heq : A0 = ∑ j, |a 0 j * 1 + a 1 j * 1 + a 2 j * 1| :=
        Finset.sum_congr rfl fun j _ => congrArg abs (by ring)
      exact heq ▸ h
    have h1' : A1 ≤ |∑ i, ∑ j, a i j * s0 i * t0 j| := by
      let sv : Fin 3 → ℝ := fun i => if i = 2 then -1 else 1
      have h := hcheck sv (fun i => by dsimp only [sv]; split_ifs <;> simp)
      have hsv0 : sv 0 = 1 := by simp [sv]
      have hsv1 : sv 1 = 1 := by simp [sv]
      have hsv2 : sv 2 = -1 := by simp [sv]
      have heq : A1 = ∑ j, |a 0 j * sv 0 + a 1 j * sv 1 + a 2 j * sv 2| :=
        Finset.sum_congr rfl fun j _ => congrArg abs (by rw [hsv0, hsv1, hsv2]; ring)
      exact heq ▸ h
    have h2' : A2 ≤ |∑ i, ∑ j, a i j * s0 i * t0 j| := by
      let sv : Fin 3 → ℝ := fun i => if i = 1 then -1 else 1
      have h := hcheck sv (fun i => by dsimp only [sv]; split_ifs <;> simp)
      have hsv0 : sv 0 = 1 := by simp [sv]
      have hsv1 : sv 1 = -1 := by simp [sv]
      have hsv2 : sv 2 = 1 := by simp [sv]
      have heq : A2 = ∑ j, |a 0 j * sv 0 + a 1 j * sv 1 + a 2 j * sv 2| :=
        Finset.sum_congr rfl fun j _ => congrArg abs (by rw [hsv0, hsv1, hsv2]; ring)
      exact heq ▸ h
    have h3' : A3 ≤ |∑ i, ∑ j, a i j * s0 i * t0 j| := by
      let sv : Fin 3 → ℝ := fun i => if i = 0 then -1 else 1
      have h := hcheck sv (fun i => by dsimp only [sv]; split_ifs <;> simp)
      have hsv0 : sv 0 = -1 := by simp [sv]
      have hsv1 : sv 1 = 1 := by simp [sv]
      have hsv2 : sv 2 = 1 := by simp [sv]
      have heq : A3 = ∑ j, |a 0 j * sv 0 + a 1 j * sv 1 + a 2 j * sv 2| :=
        Finset.sum_congr rfl fun j _ => congrArg abs (by rw [hsv0, hsv1, hsv2]; ring)
      exact heq ▸ h
    exact max_le (max_le h0' h1') (max_le h2' h3')
  have hK_nn : 0 ≤ K := (Real.sqrt_nonneg 3).trans hK
  exact ⟨s0, t0, hs0, ht0, hmain.trans (mul_le_mul_of_nonneg_left hM_le hK_nn)⟩

-- ============================================================================
-- Theorem 2: Unconditional 2D closed-unit-ball discharge (`K = π / 2 < √3`)
-- ============================================================================

private lemma exists_angle_of_unit_two (u : Fin 2 → ℝ) (hu : ∑ k, u k ^ 2 = 1) :
    ∃ β : ℝ, u 0 = Real.cos β ∧ u 1 = Real.sin β := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hu
  have hu0_lo : -1 ≤ u 0 := by nlinarith [sq_nonneg (u 1)]
  have hu0_hi : u 0 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
  by_cases h1 : 0 ≤ u 1
  · refine ⟨Real.arccos (u 0), (Real.cos_arccos hu0_lo hu0_hi).symm, ?_⟩
    rw [Real.sin_arccos]
    have hsub : 1 - u 0 ^ 2 = u 1 ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq h1]
  · refine ⟨-Real.arccos (u 0), ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hu0_lo hu0_hi]
    · rw [Real.sin_neg, Real.sin_arccos]
      have hsub : 1 - u 0 ^ 2 = u 1 ^ 2 := by linarith
      rw [hsub, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge h1), neg_neg]

private lemma intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hb : ∀ θ, |f θ| ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall fun θ => by simpa [Real.norm_eq_abs] using hb θ

private lemma integral_cos_sgn_cos (c d : ℝ) :
    ∫ φ in (-Real.pi / 2)..(3 * Real.pi / 2),
      (c * Real.cos φ + d * Real.sin φ) * (if 0 ≤ Real.cos φ then (1 : ℝ) else -1) =
    4 * c := by
  let g : ℝ → ℝ := fun φ =>
    (c * Real.cos φ + d * Real.sin φ) * (if 0 ≤ Real.cos φ then (1 : ℝ) else -1)
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun φ : ℝ => c * Real.cos φ + d * Real.sin φ) := by fun_prop
    have h2 : Measurable (fun φ : ℝ => if 0 ≤ Real.cos φ then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_le measurable_const Real.continuous_cos.measurable)
        measurable_const measurable_const
    exact h1.mul h2
  have hg_bdd : ∀ φ, |g φ| ≤ |c| + |d| := fun φ => by
    dsimp only [g]
    have hsgn : |(if 0 ≤ Real.cos φ then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    rw [abs_mul, hsgn, mul_one]
    calc
      |c * Real.cos φ + d * Real.sin φ|
          ≤ |c * Real.cos φ| + |d * Real.sin φ| := abs_add_le _ _
      _ = |c| * |Real.cos φ| + |d| * |Real.sin φ| := by rw [abs_mul, abs_mul]
      _ ≤ |c| * 1 + |d| * 1 :=
            add_le_add
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) (abs_nonneg _))
      _ = |c| + |d| := by ring
  have hint1 : IntervalIntegrable g volume (-Real.pi / 2) (Real.pi / 2) :=
    intervalIntegrable_of_measurable_bounded hg_meas hg_bdd
  have hint2 : IntervalIntegrable g volume (Real.pi / 2) (3 * Real.pi / 2) :=
    intervalIntegrable_of_measurable_bounded hg_meas hg_bdd
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsplit : ∫ φ in (-Real.pi / 2)..(3 * Real.pi / 2), g φ =
      (∫ φ in (-Real.pi / 2)..(Real.pi / 2), g φ) +
      (∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), g φ) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hpart1 : ∫ φ in (-Real.pi / 2)..(Real.pi / 2), g φ = 2 * c := by
    have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith
    have heq : ∫ φ in (-Real.pi / 2)..(Real.pi / 2), g φ =
        ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (c * Real.cos φ + d * Real.sin φ) := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
      have hpos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
      simp [g, le_of_lt hpos]
    rw [heq, intervalIntegral.integral_add
      ((Real.continuous_cos.const_mul c).intervalIntegrable _ _)
      ((Real.continuous_sin.const_mul d).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hsin_neg : Real.sin (-Real.pi / 2) = -1 := by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
    have hcos_neg : Real.cos (-Real.pi / 2) = 0 := by
      rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    rw [hsin_neg, hcos_neg]
    ring
  have hpart2 : ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), g φ = 2 * c := by
    have hle : Real.pi / 2 ≤ 3 * Real.pi / 2 := by linarith
    have heq : ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), g φ =
        ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), (-(c * Real.cos φ + d * Real.sin φ)) := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
      have hmem : φ - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith [hφ.1, hφ.2]
      have hneg : Real.cos φ < 0 := by
        have hc : Real.cos φ = -Real.cos (φ - Real.pi) := by
          rw [Real.cos_sub_pi, neg_neg]
        linarith [Real.cos_pos_of_mem_Ioo hmem]
      simp [g, not_le.mpr hneg]
    rw [heq, intervalIntegral.integral_neg, intervalIntegral.integral_add
      ((Real.continuous_cos.const_mul c).intervalIntegrable _ _)
      ((Real.continuous_sin.const_mul d).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [hsin3, hcos3]
    ring
  change ∫ φ in (-Real.pi / 2)..(3 * Real.pi / 2), g φ = 4 * c
  rw [hsplit, hpart1, hpart2]
  ring

private lemma works_ball_dim_two {m n : ℕ} {K : ℝ} (hK : Real.pi / 2 ≤ K)
    (a : Fin m → Fin n → ℝ) (x : Fin m → Fin 2 → ℝ) (y : Fin n → Fin 2 → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 = 1) (hy : ∀ j, ∑ k, y j k ^ 2 ≤ 1) :
    ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j| := by
  classical
  have hpair : ∀ j : Fin n, ∃ v : ℝ → ℝ, Measurable v ∧ (∀ θ, |v θ| ≤ 1) ∧
      ∀ i : Fin m, (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (x i 0 * Real.cos θ + x i 1 * Real.sin θ) * v θ) =
      4 * ∑ k, x i k * y j k := by
    intro j
    by_cases hm0 : m = 0
    · exact ⟨fun _ => 0, measurable_const, fun _ => by norm_num, fun i => (hm0 ▸ i).elim0⟩
    · let r : ℝ := Real.sqrt (∑ k, y j k ^ 2)
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hr_le : r ≤ 1 := by
        calc
          r = Real.sqrt (∑ k, y j k ^ 2) := rfl
          _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hy j)
          _ = 1 := Real.sqrt_one
      by_cases hr0 : r = 0
      · refine ⟨fun _ => 0, measurable_const, fun _ => by norm_num, fun i => ?_⟩
        have hy0 : ∑ k, y j k ^ 2 = 0 := by
          have hsq : r ^ 2 = ∑ k, y j k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [hr0] at hsq
          linarith
        have hyk : ∀ k : Fin 2, y j k = 0 := fun k => by
          have hk := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (y j l)).mp hy0 k (Finset.mem_univ k)
          exact sq_eq_zero_iff.mp hk
        simp [hyk]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
        let yh : Fin 2 → ℝ := fun k => y j k / r
        have hyh_unit : ∑ k, yh k ^ 2 = 1 := by
          have hsq : r ^ 2 = ∑ k, y j k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          simp only [yh, div_pow, ← Finset.sum_div, ← hsq]
          exact div_self (pow_ne_zero 2 (ne_of_gt hr_pos))
        obtain ⟨β, hβ0, hβ1⟩ := exists_angle_of_unit_two yh hyh_unit
        let v : ℝ → ℝ := fun θ => r * (if 0 ≤ Real.cos (θ - β) then (1 : ℝ) else -1)
        have hv_meas : Measurable v := by
          have hcos : Measurable (fun θ : ℝ => Real.cos (θ - β)) := by fun_prop
          exact measurable_const.mul (Measurable.ite (measurableSet_le measurable_const hcos)
            measurable_const measurable_const)
        have hv_le : ∀ θ, |v θ| ≤ 1 := fun θ => by
          dsimp only [v]
          have hsgn : |(if 0 ≤ Real.cos (θ - β) then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
          rw [abs_mul, hsgn, mul_one, abs_of_nonneg hr_nn]
          exact hr_le
        refine ⟨v, hv_meas, hv_le, fun i => ?_⟩
        let c : ℝ := x i 0 * yh 0 + x i 1 * yh 1
        let d : ℝ := x i 1 * yh 0 - x i 0 * yh 1
        have hpt : ∀ θ : ℝ,
            x i 0 * Real.cos θ + x i 1 * Real.sin θ =
              c * Real.cos (θ - β) + d * Real.sin (θ - β) := fun θ => by
          have hunit : yh 0 ^ 2 + yh 1 ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hyh_unit
          calc
            x i 0 * Real.cos θ + x i 1 * Real.sin θ
                = (x i 0 * Real.cos θ + x i 1 * Real.sin θ) * (yh 0 ^ 2 + yh 1 ^ 2) := by
                  rw [hunit, mul_one]
            _ = c * Real.cos (θ - β) + d * Real.sin (θ - β) := by
                  rw [Real.cos_sub, Real.sin_sub, ← hβ0, ← hβ1]
                  dsimp only [c, d]
                  ring
        let g : ℝ → ℝ := fun φ =>
          (c * Real.cos φ + d * Real.sin φ) * (if 0 ≤ Real.cos φ then (1 : ℝ) else -1)
        have hfun : (fun θ => (x i 0 * Real.cos θ + x i 1 * Real.sin θ) * v θ) =
            fun θ => r * g (θ - β) := by
          ext θ
          rw [hpt θ]
          dsimp only [v, g]
          ring
        rw [hfun, intervalIntegral.integral_const_mul]
        have hper : Function.Periodic (fun θ => g (θ - β)) (2 * Real.pi) := fun θ => by
          dsimp only [g]
          have hsub : θ + 2 * Real.pi - β = (θ - β) + 2 * Real.pi := by ring
          rw [hsub, Real.cos_add_two_pi, Real.sin_add_two_pi]
        have hshift :
            (∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ - β)) =
              ∫ θ in (β - Real.pi / 2)..(β - Real.pi / 2 + 2 * Real.pi), g (θ - β) := by
          simpa using hper.intervalIntegral_add_eq 0 (β - Real.pi / 2)
        rw [hshift, intervalIntegral.integral_comp_sub_right g β]
        have ha : β - Real.pi / 2 - β = -Real.pi / 2 := by ring
        have hb : β - Real.pi / 2 + 2 * Real.pi - β = 3 * Real.pi / 2 := by ring
        rw [ha, hb, integral_cos_sgn_cos c d]
        have hxy : r * c = ∑ k, x i k * y j k := by
          rw [Fin.sum_univ_two]
          dsimp only [c, yh]
          field_simp [ne_of_gt hr_pos]
        linarith
  choose v hv_meas hv_le hv_int using hpair
  let u : Fin m → ℝ → ℝ := fun i θ => x i 0 * Real.cos θ + x i 1 * Real.sin θ
  have hu_le : ∀ i θ, |u i θ| ≤ 1 := fun i θ => by
    have hcs := inner_abs_le_sqrt (x i) ![Real.cos θ, Real.sin θ] (by
      rw [Fin.sum_univ_two]
      simp [Real.cos_sq_add_sin_sq])
    rw [hx i, Real.sqrt_one] at hcs
    simpa [u, Fin.sum_univ_two] using hcs
  have hterm_int : ∀ i j,
      IntervalIntegrable (fun θ => a i j * u i θ * v j θ) volume 0 (2 * Real.pi) := fun i j => by
    refine intervalIntegrable_of_measurable_bounded (C := |a i j|) ?_ ?_
    · have hu_m : Measurable (u i) := by dsimp only [u]; fun_prop
      exact (measurable_const.mul hu_m).mul (hv_meas j)
    · intro θ
      rw [abs_mul, abs_mul]
      calc
        |a i j| * |u i θ| * |v j θ|
            ≤ |a i j| * 1 * 1 := by
              have h1 := mul_le_mul_of_nonneg_left (hu_le i θ) (abs_nonneg (a i j))
              have h2 := mul_le_mul_of_nonneg_left (hv_le j θ)
                (mul_nonneg (abs_nonneg (a i j)) (abs_nonneg (u i θ)))
              nlinarith
        _ = |a i j| := by ring
  obtain ⟨s0, t0, hs0, ht0, hmax⟩ := exists_max_sign_bilinear a
  let M : ℝ := |∑ i, ∑ j, a i j * s0 i * t0 j|
  let F : ℝ → ℝ := fun θ => ∑ i, ∑ j, a i j * u i θ * v j θ
  have hinner_int : ∀ i : Fin m,
      IntervalIntegrable (fun θ => ∑ j, a i j * u i θ * v j θ) volume 0 (2 * Real.pi) := fun i => by
    have hfeq : (fun θ => ∑ j, a i j * u i θ * v j θ) = ∑ j : Fin n, (fun θ => a i j * u i θ * v j θ) := by
      ext θ; simp [Finset.sum_apply]
    rw [hfeq]
    exact IntervalIntegrable.sum Finset.univ fun j _ => hterm_int i j
  have hF_int : IntervalIntegrable F volume 0 (2 * Real.pi) := by
    have hfeq : F = ∑ i : Fin m, (fun θ => ∑ j, a i j * u i θ * v j θ) := by
      ext θ; simp [F, Finset.sum_apply]
    rw [hfeq]
    exact IntervalIntegrable.sum Finset.univ fun i _ => hinner_int i
  have hF_eval : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ = 4 * ∑ i, ∑ j, a i j * ∑ k, x i k * y j k := by
    dsimp only [F]
    rw [intervalIntegral.integral_finsetSum (fun i _ => hinner_int i)]
    have hinner : ∀ i : Fin m,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j, a i j * u i θ * v j θ) =
          4 * ∑ j, a i j * ∑ k, x i k * y j k := fun i => by
      rw [intervalIntegral.integral_finsetSum (fun j _ => hterm_int i j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmul : (fun θ => a i j * u i θ * v j θ) = fun θ => a i j * (u i θ * v j θ) := by
        ext θ; ring
      rw [hmul, intervalIntegral.integral_const_mul, hv_int j i]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
  have hF_le : ∀ θ, |F θ| ≤ M := fun θ => by
    obtain ⟨s', t', hs', ht', hbox⟩ :=
      exists_signs_ge_box a (fun i => u i θ) (fun j => v j θ) (fun i => hu_le i θ) (fun j => hv_le j θ)
    exact hbox.trans (hmax s' t' hs' ht')
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have habs_int : |∫ θ in (0 : ℝ)..(2 * Real.pi), F θ| ≤ 2 * Real.pi * M := by
    calc
      |∫ θ in (0 : ℝ)..(2 * Real.pi), F θ|
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |F θ| :=
            intervalIntegral.abs_integral_le_integral_abs h2pi_nn
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), M :=
            intervalIntegral.integral_mono_on h2pi_nn hF_int.abs intervalIntegrable_const
              fun θ _ => hF_le θ
      _ = 2 * Real.pi * M := by simp [sub_zero, smul_eq_mul]
  rw [hF_eval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs_int
  have hpi2_le : |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ (Real.pi / 2) * M := by linarith
  have hM_nn : 0 ≤ M := abs_nonneg _
  exact ⟨s0, t0, hs0, ht0, hpi2_le.trans (mul_le_mul_of_nonneg_right hK hM_nn)⟩

-- ============================================================================
-- Theorem 3: Exact Hilbert dimension compression onto `span(x)` (`r ≤ m`)
-- ============================================================================

private lemma compress_to_span_x {m n d : ℕ}
    (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 = 1) (hy : ∀ j, ∑ k, y j k ^ 2 = 1) :
    ∃ (r : ℕ) (X : Fin m → Fin r → ℝ) (Y : Fin n → Fin r → ℝ),
      r ≤ m ∧
      (∀ i, ∑ k, X i k ^ 2 = 1) ∧
      (∀ j, ∑ k, Y j k ^ 2 ≤ 1) ∧
      (∀ i j, ∑ k, X i k * Y j k = ∑ k, x i k * y j k) := by
  classical
  let ex : Fin m → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (x i)
  let ey : Fin n → EuclideanSpace ℝ (Fin d) := fun j => WithLp.toLp 2 (y j)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range ex)
  have hdim : Module.finrank ℝ S ≤ m := by
    have h1 : Module.finrank ℝ S ≤ (Finset.univ.image ex).card := by
      have hsr : Set.range ex = ↑(Finset.univ.image ex) := by ext z; simp
      have hEq : S = Submodule.span ℝ (↑(Finset.univ.image ex) : Set (EuclideanSpace ℝ (Fin d))) := by
        dsimp only [S]; rw [hsr]
      rw [hEq]
      exact finrank_span_finset_le_card (Finset.univ.image ex)
    have h2 : (Finset.univ.image ex).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_image_le
    simpa using h1.trans h2
  let r : ℕ := Module.finrank ℝ S
  let b : OrthonormalBasis (Fin r) ℝ S := stdOrthonormalBasis ℝ S
  have hmem_x : ∀ i : Fin m, ex i ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
  let X : Fin m → Fin r → ℝ := fun i k => b.repr ⟨ex i, hmem_x i⟩ k
  let Y : Fin n → Fin r → ℝ := fun j k => inner ℝ (b k : EuclideanSpace ℝ (Fin d)) (ey j)
  have hb_ortho : ∀ k l : Fin r,
      inner ℝ (b k : EuclideanSpace ℝ (Fin d)) (b l : EuclideanSpace ℝ (Fin d)) =
        if k = l then (1 : ℝ) else 0 := fun k l => by
    have h := (orthonormal_iff_ite.mp b.orthonormal) k l
    simpa using h
  refine ⟨r, X, Y, hdim, ?_, ?_, ?_⟩
  · intro i
    have h2 := b.repr.inner_map_map ⟨ex i, hmem_x i⟩ ⟨ex i, hmem_x i⟩
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h2
    have h3 : inner ℝ (⟨ex i, hmem_x i⟩ : S) ⟨ex i, hmem_x i⟩ = ∑ k : Fin d, x i k ^ 2 := by
      change inner ℝ (ex i) (ex i) = _
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ex]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h4 : ∑ k : Fin r, X i k ^ 2 = ∑ k : Fin r, X i k * X i k := by
      refine Finset.sum_congr rfl fun k _ => sq _
    rw [h4]
    exact h2.trans (h3.trans (hx i))
  · intro j
    let vj : EuclideanSpace ℝ (Fin d) := ∑ k : Fin r, Y j k • (b k : EuclideanSpace ℝ (Fin d))
    have hnn : 0 ≤ inner ℝ (ey j - vj) (ey j - vj) := real_inner_self_nonneg
    have hv_norm : inner ℝ vj vj = ∑ k : Fin r, Y j k ^ 2 := by
      dsimp only [vj]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left, inner_sum]
      have hinner : ∑ l : Fin r, inner ℝ (b k : EuclideanSpace ℝ (Fin d)) (Y j l • (b l : EuclideanSpace ℝ (Fin d))) = Y j k := by
        have hstep : ∀ l : Fin r,
            inner ℝ (b k : EuclideanSpace ℝ (Fin d)) (Y j l • (b l : EuclideanSpace ℝ (Fin d))) =
              if k = l then Y j l else 0 := fun l => by
          rw [real_inner_smul_right, hb_ortho k l]
          split_ifs <;> ring
        simp_rw [hstep]
        simp
      rw [hinner, sq]
    have hyv : inner ℝ (ey j) vj = ∑ k : Fin r, Y j k ^ 2 := by
      dsimp only [vj]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_right, real_inner_comm]
      dsimp only [Y]
      ring
    have hy_norm : inner ℝ (ey j) (ey j) = 1 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ey]
      have hsq : ∑ k : Fin d, y j k * y j k = ∑ k : Fin d, y j k ^ 2 :=
        Finset.sum_congr rfl fun k _ => (sq _).symm
      rw [hsq, hy j]
    have hexpand : inner ℝ (ey j - vj) (ey j - vj) =
        inner ℝ (ey j) (ey j) - 2 * inner ℝ (ey j) vj + inner ℝ vj vj := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm vj (ey j)]
      ring
    linarith [hnn, hexpand, hv_norm, hyv, hy_norm]
  · intro i j
    have hX_eq : ∀ k : Fin r, X i k = inner ℝ (b k : EuclideanSpace ℝ (Fin d)) (ex i) := fun k => by
      simpa [X] using b.repr_apply_apply ⟨ex i, hmem_x i⟩ k
    have hrep : (ex i : EuclideanSpace ℝ (Fin d)) =
        ∑ k : Fin r, X i k • (b k : EuclideanSpace ℝ (Fin d)) := by
      have h := (b.sum_repr' ⟨ex i, hmem_x i⟩).symm
      have hval : (ex i : EuclideanSpace ℝ (Fin d)) =
          ∑ k : Fin r, inner ℝ (b k : EuclideanSpace ℝ (Fin d)) (ex i) • (b k : EuclideanSpace ℝ (Fin d)) := by
        simpa using congrArg Subtype.val h
      simpa [hX_eq] using hval
    have h1 : inner ℝ (ex i) (ey j) = ∑ k : Fin r, X i k * Y j k := by
      conv_lhs => rw [hrep]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left]
    have h2 : inner ℝ (ex i) (ey j) = ∑ k : Fin d, x i k * y j k := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ex, ey]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    exact h1.symm.trans h2

private lemma pad_to_dim_two {m n r : ℕ} (hr : r ≤ 2)
    (X : Fin m → Fin r → ℝ) (Y : Fin n → Fin r → ℝ)
    (hX : ∀ i, ∑ k, X i k ^ 2 = 1) (hY : ∀ j, ∑ k, Y j k ^ 2 ≤ 1) :
    ∃ (X' : Fin m → Fin 2 → ℝ) (Y' : Fin n → Fin 2 → ℝ),
      (∀ i, ∑ k, X' i k ^ 2 = 1) ∧
      (∀ j, ∑ k, Y' j k ^ 2 ≤ 1) ∧
      (∀ i j, ∑ k, X' i k * Y' j k = ∑ k, X i k * Y j k) := by
  let X' : Fin m → Fin 2 → ℝ := fun i k => if hk : k.1 < r then X i ⟨k.1, hk⟩ else 0
  let Y' : Fin n → Fin 2 → ℝ := fun j k => if hk : k.1 < r then Y j ⟨k.1, hk⟩ else 0
  have hsum_pad : ∀ (f : Fin r → ℝ) (g : Fin 2 → ℝ),
      (∀ k : Fin 2, g k = if hk : k.1 < r then f ⟨k.1, hk⟩ else 0) →
      ∑ k : Fin 2, g k = ∑ k : Fin r, f k := by
    intro f g hg
    have hsub : Finset.univ.image (Fin.castLE hr) ⊆ (Finset.univ : Finset (Fin 2)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hr h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hg (Fin.castLE hr k)]
      simp [k.isLt]
    · intro k _ hk
      have hge : ¬ k.1 < r := by
        intro hlt
        apply hk
        exact Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
      rw [hg k]
      simp [hge]
  refine ⟨X', Y', ?_, ?_, ?_⟩
  · intro i
    have h := hsum_pad (fun k => X i k ^ 2) (fun k => X' i k ^ 2) (fun k => by
      dsimp only [X']; split_ifs <;> simp)
    rw [h, hX i]
  · intro j
    have h := hsum_pad (fun k => Y j k ^ 2) (fun k => Y' j k ^ 2) (fun k => by
      dsimp only [Y']; split_ifs <;> simp)
    rw [h]; exact hY j
  · intro i j
    exact hsum_pad (fun k => X i k * Y j k) (fun k => X' i k * Y' j k) (fun k => by
      dsimp only [X', Y']; split_ifs <;> simp)

private lemma lift_ball_to_sphere_plus_one {m n r : ℕ}
    (X : Fin m → Fin r → ℝ) (Y : Fin n → Fin r → ℝ)
    (hX : ∀ i, ∑ k, X i k ^ 2 = 1) (hY : ∀ j, ∑ k, Y j k ^ 2 ≤ 1) :
    ∃ (X' : Fin m → Fin (r + 1) → ℝ) (Y' : Fin n → Fin (r + 1) → ℝ),
      (∀ i, ∑ k, X' i k ^ 2 = 1) ∧
      (∀ j, ∑ k, Y' j k ^ 2 = 1) ∧
      (∀ i j, ∑ k, X' i k * Y' j k = ∑ k, X i k * Y j k) := by
  let X' : Fin m → Fin (r + 1) → ℝ := fun i k =>
    if hk : k.1 < r then X i ⟨k.1, hk⟩ else 0
  let Y' : Fin n → Fin (r + 1) → ℝ := fun j k =>
    if hk : k.1 < r then Y j ⟨k.1, hk⟩ else Real.sqrt (1 - ∑ l, Y j l ^ 2)
  refine ⟨X', Y', ?_, ?_, ?_⟩
  · intro i
    rw [Fin.sum_univ_castSucc]
    have hbody : ∑ k : Fin r, X' i k.castSucc ^ 2 = ∑ k : Fin r, X i k ^ 2 :=
      Finset.sum_congr rfl fun k _ => by simp [X', k.isLt]
    have hlast : X' i (Fin.last r) ^ 2 = 0 := by simp [X']
    rw [hbody, hlast, hX i, add_zero]
  · intro j
    rw [Fin.sum_univ_castSucc]
    have hbody : ∑ k : Fin r, Y' j k.castSucc ^ 2 = ∑ k : Fin r, Y j k ^ 2 :=
      Finset.sum_congr rfl fun k _ => by simp [Y', k.isLt]
    have hlast : Y' j (Fin.last r) ^ 2 = 1 - ∑ l, Y j l ^ 2 := by
      simp only [Y', Fin.val_last, lt_irrefl, ↓reduceDIte]
      exact Real.sq_sqrt (sub_nonneg.mpr (hY j))
    rw [hbody, hlast]
    ring
  · intro i j
    rw [Fin.sum_univ_castSucc]
    have hbody : ∑ k : Fin r, X' i k.castSucc * Y' j k.castSucc = ∑ k : Fin r, X i k * Y j k :=
      Finset.sum_congr rfl fun k _ => by simp [X', Y', k.isLt]
    have hlast : X' i (Fin.last r) * Y' j (Fin.last r) = 0 := by simp [X']
    rw [hbody, hlast, add_zero]

-- ============================================================================
-- Theorem 4 & 5: Cut-signed matrix discharge (`K = 1`) and cut-norm positivity
-- ============================================================================

private lemma works_of_sign_consistent {m n d : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (a : Fin m → Fin n → ℝ) (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ)
    (hx : ∀ i, ∑ k, x i k ^ 2 = 1) (hy : ∀ j, ∑ k, y j k ^ 2 = 1)
    (σ : Fin m → ℝ) (τ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hτ : ∀ j, τ j = 1 ∨ τ j = -1)
    (hnonneg : ∀ i j, 0 ≤ a i j * σ i * τ j) :
    ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
      |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j| := by
  refine ⟨σ, τ, hσ, hτ, ?_⟩
  have hsum_abs : |∑ i, ∑ j, a i j * σ i * τ j| = ∑ i, ∑ j, |a i j| := by
    have hnn : 0 ≤ ∑ i, ∑ j, a i j * σ i * τ j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j
    rw [abs_of_nonneg hnn]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hσ1 : |σ i| = 1 := by rcases hσ i with h | h <;> simp [h]
    have hτ1 : |τ j| = 1 := by rcases hτ j with h | h <;> simp [h]
    rw [← abs_of_nonneg (hnonneg i j), abs_mul, abs_mul, hσ1, hτ1, mul_one, mul_one]
  have hle : |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ ∑ i, ∑ j, |a i j| := by
    calc
      |∑ i, ∑ j, a i j * ∑ k, x i k * y j k|
          ≤ ∑ i, |∑ j, a i j * ∑ k, x i k * y j k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |a i j * ∑ k, x i k * y j k| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ j, |a i j| * |∑ k, x i k * y j k| := by simp_rw [abs_mul]
      _ ≤ ∑ i, ∑ j, |a i j| * 1 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hcs := inner_abs_le_sqrt (x i) (y j) (le_of_eq (hy j))
            rw [hx i, Real.sqrt_one] at hcs
            exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      _ = ∑ i, ∑ j, |a i j| := by simp
  rw [hsum_abs]
  have hnn : 0 ≤ ∑ i, ∑ j, |a i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  nlinarith

private lemma entry_eq_zero_of_all_sign_sum_zero {m n : ℕ} (a : Fin m → Fin n → ℝ)
    (hzero : ∀ s : Fin m → ℝ, ∀ t : Fin n → ℝ,
      (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
      ∑ i, ∑ j, a i j * s i * t j = 0) :
    ∀ i j, a i j = 0 := by
  classical
  intro i0 j0
  let s1 : Fin m → ℝ := fun _ => 1
  let s2 : Fin m → ℝ := fun i => if i = i0 then -1 else 1
  let t1 : Fin n → ℝ := fun _ => 1
  let t2 : Fin n → ℝ := fun j => if j = j0 then -1 else 1
  have hs1 : ∀ i, s1 i = 1 ∨ s1 i = -1 := fun _ => Or.inl rfl
  have hs2 : ∀ i, s2 i = 1 ∨ s2 i = -1 := fun i => by dsimp only [s2]; split_ifs <;> simp
  have ht1 : ∀ j, t1 j = 1 ∨ t1 j = -1 := fun _ => Or.inl rfl
  have ht2 : ∀ j, t2 j = 1 ∨ t2 j = -1 := fun j => by dsimp only [t2]; split_ifs <;> simp
  have h11 := hzero s1 t1 hs1 ht1
  have h12 := hzero s1 t2 hs1 ht2
  have h21 := hzero s2 t1 hs2 ht1
  have h22 := hzero s2 t2 hs2 ht2
  have hcomb :
      (∑ i, ∑ j, a i j * s1 i * t1 j) - (∑ i, ∑ j, a i j * s1 i * t2 j) -
      (∑ i, ∑ j, a i j * s2 i * t1 j) + (∑ i, ∑ j, a i j * s2 i * t2 j) =
      4 * a i0 j0 := by
    have hrew :
        (∑ i, ∑ j, a i j * s1 i * t1 j) - (∑ i, ∑ j, a i j * s1 i * t2 j) -
        (∑ i, ∑ j, a i j * s2 i * t1 j) + (∑ i, ∑ j, a i j * s2 i * t2 j) =
        ∑ i, ∑ j, a i j * (s1 i - s2 i) * (t1 j - t2 j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    have hterm : ∀ i j, a i j * (s1 i - s2 i) * (t1 j - t2 j) =
        if i = i0 then (if j = j0 then 4 * a i0 j0 else 0) else 0 := fun i j => by
      dsimp only [s1, s2, t1, t2]
      by_cases hi : i = i0 <;> by_cases hj : j = j0
      · subst hi; subst hj; simp; ring
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    simp_rw [hterm]
    simp
  linarith

-- ============================================================================
-- Orthogonal 3-hypothesis split along the real Grothendieck dimension hierarchy
-- ============================================================================

/-- Normalized non-sign-consistent 3D real Grothendieck constant bound (`d = 3`, `4 ≤ m ≤ n`). -/
def H1 : Prop :=
  ∃ K : ℝ, K < 177987164 / 100000000 ∧
    ∀ m n : ℕ, 4 ≤ m → m ≤ n →
      ∀ a : Fin m → Fin n → ℝ,
        (∀ s : Fin m → ℝ, ∀ t : Fin n → ℝ,
          (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
          |∑ i, ∑ j, a i j * s i * t j| ≤ 1) →
        (¬ ∃ σ : Fin m → ℝ, ∃ τ : Fin n → ℝ,
          (∀ i, σ i = 1 ∨ σ i = -1) ∧ (∀ j, τ j = 1 ∨ τ j = -1) ∧
          ∀ i j, 0 ≤ a i j * σ i * τ j) →
        ∀ x : Fin m → Fin 3 → ℝ, ∀ y : Fin n → Fin 3 → ℝ,
          (∀ i, ∑ k, x i k ^ 2 = 1) → (∀ j, ∑ k, y j k ^ 2 = 1) →
          |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K

/-- Normalized non-sign-consistent 4D real Grothendieck constant bound (`d = 4`, `4 ≤ m ≤ n`). -/
def H2 : Prop :=
  ∃ K : ℝ, K < 177987164 / 100000000 ∧
    ∀ m n : ℕ, 4 ≤ m → m ≤ n →
      ∀ a : Fin m → Fin n → ℝ,
        (∀ s : Fin m → ℝ, ∀ t : Fin n → ℝ,
          (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
          |∑ i, ∑ j, a i j * s i * t j| ≤ 1) →
        (¬ ∃ σ : Fin m → ℝ, ∃ τ : Fin n → ℝ,
          (∀ i, σ i = 1 ∨ σ i = -1) ∧ (∀ j, τ j = 1 ∨ τ j = -1) ∧
          ∀ i j, 0 ≤ a i j * σ i * τ j) →
        ∀ x : Fin m → Fin 4 → ℝ, ∀ y : Fin n → Fin 4 → ℝ,
          (∀ i, ∑ k, x i k ^ 2 = 1) → (∀ j, ∑ k, y j k ^ 2 = 1) →
          |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K

/-- Normalized non-sign-consistent high-dimensional real Grothendieck constant bound
(`5 ≤ d ≤ m + 1`, `4 ≤ m ≤ n`). -/
def H3 : Prop :=
  ∃ K : ℝ, K < 177987164 / 100000000 ∧
    ∀ m n d : ℕ, 4 ≤ m → m ≤ n → 5 ≤ d → d ≤ m + 1 →
      ∀ a : Fin m → Fin n → ℝ,
        (∀ s : Fin m → ℝ, ∀ t : Fin n → ℝ,
          (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
          |∑ i, ∑ j, a i j * s i * t j| ≤ 1) →
        (¬ ∃ σ : Fin m → ℝ, ∃ τ : Fin n → ℝ,
          (∀ i, σ i = 1 ∨ σ i = -1) ∧ (∀ j, τ j = 1 ∨ τ j = -1) ∧
          ∀ i j, 0 ≤ a i j * σ i * τ j) →
        ∀ x : Fin m → Fin d → ℝ, ∀ y : Fin n → Fin d → ℝ,
          (∀ i, ∑ k, x i k ^ 2 = 1) → (∀ j, ∑ k, y j k ^ 2 = 1) →
          |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K

theorem main : H1 → H2 → H3 → OMA.R_aist_real_grothendieck_constant_R3.H1 := by
  rintro ⟨K1, hK1_lt, h1⟩ ⟨K2, hK2_lt, h2⟩ ⟨K3, hK3_lt, h3⟩
  let K : ℝ := max (Real.sqrt 3) (max K1 (max K2 K3))
  have hsqrt3_lt : Real.sqrt 3 < 177987164 / 100000000 := by
    have hsq : Real.sqrt 3 ^ 2 < (177987164 / 100000000 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    nlinarith
  have hK_lt : K < 177987164 / 100000000 :=
    max_lt hsqrt3_lt (max_lt hK1_lt (max_lt hK2_lt hK3_lt))
  have hsqrt3_le : Real.sqrt 3 ≤ K := le_max_left _ _
  have hK1_le : K1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK2_le : K2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK3_le : K3 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hpi2_le_sqrt3 : Real.pi / 2 ≤ Real.sqrt 3 := by
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hsq : (Real.pi / 2) ^ 2 ≤ Real.sqrt 3 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      have hpos : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    nlinarith
  have hpi2_le : Real.pi / 2 ≤ K := hpi2_le_sqrt3.trans hsqrt3_le
  have h1_le : (1 : ℝ) ≤ K := by
    have h1s : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact h1s.trans hsqrt3_le
  refine ⟨K, hK_lt, ?_⟩
  intro m n d hm hmn hd a x y hx hy
  -- Unconditionally discharge `m = 3` via Walsh-Hadamard Parseval (`K = √3`)
  by_cases hm3 : m = 3
  · subst hm3
    exact works_three_rows hsqrt3_le a x y hx hy
  have hm4 : 4 ≤ m := by omega
  -- Unconditionally discharge `d = 2` via 1D trigonometric integral (`K = π / 2`)
  by_cases hd2 : d = 2
  · subst hd2
    exact works_ball_dim_two hpi2_le a x y hx (fun j => le_of_eq (hy j))
  -- Unconditionally discharge sign-consistent matrices (`K = 1`)
  by_cases hsc : ∃ σ : Fin m → ℝ, ∃ τ : Fin n → ℝ,
      (∀ i, σ i = 1 ∨ σ i = -1) ∧ (∀ j, τ j = 1 ∨ τ j = -1) ∧
      ∀ i j, 0 ≤ a i j * σ i * τ j
  · rcases hsc with ⟨σ, τ, hσ, hτ, hnn⟩
    exact works_of_sign_consistent h1_le a x y hx hy σ τ hσ hτ hnn
  -- Cut-norm normalization: `M = max_{s, t ∈ {±1}} |∑ a_ij s_i t_j| > 0`
  obtain ⟨s0, t0, hs0, ht0, hmax⟩ := exists_max_sign_bilinear a
  let M : ℝ := |∑ i, ∑ j, a i j * s0 i * t0 j|
  have hM_pos : 0 < M := by
    have hM_nn : 0 ≤ M := abs_nonneg _
    rcases lt_or_eq_of_le hM_nn with hpos | hzero
    · exact hpos
    · exfalso
      apply hsc
      have hall0 : ∀ i j, a i j = 0 := entry_eq_zero_of_all_sign_sum_zero a fun s t hs ht => by
        have hle := hmax s t hs ht
        have h0 : |∑ i, ∑ j, a i j * s i * t j| ≤ 0 := by linarith [hzero.symm]
        exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
      exact ⟨fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl,
        fun i j => by simp [hall0 i j]⟩
  let a' : Fin m → Fin n → ℝ := fun i j => a i j / M
  have ha'_norm : ∀ s : Fin m → ℝ, ∀ t : Fin n → ℝ,
      (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
      |∑ i, ∑ j, a' i j * s i * t j| ≤ 1 := by
    intro s t hs ht
    have hrew : (∑ i, ∑ j, a' i j * s i * t j) = (∑ i, ∑ j, a i j * s i * t j) / M := by
      simp only [a', div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hrew, abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
    exact hmax s t hs ht
  have ha'_nsc : ¬ ∃ σ : Fin m → ℝ, ∃ τ : Fin n → ℝ,
      (∀ i, σ i = 1 ∨ σ i = -1) ∧ (∀ j, τ j = 1 ∨ τ j = -1) ∧
      ∀ i j, 0 ≤ a' i j * σ i * τ j := by
    rintro ⟨σ, τ, hσ, hτ, hnn⟩
    apply hsc
    refine ⟨σ, τ, hσ, hτ, fun i j => ?_⟩
    have hij := hnn i j
    have hmul : a i j * σ i * τ j = M * (a' i j * σ i * τ j) := by
      dsimp only [a']
      field_simp [ne_of_gt hM_pos]
    rw [hmul]
    exact mul_nonneg (le_of_lt hM_pos) hij
  have hunscale : ∀ {C : ℝ}, C ≤ K →
      |∑ i, ∑ j, a' i j * ∑ k, x i k * y j k| ≤ C →
      ∃ s : Fin m → ℝ, ∃ t : Fin n → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
        |∑ i, ∑ j, a i j * ∑ k, x i k * y j k| ≤ K * |∑ i, ∑ j, a i j * s i * t j| := by
    intro C hCK hC
    refine ⟨s0, t0, hs0, ht0, ?_⟩
    have hrew : (∑ i, ∑ j, a' i j * ∑ k, x i k * y j k) =
        (∑ i, ∑ j, a i j * ∑ k, x i k * y j k) / M := by
      simp only [a', div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hrew, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos] at hC
    exact hC.trans (mul_le_mul_of_nonneg_right hCK (le_of_lt hM_pos))
  -- Dispatch `d = 3` -> `H1`, `d = 4` -> `H2`, `5 ≤ d` -> orthogonal compression onto `span(x)`
  by_cases hd3 : d = 3
  · subst hd3
    exact hunscale hK1_le (h1 m n hm4 hmn a' ha'_norm ha'_nsc x y hx hy)
  by_cases hd4 : d = 4
  · subst hd4
    exact hunscale hK2_le (h2 m n hm4 hmn a' ha'_norm ha'_nsc x y hx hy)
  -- For `5 ≤ d`, compress to `r = finrank(span x) ≤ m`
  obtain ⟨r, Xb, Yb, hr_le_m, hXb, hYb, hXYb⟩ := compress_to_span_x x y hx hy
  by_cases hr2 : r ≤ 2
  · obtain ⟨X2, Y2, hX2, hY2, hXY2⟩ := pad_to_dim_two hr2 Xb Yb hXb hYb
    obtain ⟨s, t, hs, ht, hle⟩ := works_ball_dim_two hpi2_le a X2 Y2 hX2 hY2
    refine ⟨s, t, hs, ht, ?_⟩
    have hEq : ∀ i j, ∑ k, X2 i k * Y2 j k = ∑ k, x i k * y j k :=
      fun i j => (hXY2 i j).trans (hXYb i j)
    simpa only [hEq] using hle
  · obtain ⟨Xs, Ys, hXs, hYs, hXYs⟩ := lift_ball_to_sphere_plus_one Xb Yb hXb hYb
    have hEq : ∀ i j, ∑ k, Xs i k * Ys j k = ∑ k, x i k * y j k :=
      fun i j => (hXYs i j).trans (hXYb i j)
    by_cases hr3 : r = 3
    · subst hr3
      have hC := h2 m n hm4 hmn a' ha'_norm ha'_nsc Xs Ys hXs hYs
      simp_rw [hEq] at hC
      exact hunscale hK2_le hC
    · have hr4 : 5 ≤ r + 1 := by omega
      have hrm : r + 1 ≤ m + 1 := by omega
      have hC := h3 m n (r + 1) hm4 hmn hr4 hrm a' ha'_norm ha'_nsc Xs Ys hXs hYs
      simp_rw [hEq] at hC
      exact hunscale hK3_le hC

end OMA.R_aist_real_grothendieck_constant_R3_H1_R1
