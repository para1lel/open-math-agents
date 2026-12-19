import OMAReductions.R_wp_volume_conjecture_R1

/-!
Reduction wp-volume-conjecture.R1.H1.R1 of step wp-volume-conjecture.R1.H1
Credit: @para1lel

This reduction proves two unconditional structural theorems for the braid-index
at-most-2 Murakami-Murakami Volume Conjecture:

1. Topological Braid-Parity Theorem (`word_length_odd_of_strands_two`):
   For `strands = 2`, the equality `coreImage tube = braidClosure 2 word` forces
   `Odd word.length`. Indeed, when `word.length` is even, the two strand trajectories
   partition `braidClosure 2 word` into two nonempty, disjoint, compact (hence closed)
   subsets of the T2 one-point compactification `Sphere`, contradicting the
   connectedness of `coreImage tube` (continuous image of the real line via the
   exponential map onto `Circle`). This rules out all 2-component torus links (for
   which the reduced colored Jones polynomial vanishes at `bracketRoot`).

2. Gromov Degree Self-Map Vanishing Theorem
   (`simplicialVolume_eq_zero_of_exists_degree_self_map`):
   Any boundary-preserving continuous self-map `f : X ⟶ X` of a pair `(X, B)`
   inducing multiplication by `d` with `2 ≤ |d|` on the relative 3-chain `z`
   forces `simplicialVolume B z = 0`. The proof establishes functoriality of
   `chainPushforward` with `chainBoundary`, preservation of `SupportedIn B`,
   compatibility with `ℤ → ℝ` realification, l1-norm contraction
   `‖f_* w‖₁ ≤ ‖w‖₁`, and the inequality `|d| * simplicialVolume B z ≤ simplicialVolume B z`.

Combined with the 1-strand quantum side from `wp-volume-conjecture.R1`, this
eliminates `simplicialVolume` and `regularIdealTetrahedronVolume` completely and
splits the remaining proof into two orthogonal hypotheses:
- `H1` (pure 3-manifold topology): every 1-strand unknot exterior and every odd
  2-strand `(2, q)` torus knot exterior has a boundary-preserving continuous
  self-map of homological degree `d` with `2 ≤ |d|` (realized by self-coverings
  along the `S^1`-fibers of the solid torus / Seifert fibered space).
- `H2` (pure quantum algebra, Kashaev-Tirkkonen 2000): every odd 2-strand braid
  has reduced colored Jones polynomials `J n` with `jonesGrowth (J n) (n + 2) → 1`.
-/

namespace OMA.R_wp_volume_conjecture_R1_H1_R1

open CategoryTheory Filter Set OMA.S_wp_volume_conjecture
open scoped BigOperators Topology

/-! Part 1: Topological parity of 2-strand braids -/

private noncomputable def braidPoint (word : Word) (k : Fin (word.length + 1))
    (j : ℕ) (t : ℝ) : Sphere :=
  let u := strandStep word[k.val]? j t
  let angle := 2 * Real.pi * ((k.val : ℝ) + t) / (word.length + 1 : ℕ)
  let p : Space := WithLp.toLp 2
    ![(u.1 + 1) * Real.cos angle, (u.1 + 1) * Real.sin angle, u.2]
  (p : Sphere)

private lemma continuous_braidPoint (word : Word) (k : Fin (word.length + 1)) (j : ℕ) :
    Continuous (fun t : ℝ => braidPoint word k j t) := by
  have hu1 : Continuous (fun t : ℝ => (strandStep word[k.val]? j t).1) := by
    cases h : word[k.val]? with
    | none =>
      simpa [strandStep, h] using (continuous_const : Continuous (fun _ : ℝ => (j : ℝ)))
    | some m =>
      rcases m with ⟨i, pos⟩
      dsimp [strandStep]
      split_ifs <;> fun_prop
  have hu2 : Continuous (fun t : ℝ => (strandStep word[k.val]? j t).2) := by
    cases h : word[k.val]? with
    | none =>
      simpa [strandStep, h] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    | some m =>
      rcases m with ⟨i, pos⟩
      dsimp [strandStep]
      split_ifs <;> fun_prop
  have hang : Continuous (fun t : ℝ =>
      2 * Real.pi * ((k.val : ℝ) + t) / (word.length + 1 : ℕ)) := by
    fun_prop
  have hvec : Continuous (fun t : ℝ =>
      ![((strandStep word[k.val]? j t).1 + 1) *
          Real.cos (2 * Real.pi * ((k.val : ℝ) + t) / (word.length + 1 : ℕ)),
        ((strandStep word[k.val]? j t).1 + 1) *
          Real.sin (2 * Real.pi * ((k.val : ℝ) + t) / (word.length + 1 : ℕ)),
        (strandStep word[k.val]? j t).2]) := by
    refine continuous_pi fun idx => ?_
    fin_cases idx
    · exact (hu1.add continuous_const).mul (Real.continuous_cos.comp hang)
    · exact (hu1.add continuous_const).mul (Real.continuous_sin.comp hang)
    · exact hu2
  have hspace : Continuous (fun t : ℝ =>
      (WithLp.toLp 2
        ![((strandStep word[k.val]? j t).1 + 1) *
            Real.cos (2 * Real.pi * ((k.val : ℝ) + t) / (word.length + 1 : ℕ)),
          ((strandStep word[k.val]? j t).1 + 1) *
            Real.sin (2 * Real.pi * ((k.val : ℝ) + t) / (word.length + 1 : ℕ)),
          (strandStep word[k.val]? j t).2] : Space)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hvec
  exact OnePoint.continuous_coe.comp hspace

private lemma cos_sin_eq_iff_on_Icc {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Icc 0 (2 * Real.pi)) (h2 : θ₂ ∈ Icc 0 (2 * Real.pi))
    (hc : Real.cos θ₁ = Real.cos θ₂) (hs : Real.sin θ₁ = Real.sin θ₂) :
    θ₁ = θ₂ ∨ (θ₁ = 0 ∧ θ₂ = 2 * Real.pi) ∨ (θ₁ = 2 * Real.pi ∧ θ₂ = 0) := by
  have hcos : Real.cos (θ₁ - θ₂) = 1 := by
    rw [Real.cos_sub, hc, hs]
    nlinarith [Real.cos_sq_add_sin_sq θ₂]
  have hsin : Real.sin (θ₁ - θ₂) = 0 := by
    rw [Real.sin_sub, hc, hs]
    ring
  have hexp : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    simp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hk_real : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by
    have hk' : (((θ₁ - θ₂ : ℝ) : ℂ)) * Complex.I =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      simpa [mul_assoc] using hk
    exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hk')
  have hpi : 0 < 2 * Real.pi := by positivity
  have hle1 : (k : ℝ) ≤ 1 := by
    have hdiff : θ₁ - θ₂ ≤ 2 * Real.pi := by linarith [h1.2, h2.1]
    nlinarith
  have hge1 : (-1 : ℝ) ≤ (k : ℝ) := by
    have hdiff : -(2 * Real.pi) ≤ θ₁ - θ₂ := by linarith [h1.1, h2.2]
    nlinarith
  have hk_int : k = -1 ∨ k = 0 ∨ k = 1 := by
    have h1' : k ≤ 1 := by exact_mod_cast hle1
    have h2' : -1 ≤ k := by exact_mod_cast hge1
    omega
  rcases hk_int with rfl | rfl | rfl
  · right; left
    push_cast at hk_real
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · left
    push_cast at hk_real
    linarith
  · right; right
    push_cast at hk_real
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma strandStep_fst_ge_zero {move : Option (ℕ × Bool)}
    (hm : ∀ c, move = some c → c.1 = 0) {j : ℕ} (hj : j < 2) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ (strandStep move j t).1 := by
  cases move with
  | none =>
    simp only [strandStep]
    positivity
  | some c =>
    have hc0 : c.1 = 0 := hm c rfl
    rcases c with ⟨i, pos⟩
    dsimp only at hc0
    subst hc0
    interval_cases j <;> simp [strandStep] <;> linarith [ht.1, ht.2]

private lemma strandStep_fst_zero {move : Option (ℕ × Bool)}
    (hm : ∀ c, move = some c → c.1 = 0) {j : ℕ} (hj : j < 2) :
    (strandStep move j 0).1 = (j : ℝ) := by
  cases move with
  | none => simp [strandStep]
  | some c =>
    have hc0 : c.1 = 0 := hm c rfl
    rcases c with ⟨i, pos⟩
    dsimp only at hc0
    subst hc0
    interval_cases j <;> simp [strandStep]

private lemma strandStep_fst_one_some {pos : Bool} {j : ℕ} (hj : j < 2) :
    (strandStep (some (0, pos)) j 1).1 = ((1 - j : ℕ) : ℝ) := by
  interval_cases j <;> simp [strandStep]

private lemma braidPoint_ne_of_even_parity {word : Word}
    (heven : word.length % 2 = 0)
    (hcross0 : ∀ k : Fin (word.length + 1), ∀ c, word[k.val]? = some c → c.1 = 0)
    {k₁ k₂ : Fin (word.length + 1)} {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 1) (ht₂ : t₂ ∈ Icc 0 1) :
    braidPoint word k₁ ((0 + k₁.val) % 2) t₁ ≠
      braidPoint word k₂ ((1 + k₂.val) % 2) t₂ := by
  intro hpt
  let j₁ := (0 + k₁.val) % 2
  let j₂ := (1 + k₂.val) % 2
  let u₁ := strandStep word[k₁.val]? j₁ t₁
  let u₂ := strandStep word[k₂.val]? j₂ t₂
  let θ₁ := 2 * Real.pi * ((k₁.val : ℝ) + t₁) / (word.length + 1 : ℕ)
  let θ₂ := 2 * Real.pi * ((k₂.val : ℝ) + t₂) / (word.length + 1 : ℕ)
  have hvec : (WithLp.toLp 2 ![(u₁.1 + 1) * Real.cos θ₁, (u₁.1 + 1) * Real.sin θ₁, u₁.2] : Space) =
      WithLp.toLp 2 ![(u₂.1 + 1) * Real.cos θ₂, (u₂.1 + 1) * Real.sin θ₂, u₂.2] :=
    OnePoint.coe_eq_coe.mp hpt
  have h0 : (u₁.1 + 1) * Real.cos θ₁ = (u₂.1 + 1) * Real.cos θ₂ := by
    simpa using congrArg (fun v : Space => v 0) hvec
  have h1 : (u₁.1 + 1) * Real.sin θ₁ = (u₂.1 + 1) * Real.sin θ₂ := by
    simpa using congrArg (fun v : Space => v 1) hvec
  have h2 : u₁.2 = u₂.2 := by
    simpa using congrArg (fun v : Space => v 2) hvec
  have hu1_pos : 0 < u₁.1 + 1 := by
    have := strandStep_fst_ge_zero (hcross0 k₁) (by omega : j₁ < 2) ht₁
    linarith
  have hu2_pos : 0 < u₂.1 + 1 := by
    have := strandStep_fst_ge_zero (hcross0 k₂) (by omega : j₂ < 2) ht₂
    linarith
  have hsq : (u₁.1 + 1) ^ 2 = (u₂.1 + 1) ^ 2 := by
    calc (u₁.1 + 1) ^ 2
        = ((u₁.1 + 1) * Real.cos θ₁) ^ 2 + ((u₁.1 + 1) * Real.sin θ₁) ^ 2 := by
            nlinarith [Real.cos_sq_add_sin_sq θ₁]
      _ = ((u₂.1 + 1) * Real.cos θ₂) ^ 2 + ((u₂.1 + 1) * Real.sin θ₂) ^ 2 := by
            rw [h0, h1]
      _ = (u₂.1 + 1) ^ 2 := by
            nlinarith [Real.cos_sq_add_sin_sq θ₂]
  have hu_eq : u₁.1 = u₂.1 := by nlinarith
  have hcos_eq : Real.cos θ₁ = Real.cos θ₂ := by
    rw [hu_eq] at h0
    exact mul_left_cancel₀ hu2_pos.ne' h0
  have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := by
    rw [hu_eq] at h1
    exact mul_left_cancel₀ hu2_pos.ne' h1
  have hLpos : (0 : ℝ) < (word.length + 1 : ℕ) := by positivity
  have h2pi_ne : (2 * Real.pi) ≠ 0 := by positivity
  have hθ₁ : θ₁ ∈ Icc 0 (2 * Real.pi) := by
    have hk1le : (k₁.val : ℝ) + t₁ ≤ (word.length + 1 : ℕ) := by
      have hk1 : (k₁.val : ℝ) ≤ word.length := by exact_mod_cast Nat.lt_succ_iff.mp k₁.isLt
      push_cast; linarith [ht₁.2]
    have hk1ge : 0 ≤ (k₁.val : ℝ) + t₁ := by linarith [Nat.cast_nonneg (α := ℝ) k₁.val, ht₁.1]
    constructor
    · dsimp [θ₁]; positivity
    · dsimp [θ₁]
      rw [div_le_iff₀ hLpos]
      nlinarith [Real.pi_pos]
  have hθ₂ : θ₂ ∈ Icc 0 (2 * Real.pi) := by
    have hk2le : (k₂.val : ℝ) + t₂ ≤ (word.length + 1 : ℕ) := by
      have hk2 : (k₂.val : ℝ) ≤ word.length := by exact_mod_cast Nat.lt_succ_iff.mp k₂.isLt
      push_cast; linarith [ht₂.2]
    have hk2ge : 0 ≤ (k₂.val : ℝ) + t₂ := by linarith [Nat.cast_nonneg (α := ℝ) k₂.val, ht₂.1]
    constructor
    · dsimp [θ₂]; positivity
    · dsimp [θ₂]
      rw [div_le_iff₀ hLpos]
      nlinarith [Real.pi_pos]
  rcases cos_sin_eq_iff_on_Icc hθ₁ hθ₂ hcos_eq hsin_eq with hθ | ⟨hθ10, hθ2p⟩ | ⟨hθ1p, hθ20⟩
  · have hkt : (k₁.val : ℝ) + t₁ = (k₂.val : ℝ) + t₂ := by
      dsimp [θ₁, θ₂] at hθ
      have h1' := (div_eq_div_iff hLpos.ne' hLpos.ne').mp hθ
      exact mul_left_cancel₀ h2pi_ne (mul_right_cancel₀ hLpos.ne' h1')
    by_cases hk : k₁.val = k₂.val
    · have ht : t₁ = t₂ := by
        have hkR : (k₁.val : ℝ) = (k₂.val : ℝ) := by exact_mod_cast hk
        linarith only [hkt, hkR]
      have hjne : j₁ ≠ j₂ := by omega
      cases hm : word[k₁.val]? with
      | none =>
        have hu1' : u₁.1 = (j₁ : ℝ) := by simp [u₁, hm, strandStep]
        have hu2' : u₂.1 = (j₂ : ℝ) := by simp [u₂, ← hk, hm, strandStep]
        have : (j₁ : ℝ) = (j₂ : ℝ) := by linarith only [hu_eq, hu1', hu2']
        exact hjne (by exact_mod_cast this)
      | some c =>
        have hc0 : c.1 = 0 := hcross0 k₁ c hm
        rcases c with ⟨i, pos⟩
        dsimp only at hc0; subst hc0
        have hm2 : word[k₂.val]? = some (0, pos) := by rw [← hk]; exact hm
        have h12 : (j₁ = 0 ∧ j₂ = 1) ∨ (j₁ = 1 ∧ j₂ = 0) := by omega
        rcases h12 with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
        · have hu1_1 : u₁.1 = t₁ := by simp [u₁, hm, hj1, strandStep]
          have hu2_1 : u₂.1 = 1 - t₁ := by simp [u₂, hm2, hj2, ht, strandStep]
          have ht_half : t₁ = 1 / 2 := by linarith only [hu_eq, hu1_1, hu2_1]
          have hu1_2 : u₁.2 = (if pos then 1 else -1) * Real.sin (Real.pi * t₁) := by
            simp [u₁, hm, hj1, strandStep]
          have hu2_2 : u₂.2 = -((if pos then 1 else -1) * Real.sin (Real.pi * t₁)) := by
            simp [u₂, hm2, hj2, ht, strandStep]
          have hsin : Real.sin (Real.pi * t₁) = 1 := by
            rw [ht_half, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
          rw [hu1_2, hu2_2, hsin, mul_one] at h2
          cases pos <;> norm_num at h2
        · have hu1_1 : u₁.1 = 1 - t₁ := by simp [u₁, hm, hj1, strandStep]
          have hu2_1 : u₂.1 = t₁ := by simp [u₂, hm2, hj2, ht, strandStep]
          have ht_half : t₁ = 1 / 2 := by linarith only [hu_eq, hu1_1, hu2_1]
          have hu1_2 : u₁.2 = -((if pos then 1 else -1) * Real.sin (Real.pi * t₁)) := by
            simp [u₁, hm, hj1, strandStep]
          have hu2_2 : u₂.2 = (if pos then 1 else -1) * Real.sin (Real.pi * t₁) := by
            simp [u₂, hm2, hj2, ht, strandStep]
          have hsin : Real.sin (Real.pi * t₁) = 1 := by
            rw [ht_half, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
          rw [hu1_2, hu2_2, hsin, mul_one] at h2
          cases pos <;> norm_num at h2
    · rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
      · have hk1_lt : k₁.val < word.length := by omega
        have hkdiff : k₂.val = k₁.val + 1 := by
          have hle : (k₂.val : ℝ) ≤ (k₁.val : ℝ) + 1 := by linarith only [hkt, ht₁.2, ht₂.1]
          have hleN : k₂.val ≤ k₁.val + 1 := by exact_mod_cast hle
          omega
        have hkR : (k₂.val : ℝ) = (k₁.val : ℝ) + 1 := by exact_mod_cast hkdiff
        have ht1_eq : t₁ = 1 := by linarith only [hkt, hkR, ht₁.2, ht₂.1]
        have ht2_eq : t₂ = 0 := by linarith only [hkt, hkR, ht₁.2, ht₂.1]
        have hm1 : word[k₁.val]? = some (word[k₁.val]) := List.getElem?_eq_getElem hk1_lt
        have hc0 : (word[k₁.val]).1 = 0 := hcross0 k₁ _ hm1
        have hu1_1 : u₁.1 = ((1 - j₁ : ℕ) : ℝ) := by
          dsimp only [u₁]
          rw [hm1, ht1_eq]
          have : word[k₁.val] = (0, (word[k₁.val]).2) := Prod.ext hc0 rfl
          rw [this]
          exact strandStep_fst_one_some (by omega)
        have hu2_1 : u₂.1 = (j₂ : ℝ) := by
          dsimp only [u₂]
          rw [ht2_eq]
          exact strandStep_fst_zero (hcross0 k₂) (by omega)
        have hneq : 1 - j₁ ≠ j₂ := by omega
        have : ((1 - j₁ : ℕ) : ℝ) = (j₂ : ℝ) := by linarith only [hu_eq, hu1_1, hu2_1]
        exact hneq (by exact_mod_cast this)
      · have hk2_lt : k₂.val < word.length := by omega
        have hkdiff : k₁.val = k₂.val + 1 := by
          have hle : (k₁.val : ℝ) ≤ (k₂.val : ℝ) + 1 := by linarith only [hkt, ht₂.2, ht₁.1]
          have hleN : k₁.val ≤ k₂.val + 1 := by exact_mod_cast hle
          omega
        have hkR : (k₁.val : ℝ) = (k₂.val : ℝ) + 1 := by exact_mod_cast hkdiff
        have ht2_eq : t₂ = 1 := by linarith only [hkt, hkR, ht₂.2, ht₁.1]
        have ht1_eq : t₁ = 0 := by linarith only [hkt, hkR, ht₂.2, ht₁.1]
        have hm2 : word[k₂.val]? = some (word[k₂.val]) := List.getElem?_eq_getElem hk2_lt
        have hc0 : (word[k₂.val]).1 = 0 := hcross0 k₂ _ hm2
        have hu2_1 : u₂.1 = ((1 - j₂ : ℕ) : ℝ) := by
          dsimp only [u₂]
          rw [hm2, ht2_eq]
          have : word[k₂.val] = (0, (word[k₂.val]).2) := Prod.ext hc0 rfl
          rw [this]
          exact strandStep_fst_one_some (by omega)
        have hu1_1 : u₁.1 = (j₁ : ℝ) := by
          dsimp only [u₁]
          rw [ht1_eq]
          exact strandStep_fst_zero (hcross0 k₁) (by omega)
        have hneq : j₁ ≠ 1 - j₂ := by omega
        have : (j₁ : ℝ) = ((1 - j₂ : ℕ) : ℝ) := by linarith only [hu_eq, hu1_1, hu2_1]
        exact hneq (by exact_mod_cast this)
  · have hkt1 : (k₁.val : ℝ) + t₁ = 0 := by
      dsimp [θ₁] at hθ10
      have h1' := (div_eq_zero_iff.mp hθ10).resolve_right hLpos.ne'
      exact (mul_eq_zero.mp h1').resolve_left h2pi_ne
    have hk10 : k₁.val = 0 := by
      have hnon : (0 : ℝ) ≤ (k₁.val : ℝ) := Nat.cast_nonneg _
      have : (k₁.val : ℝ) = 0 := by linarith only [hkt1, hnon, ht₁.1]
      exact_mod_cast this
    have ht10 : t₁ = 0 := by
      have : (k₁.val : ℝ) = 0 := by exact_mod_cast hk10
      linarith only [hkt1, this]
    have hkt2 : (k₂.val : ℝ) + t₂ = (word.length + 1 : ℕ) := by
      dsimp [θ₂] at hθ2p
      have h1' := (div_eq_iff hLpos.ne').mp hθ2p
      exact mul_left_cancel₀ h2pi_ne h1'
    have hk2L : k₂.val = word.length := by
      have hge : (word.length : ℝ) ≤ (k₂.val : ℝ) := by
        push_cast at hkt2; linarith only [hkt2, ht₂.2]
      have hgeN : word.length ≤ k₂.val := by exact_mod_cast hge
      omega
    have hm2 : word[k₂.val]? = none := List.getElem?_eq_none (by omega)
    have hu1_1 : u₁.1 = 0 := by
      dsimp only [u₁]
      rw [ht10, strandStep_fst_zero (hcross0 k₁) (by omega)]
      simp [j₁, hk10]
    have hu2_1 : u₂.1 = 1 := by
      have hj2 : j₂ = 1 := by omega
      simp [u₂, hm2, hj2, strandStep]
    linarith only [hu_eq, hu1_1, hu2_1]
  · have hkt2 : (k₂.val : ℝ) + t₂ = 0 := by
      dsimp [θ₂] at hθ20
      have h1' := (div_eq_zero_iff.mp hθ20).resolve_right hLpos.ne'
      exact (mul_eq_zero.mp h1').resolve_left h2pi_ne
    have hk20 : k₂.val = 0 := by
      have hnon : (0 : ℝ) ≤ (k₂.val : ℝ) := Nat.cast_nonneg _
      have : (k₂.val : ℝ) = 0 := by linarith only [hkt2, hnon, ht₂.1]
      exact_mod_cast this
    have ht20 : t₂ = 0 := by
      have : (k₂.val : ℝ) = 0 := by exact_mod_cast hk20
      linarith only [hkt2, this]
    have hkt1 : (k₁.val : ℝ) + t₁ = (word.length + 1 : ℕ) := by
      dsimp [θ₁] at hθ1p
      have h1' := (div_eq_iff hLpos.ne').mp hθ1p
      exact mul_left_cancel₀ h2pi_ne h1'
    have hk1L : k₁.val = word.length := by
      have hge : (word.length : ℝ) ≤ (k₁.val : ℝ) := by
        push_cast at hkt1; linarith only [hkt1, ht₁.2]
      have hgeN : word.length ≤ k₁.val := by exact_mod_cast hge
      omega
    have hm1 : word[k₁.val]? = none := List.getElem?_eq_none (by omega)
    have hu2_1 : u₂.1 = 1 := by
      dsimp only [u₂]
      rw [ht20, strandStep_fst_zero (hcross0 k₂) (by omega)]
      simp [j₂, hk20]
    have hu1_1 : u₁.1 = 0 := by
      have hj1 : j₁ = 0 := by omega
      simp [u₁, hm1, hj1, strandStep]
    linarith only [hu_eq, hu1_1, hu2_1]

private lemma word_length_odd_of_strands_two {word : Word}
    (hcross : ∀ crossing ∈ word, crossing.1 + 1 < 2)
    {tube : TubeDomain → Sphere} (hopen : Topology.IsOpenEmbedding tube)
    (hcore : coreImage tube = braidClosure 2 word) :
    Odd word.length := by
  by_contra hnotodd
  have heven : word.length % 2 = 0 := by
    rw [Nat.odd_iff] at hnotodd
    omega
  have hcross0 : ∀ k : Fin (word.length + 1), ∀ c, word[k.val]? = some c → c.1 = 0 := by
    intro k c hc
    have hmem : c ∈ word := List.mem_of_getElem? hc
    have hlt := hcross c hmem
    omega
  let comp (b : Fin 2) : Set Sphere :=
    ⋃ k : Fin (word.length + 1),
      (fun t : ℝ => braidPoint word k ((b.val + k.val) % 2) t) '' Icc 0 1
  have hclosed : ∀ b : Fin 2, IsClosed (comp b) := by
    intro b
    refine (isCompact_iUnion fun k => ?_).isClosed
    exact isCompact_Icc.image (continuous_braidPoint word k ((b.val + k.val) % 2))
  have hunion : braidClosure 2 word = comp 0 ∪ comp 1 := by
    ext x
    constructor
    · rintro ⟨k, j, t, ht, rfl⟩
      by_cases hpar : (j.val + k.val) % 2 = 0
      · left
        refine mem_iUnion.mpr ⟨k, t, ht, ?_⟩
        have hj : (0 + k.val) % 2 = j.val := by omega
        change braidPoint word k ((0 + k.val) % 2) t = braidPoint word k j.val t
        rw [hj]
      · right
        refine mem_iUnion.mpr ⟨k, t, ht, ?_⟩
        have hj : (1 + k.val) % 2 = j.val := by omega
        change braidPoint word k ((1 + k.val) % 2) t = braidPoint word k j.val t
        rw [hj]
    · rintro (hx | hx)
      · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hx
        exact ⟨k, ⟨(0 + k.val) % 2, by omega⟩, t, ht, rfl⟩
      · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hx
        exact ⟨k, ⟨(1 + k.val) % 2, by omega⟩, t, ht, rfl⟩
  have hne0 : (braidClosure 2 word ∩ comp 0).Nonempty := by
    refine ⟨braidPoint word ⟨0, Nat.succ_pos _⟩ 0 0, ?_, ?_⟩
    · exact ⟨⟨0, Nat.succ_pos _⟩, ⟨0, by omega⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact mem_iUnion.mpr ⟨⟨0, Nat.succ_pos _⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hne1 : (braidClosure 2 word ∩ comp 1).Nonempty := by
    refine ⟨braidPoint word ⟨0, Nat.succ_pos _⟩ 1 0, ?_, ?_⟩
    · exact ⟨⟨0, Nat.succ_pos _⟩, ⟨1, by omega⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact mem_iUnion.mpr ⟨⟨0, Nat.succ_pos _⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hdisj : Disjoint (comp 0) (comp 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    obtain ⟨k₁, t₁, ht₁, hEq₁⟩ := mem_iUnion.mp hx0
    obtain ⟨k₂, t₂, ht₂, hEq₂⟩ := mem_iUnion.mp hx1
    exact braidPoint_ne_of_even_parity heven hcross0 ht₁ ht₂ (hEq₁.trans hEq₂.symm)
  have hconn : IsConnected (braidClosure 2 word) := by
    rw [← hcore]
    let φ : ℝ → Sphere := fun t =>
      tube (⟨Complex.exp ((t : ℂ) * Complex.I),
        mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I t)⟩, ⟨0, by simp⟩)
    have hφ_cont : Continuous φ := by
      refine hopen.continuous.comp (Continuous.prodMk ?_ continuous_const)
      exact Continuous.subtype_mk
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)) _
    have hφ_range : range φ = coreImage tube := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨⟨Complex.exp ((t : ℂ) * Complex.I),
          mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I t)⟩, rfl⟩
      · rintro ⟨z, rfl⟩
        refine ⟨Complex.arg (z : ℂ), ?_⟩
        dsimp only [φ]
        congr 1
        ext
        · have hz1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
          have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
          rw [hz1, Complex.ofReal_one, one_mul] at h
          exact h
        · rfl
    rw [← hφ_range]
    exact isConnected_range hφ_cont
  have hsubUV : braidClosure 2 word ⊆ (comp 1)ᶜ ∪ (comp 0)ᶜ := by
    rw [hunion]
    intro y hy
    rcases hy with hy0 | hy1
    · exact Or.inl (Set.disjoint_left.mp hdisj hy0)
    · exact Or.inr (Set.disjoint_right.mp hdisj hy1)
  have hneU : (braidClosure 2 word ∩ (comp 1)ᶜ).Nonempty := by
    obtain ⟨y, hyB, hy0⟩ := hne0
    exact ⟨y, hyB, Set.disjoint_left.mp hdisj hy0⟩
  have hneV : (braidClosure 2 word ∩ (comp 0)ᶜ).Nonempty := by
    obtain ⟨y, hyB, hy1⟩ := hne1
    exact ⟨y, hyB, Set.disjoint_right.mp hdisj hy1⟩
  obtain ⟨y, hyB, hy1, hy0⟩ :=
    hconn.isPreconnected (comp 1)ᶜ (comp 0)ᶜ (hclosed 1).isOpen_compl (hclosed 0).isOpen_compl
      hsubUV hneU hneV
  rw [hunion] at hyB
  rcases hyB with h0 | h1
  · exact hy0 h0
  · exact hy1 h1

/-! Part 2: Gromov degree-|d|>=2 self-map vanishing theorem for simplicialVolume -/

private noncomputable def chainPushforward {R : Type} [CommRing R] {X : TopCat} {n : ℕ}
    (f : X ⟶ X) (w : SingularChains R X n) : SingularChains R X n :=
  w.mapDomain (fun σ => σ ≫ f)

private lemma chainBoundary_add {R : Type} [CommRing R] {X : TopCat} {n : ℕ}
    (u v : SingularChains R X (n + 1)) :
    chainBoundary (u + v) = chainBoundary u + chainBoundary v := by
  unfold chainBoundary
  refine Finsupp.sum_add_index' (fun σ => by simp) (fun σ a b => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Finsupp.single_add]

private lemma chainPushforward_boundary {R : Type} [CommRing R] {X : TopCat} {n : ℕ}
    (f : X ⟶ X) (w : SingularChains R X (n + 1)) :
    chainPushforward f (chainBoundary w) = chainBoundary (chainPushforward f w) := by
  classical
  induction w using Finsupp.induction_linear with
  | zero =>
    simp [chainPushforward, chainBoundary]
  | add w₁ w₂ ih₁ ih₂ =>
    simp only [chainPushforward] at ih₁ ih₂ ⊢
    rw [chainBoundary_add, Finsupp.mapDomain_add, ih₁, ih₂, ← chainBoundary_add,
      Finsupp.mapDomain_add]
  | single σ a =>
    simp only [chainPushforward, Finsupp.mapDomain_single, chainBoundary, Finsupp.sum_single_index,
      mul_zero, Finsupp.single_zero, Finset.sum_const_zero]
    rw [Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.mapDomain_single, Category.assoc]

private lemma supportedIn_chainPushforward {R : Type} [CommRing R] {X : TopCat} {B : Set X} {n : ℕ}
    {f : X ⟶ X} (hfB : ∀ x ∈ B, f x ∈ B) {c : SingularChains R X n} (hc : SupportedIn B c) :
    SupportedIn B (chainPushforward f c) := by
  classical
  intro τ hτ
  have hmem : τ ∈ (chainPushforward f c).support := Finsupp.mem_support_iff.mpr hτ
  have hsub := Finsupp.mapDomain_support (f := fun σ : Simplex n ⟶ X => σ ≫ f) (s := c) hmem
  obtain ⟨σ, hσsupp, rfl⟩ := Finset.mem_image.mp hsub
  have hσB : range σ ⊆ B := hc σ (Finsupp.mem_support_iff.mp hσsupp)
  rintro _ ⟨t, rfl⟩
  exact hfB (σ t) (hσB ⟨t, rfl⟩)

private lemma relativeHomologous_chainPushforward {R : Type} [CommRing R] {X : TopCat} {B : Set X}
    {f : X ⟶ X} (hfB : ∀ x ∈ B, f x ∈ B) {w₁ w₂ : SingularChains R X 3}
    (h : RelativeHomologous B w₁ w₂) :
    RelativeHomologous B (chainPushforward f w₁) (chainPushforward f w₂) := by
  obtain ⟨b, c, hcB, heq⟩ := h
  refine ⟨chainPushforward f b, chainPushforward f c, supportedIn_chainPushforward hfB hcB, ?_⟩
  have hsub : chainPushforward f (w₁ - w₂) = chainPushforward f w₁ - chainPushforward f w₂ := by
    apply eq_sub_of_add_eq
    simp only [chainPushforward, ← Finsupp.mapDomain_add, sub_add_cancel]
  rw [← hsub, heq, chainPushforward, Finsupp.mapDomain_add, ← chainPushforward, ← chainPushforward,
    chainPushforward_boundary]

private lemma mapRange_intCast_add {α : Type*} (u v : α →₀ ℤ) :
    (u + v).mapRange (fun a : ℤ => (a : ℝ)) (by simp) =
      u.mapRange (fun a : ℤ => (a : ℝ)) (by simp) +
      v.mapRange (fun a : ℤ => (a : ℝ)) (by simp) := by
  ext σ; simp

private lemma chainBoundary_mapRange_intCast {X : TopCat} {n : ℕ}
    (w : SingularChains ℤ X (n + 1)) :
    (chainBoundary w).mapRange (fun a : ℤ => (a : ℝ)) (by simp) =
      chainBoundary (w.mapRange (fun a : ℤ => (a : ℝ)) (by simp)) := by
  classical
  induction w using Finsupp.induction_linear with
  | zero =>
    simp [chainBoundary]
  | add w₁ w₂ ih₁ ih₂ =>
    rw [chainBoundary_add, mapRange_intCast_add, ih₁, ih₂, ← chainBoundary_add,
      ← mapRange_intCast_add]
  | single σ a =>
    simp only [chainBoundary, Finsupp.sum_single_index, mul_zero, Finsupp.single_zero,
      Finset.sum_const_zero, Finsupp.mapRange_single]
    ext τ
    simp only [Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Int.cast_sum,
      Finsupp.single_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

private lemma mapRange_chainPushforward_intCast {X : TopCat} {n : ℕ} (f : X ⟶ X)
    (w : SingularChains ℤ X n) :
    (chainPushforward f w).mapRange (fun a : ℤ => (a : ℝ)) (by simp) =
      chainPushforward f (w.mapRange (fun a : ℤ => (a : ℝ)) (by simp)) := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp [chainPushforward]
  | add w₁ w₂ ih₁ ih₂ =>
    simp only [chainPushforward, Finsupp.mapDomain_add] at ih₁ ih₂ ⊢
    rw [mapRange_intCast_add, ih₁, ih₂, ← Finsupp.mapDomain_add, ← mapRange_intCast_add]
  | single σ a =>
    simp [chainPushforward, Finsupp.mapDomain_single, Finsupp.mapRange_single]

private lemma relativeHomologous_mapRange_intCast {X : TopCat} {B : Set X}
    {z₁ z₂ : SingularChains ℤ X 3} (h : RelativeHomologous B z₁ z₂) :
    RelativeHomologous B
      (z₁.mapRange (fun a : ℤ => (a : ℝ)) (by simp))
      (z₂.mapRange (fun a : ℤ => (a : ℝ)) (by simp)) := by
  obtain ⟨b, c, hcB, heq⟩ := h
  refine ⟨b.mapRange (fun a : ℤ => (a : ℝ)) (by simp),
    c.mapRange (fun a : ℤ => (a : ℝ)) (by simp), ?_, ?_⟩
  · intro σ hσ
    apply hcB σ
    intro hc0
    apply hσ
    simp [hc0]
  · have hsub : (z₁ - z₂).mapRange (fun a : ℤ => (a : ℝ)) (by simp) =
        z₁.mapRange (fun a : ℤ => (a : ℝ)) (by simp) -
        z₂.mapRange (fun a : ℤ => (a : ℝ)) (by simp) := by
      ext σ; simp
    rw [← hsub, heq, mapRange_intCast_add, chainBoundary_mapRange_intCast]

private lemma relativeHomologous_trans {R : Type} [CommRing R] {X : TopCat} {B : Set X}
    {w₁ w₂ w₃ : SingularChains R X 3}
    (h₁ : RelativeHomologous B w₁ w₂) (h₂ : RelativeHomologous B w₂ w₃) :
    RelativeHomologous B w₁ w₃ := by
  obtain ⟨b₁, c₁, hc₁, he₁⟩ := h₁
  obtain ⟨b₂, c₂, hc₂, he₂⟩ := h₂
  refine ⟨b₁ + b₂, c₁ + c₂, ?_, ?_⟩
  · intro σ hσ
    by_cases h1 : c₁ σ ≠ 0
    · exact hc₁ σ h1
    · push Not at h1
      have h2 : c₂ σ ≠ 0 := by
        intro h2'
        exact hσ (by simp [h1, h2'])
      exact hc₂ σ h2
  · rw [chainBoundary_add]
    calc w₁ - w₃ = (w₁ - w₂) + (w₂ - w₃) := by abel
      _ = (chainBoundary (n := 3) b₁ + c₁) + (chainBoundary (n := 3) b₂ + c₂) := by rw [he₁, he₂]
      _ = (chainBoundary (n := 3) b₁ + chainBoundary (n := 3) b₂) + (c₁ + c₂) := by abel

private lemma chainBoundary_smul {R : Type} [CommRing R] {X : TopCat} {n : ℕ}
    (r : R) (w : SingularChains R X (n + 1)) :
    chainBoundary (r • w) = r • chainBoundary w := by
  classical
  induction w using Finsupp.induction_linear with
  | zero =>
    simp [chainBoundary]
  | add w₁ w₂ ih₁ ih₂ =>
    rw [smul_add, chainBoundary_add, ih₁, ih₂, ← smul_add, ← chainBoundary_add]
  | single σ a =>
    simp only [Finsupp.smul_single, smul_eq_mul, chainBoundary, Finsupp.sum_single_index,
      mul_zero, Finsupp.single_zero, Finset.sum_const_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring

private lemma relativeHomologous_smul {R : Type} [CommRing R] {X : TopCat} {B : Set X}
    (r : R) {w₁ w₂ : SingularChains R X 3} (h : RelativeHomologous B w₁ w₂) :
    RelativeHomologous B (r • w₁) (r • w₂) := by
  obtain ⟨b, c, hcB, heq⟩ := h
  refine ⟨r • b, r • c, ?_, ?_⟩
  · intro σ hσ
    apply hcB σ
    intro hc0
    exact hσ (by simp [hc0])
  · rw [← smul_sub, heq, smul_add, chainBoundary_smul]

private lemma l1_add_le {α : Type*} (u v : α →₀ ℝ) :
    (u + v).sum (fun _ a => |a|) ≤ u.sum (fun _ a => |a|) + v.sum (fun _ a => |a|) := by
  classical
  let s := u.support ∪ v.support
  have hu : u.sum (fun _ a => |a|) = ∑ x ∈ s, |u x| :=
    Finset.sum_subset Finset.subset_union_left
      (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])
  have hv : v.sum (fun _ a => |a|) = ∑ x ∈ s, |v x| :=
    Finset.sum_subset Finset.subset_union_right
      (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])
  have huv : (u + v).sum (fun _ a => |a|) = ∑ x ∈ s, |u x + v x| := by
    refine Finset.sum_subset Finsupp.support_add fun x _ hx => ?_
    simp [Finsupp.notMem_support_iff.mp hx]
  rw [hu, hv, huv, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_add_le (u x) (v x)

private lemma l1_chainPushforward_le {X : TopCat} {n : ℕ} (f : X ⟶ X) (w : SingularChains ℝ X n) :
    (chainPushforward f w).sum (fun _ a => |a|) ≤ w.sum (fun _ a => |a|) := by
  classical
  induction w using Finsupp.induction with
  | zero => simp [chainPushforward]
  | @single_add σ a w hσ ha ih =>
    rw [chainPushforward, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← chainPushforward]
    have h1 := l1_add_le (Finsupp.single (σ ≫ f) a) (chainPushforward f w)
    have h2 : (Finsupp.single (σ ≫ f) a).sum (fun _ b => |b|) = |a| := by
      simp [Finsupp.sum_single_index]
    have hsupp : (Finsupp.single σ a + w).support = insert σ w.support := by
      ext τ
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
      by_cases h : τ = σ
      · subst h
        have hw0 : w τ = 0 := Finsupp.notMem_support_iff.mp hσ
        simp [hw0, ha]
      · simp [h]
    have h3 : (Finsupp.single σ a + w).sum (fun _ b => |b|) = |a| + w.sum (fun _ b => |b|) := by
      rw [Finsupp.sum, hsupp, Finset.sum_insert hσ]
      have hw0 : w σ = 0 := Finsupp.notMem_support_iff.mp hσ
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hw0, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have hne : τ ≠ σ := fun h => hσ (h ▸ hτ)
      simp [Ne.symm hne]
    linarith

private lemma l1_smul {α : Type*} (r : ℝ) (w : α →₀ ℝ) :
    (r • w).sum (fun _ a => |a|) = |r| * w.sum (fun _ a => |a|) := by
  classical
  have hsub : (r • w).support ⊆ w.support := Finsupp.support_smul
  have h1 : (r • w).sum (fun _ a => |a|) = ∑ x ∈ w.support, |(r • w) x| :=
    Finset.sum_subset hsub (fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx])
  rw [h1, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [abs_mul]

private lemma simplicialVolume_eq_zero_of_exists_degree_self_map {X : TopCat} {B : Set X}
    {z : SingularChains ℤ X 3} (hnonneg : 0 ≤ simplicialVolume B z)
    (f : X ⟶ X) (d : ℤ) (hd : 2 ≤ |d|)
    (hfB : ∀ x ∈ B, f x ∈ B)
    (hdeg : RelativeHomologous B (chainPushforward f z) (d • z)) :
    simplicialVolume B z = 0 := by
  let zReal : SingularChains ℝ X 3 := z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)
  let S : Set ℝ := {v | ∃ w : SingularChains ℝ X 3,
    RelativeHomologous B w zReal ∧ v = w.sum (fun _ a => |a|)}
  have hS_ne : S.Nonempty := by
    refine ⟨zReal.sum (fun _ a => |a|), zReal, ?_, rfl⟩
    refine ⟨0, 0, fun _ h => False.elim (h rfl), ?_⟩
    simp [chainBoundary]
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro v ⟨w, _, rfl⟩
    unfold Finsupp.sum
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd_abs : (2 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast hd
  have hd_ne : (d : ℝ) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hd_abs
    linarith
  have hdegR : RelativeHomologous B (chainPushforward f zReal) ((d : ℝ) • zReal) := by
    have h1 := relativeHomologous_mapRange_intCast hdeg
    rw [mapRange_chainPushforward_intCast] at h1
    have hdz : (d • z).mapRange (fun a : ℤ => (a : ℝ)) (by simp) = (d : ℝ) • zReal := by
      ext σ; simp [zReal]
    rwa [hdz] at h1
  have hle : |(d : ℝ)| * simplicialVolume B z ≤ simplicialVolume B z := by
    change |(d : ℝ)| * sInf S ≤ sInf S
    refine le_csInf hS_ne ?_
    rintro v ⟨w, hw, rfl⟩
    have hfw : RelativeHomologous B (chainPushforward f w) ((d : ℝ) • zReal) :=
      relativeHomologous_trans (relativeHomologous_chainPushforward hfB hw) hdegR
    have hscaled : RelativeHomologous B ((d : ℝ)⁻¹ • chainPushforward f w) zReal := by
      have h1 := relativeHomologous_smul (d : ℝ)⁻¹ hfw
      rwa [inv_smul_smul₀ hd_ne] at h1
    have hmem : ((d : ℝ)⁻¹ • chainPushforward f w).sum (fun _ a => |a|) ∈ S :=
      ⟨(d : ℝ)⁻¹ • chainPushforward f w, hscaled, rfl⟩
    have hinf : sInf S ≤ ((d : ℝ)⁻¹ • chainPushforward f w).sum (fun _ a => |a|) :=
      csInf_le hS_bdd hmem
    rw [l1_smul, abs_inv] at hinf
    have hcontr := l1_chainPushforward_le f w
    have hmul := mul_le_mul_of_nonneg_left hinf (abs_nonneg (d : ℝ))
    rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hd_ne), one_mul] at hmul
    exact hmul.trans hcontr
  nlinarith

/-! Part 3: Orthogonal hypotheses and main reduction theorem -/

def H1 : Prop :=
  ∀ (strands : ℕ) (word : Word),
    ((strands = 1 ∧ word = []) ∨
      (strands = 2 ∧ Odd word.length ∧ ∀ crossing ∈ word, crossing.1 = 0)) →
    ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
      coreImage tube = braidClosure strands word →
    ∀ z : SingularChains ℤ (TopCat.of (Exterior tube)) 3,
      IsFundamental (exteriorBoundary tube) z →
      ∃ (f : TopCat.of (Exterior tube) ⟶ TopCat.of (Exterior tube)) (d : ℤ),
        2 ≤ |d| ∧
        (∀ x ∈ exteriorBoundary tube, f x ∈ exteriorBoundary tube) ∧
        RelativeHomologous (exteriorBoundary tube)
          (z.mapDomain (fun σ => σ ≫ f)) (d • z)

def H2 : Prop :=
  ∀ (word : Word), Odd word.length → (∀ crossing ∈ word, crossing.1 = 0) →
    ∃ J : ℕ → Laurent,
      (∀ n, IsReducedJones 2 word (n + 2) (J n)) ∧
      Tendsto (fun n => jonesGrowth (J n) (n + 2)) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_wp_volume_conjecture_R1.H1 := by
  intro h1 h2 strands word hpos hle2 hcross hunknot tube hopen hcore z hfund hnonneg _ _
  have hcases : (strands = 1 ∧ word = []) ∨
      (strands = 2 ∧ Odd word.length ∧ ∀ crossing ∈ word, crossing.1 = 0) := by
    have h12 : strands = 1 ∨ strands = 2 := by omega
    rcases h12 with rfl | rfl
    · exact Or.inl ⟨rfl, (hunknot rfl).1⟩
    · refine Or.inr ⟨rfl, word_length_odd_of_strands_two hcross hopen hcore, fun c hc => ?_⟩
      have := hcross c hc
      omega
  obtain ⟨f, d, hd, hfB, hdeg⟩ := h1 strands word hcases tube hopen hcore z hfund
  have hsv0 : simplicialVolume (exteriorBoundary tube) z = 0 :=
    simplicialVolume_eq_zero_of_exists_degree_self_map hnonneg f d hd hfB hdeg
  have hexp : Real.exp (regularIdealTetrahedronVolume *
      simplicialVolume (exteriorBoundary tube) z / (2 * Real.pi)) = 1 := by
    rw [hsv0, mul_zero, zero_div, Real.exp_zero]
  rw [hexp]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, hodd, hcross0⟩
  · refine ⟨fun _ => 1, fun n => ((hunknot rfl).2 n).1, ?_⟩
    have hj : (fun n : ℕ => jonesGrowth 1 (n + 2)) = fun _ => (1 : ℝ) :=
      funext fun n => ((hunknot rfl).2 n).2
    rw [hj]
    exact tendsto_const_nhds
  · exact h2 word hodd hcross0

end OMA.R_wp_volume_conjecture_R1_H1_R1
