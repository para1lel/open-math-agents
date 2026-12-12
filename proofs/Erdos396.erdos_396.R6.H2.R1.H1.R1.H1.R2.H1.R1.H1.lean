import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2_H1_R1

/-!
An elementary lower bound for smooth numbers. Sum the identity
`log n = ∑ d ∣ n, Λ d` first over full intervals, then over smooth numbers.
Comparing the full intervals up to y and y^8 gives a reservoir of divisors
large enough to lower the exponent by one in each induction step.
-/

open Nat Finset ArithmeticFunction

namespace SmoothDensity

private lemma countLog {X : ℕ} {A : Finset ℕ} (h : A ⊆ Icc 1 X) :
    ∑ d ∈ Icc 1 X, ((A.filter (d ∣ ·)).card : ℝ) * Λ d = ∑ n ∈ A, Real.log n := by
  calc
    _ = ∑ d ∈ Icc 1 X, ∑ n ∈ A, if d ∣ n then Λ d else 0 := by
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (h hn)
      have he : (Icc 1 X).filter (· ∣ n) = n.divisors := by
        ext d
        rw [mem_filter, mem_Icc, mem_divisors]
        exact ⟨fun hc => ⟨hc.2, Nat.ne_of_gt hn₁⟩, fun hc =>
          ⟨⟨Nat.pos_of_dvd_of_pos hc.1 hn₁, (Nat.le_of_dvd hn₁ hc.1).trans hn₂⟩, hc.1⟩⟩
      rw [← sum_filter, he, vonMangoldt_sum]

private lemma fullLog (X : ℕ) :
    ∑ d ∈ Icc 1 X, ((X / d : ℕ) : ℝ) * Λ d = ∑ n ∈ Icc 1 X, Real.log n := by
  rw [← countLog (show Icc 1 X ⊆ Icc 1 X from fun _ h => h)]
  refine sum_congr rfl fun d hd => ?_
  have hd₁ : 0 < d := (mem_Icc.mp hd).1
  have he : (Icc 1 X).filter (d ∣ ·) = (Icc 1 (X / d)).image (· * d) := by
    ext n
    rw [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn₁, hn₂⟩, hdn⟩
      exact ⟨n / d, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₁ hdn) hd₁,
        Nat.div_le_div_right hn₂⟩, Nat.div_mul_cancel hdn⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
      exact ⟨⟨Nat.mul_pos ha₁ hd₁, (Nat.le_div_iff_mul_le hd₁).mp ha₂⟩, dvd_mul_left d a⟩
  rw [he, card_image_of_injective _ (fun _ _ h => Nat.mul_right_cancel hd₁ h), Nat.card_Icc,
    Nat.add_sub_cancel]

private noncomputable def weight (d : ℕ) : ℝ := Λ d / d

private lemma floorBound {d X : ℕ} (hd : 0 < d) (hx : d ≤ X) :
    (X : ℝ) * weight d ≤ 2 * ((X / d : ℕ) : ℝ) * Λ d := by
  have h : X ≤ 2 * (X / d) * d := by
    have h₁ := Nat.lt_div_mul_add (a := X) hd
    have h₂ := Nat.mul_le_mul_right d (show 1 ≤ X / d from Nat.div_pos hx hd)
    rw [mul_assoc]
    omega
  have hr : (X : ℝ) ≤ 2 * ((X / d : ℕ) : ℝ) * d := by exact_mod_cast h
  calc
    _ ≤ 2 * ((X / d : ℕ) : ℝ) * d * weight d :=
      mul_le_mul_of_nonneg_right hr (div_nonneg vonMangoldt_nonneg (by positivity))
    _ = _ := by rw [mul_assoc _ (d : ℝ), weight, mul_div_cancel₀ _ (by positivity)]

private lemma weightUpper {y : ℕ} (hy : 2 ≤ y) :
    ∑ d ∈ Icc 1 y, weight d ≤ 2 * Real.log y := by
  apply le_of_mul_le_mul_left _ (show 0 < (y : ℝ) by positivity)
  calc
    _ ≤ ∑ d ∈ Icc 1 y, 2 * ((y / d : ℕ) : ℝ) * Λ d := by
      rw [mul_sum]
      exact sum_le_sum fun d hd => floorBound (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    _ = 2 * ∑ n ∈ Icc 1 y, Real.log n := by
      rw [← fullLog, mul_sum]
      exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ ≤ 2 * ∑ _n ∈ Icc 1 y, Real.log y := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => ?_) (by norm_num)
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      exact Real.log_le_log (by positivity) (by exact_mod_cast hn₂)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_left_comm]

private lemma weightLower {y : ℕ} (hy : 2 ≤ y) :
    3 * Real.log y ≤ ∑ d ∈ Icc 1 (y^8), weight d := by
  have hh : 4 ≤ y^4 := (show 4 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hy 4)
  have hc : 3 * (y^8 : ℕ) ≤ 4 * (Icc (y^4) (y^8)).card := by
    have h := Nat.mul_le_mul_right (y^4) hh
    rw [← pow_add, show 4 + 4 = 8 by decide] at h
    rw [Nat.card_Icc]
    omega
  have hc' : 3 * (↑(y^8 : ℕ) : ℝ) ≤ 4 * ((Icc (y^4) (y^8)).card : ℝ) := by
    exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show 0 < (↑(y^8 : ℕ) : ℝ) by positivity)
  calc
    _ ≤ ∑ _n ∈ Icc (y^4) (y^8), Real.log ((y : ℝ)^4) := by
      rw [sum_const, nsmul_eq_mul, Real.log_pow]
      push_cast
      have h := mul_le_mul_of_nonneg_right hc' (Real.log_natCast_nonneg y)
      push_cast at h
      linarith only [h]
    _ ≤ ∑ n ∈ Icc (y^4) (y^8), Real.log n := by
      exact sum_le_sum fun n hn => Real.log_le_log (by positivity) (by exact_mod_cast (mem_Icc.mp hn).1)
    _ ≤ ∑ n ∈ Icc 1 (y^8), Real.log n :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl)
        (fun n _ _ => Real.log_natCast_nonneg n)
    _ ≤ _ := by
      rw [← fullLog, mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hpos : 0 < d := (mem_Icc.mp hd).1
      have h : ((↑(y^8 / d : ℕ) : ℝ) * d) ≤ ↑(y^8 : ℕ) := by
        exact_mod_cast Nat.div_mul_le_self (y^8) d
      calc
        _ = ((↑(y^8 / d : ℕ) : ℝ) * d) * weight d := by
          rw [mul_assoc, weight, mul_div_cancel₀ _ (by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_right h (div_nonneg vonMangoldt_nonneg (by positivity))

private def block (y : ℕ) := Icc 1 (y^8) \ Icc 1 y

private lemma blockWeight {y : ℕ} (hy : 2 ≤ y) :
    Real.log y ≤ ∑ d ∈ block y, weight d := by
  unfold block
  rw [sum_sdiff_eq_sub (Icc_subset_Icc le_rfl (Nat.le_self_pow (by decide : 8 ≠ 0) _))]
  linarith only [weightUpper hy, weightLower hy]

private def small (y X : ℕ) := (Icc 1 X).filter (· ∈ smoothNumbers (y^8+1))

private lemma smallAll {y X : ℕ} (h : X ≤ y^8) : (small y X).card = X := by
  have he : small y X = Icc 1 X := by
    apply filter_true_of_mem
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    exact mem_smoothNumbers_of_lt hn₁ (Nat.lt_succ_of_le (hn₂.trans h))
  rw [he, Nat.card_Icc, Nat.add_sub_cancel]

private lemma smallMul {y d : ℕ} (hd : 0 < d) (hdy : d ≤ y^8) (X : ℕ) :
    (small y (X / d)).card ≤ ((small y X).filter (d ∣ ·)).card := by
  rw [← card_image_of_injective _ (show Function.Injective (· * d) from
    fun _ _ h => Nat.mul_right_cancel hd h)]
  apply card_le_card
  intro n hn
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
  obtain ⟨hm₁, hm₂⟩ := mem_filter.mp hm
  obtain ⟨hm₃, hm₄⟩ := mem_Icc.mp hm₁
  apply mem_filter.mpr
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm₃ hd, (Nat.le_div_iff_mul_le hd).mp hm₄⟩,
    mul_mem_smoothNumbers hm₂ (mem_smoothNumbers_of_lt hd (Nat.lt_succ_of_le hdy))⟩,
    dvd_mul_left d m⟩

/-- Each large smooth divisor lowers the remaining exponent by one. Weighting by
Λ permits counting different divisors of the same product without a loss in y. -/
private lemma raiseHeight {k X y : ℕ} (hy : 2 ≤ y) (hx : y^8 < X) (hk : X ≤ y^(k+1))
    {C : ℝ} (hc : 1 ≤ C) (ih : ∀ z ≤ y^k, (z : ℝ) ≤ C * (small y z).card) :
    (X : ℝ) ≤ 2 * C * (k+1 : ℝ) * (small y X).card := by
  have hc₀ : 0 ≤ C := by linarith
  let A := small y X
  let F (d : ℕ) := ((A.filter (d ∣ ·)).card : ℝ) * Λ d
  have hbound (d : ℕ) (hd : d ∈ block y) : (X : ℝ) * weight d ≤ 2 * C * F d := by
    obtain ⟨hd₁, hd₂⟩ := mem_sdiff.mp hd
    obtain ⟨hdpos, hdy⟩ := mem_Icc.mp hd₁
    have hyd : y ≤ d := le_of_not_ge fun h => hd₂ (mem_Icc.mpr ⟨hdpos, h⟩)
    have hstep : X / d ≤ y^k := by
      have hxd : X ≤ y^k * d := hk.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ hyd)
      exact le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans hxd) hdpos
    have hmul : ((X / d : ℕ) : ℝ) ≤ C * ((A.filter (d ∣ ·)).card : ℝ) := by
      apply (ih _ hstep).trans
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast smallMul hdpos hdy X) hc₀
    calc
      _ ≤ 2 * ((X / d : ℕ) : ℝ) * Λ d := floorBound hdpos (hdy.trans hx.le)
      _ ≤ 2 * (C * ((A.filter (d ∣ ·)).card : ℝ)) * Λ d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) vonMangoldt_nonneg
      _ = _ := by unfold F; ring
  have hsum : ∑ d ∈ block y, F d ≤ ∑ n ∈ A, Real.log n := by
    rw [← countLog (show A ⊆ Icc 1 X from filter_subset _ _)]
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun d hd => Icc_subset_Icc le_rfl hx.le (mem_sdiff.mp hd).1
    · exact fun _ _ _ => mul_nonneg (by positivity) vonMangoldt_nonneg
  apply le_of_mul_le_mul_right _ (Real.log_pos (show 1 < (y : ℝ) by exact_mod_cast hy))
  calc
    _ ≤ (X : ℝ) * ∑ d ∈ block y, weight d :=
      mul_le_mul_of_nonneg_left (blockWeight hy) (by positivity)
    _ ≤ 2 * C * ∑ d ∈ block y, F d := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum hbound
    _ ≤ 2 * C * ∑ n ∈ A, Real.log n := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 2 * C * ∑ _n ∈ A, Real.log ((y : ℝ)^(k+1)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => ?_) (by positivity)
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
      exact Real.log_le_log (by positivity) (by exact_mod_cast hn₂.trans hk)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Real.log_pow]
      push_cast
      unfold A
      ring

private lemma uniformBound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y : ℕ, 2 ≤ y → ∀ X ≤ y^k, (X : ℝ) ≤ C * (small y X).card := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, fun y hy X hx => ?_⟩
    rw [smallAll (hx.trans (Nat.pow_le_pow_right (by omega) (by decide))), one_mul]
  | succ k ih =>
    obtain ⟨C, hc, h⟩ := ih
    have hC : 1 ≤ 2 * C * (k+1 : ℝ) := by
      have : 0 ≤ C * k := mul_nonneg (by linarith) (by positivity)
      linarith
    refine ⟨_, hC, fun y hy X hx => ?_⟩
    rcases le_or_gt X (y^8) with hsmall | hbig
    · rw [smallAll hsmall]
      exact le_mul_of_one_le_left (by positivity) hC
    · exact raiseHeight hy hbig hx hc (h y hy)

end SmoothDensity

open SmoothDensity

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro s hs
  obtain ⟨C, hc, h⟩ := uniformBound (16*s)
  have hc₀ : 0 < C := by linarith
  refine ⟨1 / (4*C), by positivity, max 8 (2^(8*s)), fun T ht => ?_⟩
  obtain ⟨ht₁, ht₂⟩ := max_le_iff.mp ht
  let y := nthRoot (8*s) T
  have he : 8*s ≠ 0 := by omega
  have hy : 2 ≤ y := (Nat.le_nthRoot_iff he).mpr ht₂
  have hy₁ : y^8 ≤ nthRoot s T := by
    apply (Nat.le_nthRoot_iff (by omega : s ≠ 0)).mpr
    rw [← pow_mul]
    exact Nat.pow_nthRoot_le (.inl he)
  have hy₂ : T ≤ y^(16*s) := by
    have ht' : T < (y+1)^(8*s) := lt_of_not_ge fun hle =>
      Nat.not_succ_le_self y ((Nat.le_nthRoot_iff he).mpr hle)
    have hy' : y + 1 ≤ y^2 := by nlinarith
    rw [show 16*s = 2*(8*s) by omega, pow_mul]
    exact ht'.le.trans (Nat.pow_le_pow_left hy' _)
  let X := T / 2 - 1
  have hx : X ≤ T := by unfold X; omega
  have hx' : T ≤ 4*X := by unfold X; omega
  have hs' : small y X ⊆ ((range (T/2)).filter fun n => n ∈ smoothNumbers (nthRoot s T + 1)) := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_filter.mp hn
    have hn₃ := (mem_Icc.mp hn₁).2
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold X at hn₃; omega),
      smoothNumbers_mono (Nat.succ_le_succ hy₁) hn₂⟩
  calc
    _ = (T : ℝ) / (4*C) := by ring
    _ ≤ ((small y X).card : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hr : (T : ℝ) ≤ 4 * X := by exact_mod_cast hx'
      linarith only [hr, h y hy X (hx.trans hy₂)]
    _ ≤ _ := by exact_mod_cast card_le_card hs'
