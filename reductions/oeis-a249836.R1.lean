import OMAStatements.S_oeis_a249836

-- Reduction oeis-a249836.R1 of Hasler's conjecture on tan(n) > n.
-- Credit: @para1lel
-- The exact arctangent pole interval was also formalized by @Bazzuri-oss in the problem notes.
-- Replace the trigonometric condition by a one-sided lattice window and a cubic-width correction.

namespace OMA.R_oeis_a249836_R1

open Filter Topology

/-- The reciprocal-width window below the next pole has the logarithmic count predicted by its length. -/
def H1 : Prop := by
  classical
  let d (m : ℕ) : ℝ := (↑⌊((m : ℝ) + Real.pi / 2) / Real.pi⌋ : ℝ) * Real.pi + Real.pi / 2 - m
  exact Tendsto (fun N : ℕ => (Nat.count (fun m => 0 < m ∧ d m < (m : ℝ)⁻¹) N : ℝ) /
    Real.log N) atTop (𝓝 Real.pi⁻¹)

/-- The strip of cubic width at the outer end of that window contributes negligibly. -/
def H2 : Prop := by
  classical
  let d (m : ℕ) : ℝ := (↑⌊((m : ℝ) + Real.pi / 2) / Real.pi⌋ : ℝ) * Real.pi + Real.pi / 2 - m
  exact Tendsto (fun N : ℕ => (Nat.count (fun m => 0 < m ∧
    (m : ℝ)⁻¹ - ((m : ℝ)⁻¹) ^ 3 ≤ d m ∧ d m < (m : ℝ)⁻¹) N : ℝ) /
    Real.log N) atTop (𝓝 0)

theorem tangent_pole_window {m : ℕ} (hm : 0 < m) :
    (m : ℝ) < Real.tan m ↔
    (↑⌊((m : ℝ) + Real.pi / 2) / Real.pi⌋ : ℝ) * Real.pi + Real.pi / 2 - m <
      Real.arctan (m : ℝ)⁻¹ := by
  let k : ℤ := ⌊((m : ℝ) + Real.pi / 2) / Real.pi⌋
  let x : ℝ := m - (k : ℝ) * Real.pi
  have hk₁ : (k : ℝ) ≤ ((m : ℝ) + Real.pi / 2) / Real.pi := Int.floor_le _
  have hk₂ : ((m : ℝ) + Real.pi / 2) / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hx₁ : -(Real.pi / 2) ≤ x := by
    have h := (le_div_iff₀ Real.pi_pos).1 hk₁
    dsimp [x]
    linarith
  have hx₂ : x < Real.pi / 2 := by
    have h := (div_lt_iff₀ Real.pi_pos).1 hk₂
    dsimp [x]
    linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hperiod : Real.tan (m : ℝ) = Real.tan x := by
    simpa only [x, sub_add_cancel] using Real.tan_add_int_mul_pi x k
  have hbranch : (m : ℝ) < Real.tan x ↔ Real.arctan (m : ℝ) < x := by
    rcases hx₁.eq_or_lt with h | h
    · rw [← h, Real.tan_neg, Real.tan_pi_div_two, neg_zero]
      exact iff_of_false hm'.not_gt (Real.neg_pi_div_two_lt_arctan m).not_gt
    · rw [← Real.arctan_lt_arctan_iff, Real.arctan_tan h hx₂]
  rw [hperiod, hbranch, Real.arctan_inv_of_pos hm']
  change Real.arctan (m : ℝ) < m - (k : ℝ) * Real.pi ↔
    (k : ℝ) * Real.pi + Real.pi / 2 - m < Real.pi / 2 - Real.arctan (m : ℝ)
  constructor <;> intro h <;> linarith

theorem arctan_cubic_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 ≤ Real.arctan x ∧ Real.arctan x ≤ x := by
  have hf (y : ℝ) : HasDerivAt (fun t => t - Real.arctan t) (1 - 1 / (1 + y ^ 2)) y :=
    (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
  have hfm : Monotone (fun t => t - Real.arctan t) := by
    apply monotone_of_deriv_nonneg (fun y => (hf y).differentiableAt)
    intro y
    rw [(hf y).deriv, sub_nonneg, div_le_iff₀ (by positivity : 0 < 1 + y ^ 2)]
    nlinarith [sq_nonneg y]
  have hg (y : ℝ) : HasDerivAt (fun t => Real.arctan t - t + t ^ 3)
      (1 / (1 + y ^ 2) - 1 + 3 * y ^ 2) y := by
    change HasDerivAt (Real.arctan - id + id ^ 3) _ y
    simpa only [id_eq, Nat.cast_ofNat, show 3 - 1 = (2 : ℕ) by decide, mul_one] using
      ((Real.hasDerivAt_arctan y).sub (hasDerivAt_id y)).add ((hasDerivAt_id y).pow 3)
  have hgm : Monotone (fun t => Real.arctan t - t + t ^ 3) := by
    apply monotone_of_deriv_nonneg (fun y => (hg y).differentiableAt)
    intro y
    rw [(hg y).deriv]
    have h : 1 - 3 * y ^ 2 ≤ 1 / (1 + y ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 1 + y ^ 2)]
      nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
    linarith
  have hu := hfm hx
  have hl := hgm hx
  simp only [Real.arctan_zero, sub_self, zero_pow (by decide : (3 : ℕ) ≠ 0), add_zero] at hu hl
  constructor <;> linarith

theorem count_le_sum {p q r : ℕ → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : ∀ m, p m → q m ∨ r m) (N : ℕ) : Nat.count p N ≤ Nat.count q N + Nat.count r N := by
  simp only [Nat.count_eq_card_filter_range]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro m hm
  obtain ⟨hmN, hmp⟩ := Finset.mem_filter.1 hm
  exact Finset.mem_union.2 ((h m hmp).imp (fun hmq => Finset.mem_filter.2 ⟨hmN, hmq⟩)
    (fun hmr => Finset.mem_filter.2 ⟨hmN, hmr⟩))

theorem log_nth_of_log_count {p : ℕ → Prop} [DecidablePred p] {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun N : ℕ => (Nat.count p N : ℝ) / Real.log N) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Real.log (Nat.nth p (n - 1)) / n) atTop (𝓝 c⁻¹) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlogpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log N := hlog.eventually_gt_atTop 0
  have hcnt : Tendsto (fun N : ℕ => (Nat.count p N : ℝ)) atTop atTop := by
    apply (Filter.Tendsto.pos_mul_atTop hc h hlog).congr'
    filter_upwards [hlogpos] with N hN
    exact div_mul_cancel₀ _ hN.ne'
  have hp : (Set.ofPred p).Infinite := by
    intro hfinite
    obtain ⟨N, hN⟩ := (hcnt.eventually_gt_atTop (hfinite.toFinset.card : ℝ)).exists
    exact hN.not_ge (by exact_mod_cast Nat.count_le_card hfinite N)
  have hnat : Tendsto (fun n : ℕ => Nat.nth p n) atTop atTop :=
    tendsto_atTop_mono (Nat.nth_strictMono hp).id_le tendsto_id
  have ha := hnat.comp (tendsto_sub_atTop_nat 1)
  have hbase := h.comp ha
  have hunit := (hlog.comp ha).inv_tendsto_atTop
  have hnorm : Tendsto (fun n : ℕ => (n : ℝ) / Real.log (Nat.nth p (n - 1))) atTop (𝓝 c) := by
    have hsum := hbase.add hunit
    rw [add_zero] at hsum
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change (Nat.count p (Nat.nth p (n - 1)) : ℝ) / Real.log (Nat.nth p (n - 1)) +
      (Real.log (Nat.nth p (n - 1)))⁻¹ = _
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    rw [Nat.count_nth_of_infinite hp, ← one_div, ← add_div, hcast]
  simpa only [inv_div] using hnorm.inv₀ hc.ne'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249836.main := by
  classical
  intro hmodel hstrip
  let d (m : ℕ) : ℝ := (↑⌊((m : ℝ) + Real.pi / 2) / Real.pi⌋ : ℝ) * Real.pi + Real.pi / 2 - m
  let P (m : ℕ) := 0 < m ∧ (m : ℝ) < Real.tan m
  let W (m : ℕ) := 0 < m ∧ d m < (m : ℝ)⁻¹
  let S (m : ℕ) := 0 < m ∧ (m : ℝ)⁻¹ - ((m : ℝ)⁻¹) ^ 3 ≤ d m ∧ d m < (m : ℝ)⁻¹
  have hw : Tendsto (fun N : ℕ => (Nat.count W N : ℝ) / Real.log N) atTop (𝓝 Real.pi⁻¹) := hmodel
  have hs : Tendsto (fun N : ℕ => (Nat.count S N : ℝ) / Real.log N) atTop (𝓝 0) := hstrip
  have hupper (N : ℕ) : Nat.count P N ≤ Nat.count W N := by
    apply Nat.count_mono_left
    intro m _ hm
    have harc := (arctan_cubic_bounds (inv_nonneg.mpr (Nat.cast_nonneg m))).2
    exact ⟨hm.1, ((tangent_pole_window hm.1).1 hm.2).trans_le harc⟩
  have hlower (N : ℕ) : Nat.count W N ≤ Nat.count P N + Nat.count S N := by
    apply count_le_sum
    intro m hm
    by_cases ht : d m < Real.arctan (m : ℝ)⁻¹
    · exact Or.inl ⟨hm.1, (tangent_pole_window hm.1).2 ht⟩
    · have harc := (arctan_cubic_bounds (inv_nonneg.mpr (Nat.cast_nonneg m))).1
      exact Or.inr ⟨hm.1, harc.trans (le_of_not_gt ht), hm.2⟩
  have hlogpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log N :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 0
  have ht : Tendsto (fun N : ℕ => (Nat.count P N : ℝ) / Real.log N) atTop (𝓝 Real.pi⁻¹) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hw.sub hs) hw ?_ ?_
    · filter_upwards [hlogpos] with N hN
      rw [← sub_div, div_le_div_iff_of_pos_right hN, sub_le_iff_le_add]
      exact_mod_cast hlower N
    · filter_upwards [hlogpos] with N hN
      exact div_le_div_of_nonneg_right (by exact_mod_cast hupper N) hN.le
  simpa only [P, OMA.S_oeis_a249836.a, inv_inv] using
    log_nth_of_log_count (inv_pos.mpr Real.pi_pos) ht

end OMA.R_oeis_a249836_R1
