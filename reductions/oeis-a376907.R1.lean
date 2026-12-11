import OMAStatements.S_oeis_a376907

/-!
Source: https://oeis.org/A376907
Credit: @max-otc

Small relative gaps between prime-producing parameters give small relative
gaps between their quadratic values. This controls the first such prime
in each sufficiently large decimal interval.
-/

namespace OMA.R_oeis_a376907_R1

open OMA.S_oeis_a376907 Filter
open scoped Topology

private theorem quadratic_growth {y z : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : (z : ℝ) ≤ (1 + δ) * y) :
    ((3 * z ^ 2 + 3 * z + 1 : ℕ) : ℝ) ≤ (1 + δ) ^ 2 * ((3 * y ^ 2 + 3 * y + 1 : ℕ) : ℝ) := by
  have hscale : 1 + δ ≤ (1 + δ) ^ 2 := by nlinarith [sq_nonneg δ]
  have hlin : (z : ℝ) ≤ (1 + δ) ^ 2 * y :=
    hz.trans (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg y))
  have hquad := pow_le_pow_left₀ (Nat.cast_nonneg z) hz 2
  rw [mul_pow] at hquad
  push_cast
  nlinarith only [hlin, hquad, hscale, hδ]

private theorem prime_near_threshold (hinf : Set.Infinite {y : ℕ | (3 * y ^ 2 + 3 * y + 1).Prime})
    (hgap : let u := Nat.nth (fun y : ℕ => (3 * y ^ 2 + 3 * y + 1).Prime)
      ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, (u (j + 1) : ℝ) ≤ (1 + δ) * u j)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ (∃ y : ℕ, p = 3 * y ^ 2 + 3 * y + 1) ∧
      x ≤ p ∧ (p : ℝ) ≤ (1 + ε) * x := by
  let S := fun y : ℕ => (3 * y ^ 2 + 3 * y + 1).Prime
  let u := Nat.nth S
  let F := fun y : ℕ => 3 * y ^ 2 + 3 * y + 1
  let v := F ∘ u
  have hu : StrictMono u := Nat.nth_strictMono hinf
  have hF : Monotone F := by
    intro y z hyz
    have hs : y ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hyz 2
    dsimp only [F]
    omega
  have huv : Monotone v := hF.comp hu.monotone
  have hv : Tendsto v atTop atTop := by
    refine tendsto_atTop.mpr (fun m => ?_)
    filter_upwards [(tendsto_atTop.mp hu.tendsto_atTop) m] with i hi
    have h : u i ≤ v i := by dsimp only [v, Function.comp_apply, F]; omega
    exact hi.trans h
  let δ := min 1 (ε / 3)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : 3 * δ ≤ ε := by linarith only [min_le_right 1 (ε / 3)]
  have hscale : (1 + δ) ^ 2 ≤ 1 + ε := by
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁), hδε]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hgap δ hδ)
  apply eventually_atTop.mpr
  refine ⟨v K + 1, fun x hx => ?_⟩
  have he : ∃ i : ℕ, x ≤ v i := ⟨_, (eventually_atTop.mp ((tendsto_atTop.mp hv) x)).choose_spec _ le_rfl⟩
  let i := Nat.find he
  have hi : x ≤ v i := Nat.find_spec he
  have hKi : K < i := by
    by_contra! h
    have h' := huv h
    omega
  let j := i - 1
  have hji : j + 1 = i := by omega
  have hjx : v j < x := lt_of_not_ge (Nat.find_min he (by omega : j < i))
  have hgap' : (u i : ℝ) ≤ (1 + δ) * u j := by
    have h := hK j (by omega : K ≤ j)
    change (u (j + 1) : ℝ) ≤ (1 + δ) * u j at h
    rwa [hji] at h
  refine ⟨v i, Nat.nth_mem_of_infinite hinf i, ⟨u i, rfl⟩, hi, ?_⟩
  have hval : (v i : ℝ) ≤ (1 + δ) ^ 2 * v j := quadratic_growth hδ.le hgap'
  exact hval.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hjx.le) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg x)))

private theorem digits_between {p n : ℕ} (hn : 1 ≤ n) :
    (Nat.digits 10 p).length = n ↔ 10 ^ (n - 1) ≤ p ∧ p < 10 ^ n := by
  rw [← Nat.lt_digits_length_iff (by decide : 1 < (10 : ℕ)) p,
    ← Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) p]
  omega

private theorem normalized_least
    (hnear : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ (∃ y : ℕ, p = 3 * y ^ 2 + 3 * y + 1) ∧ x ≤ p ∧ (p : ℝ) ≤ (1 + η) * x) :
    Tendsto (fun n : ℕ => (a n : ℝ) / (10 : ℝ) ^ (n - 1)) atTop (𝓝 1) := by
  have hbase : Tendsto (fun n : ℕ => (10 : ℕ) ^ (n - 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (10 : ℕ))).comp (tendsto_sub_atTop_nat 1)
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  let η := min 1 (ε / 2)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : η < ε := (min_le_right _ _).trans_lt (by linarith)
  filter_upwards [hbase.eventually (hnear η hη), eventually_ge_atTop (1 : ℕ)] with n hpn hn
  obtain ⟨p, hp, hform, hlow, hup⟩ := hpn
  have hB : (0 : ℝ) < (10 : ℝ) ^ (n - 1) := by positivity
  have hstep : n = (n - 1) + 1 := by omega
  have hpow : (10 : ℝ) ^ n = (10 : ℝ) ^ (n - 1) * 10 := by
    conv_lhs => rw [hstep, pow_succ]
  have htop : p < 10 ^ n := by
    have hp' : (p : ℝ) ≤ (1 + η) * (10 : ℝ) ^ (n - 1) := by exact_mod_cast hup
    have hs : (1 + η) * (10 : ℝ) ^ (n - 1) < (10 : ℝ) ^ n := by
      rw [hpow, mul_comm ((10 : ℝ) ^ (n - 1)) 10]
      exact mul_lt_mul_of_pos_right (by linarith) hB
    exact_mod_cast hp'.trans_lt hs
  have hmem : p ∈ {q : ℕ | q.Prime ∧ (∃ y : ℕ, q = 3 * y ^ 2 + 3 * y + 1) ∧
      (Nat.digits 10 q).length = n} := ⟨hp, hform, (digits_between hn).2 ⟨hlow, htop⟩⟩
  have ha_mem := Nat.sInf_mem ⟨p, hmem⟩
  have ha_digits : (Nat.digits 10 (a n)).length = n := ha_mem.2.2
  have ha_le : a n ≤ p := Nat.sInf_le hmem
  have ha_low := ((digits_between hn).1 ha_digits).1
  have hleft : 1 ≤ (a n : ℝ) / (10 : ℝ) ^ (n - 1) := by
    rw [le_div_iff₀ hB, one_mul]
    exact_mod_cast ha_low
  have hright : (a n : ℝ) / (10 : ℝ) ^ (n - 1) ≤ 1 + η := (div_le_iff₀ hB).2 (by
    exact (Nat.cast_le.mpr ha_le).trans (by exact_mod_cast hup))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hleft)]
  linarith only [hright, hηε]

/-- There are infinitely many parameters for which the Cuban quadratic is prime. -/
def H1 : Prop := Set.Infinite {y : ℕ | (3 * y ^ 2 + 3 * y + 1).Prime}

/-- Consecutive prime-producing parameters have sublinear gaps. -/
def H2 : Prop :=
  let u := Nat.nth (fun y : ℕ => (3 * y ^ 2 + 3 * y + 1).Prime)
  ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, (u (j + 1) : ℝ) ≤ (1 + δ) * u j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a376907.main := by
  intro h₁ h₂
  let T := fun n : ℕ => (a n : ℝ) / (10 : ℝ) ^ (n - 1)
  have hT : Tendsto T atTop (𝓝 1) := normalized_least (prime_near_threshold h₁ h₂)
  have hnext := hT.comp (tendsto_add_atTop_nat 1)
  have h := (hnext.div hT one_ne_zero).const_mul (10 : ℝ)
  simp only [div_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hT.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn hpos
  have ha : (a n : ℝ) ≠ 0 := by
    intro hz
    change 0 < (a n : ℝ) / (10 : ℝ) ^ (n - 1) at hpos
    simp [hz] at hpos
  have hstep : n = (n - 1) + 1 := by omega
  have hpow : (10 : ℝ) ^ n = (10 : ℝ) ^ (n - 1) * 10 := by
    conv_lhs => rw [hstep, pow_succ]
  change 10 * (((a (n + 1) : ℝ) / (10 : ℝ) ^ (n + 1 - 1)) /
    ((a n : ℝ) / (10 : ℝ) ^ (n - 1))) = (a (n + 1) : ℝ) / (a n : ℝ)
  rw [Nat.add_sub_cancel, hpow]
  field_simp [ha] <;> ring

end OMA.R_oeis_a376907_R1
