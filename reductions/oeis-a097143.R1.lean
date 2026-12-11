import OMAStatements.S_oeis_a097143
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Source: https://oeis.org/A097143
Credit: @scipher888

The mean increment of the greedy prime rank is two if its clipped means
have the geometric-law limits and its excess tails are uniformly small.
The complementary primes then have the same asymptotic ranks. The
classical nth-prime asymptotic transfers the rank comparison to values.
-/

namespace OMA.R_oeis_a097143_R1

open Filter OMA.S_oeis_a097143
open scoped BigOperators Topology

private theorem greedy_step (n : ℕ) :
    Nat.Prime (a097143 (n + 2)) ∧ a097143 (n + 1) < a097143 (n + 2) := by
  have hne : Set.Nonempty {p : ℕ | Nat.Prime p ∧ a097143 (n + 1) < p ∧ jacobiSym (n + 2 : ℤ) p = 1} := by
    obtain ⟨p, hp, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one
      (max 2 (a097143 (n + 1))) (k := 4 * (n + 2)) (by omega)
    have hpodd := hp.odd_of_ne_two (by omega)
    have hrem : p % (4 * (n + 2)) = 1 := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < 4 * (n + 2) by omega)] using hmod
    have hJ : jacobiSym ((n + 2 : ℕ) : ℤ) p = 1 := by
      rw [jacobiSym.mod_right' _ hpodd, hrem, jacobiSym.one_right]
    exact ⟨p, hp, by omega, by exact_mod_cast hJ⟩
  have h := Nat.sInf_mem hne
  exact ⟨h.1, h.2.1⟩

private theorem clipped_mean (g : ℕ → ℕ)
    (hc : ∀ K : ℕ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, ((min K (g i) : ℕ) : ℝ)) / n)
      atTop (𝓝 (2 * (1 - (1 / 2 : ℝ) ^ K))))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range n, ((g i - K : ℕ) : ℝ)) / n < ε) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (g i : ℝ)) / n) atTop (𝓝 2) := by
  have hsplit (n K : ℕ) : (∑ i ∈ Finset.range n, (g i : ℝ)) / n =
      (∑ i ∈ Finset.range n, ((min K (g i) : ℕ) : ℝ)) / n +
      (∑ i ∈ Finset.range n, ((g i - K : ℕ) : ℝ)) / n := by
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact_mod_cast (show g i = min K (g i) + (g i - K) by omega)
  apply tendsto_order.2
  constructor
  · intro b hb
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hnear : ∀ᶠ K : ℕ in atTop, (1 / 2 : ℝ) ^ K < (2 - b) / 2 :=
      hp.eventually (gt_mem_nhds (by linarith))
    obtain ⟨K, hK⟩ := hnear.exists
    have hb' : b < 2 * (1 - (1 / 2 : ℝ) ^ K) := by linarith
    filter_upwards [(hc K).eventually (lt_mem_nhds hb')] with n hn
    rw [hsplit n K]
    exact hn.trans_le (le_add_of_nonneg_right (by positivity))
  · intro b hb
    let ε := (b - 2) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨K, hK⟩ := ht ε hε
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
    have hnear : 2 * (1 - (1 / 2 : ℝ) ^ K) < 2 + ε := by linarith
    filter_upwards [(hc K).eventually (gt_mem_nhds hnear), hK] with n hc' ht'
    rw [hsplit n K]
    dsimp only [ε] at hc' ht'
    linarith

private theorem count_partition (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    Nat.count P x + Nat.count (fun k => ¬P k) x = x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases h : P x <;> simp [h] <;> omega

private theorem count_diverges (P : ℕ → Prop) [DecidablePred P]
    (hP : (Set.ofPred P).Infinite) : Tendsto (Nat.count P) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (Nat.count_monotone P) fun n =>
    ⟨Nat.nth P n, (Nat.count_nth_of_infinite hP n).ge⟩

private theorem complement_rank (r : ℕ → ℕ) (hr : StrictMono r)
    (hlim : Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 2)) :
    ∃ hi : (Set.ofPred fun k => k ∉ Set.range r).Infinite,
      Tendsto (fun n : ℕ => (Nat.nth (fun k => k ∉ Set.range r) n : ℝ) / n) atTop (𝓝 2) := by
  classical
  let A := fun k : ℕ => k ∈ Set.range r
  let B := fun k : ℕ => k ∉ Set.range r
  have hA : (Set.ofPred A).Infinite := Set.infinite_range_of_injective hr.injective
  have hna : Nat.nth A = r := by
    funext n
    symm
    refine Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := A) r ?_ ?_ (hr.strictMonoOn _) ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, fun h => (hA h).elim, rfl⟩
    · exact fun i _ => ⟨i, rfl⟩
    · exact fun h => (hA h).elim
  let s := Nat.count A
  have hstop : Tendsto s atTop atTop := count_diverges A hA
  have hsubtop : Tendsto (fun n : ℕ => n - 1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    omega
  have hone : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat.const_sub (1 : ℝ)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self (by exact_mod_cast (show n ≠ 0 by omega))]
  have hlow : Tendsto (fun n : ℕ => (r (n - 1) : ℝ) / n) atTop (𝓝 2) := by
    have h := (hlim.comp hsubtop).mul hone
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    change (r (n - 1) : ℝ) / ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) / n) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by exact_mod_cast (show n - 1 ≠ 0 by omega))]
  have hratio : Tendsto (fun x : ℕ => (x : ℝ) / s x) atTop (𝓝 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlow.comp hstop) (hlim.comp hstop) ?_ ?_
    · filter_upwards [hstop.eventually_gt_atTop 0] with x hx
      have hsx : s x - 1 < Nat.count A x := by change s x - 1 < s x; omega
      have hlt := (Nat.lt_nth_iff_count_lt hA (a := s x - 1) (b := x)).1 hsx
      rw [hna] at hlt
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (Nat.cast_nonneg _)
    · filter_upwards with x
      have hle := Nat.le_nth_count hA (n := x)
      rw [hna] at hle
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
  have hshare : Tendsto (fun x : ℕ => (s x : ℝ) / x) atTop (𝓝 (1 / 2)) := by
    simpa only [inv_div, one_div] using hratio.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
  have hBshare : Tendsto (fun x : ℕ => (Nat.count B x : ℝ) / x) atTop (𝓝 (1 / 2)) := by
    have h := hshare.const_sub (1 : ℝ)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
    have hsum : (s x : ℝ) + (Nat.count B x : ℝ) = x := by exact_mod_cast count_partition A x
    have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    change 1 - (s x : ℝ) / x = (Nat.count B x : ℝ) / x
    rw [← div_self hx', ← sub_div]
    congr 1
    linarith
  have hB : (Set.ofPred B).Infinite := by
    intro hfin
    have htop := hBshare.eventually (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
    have hzero : Tendsto (fun x : ℕ => (hfin.toFinset.card : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    obtain ⟨x, hlt, hval⟩ := (htop.and (hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    have hle : (Nat.count B x : ℝ) ≤ hfin.toFinset.card := by exact_mod_cast Nat.count_le_card hfin x
    exact (not_lt_of_ge (div_le_div_of_nonneg_right hle (Nat.cast_nonneg x))) (hval.trans hlt)
  refine ⟨hB, ?_⟩
  have hnth := (Nat.nth_strictMono hB).tendsto_atTop
  have h := (hBshare.comp hnth).inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change ((Nat.count B (Nat.nth B n) : ℝ) / Nat.nth B n)⁻¹ = _
  rw [inv_div, Nat.count_nth_of_infinite hB]

private theorem prime_value_rate (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hlim : Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 2))
    (hp : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) /
      (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (r n) : ℝ) / ((n : ℝ) * Real.log n)) atTop (𝓝 2) := by
  have hshift : Tendsto (fun n : ℕ => ((r n : ℝ) + 1) / n) atTop (𝓝 2) := by
    simpa only [← add_div, add_zero] using hlim.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlog : Tendsto (fun n : ℕ => Real.log ((r n : ℝ) + 1) / Real.log n) atTop (𝓝 1) := by
    have hcont := (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hshift
    have hlt : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h := (hcont.div_atTop hlt).const_add (1 : ℝ)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hpos : 0 < (r n : ℝ) + 1 := by positivity
    have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn').ne'
    change 1 + Real.log (((r n : ℝ) + 1) / n) / Real.log n = _
    rw [Real.log_div hpos.ne' (by positivity), sub_div, div_self hln]
    ring
  have h := ((hp.comp hr).mul hshift).mul hlog
  rw [one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ), hr.eventually_gt_atTop 0] with n hn hrn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hr' : (1 : ℝ) < (r n : ℝ) + 1 := by exact_mod_cast (show 1 < r n + 1 by omega)
  have hn'' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp' : (r n : ℝ) + 1 ≠ 0 := by positivity
  have hlr := (Real.log_pos hr').ne'
  have hln := (Real.log_pos hn'').ne'
  change ((Nat.nth Nat.Prime (r n) : ℝ) / (((r n : ℝ) + 1) * Real.log ((r n : ℝ) + 1))) *
    (((r n : ℝ) + 1) / n) * (Real.log ((r n : ℝ) + 1) / Real.log n) = _
  field_simp

/-- For each fixed cap, the clipped prime-rank advances have the mean of
that clipping of a geometric distribution of parameter one half. -/
def H1 : Prop := ∀ K : ℕ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
    ((min K (Nat.count Nat.Prime (a097143 (i + 2)) - Nat.count Nat.Prime (a097143 (i + 1))) : ℕ) : ℝ)) / n)
    atTop (𝓝 (2 * (1 - (1 / 2 : ℝ) ^ K)))

/-- The mean excess above a large fixed cap is eventually arbitrarily small. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
    (∑ i ∈ Finset.range n,
      ((Nat.count Nat.Prime (a097143 (i + 2)) - Nat.count Nat.Prime (a097143 (i + 1)) - K : ℕ) : ℝ)) / n < ε

/-- The classical asymptotic for the increasing enumeration of primes. -/
def H3 : Prop := Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) /
    (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a097143.main := by
  intro h₁ h₂ h₃
  classical
  let a := fun n : ℕ => a097143 (n + 1)
  let r := fun n : ℕ => Nat.count Nat.Prime (a n)
  let B := fun k : ℕ => k ∉ Set.range r
  let b := Nat.nth B
  let p := Nat.nth Nat.Prime
  have ha (n : ℕ) : Nat.Prime (a n) := by
    cases n with
    | zero => exact Nat.prime_two
    | succ n => exact (greedy_step n).1
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun n => (greedy_step n).2
  have hpr : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hr : StrictMono r := fun i j hij => Nat.count_strict_mono (ha i) (hmono hij)
  have hra (n : ℕ) : p (r n) = a n := Nat.nth_count (ha n)
  have hr0 : r 0 = 0 := by decide
  have hsum (n : ℕ) : ∑ i ∈ Finset.range n, ((r (i + 1) - r i : ℕ) : ℝ) = (r n : ℝ) := by
    induction n with
    | zero => simp [hr0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_sub (hr.monotone (Nat.le_succ n))]
      ring
  have hrlim : Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 2) := by
    simpa only [hsum] using clipped_mean (fun i => r (i + 1) - r i) h₁ h₂
  obtain ⟨hBi, hbLim⟩ := complement_rank r hr hrlim
  let Q := fun q : ℕ => Nat.Prime q ∧ q ∉ Set.range a
  have hQ (k : ℕ) : Q (p k) ↔ B k := by
    refine and_iff_right_of_imp ?_ |>.trans ?_
    · intro _
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    · change (p k ∉ Set.range a) ↔ k ∉ Set.range r
      constructor
      · rintro hn ⟨i, rfl⟩
        exact hn ⟨i, (hra i).symm⟩
      · rintro hn ⟨i, hi⟩
        exact hn ⟨i, hpr.injective ((hra i).trans hi)⟩
  have hQi : (Set.ofPred Q).Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun n => p (b n))
      (hpr.injective.comp (Nat.nth_injective hBi))
    intro n
    exact (hQ (b n)).2 (Nat.nth_mem_of_infinite hBi n)
  have hpb (n : ℕ) : p (b n) = a097144 (n + 1) := by
    have hi := Nat.nth_comp_of_strictMono (p := Q) (n := n) hpr
      (fun q hq => Nat.subset_range_nth hq.1) (fun hf => (hQi hf).elim)
    have heq : (fun k => Q (p k)) = B := funext fun k => propext (hQ k)
    rw [heq] at hi
    rw [a097144, if_neg (by omega : n + 1 ≠ 0), Nat.add_sub_cancel]
    exact hi
  have hla := prime_value_rate r hr.tendsto_atTop hrlim h₃
  have hlb := prime_value_rate b (Nat.nth_strictMono hBi).tendsto_atTop hbLim h₃
  have h := hla.div hlb (by norm_num : (2 : ℝ) ≠ 0)
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hden : (n : ℝ) * Real.log n ≠ 0 := (mul_pos (by positivity) (Real.log_pos hn')).ne'
  change (p (r n) : ℝ) / ((n : ℝ) * Real.log n) / ((p (b n) : ℝ) / ((n : ℝ) * Real.log n)) = _
  rw [div_div_div_cancel_right₀ hden, hra, hpb]

end OMA.R_oeis_a097143_R1
