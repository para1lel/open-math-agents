import OMAStatements.S_oeis_a118955

/-!
Source: https://oeis.org/A118955

Count distinct representations by their powers of two. A finite sum of the
positive multiplicity fibers approximates the represented set, with the error
bounded by the mean representation count divided by the cutoff.
-/

namespace OMA.R_oeis_a118955_R1

open OMA.S_oeis_a118955 Filter
open scoped Topology

private theorem representation_iff (n : ℕ) :
    0 < ((Finset.range (Nat.log 2 n + 1)).filter (fun k => (n - 2 ^ k).Prime)).card ↔
      ∃ p k : ℕ, p.Prime ∧ n = p + 2 ^ k := by
  rw [Finset.card_pos]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    have hp := (Finset.mem_filter.1 hk).2
    have hle : 2 ^ k ≤ n := by
      by_contra! hlt
      have hz : n - 2 ^ k = 0 := Nat.sub_eq_zero_of_le hlt.le
      exact Nat.not_prime_zero (hz ▸ hp)
    exact ⟨n - 2 ^ k, k, hp, by omega⟩
  · rintro ⟨p, k, hp, rfl⟩
    have hk := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ k ≤ p + 2 ^ k)
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk), by simpa using hp⟩⟩

private theorem count_le_tail (s : Finset ℕ) (r : ℕ → ℕ) (M : ℕ) :
    (s.filter (fun n => 0 < r n)).card =
      (∑ j ∈ Finset.range M, (s.filter (fun n => r n = j + 1)).card) +
        (s.filter (fun n => M < r n)).card := by
  let positive := s.filter (fun n => 0 < r n)
  let low := positive.filter (fun n => r n - 1 ∈ Finset.range M)
  let high := positive.filter (fun n => r n - 1 ∉ Finset.range M)
  have hlow : low.card = ∑ j ∈ Finset.range M, (s.filter (fun n => r n = j + 1)).card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter positive (Finset.range M) (fun n => r n - 1)]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ext n
    change (n ∈ positive.filter (fun n => r n - 1 = j)) ↔ _
    simp only [positive, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, hpos⟩, heq⟩
      exact ⟨hn, by omega⟩
    · rintro ⟨hn, heq⟩
      exact ⟨⟨hn, by omega⟩, by omega⟩
  have hhigh : high = s.filter (fun n => M < r n) := by
    ext n
    simp only [high, positive, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hn, hpos⟩, hnot⟩
      exact ⟨hn, by omega⟩
    · rintro ⟨hn, hbig⟩
      exact ⟨⟨hn, by omega⟩, by omega⟩
  have h := Finset.card_filter_add_card_filter_not (s := positive)
    (p := fun n => r n - 1 ∈ Finset.range M)
  change low.card + high.card = positive.card at h
  rw [hlow, hhigh] at h
  exact h.symm

private theorem tail_first_moment (s : Finset ℕ) (r : ℕ → ℕ) (M : ℕ) :
    (M + 1) * (s.filter (fun n => M < r n)).card ≤ ∑ n ∈ s, r n := by
  let tail := s.filter (fun n => M < r n)
  calc
    _ = ∑ _n ∈ tail, (M + 1) := by simp [tail, mul_comm]
    _ ≤ ∑ n ∈ tail, r n := Finset.sum_le_sum (fun n hn => (Finset.mem_filter.1 hn).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

private theorem limit_from_caps (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hL : ∀ M, Tendsto (g M) atTop (𝓝 (L M)))
    (hmono : ∀ M K, M ≤ K → ∀ N, g M N ≤ g K N)
    (hunit : ∀ M N, g M N ≤ 1)
    (hle : ∀ M N, g M N ≤ f N)
    (herror : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ᶠ N in atTop, f N - g M N ≤ ε) :
    ∃ d, Tendsto f atTop (𝓝 d) := by
  have hLm : Monotone L := fun M K h => le_of_tendsto_of_tendsto' (hL M) (hL K) (hmono M K h)
  have hLb : BddAbove (Set.range L) := ⟨1, by
    rintro _ ⟨M, rfl⟩
    exact le_of_tendsto' (hL M) (hunit M)⟩
  let d := ⨆ M, L M
  have hd : Tendsto L atTop (𝓝 d) := tendsto_atTop_ciSup hLm hLb
  refine ⟨d, Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := herror (ε / 3) (by positivity)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hd (ε / 3) (by positivity)
  let J := max M K
  have hJ := hK J (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hM
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 (hL J) (ε / 3) (by positivity)
  refine ⟨max N₀ N₁, fun N hN => ?_⟩
  have hdiff := hN₀ N ((le_max_left _ _).trans hN)
  have hnear := hN₁ N ((le_max_right _ _).trans hN)
  have hMJ := hmono M J (le_max_left _ _) N
  have hJN := hle J N
  rw [Real.dist_eq, abs_lt] at hJ hnear ⊢
  constructor <;> linarith only [hJ.1, hJ.2, hnear.1, hnear.2, hdiff, hMJ, hJN]

/-- Each fixed positive representation multiplicity has a limiting frequency. -/
def H1 : Prop :=
  let r := fun n : ℕ => ((Finset.range (Nat.log 2 n + 1)).filter
    (fun k => (n - 2 ^ k).Prime)).card
  ∀ j : ℕ, ∃ L : ℝ, Tendsto (fun N : ℕ =>
    (((Finset.Icc 1 N).filter (fun n => r n = j + 1)).card : ℝ) / N) atTop (𝓝 L)

/-- The total number of representations up to `N` grows at most linearly. -/
def H2 : Prop :=
  let r := fun n : ℕ => ((Finset.range (Nat.log 2 n + 1)).filter
    (fun k => (n - 2 ^ k).Prime)).card
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, (∑ n ∈ Finset.Icc 1 N, (r n : ℝ)) ≤ C * N

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a118955.main := by
  classical
  intro hfibers hfirst
  let r := fun n : ℕ => ((Finset.range (Nat.log 2 n + 1)).filter
    (fun k => (n - 2 ^ k).Prime)).card
  let fiber := fun j N : ℕ => ((Finset.Icc 1 N).filter (fun n => r n = j + 1)).card
  let f := fun N : ℕ => (count N : ℝ) / N
  let g := fun M N : ℕ => (∑ j ∈ Finset.range M, (fiber j N : ℝ)) / N
  choose L hL using hfibers
  obtain ⟨C, hC, hCbound⟩ := hfirst
  have hcount (M N : ℕ) : count N = (∑ j ∈ Finset.range M, fiber j N) +
      ((Finset.Icc 1 N).filter (fun n => M < r n)).card := by
    have hsets : (Finset.Icc 1 N).filter (fun n => ∃ p k : ℕ, p.Prime ∧ n = p + 2 ^ k) =
        (Finset.Icc 1 N).filter (fun n => 0 < r n) := by
      ext n
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => (representation_iff n).symm)
    rw [count, hsets]
    exact count_le_tail (Finset.Icc 1 N) r M
  have hdecomp (M N : ℕ) : f N = g M N +
      (((Finset.Icc 1 N).filter (fun n => M < r n)).card : ℝ) / N := by
    change (count N : ℝ) / N = (∑ j ∈ Finset.range M, (fiber j N : ℝ)) / N + _
    rw [hcount M N, Nat.cast_add, Nat.cast_sum, add_div]
  have hle (M N : ℕ) : g M N ≤ f N := by
    rw [hdecomp M N]
    exact le_add_of_nonneg_right (by positivity)
  refine limit_from_caps f g (fun M => ∑ j ∈ Finset.range M, L j) ?_ ?_ ?_ hle ?_
  · intro M
    simp only [g, Finset.sum_div]
    exact tendsto_finset_sum _ (fun j _ => hL j)
  · intro M K hMK N
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMK) (fun _ _ _ => Nat.cast_nonneg _)
  · intro M N
    apply (hle M N).trans
    have hcard : count N ≤ N := by
      unfold count
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
    by_cases hN : N = 0
    · simp [f, hN]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).2 (by exact_mod_cast hcard)
  · intro ε hε
    obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (C / ε)
    have hMε : C ≤ ((M : ℝ) + 1) * ε := by
      have hh := (div_lt_iff₀ hε).1 hM
      nlinarith
    refine ⟨M, ?_⟩
    filter_upwards [hCbound, eventually_gt_atTop (0 : ℕ)] with N hN hN₀
    rw [hdecomp, add_sub_cancel_left]
    have hmass : ((M : ℝ) + 1) * (((Finset.Icc 1 N).filter (fun n => M < r n)).card : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 N, (r n : ℝ) := by
      exact_mod_cast tail_first_moment (Finset.Icc 1 N) r M
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN₀
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    apply (div_le_iff₀ hNpos).2
    apply le_of_mul_le_mul_left _ hMpos
    exact hmass.trans (hN.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hMε hNpos.le))

end OMA.R_oeis_a118955_R1
