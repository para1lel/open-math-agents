import OMAStatements.S_oeis_a319148

-- Reduction oeis-a319148.R1 of the Jacobsthal next-prime coprimality conjecture.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a319148_R1

open OMA.S_oeis_a319148 (jacobsthal primorialN)

private def HitsEveryWindow (M r : ℕ) : Prop :=
  ∀ a : ℕ, ∃ i, a < i ∧ i ≤ a + r ∧ i.Coprime M

private def BlocksWindow (M r : ℕ) : Prop :=
  ∃ a < M, ∀ i : ℕ, a < i → i ≤ a + r → ¬ i.Coprime M

private theorem hits_of_one_period {M r : ℕ} (hM : 0 < M)
    (h : ∀ a < M, ∃ i : ℕ, a < i ∧ i ≤ a + r ∧ i.Coprime M) :
    HitsEveryWindow M r := by
  intro a
  obtain ⟨j, hjl, hju, hjc⟩ := h (a % M) (Nat.mod_lt _ hM)
  refine ⟨j + M * (a / M), ?_, ?_, (Nat.coprime_add_mul_left_left _ _ _).2 hjc⟩
  · have ha := Nat.mod_add_div a M
    omega
  · have ha := Nat.mod_add_div a M
    omega

private theorem hits_full_period {M : ℕ} (hM : 0 < M) : HitsEveryWindow M M := by
  apply hits_of_one_period hM
  intro a ha
  by_cases hz : a = 0
  · exact ⟨1, by omega, by omega, Nat.coprime_one_left M⟩
  · exact ⟨M + 1, by omega, by omega, by simp⟩

private theorem jacobsthal_spec {M : ℕ} (hM : 0 < M) :
    0 < jacobsthal M ∧ HitsEveryWindow M (jacobsthal M) := by
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ HitsEveryWindow M m})
    ⟨M, hM, hits_full_period hM⟩

private theorem jacobsthal_le_of_hits {M r : ℕ} (h : HitsEveryWindow M r) :
    jacobsthal M ≤ r := by
  obtain ⟨i, hi, hi', _⟩ := h 0
  exact Nat.sInf_le (s := {m : ℕ | 0 < m ∧ HitsEveryWindow M m}) ⟨by omega, h⟩

private theorem blocks_iff {M r : ℕ} (hM : 0 < M) :
    BlocksWindow M r ↔ r < jacobsthal M := by
  constructor
  · rintro ⟨a, _, hblock⟩
    by_contra! hle
    obtain ⟨i, hi, hi', hic⟩ := (jacobsthal_spec hM).2 a
    exact hblock i hi (by omega) hic
  · intro hr
    by_contra hn
    apply (not_le_of_gt hr)
    apply jacobsthal_le_of_hits
    apply hits_of_one_period hM
    intro a ha
    by_contra! hnone
    exact hn ⟨a, ha, hnone⟩

private theorem hits_double {M r : ℕ} (hM : Odd M) (h : HitsEveryWindow M r) :
    HitsEveryWindow (2 * M) (2 * r) := by
  obtain ⟨c, hc⟩ := hM
  intro a
  let b := (a + 1) / 2
  obtain ⟨j, hjl, hju, hjc⟩ := h (b + c)
  let t := j - c - 1
  have hc2 : Nat.Coprime 2 M := Nat.coprime_two_left.mpr ⟨c, hc⟩
  have heq : 2 * t + 1 + M = 2 * j := by dsimp [t]; omega
  have hodd : (2 * t + 1).Coprime 2 := Nat.coprime_two_right.mpr ⟨t, rfl⟩
  have hcop : (2 * t + 1).Coprime M := by
    apply Nat.coprime_add_self_left.mp
    rw [heq]
    exact hc2.mul_left hjc
  refine ⟨2 * t + 1, ?_, ?_, Nat.coprime_mul_iff_right.mpr ⟨hodd, hcop⟩⟩
  · dsimp [b, t] at *
    omega
  · dsimp [b, t] at *
    omega

private theorem hits_half {M r : ℕ} (hM : Odd M) (h : HitsEveryWindow (2 * M) r) :
    HitsEveryWindow M (r / 2) := by
  obtain ⟨c, hc⟩ := hM
  intro a
  obtain ⟨i, hi, hi', hic⟩ := h (2 * (a + c) + 1)
  obtain ⟨hoddcop, hcop⟩ := Nat.coprime_mul_iff_right.mp hic
  obtain ⟨t, ht⟩ := Nat.coprime_two_right.mp hoddcop
  have heq : 2 * (t - c) + M = i := by omega
  have hc' : (t - c).Coprime M := by
    have hd : (2 * (t - c) + M).Coprime M := heq ▸ hcop
    exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_add_self_left.mp hd)).2
  exact ⟨t - c, by omega, by omega, hc'⟩

/-- Doubling an odd modulus doubles its Jacobsthal value. -/
theorem jacobsthal_double {M : ℕ} (hM : Odd M) :
    jacobsthal (2 * M) = 2 * jacobsthal M := by
  have hpos : 0 < M := by obtain ⟨c, hc⟩ := hM; omega
  have hle := jacobsthal_le_of_hits (hits_double hM (jacobsthal_spec hpos).2)
  have hhalf := jacobsthal_le_of_hits (hits_half hM (jacobsthal_spec (by omega : 0 < 2 * M)).2)
  omega

private noncomputable def oddPrimorial (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (n - 1), Nat.nth Nat.Prime (i + 1)

private theorem two_lt_nth_prime {n : ℕ} (hn : 1 ≤ n) : 2 < Nat.nth Nat.Prime n := by
  rw [← Nat.nth_prime_zero_eq_two]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private theorem odd_oddPrimorial (n : ℕ) : Odd (oddPrimorial n) := by
  apply Nat.coprime_two_left.mp
  unfold oddPrimorial
  generalize n - 1 = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.coprime_mul_iff_right]
    exact ⟨ih, Nat.coprime_two_left.mpr ((Nat.prime_nth_prime _).odd_of_ne_two
      (ne_of_gt (two_lt_nth_prime (by omega))))⟩

private theorem oddPrimorial_pos (n : ℕ) : 0 < oddPrimorial n := by
  obtain ⟨c, hc⟩ := odd_oddPrimorial n
  omega

private theorem primorial_split {n : ℕ} (hn : 1 ≤ n) : primorialN n = 2 * oddPrimorial n := by
  conv_lhs =>
    unfold primorialN
    rw [show n = n - 1 + 1 by omega, Finset.prod_range_succ', Nat.nth_prime_zero_eq_two]
  exact Nat.mul_comm _ _

private theorem gcd_iff {n : ℕ} (hn : 1 ≤ n) :
    (jacobsthal (primorialN n)).gcd (Nat.nth Nat.Prime n) = 1 ↔
      ¬ Nat.nth Nat.Prime n ∣ jacobsthal (oddPrimorial n) := by
  change (jacobsthal (primorialN n)).Coprime (Nat.nth Nat.Prime n) ↔ _
  rw [primorial_split hn, jacobsthal_double (odd_oddPrimorial n), Nat.coprime_comm,
    (Nat.prime_nth_prime n).coprime_iff_not_dvd, (Nat.prime_nth_prime n).dvd_mul]
  have hnot : ¬ Nat.nth Nat.Prime n ∣ 2 := fun h =>
    (not_le_of_gt (two_lt_nth_prime hn)) (Nat.le_of_dvd (by decide) h)
  simp [hnot]

private theorem period_bound {M r : ℕ} (hM : 0 < M)
    (h : ∀ a : Fin M, ∃ d : Fin r, (a.val + d.val + 1).Coprime M) : jacobsthal M ≤ r := by
  apply jacobsthal_le_of_hits (hits_of_one_period hM ?_)
  intro a ha
  obtain ⟨d, hd⟩ := h ⟨a, ha⟩
  exact ⟨a + d.val + 1, by omega, by have := d.isLt; omega, hd⟩

private theorem first_cases {n : ℕ} (hn : 1 ≤ n) (h4 : n ≤ 4) :
    (jacobsthal (primorialN n)).gcd (Nat.nth Nat.Prime n) = 1 := by
  apply (gcd_iff hn).2
  have hlt : jacobsthal (oddPrimorial n) < Nat.nth Nat.Prime n := by
    interval_cases n
    · rw [show oddPrimorial 1 = 1 by simp [oddPrimorial], Nat.nth_prime_one_eq_three]
      exact (period_bound (M := 1) (r := 1) (by decide) (by decide)).trans_lt (by decide)
    · have hM : oddPrimorial 2 = 3 := by
        norm_num [oddPrimorial, Finset.prod_range_succ, Nat.nth_prime_one_eq_three]
      rw [hM, Nat.nth_prime_two_eq_five]
      exact (period_bound (M := 3) (r := 2) (by decide) (by decide)).trans_lt (by decide)
    · have hM : oddPrimorial 3 = 15 := by
        norm_num [oddPrimorial, Finset.prod_range_succ, Nat.nth_prime_one_eq_three,
          Nat.nth_prime_two_eq_five]
      rw [hM, Nat.nth_prime_three_eq_seven]
      exact (period_bound (M := 15) (r := 3) (by decide) (by decide)).trans_lt (by decide)
    · have hM : oddPrimorial 4 = 105 := by
        norm_num [oddPrimorial, Finset.prod_range_succ, Nat.nth_prime_one_eq_three,
          Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
      have hp : 7 < Nat.nth Nat.Prime 4 := by
        rw [← Nat.nth_prime_three_eq_seven]
        exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by decide : 3 < 4)
      rw [hM]
      exact (period_bound (M := 105) (r := 5) (by decide) (by decide)).trans_lt
        ((by decide : 5 < 7).trans hp)
  exact fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd (jacobsthal_spec (oddPrimorial_pos n)).1 hd)

private theorem extend_of_no_divisor {M p k : ℕ} (hM : 0 < M) (hp : 0 < p) (hk : 0 < k)
    (hnot : ¬ p ∣ jacobsthal M) (h : BlocksWindow M (k * p - 1)) :
    BlocksWindow M (k * p) := by
  have hprev := (blocks_iff hM).1 h
  have hkp : 0 < k * p := Nat.mul_pos hk hp
  apply (blocks_iff hM).2
  by_contra! hnext
  have heq : jacobsthal M = k * p := by omega
  exact hnot (heq ▸ Nat.dvd_mul_left p k)

/-- For the first positive multiple of the next prime, the existence of a blocked
window one shorter forces the existence of a blocked window of that length. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n →
  let M := ∏ i ∈ Finset.range (n - 1), Nat.nth Nat.Prime (i + 1)
  let p := Nat.nth Nat.Prime n
  (∃ a < M, ∀ i : ℕ, a < i → i ≤ a + (p - 1) → ¬ i.Coprime M) →
  ∃ a < M, ∀ i : ℕ, a < i → i ≤ a + p → ¬ i.Coprime M

/-- The window-extension property for higher multiples within one odd primorial period. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ k : ℕ, 2 ≤ k →
  let M := ∏ i ∈ Finset.range (n - 1), Nat.nth Nat.Prime (i + 1)
  let p := Nat.nth Nat.Prime n
  k * p ≤ M →
  (∃ a < M, ∀ i : ℕ, a < i → i ≤ a + (k * p - 1) → ¬ i.Coprime M) →
  ∃ a < M, ∀ i : ℕ, a < i → i ≤ a + k * p → ¬ i.Coprime M

/-- The original coprimality assertion is equivalent to the two window-extension
properties on the odd primorial. Each search for a blocked window uses only one period. -/
theorem coprimality_iff :
    (∀ n : ℕ, 1 ≤ n → (jacobsthal (primorialN n)).gcd (Nat.nth Nat.Prime n) = 1) ↔
      H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro n hn
      have h1 : 1 ≤ n := by omega
      change BlocksWindow (oddPrimorial n) (Nat.nth Nat.Prime n - 1) →
        BlocksWindow (oddPrimorial n) (Nat.nth Nat.Prime n)
      simpa only [one_mul] using extend_of_no_divisor (oddPrimorial_pos n)
        (Nat.prime_nth_prime n).pos (k := 1) (by decide) ((gcd_iff h1).1 (h n h1))
    · intro n hn k hk
      change k * Nat.nth Nat.Prime n ≤ oddPrimorial n →
        BlocksWindow (oddPrimorial n) (k * Nat.nth Nat.Prime n - 1) →
        BlocksWindow (oddPrimorial n) (k * Nat.nth Nat.Prime n)
      intro _
      have h1 : 1 ≤ n := by omega
      exact extend_of_no_divisor (oddPrimorial_pos n) (Nat.prime_nth_prime n).pos
        (k := k) (by omega) ((gcd_iff h1).1 (h n h1))
  · rintro ⟨hs, hl⟩ n hn
    by_cases hsmall : n ≤ 4
    · exact first_cases hn hsmall
    have hlarge : 5 ≤ n := by omega
    apply (gcd_iff hn).2
    rintro ⟨k, hk⟩
    rw [Nat.mul_comm] at hk
    have hpos := (jacobsthal_spec (oddPrimorial_pos n)).1
    have hkpos : 0 < k := by
      by_contra! hzero
      rw [show k = 0 by omega, zero_mul] at hk
      omega
    have hblock : BlocksWindow (oddPrimorial n) (k * Nat.nth Nat.Prime n - 1) :=
      (blocks_iff (oddPrimorial_pos n)).2 (by omega)
    have hbound : k * Nat.nth Nat.Prime n ≤ oddPrimorial n := by
      rw [← hk]
      exact jacobsthal_le_of_hits (hits_full_period (oddPrimorial_pos n))
    have hnext : BlocksWindow (oddPrimorial n) (k * Nat.nth Nat.Prime n) := by
      by_cases hone : k = 1
      · subst k
        have hs' : BlocksWindow (oddPrimorial n) (Nat.nth Nat.Prime n - 1) →
            BlocksWindow (oddPrimorial n) (Nat.nth Nat.Prime n) := hs n hlarge
        simpa only [one_mul] using hs' (by simpa only [one_mul] using hblock)
      · exact hl n hlarge k (by omega) hbound hblock
    have hlt := (blocks_iff (oddPrimorial_pos n)).1 hnext
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a319148.main := by
  intro h1 h2
  exact coprimality_iff.mpr ⟨h1, h2⟩

end OMA.R_oeis_a319148_R1
