import OMAStatements.S_oeis_a238855

-- Reduction oeis-a238855.R1 of A238855: Number of all right-truncatable reversible primes in base n.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a238855_R1

open OMA.S_oeis_a238855

private theorem positive_prefix {b p d k : ℕ} (hb : 2 ≤ b)
    (hp : b ^ d ≤ p) (hk : k ≤ d) : 0 < p / b ^ k := by
  have hle : b ^ k ≤ p := (Nat.pow_le_pow_right (by omega) hk).trans hp
  exact Nat.div_pos hle (by positivity)

private theorem truncate {b p : ℕ} (hp : IsRTRP b p) (hq : 0 < p / b) :
    IsRTRP b (p / b) := by
  refine ⟨hq, fun k hk => ?_⟩
  have h : p / b / b ^ k = p / b ^ (k + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm b]
  rw [h] at hk ⊢
  exact hp.2 _ hk

private theorem bounded_of_empty_level {b d : ℕ} (hb : 2 ≤ b)
    (hempty : ∀ p : ℕ, b ^ d ≤ p → p < b ^ (d + 1) → ¬ IsRTRP b p) :
    Set.Finite {p : ℕ | IsRTRP b p} := by
  apply (Set.finite_lt_nat (b ^ d)).subset
  intro p hp
  change IsRTRP b p at hp
  change p < b ^ d
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_contra! hpd
    by_cases hlt : p < b ^ (d + 1)
    · exact hempty p hpd hlt hp
    · have hbpos : 0 < b := by omega
      have hq : b ^ d ≤ p / b := (Nat.le_div_iff_mul_le hbpos).2 (by
        rw [← pow_succ]
        exact Nat.le_of_not_gt hlt)
      have hqpos : 0 < p / b := (show 0 < b ^ d by positivity).trans_le hq
      exact (Nat.not_lt_of_ge hq) (ih _ (Nat.div_lt_self hp.1 (by omega)) (truncate hp hqpos))

private theorem prime_trial_division {p : ℕ} (hp : p.Prime) :
    (decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all
      (fun m => decide (m < 2 ∨ p % m ≠ 0))) = true := by
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, ?_⟩
  intro m hm
  rw [decide_eq_true_eq]
  by_cases hlo : m < 2
  · exact Or.inl hlo
  · exact Or.inr (fun hz => (Nat.prime_def_le_sqrt.mp hp).2 m (by omega)
      (by have := List.mem_range.mp hm; omega) (Nat.dvd_of_mod_eq_zero hz))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem small_bases (b : ℕ) (hb : 2 ≤ b) (hsmall : b ≤ 10) :
    Set.Finite {p : ℕ | IsRTRP b p} := by
  let primeTest (p : ℕ) : Bool := decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all
    (fun m => decide (m < 2 ∨ p % m ≠ 0))
  let advance (base : ℕ) (prefixes : List ℕ) : List ℕ := prefixes.flatMap fun q =>
    (List.range base).filterMap fun digit =>
      let p := base * q + digit
      if primeTest p && primeTest (rev base p) then some p else none
  let level (base : ℕ) (n : ℕ) := (advance base)^[n] [0]
  have extend {n q digit : ℕ} (hq : q ∈ level b n) (hdigit : digit < b)
      (hp : (b * q + digit).Prime ∧ (rev b (b * q + digit)).Prime) :
      b * q + digit ∈ level b (n + 1) := by
    simp only [level, Function.iterate_succ_apply'] at hq ⊢
    apply List.mem_flatMap.mpr
    refine ⟨q, hq, List.mem_filterMap.mpr ⟨digit, List.mem_range.mpr hdigit, ?_⟩⟩
    have hforward : primeTest (b * q + digit) = true := prime_trial_division hp.1
    have hreverse : primeTest (rev b (b * q + digit)) = true := prime_trial_division hp.2
    simp [hforward, hreverse]
  have sound (d p : ℕ) (hlo : b ^ d ≤ p) (hhi : p < b ^ (d + 1))
      (hp : IsRTRP b p) : p ∈ level b (d + 1) := by
    induction d generalizing p with
    | zero =>
      have hprime := hp.2 0 (by simpa using hp.1)
      simpa using extend (n := 0) (q := 0) (digit := p) (by simp [level])
        (by simpa using hhi) (by simpa using hprime)
    | succ d ih =>
      have hbpos : 0 < b := by omega
      have hqlo : b ^ d ≤ p / b := (Nat.le_div_iff_mul_le hbpos).2 (by
        rwa [← pow_succ])
      have hqhi : p / b < b ^ (d + 1) := (Nat.div_lt_iff_lt_mul hbpos).2 (by
        rwa [← pow_succ])
      have hqpos : 0 < p / b := (show 0 < b ^ d by positivity).trans_le hqlo
      have hq := ih _ hqlo hqhi (truncate hp hqpos)
      have hpEq : b * (p / b) + p % b = p := by
        simpa [Nat.mul_comm] using Nat.div_add_mod p b
      have hprime : p.Prime ∧ (rev b p).Prime := by
        simpa using hp.2 0 (by simpa using hp.1)
      have hmem := extend (n := d + 1) (q := p / b) (digit := p % b) hq (Nat.mod_lt p hbpos)
        (by rw [hpEq]; exact hprime)
      rwa [hpEq] at hmem
  have dead (base : ℕ) : advance base [] = [] := rfl
  have hempty : level b 6 = [] := by
    change advance b (advance b (advance b (advance b (advance b (advance b [0]))))) = []
    interval_cases b
    · rw [show advance 2 [0] = [] by unfold advance; decide +kernel] <;> simp only [dead]
    · rw [show advance 3 [0] = [2] by unfold advance; decide +kernel,
          show advance 3 [2] = [7] by unfold advance; decide +kernel,
          show advance 3 [7] = [23] by unfold advance; decide +kernel,
          show advance 3 [23] = [] by unfold advance; decide +kernel] <;> simp only [dead]
    · rw [show advance 4 [0] = [2, 3] by unfold advance; decide +kernel,
          show advance 4 [2, 3] = [13] by unfold advance; decide +kernel,
          show advance 4 [13] = [53] by unfold advance; decide +kernel,
          show advance 4 [53] = [] by unfold advance; decide +kernel] <;> simp only [dead]
    · rw [show advance 5 [0] = [2, 3] by unfold advance; decide +kernel,
          show advance 5 [2, 3] = [11, 13, 17, 19] by unfold advance; decide +kernel,
          show advance 5 [11, 13, 17, 19] = [59, 67, 89, 97] by unfold advance; decide +kernel,
          show advance 5 [59, 67, 89, 97] = [337, 449] by unfold advance; decide +kernel,
          show advance 5 [337, 449] = [] by unfold advance; decide +kernel]
      simp only [dead]
    · rw [show advance 6 [0] = [2, 3, 5] by unfold advance; decide +kernel,
          show advance 6 [2, 3, 5] = [31] by unfold advance; decide +kernel,
          show advance 6 [31] = [191] by unfold advance; decide +kernel,
          show advance 6 [191] = [] by unfold advance; decide +kernel]
      simp only [dead]
    · rw [show advance 7 [0] = [2, 3, 5] by unfold advance; decide +kernel,
          show advance 7 [2, 3, 5] = [17, 19, 23, 37, 41] by unfold advance; decide +kernel,
          show advance 7 [17, 19, 23, 37, 41] = [137, 139, 167] by unfold advance; decide +kernel,
          show advance 7 [137, 139, 167] = [1171] by unfold advance; decide +kernel,
          show advance 7 [1171] = [] by unfold advance; decide +kernel]
      simp only [dead]
    · rw [show advance 8 [0] = [2, 3, 5, 7] by unfold advance; decide +kernel,
          show advance 8 [2, 3, 5, 7] = [29, 31, 41, 43, 47, 59, 61] by unfold advance; decide +kernel,
          show advance 8 [29, 31, 41, 43, 47, 59, 61] = [233, 239, 251, 349, 383, 479, 491] by
            unfold advance; decide +kernel,
          show advance 8 [233, 239, 251, 349, 383, 479, 491] = [1871, 2011, 2797, 3833, 3929] by
            unfold advance; decide +kernel,
          show advance 8 [1871, 2011, 2797, 3833, 3929] = [30671] by unfold advance; decide +kernel,
          show advance 8 [30671] = [] by unfold advance; decide +kernel]
    · rw [show advance 9 [0] = [2, 3, 5, 7] by unfold advance; decide +kernel,
          show advance 9 [2, 3, 5, 7] = [19, 23, 47, 67, 71] by unfold advance; decide +kernel,
          show advance 9 [19, 23, 47, 67, 71] = [173, 179, 607, 641, 647] by
            unfold advance; decide +kernel,
          show advance 9 [173, 179, 607, 641, 647] = [1619, 5471, 5827] by unfold advance; decide +kernel,
          show advance 9 [1619, 5471, 5827] = [] by unfold advance; decide +kernel] <;> simp only [dead]
    · rw [show advance 10 [0] = [2, 3, 5, 7] by unfold advance; decide +kernel,
          show advance 10 [2, 3, 5, 7] = [31, 37, 71, 73, 79] by unfold advance; decide +kernel,
          show advance 10 [31, 37, 71, 73, 79] = [311, 313, 373, 733, 739, 797] by
            unfold advance; decide +kernel,
          show advance 10 [311, 313, 373, 733, 739, 797] = [3733] by unfold advance; decide +kernel,
          show advance 10 [3733] = [] by unfold advance; decide +kernel] <;> simp only [dead]
  apply bounded_of_empty_level (d := 5) hb
  intro p hlo hhi hp
  have hm := sound 5 p hlo hhi hp
  rw [hempty] at hm
  exact List.not_mem_nil hm

private theorem odd_prefix {b p d k : ℕ} (hb : 11 ≤ b)
    (hp : IsRTRP b p) (hlo : b ^ d ≤ p) (hk : k < d) :
    (p / b ^ k) % 2 = 1 := by
  have hlarge : b ≤ p / b ^ k := (Nat.le_div_iff_mul_le (by positivity)).2 (by
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (show k + 1 ≤ d by omega)).trans hlo)
  exact ((hp.2 k (by omega)).1.eq_two_or_odd).resolve_left (by omega)

private theorem digit_mod_two (b q : ℕ) :
    (q % b % 2 + ((b % 2) * (q / b % 2)) % 2) % 2 = q % 2 := by
  have h := congrArg (fun n : ℕ => n % 2) (Nat.mod_add_div q b)
  change (q % b + b * (q / b)) % 2 = q % 2 at h
  rw [Nat.add_mod, Nat.mul_mod] at h
  exact h

/-- In every remaining even base, some level has no prime-reversible path
among words with odd digits following the leading digit. -/
def H1 : Prop :=
  ∀ b : ℕ, 11 ≤ b → b % 2 = 0 → ∃ d : ℕ, 2 ≤ d ∧
    ∀ p : ℕ, b ^ d ≤ p → p < b ^ (d + 1) →
      (∀ k < d, (p / b ^ k % b) % 2 = 1) →
      ∃ k < d + 1, ¬ ((p / b ^ k).Prime ∧ (rev b (p / b ^ k)).Prime)

/-- In every remaining odd base, the digits after the second digit can
all be restricted to even digits. -/
def H2 : Prop :=
  ∀ b : ℕ, 11 ≤ b → b % 2 = 1 → ∃ d : ℕ, 2 ≤ d ∧
    ∀ p : ℕ, b ^ d ≤ p → p < b ^ (d + 1) →
      (∀ k : ℕ, k + 1 < d → (p / b ^ k % b) % 2 = 0) →
      ∃ k < d + 1, ¬ ((p / b ^ k).Prime ∧ (rev b (p / b ^ k)).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238855.main := by
  intro evenObstruction oddObstruction b hb
  by_cases hsmall : b ≤ 10
  · exact small_bases b hb hsmall
  have hbig : 11 ≤ b := by omega
  rcases Nat.mod_two_eq_zero_or_one b with heven | hodd
  · obtain ⟨d, _, obstruct⟩ := evenObstruction b hbig heven
    apply bounded_of_empty_level (d := d) hb
    intro p hlo hhi hp
    have digits : ∀ k < d, (p / b ^ k % b) % 2 = 1 := by
      intro k hk
      simpa [heven] using (digit_mod_two b (p / b ^ k)).trans (odd_prefix hbig hp hlo hk)
    obtain ⟨k, hk, hbad⟩ := obstruct p hlo hhi digits
    exact hbad (hp.2 k (positive_prefix hb hlo (by omega)))
  · obtain ⟨d, _, obstruct⟩ := oddObstruction b hbig hodd
    apply bounded_of_empty_level (d := d) hb
    intro p hlo hhi hp
    have digits : ∀ k : ℕ, k + 1 < d → (p / b ^ k % b) % 2 = 0 := by
      intro k hk
      have hnext : p / b ^ k / b % 2 = 1 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
        exact odd_prefix hbig hp hlo hk
      have h := digit_mod_two b (p / b ^ k)
      rw [hodd, hnext, odd_prefix hbig hp hlo (by omega), Nat.one_mul] at h
      omega
    obtain ⟨k, hk, hbad⟩ := obstruct p hlo hhi digits
    exact hbad (hp.2 k (positive_prefix hb hlo (by omega)))

end OMA.R_oeis_a238855_R1
