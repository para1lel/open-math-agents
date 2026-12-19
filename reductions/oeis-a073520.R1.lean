import OMAStatements.S_oeis_a073520

-- Reduction oeis-a073520.R1 of A073520: Smallest magic constant for any n X n magic square made from consecutive primes, or 0 if no such magic square exists.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OEIS A073520: Structural reduction, explicit base cases n = 5..8, and ANT/combinatorial split

Let `nthPrime k = Nat.nth Nat.Prime k` (0-indexed: `nthPrime 0 = 2`, `nthPrime 1 = 3`, ...),
and define `blockSum n s = ∑ k ∈ Finset.range (n ^ 2), nthPrime (s + k)`.

This reduction proves unconditionally:
1. **Necessity & parity exclusion of `p_0 = 2`**: For every `n ≥ 2`, any `n × n` magic square
   of `n^2` consecutive primes starting at `s` cannot contain `2` (so `1 ≤ s`, proved by
   comparing row parities), satisfies `blockSum n s = n * c` (by double-counting the bijection),
   and hence satisfies `HasConsecPrimeMagicConstant n c → IsCandidateConstant n c`.
2. **Unified congruence & order-isomorphism**: For every `n ≥ 1`,
   `IsCandidateConstant n c ↔ ∃ s, IsAdmissibleStart n s ∧ blockSum n s = n * c`,
   where `IsAdmissibleStart n s := 1 ≤ s ∧ 2 * n ∣ blockSum n s + n ^ 2`.
   Moreover, `blockSum n` is strictly increasing in `s`, so the least candidate constant is
   precisely `blockSum n s₀ / n` for the least admissible start `s₀`, and if that block admits
   a magic square then `blockSum n s₀ / n` is simultaneously the least magic constant.
3. **Explicit verified base cases `n = 5, 6, 7, 8`**: Using a kernel-verified table of the first
   85 primes (`2..439`) and explicit consecutive-prime magic squares, the full conjecture is
   proved unconditionally for `n = 5` (`s₀ = 5, c = 313`), `n = 6` (`s₀ = 3, c = 484`),
   `n = 7` (`s₀ = 3, c = 797`), and `n = 8` (`s₀ = 21, c = 2016`).

The remaining content for `n ≥ 9` splits cleanly into two orthogonal hypotheses:
* `H1` (Pure Analytic Number Theory — no magic squares): every `n ≥ 9` admits an admissible
  block of `n^2` consecutive odd primes (`1 ≤ s` with `2 * n ∣ blockSum n s + n ^ 2`).
  This is unconditionally true in the literature by Shiu's (2000) theorem on strings of
  congruent primes (`p_{s+k} ≡ 1 [MOD 2n]`).
* `H2` (Combinatorial Magic-Square Realizability): for every `n ≥ 9`, the least admissible
  block of `n^2` consecutive odd primes can be arranged into an `n × n` magic square.
-/

namespace OMA.R_oeis_a073520_R1

open OMA.S_oeis_a073520

/-- Sum of `n^2` consecutive primes starting at 0-based index `s`. -/
private noncomputable def blockSum (n s : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n ^ 2), nthPrime (s + k)

/-- Starting index `s` is admissible for an `n × n` consecutive-prime magic square iff
`1 ≤ s` (excluding `2`) and `2 * n ∣ blockSum n s + n ^ 2` (equivalently `n ∣ blockSum n s`
and `blockSum n s / n ≡ n [MOD 2]`). -/
private def IsAdmissibleStart (n s : ℕ) : Prop :=
  1 ≤ s ∧ 2 * n ∣ blockSum n s + n ^ 2

/-! ## Section 1: Basic properties of `nthPrime` and `blockSum` -/

private lemma nthPrime_prime (k : ℕ) : Nat.Prime (nthPrime k) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nthPrime_zero : nthPrime 0 = 2 := by
  have hcnt : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  have h := Nat.nth_count Nat.prime_two
  rw [hcnt] at h
  exact h

private lemma nthPrime_odd {k : ℕ} (hk : 1 ≤ k) : nthPrime k % 2 = 1 := by
  have hp : Nat.Prime (nthPrime k) := nthPrime_prime k
  have hgt : 2 < nthPrime k := by
    rw [← nthPrime_zero]
    exact nthPrime_strictMono (by omega)
  have hne2 : nthPrime k ≠ 2 := by omega
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact (hne2 h2).elim
  · exact hodd

private lemma blockSum_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (blockSum n) := by
  refine strictMono_nat_of_lt_succ fun s => ?_
  unfold blockSum
  have hpos : 0 < n ^ 2 := by positivity
  have h1 : ∑ k ∈ Finset.range (n ^ 2), nthPrime (s + k) + nthPrime (s + n ^ 2) =
      nthPrime s + ∑ k ∈ Finset.range (n ^ 2), nthPrime (s + 1 + k) := by
    have hL : ∑ k ∈ Finset.range (n ^ 2 + 1), nthPrime (s + k) =
        ∑ k ∈ Finset.range (n ^ 2), nthPrime (s + k) + nthPrime (s + n ^ 2) :=
      Finset.sum_range_succ _ _
    have hR : ∑ k ∈ Finset.range (n ^ 2 + 1), nthPrime (s + k) =
        nthPrime s + ∑ k ∈ Finset.range (n ^ 2), nthPrime (s + 1 + k) := by
      rw [Finset.sum_range_succ', add_zero, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      omega
    linarith
  have hlt : nthPrime s < nthPrime (s + n ^ 2) := nthPrime_strictMono (by omega)
  omega

private lemma blockSum_zero_mod_two {n : ℕ} (hn : 1 ≤ n) :
    blockSum n 0 % 2 = (n ^ 2 + 1) % 2 := by
  unfold blockSum
  have hsum_odd : ∀ m : ℕ, (∑ k ∈ Finset.range m, nthPrime (k + 1)) % 2 = m % 2 := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih, nthPrime_odd (by omega)]
      omega
  have hpos : 0 < n ^ 2 := by positivity
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ^ 2 ≠ 0)
  rw [hm, Finset.sum_range_succ']
  simp only [zero_add, nthPrime_zero]
  rw [Nat.add_mod, hsum_odd m]
  omega

private lemma blockSum_pos_mod_two {n s : ℕ} (hs : 1 ≤ s) :
    blockSum n s % 2 = n ^ 2 % 2 := by
  unfold blockSum
  have hgen : ∀ m : ℕ, (∑ k ∈ Finset.range m, nthPrime (s + k)) % 2 = m % 2 := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih, nthPrime_odd (by omega)]
      omega
  exact hgen (n ^ 2)

/-! ## Section 2: Necessity, parity exclusion of `2`, and candidate equivalence -/

private lemma hasConsecPrimeMagicConstant_imp_isCandidateConstant {n c : ℕ} (hn : 2 ≤ n)
    (h : HasConsecPrimeMagicConstant n c) : IsCandidateConstant n c := by
  obtain ⟨M, ⟨s, hbij⟩, hrows, _, _, _⟩ := h
  -- First prove the total sum of M equals both n * c and blockSum n s
  have htot_rows : ∑ p : Fin n × Fin n, M p.1 p.2 = n * c := by
    rw [Fintype.sum_prod_type]
    simp_rw [hrows, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have htot_block : ∑ p : Fin n × Fin n, M p.1 p.2 = blockSum n s := by
    unfold blockSum
    have hmap : ∀ p : Fin n × Fin n, ∃ k ∈ Finset.range (n ^ 2), M p.1 p.2 = nthPrime (s + k) := by
      intro p
      have hmem : M p.1 p.2 ∈ Set.image nthPrime (Set.Ico s (s + n ^ 2)) :=
        hbij.mapsTo (Set.mem_univ p)
      obtain ⟨t, ht, hteq⟩ := hmem
      refine ⟨t - s, Finset.mem_range.mpr (by have := ht.1; have := ht.2; omega), ?_⟩
      rw [Nat.add_sub_of_le ht.1, hteq]
    choose idx hidx_mem hidx_eq using hmap
    refine Finset.sum_bij (fun p _ => idx p) ?_ ?_ ?_ ?_
    · intro p _; exact hidx_mem p
    · intro p₁ _ p₂ _ heq
      apply hbij.injOn (Set.mem_univ p₁) (Set.mem_univ p₂)
      dsimp only
      rw [hidx_eq p₁, hidx_eq p₂, heq]
    · intro k hk
      have hk_lt : k < n ^ 2 := Finset.mem_range.mp hk
      have hmem : nthPrime (s + k) ∈ Set.image nthPrime (Set.Ico s (s + n ^ 2)) :=
        ⟨s + k, ⟨Nat.le_add_right s k, by omega⟩, rfl⟩
      obtain ⟨p, _, hp⟩ := hbij.surjOn hmem
      refine ⟨p, Finset.mem_univ p, ?_⟩
      have heq : nthPrime (s + idx p) = nthPrime (s + k) := by
        rw [← hidx_eq p]; exact hp
      have hadd := nthPrime_strictMono.injective heq
      omega
    · intro p _; exact hidx_eq p
  have hsum_eq : blockSum n s = n * c := by linarith
  -- Next prove 1 ≤ s (cannot contain p_0 = 2, otherwise row containing 2 has wrong parity)
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    subst hs_eq
    have h2mem : nthPrime 0 ∈ Set.image nthPrime (Set.Ico 0 (0 + n ^ 2)) :=
      ⟨0, ⟨le_refl 0, by positivity⟩, rfl⟩
    obtain ⟨⟨i₀, j₀⟩, _, hij₀⟩ := hbij.surjOn h2mem
    dsimp only at hij₀
    -- Pick a different row i₁ ≠ i₀
    let i₁ : Fin n := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi_ne : i₁ ≠ i₀ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [i₁] at hval
      split_ifs at hval with h0 <;> dsimp only at hval <;> omega
    -- Every entry in row i₁ is an odd prime (since it cannot be M i₀ j₀ = 2)
    have hrow1_odd : ∀ j : Fin n, M i₁ j % 2 = 1 := by
      intro j
      have hmem : M i₁ j ∈ Set.image nthPrime (Set.Ico 0 (0 + n ^ 2)) :=
        hbij.mapsTo (Set.mem_univ (i₁, j))
      obtain ⟨t, _, ht⟩ := hmem
      have ht0 : t ≠ 0 := by
        intro h0
        subst h0
        have heq : M i₁ j = M i₀ j₀ := by rw [← ht, hij₀]
        have hpair : (i₁, j) = (i₀, j₀) := hbij.injOn (Set.mem_univ _) (Set.mem_univ _) heq
        exact hi_ne (congrArg Prod.fst hpair)
      rw [← ht]
      exact nthPrime_odd (by omega)
    -- Every entry in row i₀ except j₀ is an odd prime, while M i₀ j₀ = 2
    have hrow0_odd : ∀ j : Fin n, j ≠ j₀ → M i₀ j % 2 = 1 := by
      intro j hj
      have hmem : M i₀ j ∈ Set.image nthPrime (Set.Ico 0 (0 + n ^ 2)) :=
        hbij.mapsTo (Set.mem_univ (i₀, j))
      obtain ⟨t, _, ht⟩ := hmem
      have ht0 : t ≠ 0 := by
        intro h0
        subst h0
        have heq : M i₀ j = M i₀ j₀ := by rw [← ht, hij₀]
        have hpair : (i₀, j) = (i₀, j₀) := hbij.injOn (Set.mem_univ _) (Set.mem_univ _) heq
        exact hj (congrArg Prod.snd hpair)
      rw [← ht]
      exact nthPrime_odd (by omega)
    -- Parity of sum of a function whose values are all ≡ 1 (mod 2)
    have hsum_mod2 : ∀ (S : Finset (Fin n)) (g : Fin n → ℕ),
        (∀ j ∈ S, g j % 2 = 1) → (∑ j ∈ S, g j) % 2 = S.card % 2 := by
      classical
      intro S g hg
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mod,
          hg a (Finset.mem_insert_self a S),
          ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))]
        omega
    have hc1 : c % 2 = n % 2 := by
      rw [← hrows i₁, hsum_mod2 Finset.univ (fun j => M i₁ j) (fun j _ => hrow1_odd j),
        Finset.card_univ, Fintype.card_fin]
    have hc0 : c % 2 = (n - 1) % 2 := by
      rw [← hrows i₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hM0 : M i₀ j₀ = 2 := by rw [hij₀, nthPrime_zero]
      rw [hM0, Nat.add_mod,
        hsum_mod2 (Finset.univ.erase j₀) (fun j => M i₀ j)
          (fun j hj => hrow0_odd j (Finset.mem_erase.mp hj).1),
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      omega
    omega
  -- Now row 0 consists entirely of odd primes, so c % 2 = n % 2
  have hc_par : c % 2 = n % 2 := by
    have hrow0 : ∀ j : Fin n, M ⟨0, by omega⟩ j % 2 = 1 := by
      intro j
      have hmem : M ⟨0, by omega⟩ j ∈ Set.image nthPrime (Set.Ico s (s + n ^ 2)) :=
        hbij.mapsTo (Set.mem_univ (⟨0, by omega⟩, j))
      obtain ⟨t, ht, hteq⟩ := hmem
      rw [← hteq]
      exact nthPrime_odd (by have := ht.1; omega)
    have hsum_mod2 : ∀ (S : Finset (Fin n)) (g : Fin n → ℕ),
        (∀ j ∈ S, g j % 2 = 1) → (∑ j ∈ S, g j) % 2 = S.card % 2 := by
      classical
      intro S g hg
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mod,
          hg a (Finset.mem_insert_self a S),
          ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))]
        omega
    rw [← hrows ⟨0, by omega⟩,
      hsum_mod2 Finset.univ (fun j => M ⟨0, by omega⟩ j) (fun j _ => hrow0 j),
      Finset.card_univ, Fintype.card_fin]
  exact ⟨hc_par, s, hsum_eq⟩

private lemma isCandidateConstant_iff_admissibleStart {n c : ℕ} (hn : 1 ≤ n) :
    IsCandidateConstant n c ↔ ∃ s : ℕ, IsAdmissibleStart n s ∧ blockSum n s = n * c := by
  constructor
  · rintro ⟨hpar, s, hsum⟩
    have hs_pos : 1 ≤ s := by
      by_contra hs0
      have h0 : s = 0 := by omega
      subst h0
      have hmod := blockSum_zero_mod_two hn
      have hsum' : blockSum n 0 = n * c := hsum
      rw [hsum'] at hmod
      have hnc : (n * c) % 2 = (n ^ 2) % 2 := by
        rw [sq, Nat.mul_mod n c, Nat.mul_mod n n, hpar]
      omega
    have hdvd : 2 * n ∣ blockSum n s + n ^ 2 := by
      have hsum' : blockSum n s = n * c := hsum
      rw [hsum']
      have h2 : 2 ∣ c + n := by omega
      obtain ⟨q, hq⟩ := h2
      refine ⟨q, ?_⟩
      calc n * c + n ^ 2 = n * (c + n) := by ring
        _ = n * (2 * q) := by rw [hq]
        _ = 2 * n * q := by ring
    exact ⟨s, ⟨hs_pos, hdvd⟩, hsum⟩
  · rintro ⟨s, ⟨_, hdvd⟩, hsum⟩
    refine ⟨?_, s, hsum⟩
    rw [hsum] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    have heq : n * (c + n) = n * (2 * q) := by
      calc n * (c + n) = n * c + n ^ 2 := by ring
        _ = 2 * n * q := hq
        _ = n * (2 * q) := by ring
    have hcn : c + n = 2 * q := Nat.eq_of_mul_eq_mul_left (by omega) heq
    omega

private lemma blockSum_div_of_admissibleStart {n s : ℕ} (_hn : 1 ≤ n) (hs : IsAdmissibleStart n s) :
    n * (blockSum n s / n) = blockSum n s := by
  obtain ⟨_, hdvd⟩ := hs
  obtain ⟨q, hq⟩ := hdvd
  have hndvd : n ∣ blockSum n s := by
    have h1 : n ∣ blockSum n s + n ^ 2 := ⟨2 * q, by linarith⟩
    have h2 : n ∣ n ^ 2 := ⟨n, by ring⟩
    exact (Nat.dvd_add_left h2).mp h1
  exact Nat.mul_div_cancel' hndvd

private lemma isLeast_of_least_admissibleStart {n s₀ : ℕ} (hn : 2 ≤ n)
    (hleast : IsLeast { t : ℕ | IsAdmissibleStart n t } s₀)
    (hmagic : ∃ M : Fin n → Fin n → ℕ, IsConsecPrimeMagicSquare n M (blockSum n s₀ / n)) :
    let c := blockSum n s₀ / n
    IsLeast { m : ℕ | HasConsecPrimeMagicConstant n m } c ∧
    IsLeast { m : ℕ | IsCandidateConstant n m } c := by
  intro c
  have hmul : n * c = blockSum n s₀ := blockSum_div_of_admissibleStart (by omega) hleast.1
  have hcand_c : IsCandidateConstant n c :=
    (isCandidateConstant_iff_admissibleStart (by omega)).mpr ⟨s₀, hleast.1, hmul.symm⟩
  have hcand_lb : ∀ m : ℕ, IsCandidateConstant n m → c ≤ m := by
    intro m hm
    obtain ⟨s, hs_adm, hs_eq⟩ := (isCandidateConstant_iff_admissibleStart (by omega)).mp hm
    have hs_ge : s₀ ≤ s := hleast.2 hs_adm
    have hsum_le : blockSum n s₀ ≤ blockSum n s := (blockSum_strictMono (by omega)).monotone hs_ge
    rw [← hmul, hs_eq] at hsum_le
    exact Nat.le_of_mul_le_mul_left hsum_le (by omega)
  refine ⟨⟨hmagic, ?_⟩, ⟨hcand_c, ?_⟩⟩
  · intro m hm
    exact hcand_lb m (hasConsecPrimeMagicConstant_imp_isCandidateConstant hn hm)
  · intro m hm
    exact hcand_lb m hm

/-! ## Section 3: Kernel-verified prime table (`p_0..p_84 = 2..439`) and explicit orders `n = 5..8` -/

private def hasDivisorFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivisorFrom n (d + 1) fuel

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false else !hasDivisorFrom n 2 n

private lemma hasDivisorFrom_false_iff (n d fuel : ℕ) (hd : 2 ≤ d) (hfuel : n ≤ d + fuel) :
    hasDivisorFrom n d fuel = false ↔ ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [hasDivisorFrom, true_iff]
    intro k hdk hk2
    have : n < k * k := by nlinarith
    omega
  | succ fuel ih =>
    unfold hasDivisorFrom
    split_ifs with hgt hdvd
    · simp only [true_iff]
      intro k hdk hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [false_iff]
      intro hall
      exact hall d (le_refl d) (Nat.not_lt.mp hgt) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdvd))
    · rw [ih (d + 1) (by omega) (by omega)]
      constructor
      · intro h k hdk hk2
        by_cases hkd : k = d
        · subst hkd
          intro hdiv
          exact hdvd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdiv))
        · exact h k (by omega) hk2
      · intro h k hdk hk2
        exact h k (by omega) hk2

private lemma isPrimeBool_eq_true_iff (n : ℕ) : isPrimeBool n = true ↔ Nat.Prime n := by
  unfold isPrimeBool
  split_ifs with hlt
  · simp only [false_iff]
    intro hp
    have := hp.two_le
    omega
  · simp only [Bool.not_eq_true']
    rw [hasDivisorFrom_false_iff n 2 n (le_refl 2) (by omega)]
    constructor
    · intro hno
      have hne1 : n ≠ 1 := by omega
      have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hm_ge2 : 2 ≤ n.minFac := (Nat.minFac_prime hne1).two_le
      by_cases hmeq : n.minFac = n
      · rw [← hmeq]; exact Nat.minFac_prime hne1
      · have hsq : n.minFac * n.minFac ≤ n := by
          have := Nat.minFac_sq_le_self (by omega : 0 < n) (by
            intro hp
            exact hmeq (Nat.Prime.minFac_eq hp))
          simpa [sq] using this
        exact (hno n.minFac hm_ge2 hsq hm_dvd).elim
    · intro hp k hk2 hk2le hdvd
      rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl
      · omega
      · nlinarith

private lemma list_eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x : ℕ, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr (List.mem_cons_self)
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have := (hmem a).mp (List.mem_cons_self)
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha'
        · rfl
        · rcases hb with rfl | hb'
          · rfl
          · have hlt1 : b < a := h₂.1 a ha'
            have hlt2 : a < b := h₁.1 b hb'
            omega
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      intro x
      constructor
      · intro hx
        have hlt : a < x := h₁.1 x hx
        have hx2 : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem a hx)
        simp only [List.mem_cons] at hx2
        rcases hx2 with rfl | hx'
        · omega
        · exact hx'
      · intro hx
        have hlt : a < x := h₂.1 x hx
        have hx1 : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem a hx)
        simp only [List.mem_cons] at hx1
        rcases hx1 with rfl | hx'
        · omega
        · exact hx'

private lemma nthPrime_eq_filter_getElem {M k : ℕ}
    (hk : k < ((List.range M).filter isPrimeBool).length) :
    nthPrime k = ((List.range M).filter isPrimeBool)[k]'hk := by
  set L := (List.range M).filter isPrimeBool
  set p := L[k]'hk
  have hsorted : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hp_mem : p ∈ L := List.getElem_mem hk
  have hp_lt : p < M := List.mem_range.mp (List.mem_filter.mp hp_mem).1
  have hp_prime : Nat.Prime p := (isPrimeBool_eq_true_iff p).mp (List.mem_filter.mp hp_mem).2
  have htake_eq : L.take k = (List.range p).filter isPrimeBool := by
    apply list_eq_of_pairwise_lt_of_mem_iff
    · exact hsorted.sublist (List.take_sublist k L)
    · exact List.pairwise_lt_range.filter _
    · intro x
      rw [List.mem_filter, List.mem_range]
      constructor
      · intro hx
        obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
        have hik : i < k := by rw [List.length_take] at hi; omega
        have hiL : i < L.length := lt_trans hik hk
        have hxeq : L[i]'hiL = x := by simpa [List.getElem_take] using hxi
        have hmemL : x ∈ L := hxeq ▸ List.getElem_mem hiL
        have hlt : x < p := by
          rw [← hxeq]
          exact List.pairwise_iff_getElem.mp hsorted i k hiL hk hik
        exact ⟨hlt, (List.mem_filter.mp hmemL).2⟩
      · rintro ⟨hxp, hxpr⟩
        have hxL : x ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (lt_trans hxp hp_lt), hxpr⟩
        obtain ⟨i, hiL, hxi⟩ := List.mem_iff_getElem.mp hxL
        have hik : i < k := by
          by_contra hge
          have hki : k ≤ i := Nat.le_of_not_lt hge
          rcases eq_or_lt_of_le hki with rfl | hlt
          · omega
          · have : p < x := by
              rw [← hxi]
              exact List.pairwise_iff_getElem.mp hsorted k i hk hiL hlt
            omega
        rw [List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_take]; omega, by simpa [List.getElem_take] using hxi⟩
  have hcnt : Nat.count Nat.Prime p = k := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range p).filter Nat.Prime = ((List.range p).filter isPrimeBool).toFinset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
        List.mem_range, isPrimeBool_eq_true_iff]
    rw [hset, List.toFinset_card_of_nodup (List.nodup_range.filter _), ← htake_eq,
      List.length_take_of_le (Nat.le_of_lt hk)]
  have hnth := Nat.nth_count hp_prime
  rw [hcnt] at hnth
  exact hnth

private def primeList : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
   349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439]

private lemma filter_primes_440 : (List.range 440).filter isPrimeBool = primeList := by
  decide

private lemma nthPrime_eq_primeList_getD {k : ℕ} (hk : k < primeList.length) :
    nthPrime k = primeList.getD k 0 := by
  have hk' : k < ((List.range 440).filter isPrimeBool).length := by
    rw [filter_primes_440]; exact hk
  rw [nthPrime_eq_filter_getElem hk']
  simp only [filter_primes_440, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some]

private lemma blockSum_eq_primeList {n s : ℕ} (hbound : s + n ^ 2 ≤ primeList.length) :
    blockSum n s = ∑ k ∈ Finset.range (n ^ 2), primeList.getD (s + k) 0 := by
  unfold blockSum
  apply Finset.sum_congr rfl
  intro k hk
  have hk_lt : k < n ^ 2 := Finset.mem_range.mp hk
  exact nthPrime_eq_primeList_getD (by omega)

private lemma verify_case (n s c : ℕ) (perm : List ℕ)
    (hn : 2 ≤ n)
    (hbound : s + n ^ 2 ≤ primeList.length)
    (hperm_lt : ∀ idx < n * n, perm.getD idx 0 < n * n)
    (hperm_inj : ∀ a < n * n, ∀ b < n * n, perm.getD a 0 = perm.getD b 0 → a = b)
    (hleast_s : 1 ≤ s ∧ 2 * n ∣ (∑ k ∈ Finset.range (n ^ 2), primeList.getD (s + k) 0) + n ^ 2)
    (hleast_lt : ∀ t < s, ¬ (1 ≤ t ∧ 2 * n ∣ (∑ k ∈ Finset.range (n ^ 2), primeList.getD (t + k) 0) + n ^ 2))
    (hsum_c : ∑ k ∈ Finset.range (n ^ 2), primeList.getD (s + k) 0 = n * c)
    (hrows : ∀ i : Fin n, ∑ j : Fin n, primeList.getD (s + perm.getD (i.val * n + j.val) 0) 0 = c)
    (hcols : ∀ j : Fin n, ∑ i : Fin n, primeList.getD (s + perm.getD (i.val * n + j.val) 0) 0 = c)
    (hd1 : ∑ i : Fin n, primeList.getD (s + perm.getD (i.val * n + i.val) 0) 0 = c)
    (hd2 : ∑ i : Fin n, primeList.getD (s + perm.getD (i.val * n + (n - 1 - i.val)) 0) 0 = c) :
    ∃ c' : ℕ, IsLeast { m : ℕ | HasConsecPrimeMagicConstant n m } c' ∧
      IsLeast { m : ℕ | IsCandidateConstant n m } c' := by
  have hls : IsLeast { t : ℕ | IsAdmissibleStart n t } s := by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, IsAdmissibleStart, blockSum_eq_primeList hbound]
      exact hleast_s
    · intro t ht
      by_contra hlt
      have hts : t < s := Nat.lt_of_not_ge hlt
      simp only [Set.mem_ofPred_eq, IsAdmissibleStart,
        blockSum_eq_primeList (show t + n ^ 2 ≤ primeList.length by omega)] at ht
      exact hleast_lt t hts ht
  have hc_eq : blockSum n s / n = c := by
    rw [blockSum_eq_primeList hbound, hsum_c, Nat.mul_div_cancel_left c (by omega)]
  refine ⟨blockSum n s / n, isLeast_of_least_admissibleStart hn hls ?_⟩
  rw [hc_eq]
  -- Define M using the permutation offsets
  let idxFn : Fin n × Fin n → Fin (n * n) := fun p =>
    ⟨perm.getD (p.1.val * n + p.2.val) 0,
      hperm_lt _ (by
        have h1 : p.1.val ≤ n - 1 := Nat.le_sub_one_of_lt p.1.isLt
        have h2 : p.1.val * n ≤ (n - 1) * n := Nat.mul_le_mul_right n h1
        have h3 : (n - 1) * n + n = n * n := by
          cases n with
          | zero => omega
          | succ m => simp [Nat.add_mul]
        omega)⟩
  have hidx_inj : Function.Injective idxFn := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hlt1 : i₁.val * n + j₁.val < n * n := by
      have h1 : i₁.val ≤ n - 1 := Nat.le_sub_one_of_lt i₁.isLt
      have h2 : i₁.val * n ≤ (n - 1) * n := Nat.mul_le_mul_right n h1
      have h3 : (n - 1) * n + n = n * n := by
        cases n with | zero => omega | succ m => simp [Nat.add_mul]
      omega
    have hlt2 : i₂.val * n + j₂.val < n * n := by
      have h1 : i₂.val ≤ n - 1 := Nat.le_sub_one_of_lt i₂.isLt
      have h2 : i₂.val * n ≤ (n - 1) * n := Nat.mul_le_mul_right n h1
      have h3 : (n - 1) * n + n = n * n := by
        cases n with | zero => omega | succ m => simp [Nat.add_mul]
      omega
    have hflat : i₁.val * n + j₁.val = i₂.val * n + j₂.val :=
      hperm_inj _ hlt1 _ hlt2 (congrArg Fin.val heq)
    have hdiv : i₁.val = i₂.val := by
      have h1 : (i₁.val * n + j₁.val) / n = i₁.val := by
        rw [Nat.mul_comm i₁.val n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₁.isLt, add_zero]
      have h2 : (i₂.val * n + j₂.val) / n = i₂.val := by
        rw [Nat.mul_comm i₂.val n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₂.isLt, add_zero]
      rw [← h1, ← h2, hflat]
    have hmod : j₁.val = j₂.val := by
      rw [hdiv] at hflat; omega
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  have hidx_bij : Function.Bijective idxFn := by
    have hcard : Fintype.card (Fin n × Fin n) = Fintype.card (Fin (n * n)) := by
      simp [Fintype.card_prod]
    exact (Fintype.bijective_iff_injective_and_card idxFn).mpr ⟨hidx_inj, hcard⟩
  let M : Fin n → Fin n → ℕ := fun i j => nthPrime (s + (idxFn (i, j)).val)
  have hM_eq : ∀ i j : Fin n, M i j = primeList.getD (s + perm.getD (i.val * n + j.val) 0) 0 := by
    intro i j
    have hlt : (idxFn (i, j)).val < n ^ 2 := by rw [sq]; exact (idxFn (i, j)).isLt
    exact nthPrime_eq_primeList_getD (by omega)
  refine ⟨M, ⟨s, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro p _
      have hlt : (idxFn p).val < n ^ 2 := by rw [sq]; exact (idxFn p).isLt
      exact ⟨s + (idxFn p).val, ⟨Nat.le_add_right _ _, by omega⟩, rfl⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      have hadd := nthPrime_strictMono.injective heq
      dsimp only at hadd
      exact hidx_inj (Fin.ext (by omega))
    · rintro y ⟨t, ht, rfl⟩
      have hk_lt : t - s < n * n := by
        have h1 := ht.1; have h2 := ht.2; rw [sq] at h2; omega
      obtain ⟨p, hp⟩ := hidx_bij.2 ⟨t - s, hk_lt⟩
      refine ⟨p, Set.mem_univ p, ?_⟩
      change nthPrime (s + (idxFn p).val) = nthPrime t
      rw [hp]
      dsimp only
      rw [Nat.add_sub_of_le ht.1]
  · intro i
    simp_rw [hM_eq]
    exact hrows i
  · intro j
    simp_rw [hM_eq]
    exact hcols j
  · simp_rw [hM_eq]
    exact hd1
  · simp_rw [hM_eq]
    exact hd2

private def perm5 : List ℕ :=
  [12, 23, 11, 0, 14, 9, 1, 24, 22, 4, 21, 7, 6, 8, 18, 17, 16, 5, 19, 3, 2, 13, 15, 10, 20]

private def perm6 : List ℕ :=
  [11, 1, 5, 34, 26, 27, 19, 29, 9, 24, 17, 10, 14, 32, 12, 0, 23, 25,
   20, 16, 30, 13, 21, 6, 35, 22, 31, 3, 7, 4, 8, 2, 18, 28, 15, 33]

private def perm7 : List ℕ :=
  [2, 30, 32, 14, 27, 33, 31, 0, 18, 39, 48, 15, 41, 3, 21, 40, 22, 43,
   1, 29, 11, 38, 34, 4, 26, 24, 36, 9, 23, 10, 20, 19, 45, 17, 37, 46,
   16, 44, 12, 13, 7, 28, 35, 25, 5, 8, 42, 6, 47]

private def perm8 : List ℕ :=
  [34, 14, 7, 9, 61, 20, 57, 49, 12, 31, 55, 21, 1, 15, 59, 56,
   26, 32, 58, 18, 25, 24, 33, 40, 50, 43, 48, 36, 2, 35, 11, 28,
   19, 46, 38, 22, 39, 62, 23, 8, 52, 0, 29, 45, 4, 42, 17, 60,
   44, 51, 3, 54, 53, 30, 10, 5, 16, 37, 13, 47, 63, 27, 41, 6]

private lemma base_case_5 :
    ∃ c : ℕ, IsLeast { m : ℕ | HasConsecPrimeMagicConstant 5 m } c ∧
      IsLeast { m : ℕ | IsCandidateConstant 5 m } c :=
  verify_case 5 5 313 perm5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_case_6 :
    ∃ c : ℕ, IsLeast { m : ℕ | HasConsecPrimeMagicConstant 6 m } c ∧
      IsLeast { m : ℕ | IsCandidateConstant 6 m } c :=
  verify_case 6 3 484 perm6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_case_7 :
    ∃ c : ℕ, IsLeast { m : ℕ | HasConsecPrimeMagicConstant 7 m } c ∧
      IsLeast { m : ℕ | IsCandidateConstant 7 m } c :=
  verify_case 7 3 797 perm7 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma base_case_8 :
    ∃ c : ℕ, IsLeast { m : ℕ | HasConsecPrimeMagicConstant 8 m } c ∧
      IsLeast { m : ℕ | IsCandidateConstant 8 m } c :=
  verify_case 8 21 2016 perm8 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Section 4: Reduction hypotheses and main theorem -/

/-- Pure analytic number theory (no magic squares): for every `n ≥ 9`, there exists a block of
`n^2` consecutive odd primes starting at `1 ≤ s` whose sum satisfies
`2 * n ∣ (∑ k ∈ Finset.range (n ^ 2), nthPrime (s + k)) + n ^ 2`.
Follows unconditionally from Shiu's (2000) theorem on strings of congruent primes (`≡ 1 [MOD 2n]`). -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    ∃ s : ℕ, 1 ≤ s ∧ 2 * n ∣ (∑ k ∈ Finset.range (n ^ 2), nthPrime (s + k)) + n ^ 2

/-- Combinatorial magic-square realizability: for every `n ≥ 9`, the least admissible starting
index `s` admits an `n × n` consecutive-prime magic square with magic constant
`(∑ k ∈ Finset.range (n ^ 2), nthPrime (s + k)) / n`. -/
def H2 : Prop :=
  ∀ n s : ℕ, 9 ≤ n →
    IsLeast { t : ℕ | 1 ≤ t ∧ 2 * n ∣ (∑ k ∈ Finset.range (n ^ 2), nthPrime (t + k)) + n ^ 2 } s →
    ∃ M : Fin n → Fin n → ℕ,
      IsConsecPrimeMagicSquare n M ((∑ k ∈ Finset.range (n ^ 2), nthPrime (s + k)) / n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073520.main := by
  classical
  intro h1 h2 n hn
  by_cases h9 : 9 ≤ n
  · have hex : ∃ s : ℕ, IsAdmissibleStart n s := h1 n h9
    let s₀ : ℕ := Nat.find hex
    have hs₀_least : IsLeast { t : ℕ | IsAdmissibleStart n t } s₀ := by
      refine ⟨Nat.find_spec hex, fun t ht => Nat.find_min' hex ht⟩
    exact ⟨blockSum n s₀ / n, isLeast_of_least_admissibleStart (by omega) hs₀_least
      (h2 n s₀ h9 hs₀_least)⟩
  · have hcases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact base_case_5
    · exact base_case_6
    · exact base_case_7
    · exact base_case_8

end OMA.R_oeis_a073520_R1
