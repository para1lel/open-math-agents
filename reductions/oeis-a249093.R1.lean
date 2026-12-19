import OMAStatements.S_oeis_a249093

-- Reduction oeis-a249093.R1 of A249093: Length of self-iteration of the Kolakoski sequence A000002
-- Credit: @para1lel (building on the run-lifting and minimal-shift descent observations of @wzwzwz9394)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of OEIS A249093 to Palindrome Existence and Palindromic Rigidity

Unconditionally proved in this file directly from `kStep`:
1. Exact run-length characterization of `kol` (`kVal (kSum r + j) = kSym r` for `j < kVal r`),
   membership `kVal i ∈ {1, 2}`, and absence of three consecutive equal terms.
2. Run-lifting (`Even d → kMatch d m → kMatch (kSum d) (kSum m + 1)`) and run-descent
   (`1 ≤ x → kMatch x 5 → ∃ d, 1 ≤ d ∧ d < x ∧ Even d ∧ x = kSum d`, and
   `Even d → kMatch (kSum d) (kSum m + 2) → kMatch d (m + 1)`).
3. Exact `sSup` evaluation `a_eq_of_kMatch` (`kMatch x r → ¬ kMatch x (r + 1) → a (x + 1) = r`).
4. Herve quantization (`kMatch x (b k + 1) → kMatch x (b (k + 1))` for all `k ≥ 1`, `x ≥ 1`).
5. Exact return spectrum from prefix recurrence: for `k = 0, 1` explicit witnesses `n = 4, 5`;
   for `k ≥ 2`, the minimal positive shift matching `b k` cannot match `b k + 1` by descent.

The remaining open conjecture (prefix recurrence of `kol`) is split into two hypotheses:
- `H1`: `kol` contains arbitrarily long palindromic factors (Dekking / Brlek-Ladouceur conjecture).
- `H2`: Quantitative palindromic rigidity (provable via iterated run-length descent): every
  palindromic factor of length `≥ 8 * m + 20` yields a prefix match of length `m` at some `n ≥ 2`.
-/

namespace OMA.R_oeis_a249093_R1

open OMA.S_oeis_a249093

private def kState (m : ℕ) : List ℕ × ℕ :=
  kStep^[m] ([1, 2, 2], 2)

private def kList (m : ℕ) : List ℕ :=
  (kState m).1

private def kSym (r : ℕ) : ℕ :=
  if r % 2 = 0 then 1 else 2

private def kVal (i : ℕ) : ℕ :=
  kol (i + 1)

private def kMatch (x m : ℕ) : Prop :=
  ∀ i : ℕ, i < m → kVal (x + i) = kVal i

private theorem kState_zero : kState 0 = ([1, 2, 2], 2) := rfl

private theorem kState_succ (m : ℕ) : kState (m + 1) = kStep (kState m) := by
  simp only [kState, Function.iterate_succ_apply']

private theorem kState_snd (m : ℕ) : (kState m).2 = m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [kState_succ, kStep, ih]

private theorem kList_succ (m : ℕ) :
    kList (m + 1) = kList m ++ List.replicate ((kList m).getD (m + 2) 0) (kSym (m + 2)) := by
  simp only [kList, kState_succ, kStep, kState_snd, kSym]

private theorem kList_prefix_succ (m : ℕ) : kList m <+: kList (m + 1) := by
  rw [kList_succ]
  exact List.prefix_append _ _

private theorem kList_prefix_of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : kList m₁ <+: kList m₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (kList_prefix_succ _)

private theorem kSym_mem (r : ℕ) : kSym r = 1 ∨ kSym r = 2 := by
  unfold kSym
  split_ifs <;> simp

private theorem kSym_ne_succ (r : ℕ) : kSym r ≠ kSym (r + 1) := by
  unfold kSym
  split_ifs <;> omega

private theorem kSym_add_even {d r : ℕ} (hd : Even d) : kSym (d + r) = kSym r := by
  obtain ⟨k, rfl⟩ := hd
  unfold kSym
  have hmod : (k + k + r) % 2 = r % 2 := by omega
  rw [hmod]

private theorem kList_inv (m : ℕ) :
    m + 3 ≤ (kList m).length ∧ ∀ x ∈ kList m, x = 1 ∨ x = 2 := by
  induction m with
  | zero =>
    constructor
    · decide
    · intro x hx
      simp only [kList, kState_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  | succ m ih =>
    rcases ih with ⟨hlen, hmem⟩
    have hlt : m + 2 < (kList m).length := by omega
    have hget : (kList m).getD (m + 2) 0 = (kList m)[m + 2] := by
      simp [List.getD_eq_getElem?_getD, hlt]
    have hval : (kList m)[m + 2] = 1 ∨ (kList m)[m + 2] = 2 :=
      hmem _ (List.getElem_mem hlt)
    rw [kList_succ, hget]
    constructor
    · rw [List.length_append, List.length_replicate]
      omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hmem x hx
      · rw [List.mem_replicate] at hx
        rw [hx.2]
        exact kSym_mem (m + 2)

private theorem kVal_eq_getElem {m i : ℕ} (hi : i < (kList m).length) :
    kVal i = (kList m)[i] := by
  have hbase : kVal i = (kList (i + 1))[i]'(by
      have := (kList_inv (i + 1)).1
      omega) := by
    change ((kList (i + 1)).getD i 0) = _
    have hlt : i < (kList (i + 1)).length := by
      have := (kList_inv (i + 1)).1
      omega
    simp [List.getD_eq_getElem?_getD, hlt]
  rw [hbase]
  rcases le_total m (i + 1) with hle | hle
  · exact ((kList_prefix_of_le hle).getElem hi).symm
  · exact (kList_prefix_of_le hle).getElem (by
      have := (kList_inv (i + 1)).1
      omega)

private theorem kVal_mem (i : ℕ) : kVal i = 1 ∨ kVal i = 2 := by
  have hlt : i < (kList (i + 1)).length := by
    have := (kList_inv (i + 1)).1
    omega
  rw [kVal_eq_getElem hlt]
  exact (kList_inv (i + 1)).2 _ (List.getElem_mem hlt)

private theorem kVal_pos (i : ℕ) : 1 ≤ kVal i := by
  rcases kVal_mem i with h | h <;> omega

private theorem kVal_le_two (i : ℕ) : kVal i ≤ 2 := by
  rcases kVal_mem i with h | h <;> omega

private theorem kVal_0 : kVal 0 = 1 := by decide
private theorem kVal_1 : kVal 1 = 2 := by decide
private theorem kVal_2 : kVal 2 = 2 := by decide
private theorem kVal_3 : kVal 3 = 1 := by decide
private theorem kVal_4 : kVal 4 = 1 := by decide
private theorem kVal_5 : kVal 5 = 2 := by decide
private theorem kVal_6 : kVal 6 = 1 := by decide

private theorem kSum_zero : kSum 0 = 0 := by
  simp [kSum]

private theorem kSum_succ (m : ℕ) : kSum (m + 1) = kSum m + kVal m := by
  simp [kSum, kVal, Finset.sum_range_succ]

private theorem kSum_1 : kSum 1 = 1 := by
  rw [kSum_succ, kSum_zero, kVal_0]

private theorem kSum_2 : kSum 2 = 3 := by
  rw [kSum_succ, kSum_1, kVal_1]

private theorem kSum_strictMono : StrictMono kSum :=
  strictMono_nat_of_lt_succ fun n => by
    rw [kSum_succ]
    have := kVal_pos n
    omega

private theorem kSum_ge_self (m : ℕ) : m ≤ kSum m := by
  induction m with
  | zero => simp [kSum_zero]
  | succ m ih =>
    rw [kSum_succ]
    have := kVal_pos m
    omega

private theorem lt_kSum_of_two_le {m : ℕ} (hm : 2 ≤ m) : m < kSum m := by
  induction hm with
  | refl =>
    rw [kSum_2]
    omega
  | @step k hk ih =>
    rw [kSum_succ]
    have := kVal_pos k
    omega

private theorem kList_length (m : ℕ) : (kList m).length = kSum (m + 2) := by
  induction m with
  | zero =>
    rw [kSum_2]
    rfl
  | succ m ih =>
    have hlt : m + 2 < (kList m).length := by
      have := (kList_inv m).1
      omega
    have hget : (kList m).getD (m + 2) 0 = kVal (m + 2) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        kVal_eq_getElem hlt]
    rw [kList_succ, List.length_append, List.length_replicate, ih, hget,
      show m + 1 + 2 = m + 2 + 1 by omega, kSum_succ (m + 2)]

private theorem kVal_run (r j : ℕ) (hj : j < kVal r) : kVal (kSum r + j) = kSym r := by
  match r with
  | 0 =>
    rw [kVal_0] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [kSum_zero, Nat.add_zero, kVal_0]
    rfl
  | 1 =>
    rw [kVal_1] at hj
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · rw [kSum_1, Nat.add_zero, kVal_1]
      rfl
    · rw [kSum_1, kVal_2]
      rfl
  | m + 2 =>
    have hlt_rep : j < kVal (m + 2) := hj
    have hlt_m : m + 2 < (kList m).length := by
      have := (kList_inv m).1
      omega
    have hget : (kList m).getD (m + 2) 0 = kVal (m + 2) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, Option.getD_some,
        kVal_eq_getElem hlt_m]
    have hlen1 : kSum (m + 2) + j < (kList (m + 1)).length := by
      rw [kList_length, show m + 1 + 2 = m + 2 + 1 by omega, kSum_succ (m + 2)]
      omega
    rw [kVal_eq_getElem hlen1]
    have hlen0 : (kList m).length = kSum (m + 2) := kList_length m
    have heq : (kList (m + 1))[kSum (m + 2) + j]'hlen1 =
        (kList m ++ List.replicate (kVal (m + 2)) (kSym (m + 2)))[(kList m).length + j]'(by
          rw [List.length_append, List.length_replicate, hlen0]
          omega) := by
      simp only [kList_succ, hget, hlen0]
    rw [heq, List.getElem_append_right (Nat.le_add_right _ _)]
    simp

private theorem kVal_kSum (r : ℕ) : kVal (kSum r) = kSym r := by
  simpa using kVal_run r 0 (by have := kVal_pos r; omega)

private theorem run_decomp (n : ℕ) : ∃ r j : ℕ, j < kVal r ∧ n = kSum r + j := by
  induction n with
  | zero =>
    exact ⟨0, 0, by rw [kVal_0]; omega, by rw [kSum_zero]⟩
  | succ n ih =>
    obtain ⟨r, j, hj, rfl⟩ := ih
    by_cases h : j + 1 < kVal r
    · exact ⟨r, j + 1, h, by omega⟩
    · refine ⟨r + 1, 0, by have := kVal_pos (r + 1); omega, ?_⟩
      rw [kSum_succ]
      omega

private theorem kVal_no_triple (i : ℕ) :
    ¬ (kVal i = kVal (i + 1) ∧ kVal (i + 1) = kVal (i + 2)) := by
  obtain ⟨r, j, hj, rfl⟩ := run_decomp i
  have hr : kVal r = 1 ∨ kVal r = 2 := kVal_mem r
  rcases hr with hr1 | hr2
  · have hj0 : j = 0 := by omega
    subst hj0
    rw [Nat.add_zero]
    have h0 : kVal (kSum r) = kSym r := kVal_kSum r
    have h1 : kVal (kSum r + 1) = kSym (r + 1) := by
      have : kSum r + 1 = kSum (r + 1) := by rw [kSum_succ, hr1]
      rw [this, kVal_kSum]
    intro h
    exact kSym_ne_succ r (h0.symm.trans (h.1.trans h1))
  · have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · rw [Nat.add_zero]
      have h1 : kVal (kSum r + 1) = kSym r := kVal_run r 1 (by omega)
      have h2 : kVal (kSum r + 2) = kSym (r + 1) := by
        have : kSum r + 2 = kSum (r + 1) := by rw [kSum_succ, hr2]
        rw [this, kVal_kSum]
      intro h
      exact kSym_ne_succ r (h1.symm.trans (h.2.trans h2))
    · have h0 : kVal (kSum r + 1) = kSym r := kVal_run r 1 (by omega)
      have h1 : kVal (kSum r + 1 + 1) = kSym (r + 1) := by
        have : kSum r + 1 + 1 = kSum (r + 1) := by rw [kSum_succ, hr2]
        rw [this, kVal_kSum]
      intro h
      exact kSym_ne_succ r (h0.symm.trans (h.1.trans h1))

private theorem kVal_kSum_add_one_eq_kSym_iff (r : ℕ) :
    kVal (kSum r + 1) = kSym r ↔ kVal r = 2 := by
  rcases kVal_mem r with hr1 | hr2
  · have h1 : kVal (kSum r + 1) = kSym (r + 1) := by
      have : kSum r + 1 = kSum (r + 1) := by rw [kSum_succ, hr1]
      rw [this, kVal_kSum]
    rw [h1, hr1]
    constructor
    · intro h
      exact False.elim (kSym_ne_succ r h.symm)
    · omega
  · rw [hr2]
    exact ⟨fun _ => rfl, fun _ => kVal_run r 1 (by omega)⟩

private theorem kMatch_mono {x m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (h : kMatch x m₂) : kMatch x m₁ :=
  fun i hi => h i (lt_of_lt_of_le hi hle)

private theorem kSum_add_of_kMatch {d m : ℕ} (h : kMatch d m) :
    ∀ j : ℕ, j ≤ m → kSum (d + j) = kSum d + kSum j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [kSum_zero]
  | succ j ih =>
    intro hj
    rw [← Nat.add_assoc, kSum_succ, kSum_succ, ih (by omega), h j (by omega)]
    omega

private theorem kMatch_lift {d m : ℕ} (hd : Even d) (h : kMatch d m) :
    kMatch (kSum d) (kSum m + 1) := by
  intro i hi
  by_cases heq : i = kSum m
  · subst heq
    rw [← kSum_add_of_kMatch h m le_rfl, kVal_kSum, kVal_kSum, kSym_add_even hd]
  · have hlt : i < kSum m := by omega
    obtain ⟨r, j, hj, rfl⟩ := run_decomp i
    have hrm : r < m := by
      by_contra hge
      have hle : kSum m ≤ kSum r := kSum_strictMono.monotone (by omega)
      omega
    have hsum : kSum d + kSum r = kSum (d + r) := (kSum_add_of_kMatch h r (by omega)).symm
    have hlen : j < kVal (d + r) := by
      rw [h r hrm]
      exact hj
    rw [← Nat.add_assoc, hsum, kVal_run (d + r) j hlen, kVal_run r j hj, kSym_add_even hd]

private theorem kMatch_five_descent {x : ℕ} (hx : 1 ≤ x) (h5 : kMatch x 5) :
    ∃ d : ℕ, 1 ≤ d ∧ d < x ∧ Even d ∧ x = kSum d := by
  have h0 : kVal x = 1 := by simpa [kVal_0] using h5 0 (by omega)
  have h1 : kVal (x + 1) = 2 := by simpa [kVal_1] using h5 1 (by omega)
  have h2 : kVal (x + 2) = 2 := by simpa [kVal_2] using h5 2 (by omega)
  have h3 : kVal (x + 3) = 1 := by simpa [kVal_3] using h5 3 (by omega)
  have h4 : kVal (x + 4) = 1 := by simpa [kVal_4] using h5 4 (by omega)
  obtain ⟨d, j, hj, hx_eq⟩ := run_decomp x
  have hsymd : kSym d = 1 := by
    have := kVal_run d j hj
    rw [← hx_eq, h0] at this
    exact this.symm
  have hd_even : Even d := by
    unfold kSym at hsymd
    have : d % 2 = 0 := by
      by_contra hne
      simp [hne] at hsymd
    exact Nat.even_iff.mpr this
  have hx1_eq : x + 1 = kSum (d + 1) := by
    by_cases hlt : j + 1 < kVal d
    · have := kVal_run d (j + 1) hlt
      have heq : kSum d + (j + 1) = x + 1 := by omega
      rw [heq, h1, hsymd] at this
      omega
    · rw [kSum_succ]
      omega
  have hd1_val : kVal (d + 1) = 2 := by
    have hsym1 : kSym (d + 1) = 2 := by
      have := kSym_ne_succ d
      rcases kSym_mem (d + 1) with h | h <;> omega
    have hstep : kVal (kSum (d + 1) + 1) = kSym (d + 1) := by
      have : kSum (d + 1) + 1 = x + 2 := by omega
      rw [this, h2, hsym1]
    exact (kVal_kSum_add_one_eq_kSym_iff (d + 1)).mp hstep
  have hx3_eq : x + 3 = kSum (d + 2) := by
    rw [kSum_succ, hd1_val]
    omega
  have hd2_val : kVal (d + 2) = 2 := by
    have hsym2 : kSym (d + 2) = 1 := by
      unfold kSym at hsymd ⊢
      have hmod : (d + 2) % 2 = d % 2 := by omega
      rwa [hmod]
    have hstep : kVal (kSum (d + 2) + 1) = kSym (d + 2) := by
      have : kSum (d + 2) + 1 = x + 4 := by omega
      rw [this, h4, hsym2]
    exact (kVal_kSum_add_one_eq_kSym_iff (d + 2)).mp hstep
  have hd_val : kVal d = 1 := by
    rcases kVal_mem d with h | h
    · exact h
    · exfalso
      exact kVal_no_triple d ⟨by rw [h, hd1_val], by rw [hd1_val, hd2_val]⟩
  have hj0 : j = 0 := by omega
  subst hj0
  rw [Nat.add_zero] at hx_eq
  have hd_pos : 1 ≤ d := by
    by_contra h0d
    have hd0 : d = 0 := by omega
    subst hd0
    rw [kSum_zero] at hx_eq
    omega
  have hd_two : 2 ≤ d := by
    obtain ⟨t, ht⟩ := hd_even
    omega
  have hd_lt : d < x := by
    rw [hx_eq]
    exact lt_kSum_of_two_le hd_two
  exact ⟨d, hd_pos, hd_lt, hd_even, hx_eq⟩

private theorem kMatch_step_descent {d m : ℕ} (hd : Even d)
    (h : kMatch (kSum d) (kSum m + 2)) : kMatch d (m + 1) := by
  intro r hr
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hprev : kMatch d r := fun t ht => ih t ht (by omega)
    have hsum : kSum (d + r) = kSum d + kSum r := kSum_add_of_kMatch hprev r le_rfl
    have hle : kSum r ≤ kSum m := kSum_strictMono.monotone (by omega)
    have heq : kVal (kSum (d + r) + 1) = kVal (kSum r + 1) := by
      have hidx : kSum d + (kSum r + 1) = kSum (d + r) + 1 := by omega
      rw [← hidx]
      exact h (kSum r + 1) (by omega)
    have hiff : kVal (d + r) = 2 ↔ kVal r = 2 := by
      rw [← kVal_kSum_add_one_eq_kSym_iff (d + r), ← kVal_kSum_add_one_eq_kSym_iff r,
        heq, kSym_add_even hd]
    rcases kVal_mem (d + r) with h1 | h1 <;> rcases kVal_mem r with h2 | h2
    · rw [h1, h2]
    · exfalso
      have := hiff.mpr h2
      omega
    · exfalso
      have := hiff.mp h1
      omega
    · rw [h1, h2]

private theorem b_0 : b 0 = 1 := rfl
private theorem b_1 : b 1 = 2 := by simp [b, kSum_1]
private theorem b_2 : b 2 = 4 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, b, b_1, kSum_2]

private theorem b_succ (k : ℕ) : b (k + 1) = kSum (b k) + 1 := by
  simp [b, Nat.add_comm]

private theorem b_strictMono : StrictMono b :=
  strictMono_nat_of_lt_succ fun k => by
    rw [b_succ]
    have := kSum_ge_self (b k)
    omega

private theorem b_ge_four {k : ℕ} (hk : 2 ≤ k) : 4 ≤ b k := by
  have := b_strictMono.monotone hk
  rwa [b_2] at this

private theorem kMatch_quantize :
    ∀ k : ℕ, 1 ≤ k → ∀ x : ℕ, 1 ≤ x → kMatch x (b k + 1) → kMatch x (b (k + 1)) := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction j with
  | zero =>
    intro x _ h3
    rw [Nat.zero_add, b_1] at h3
    rw [Nat.zero_add, show (1 : ℕ) + 1 = 2 from rfl, b_2]
    intro i hi
    by_cases hi3 : i < 3
    · exact h3 i hi3
    · have hi_eq : i = 3 := by omega
      subst hi_eq
      have h1 : kVal (x + 1) = 2 := by simpa [kVal_1] using h3 1 (by omega)
      have h2 : kVal (x + 2) = 2 := by simpa [kVal_2] using h3 2 (by omega)
      rcases kVal_mem (x + 3) with h3v | h3v
      · rw [h3v, kVal_3]
      · exfalso
        exact kVal_no_triple (x + 1) ⟨by rw [h1, h2], by rw [h2, h3v]⟩
  | succ j ih =>
    intro x hx hplus
    have hge4 : 4 ≤ b (j + 1 + 1) := b_ge_four (by omega)
    have h5 : kMatch x 5 := kMatch_mono (by omega) hplus
    obtain ⟨d, hd_pos, _, hd_even, hx_eq⟩ := kMatch_five_descent hx h5
    rw [hx_eq] at hplus ⊢
    have hdesc : kMatch d (b (j + 1) + 1) := by
      apply kMatch_step_descent hd_even
      simpa [b_succ, Nat.add_assoc] using hplus
    have hih : kMatch d (b (j + 1 + 1)) := ih d hd_pos hdesc
    have hlift : kMatch (kSum d) (kSum (b (j + 1 + 1)) + 1) := kMatch_lift hd_even hih
    simpa [b_succ] using hlift

private theorem kol_match_iff (x m : ℕ) :
    (∀ i : ℕ, 0 < i → i ≤ m → kol ((x + 1) + i - 1) = kol i) ↔ kMatch x m := by
  constructor
  · intro h i hi
    have h' := h (i + 1) (by omega) (by omega)
    have hidx : x + 1 + (i + 1) - 1 = x + i + 1 := by omega
    rw [hidx] at h'
    exact h'
  · intro h i hi_pos hi_le
    have h' := h (i - 1) (by omega)
    have h1 : x + (i - 1) + 1 = x + 1 + i - 1 := by omega
    have h2 : i - 1 + 1 = i := by omega
    simpa [kVal, h1, h2] using h'

private theorem a_eq_of_kMatch {x r : ℕ} (hm : kMatch x r) (hnm : ¬ kMatch x (r + 1)) :
    a (x + 1) = r := by
  unfold a
  have hmem : r ∈ {k : ℕ | ∀ i, 0 < i → i ≤ k → kol ((x + 1) + i - 1) = kol i} :=
    (kol_match_iff x r).mpr hm
  have hub : ∀ k ∈ {k : ℕ | ∀ i, 0 < i → i ≤ k → kol ((x + 1) + i - 1) = kol i}, k ≤ r := by
    intro k hk
    by_contra hgt
    have hk' : kMatch x k := (kol_match_iff x k).mp hk
    exact hnm (kMatch_mono (by omega) hk')
  exact IsGreatest.csSup_eq ⟨hmem, hub⟩

/-- Conjecture (Dekking / Brlek-Ladouceur): the Kolakoski sequence contains arbitrarily long
palindromic factors. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ p L : ℕ, 1 ≤ p ∧ M ≤ L ∧
    ∀ i : ℕ, i < L → kol (p + i) = kol (p + L - 1 - i)

/-- Quantitative palindromic rigidity of the Kolakoski sequence: every palindromic factor of
length at least `8 * m + 20` yields a non-trivial prefix match of length `m` starting at some
position `n ≥ 2`. -/
def H2 : Prop :=
  ∀ m p L : ℕ, 1 ≤ p → 8 * m + 20 ≤ L →
    (∀ i : ℕ, i < L → kol (p + i) = kol (p + L - 1 - i)) →
    ∃ n : ℕ, 2 ≤ n ∧ ∀ i : ℕ, 0 < i → i ≤ m → kol (n + i - 1) = kol i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249093.main := by
  classical
  intro h1 h2 k
  have hrec : ∀ m : ℕ, ∃ x : ℕ, 1 ≤ x ∧ kMatch x m := by
    intro m
    obtain ⟨p, L, hp, hL, hpal⟩ := h1 (8 * m + 20)
    obtain ⟨n, hn, hm⟩ := h2 m p L hp hL hpal
    refine ⟨n - 1, by omega, ?_⟩
    have hn_eq : n - 1 + 1 = n := by omega
    rw [← kol_match_iff, hn_eq]
    exact hm
  match k with
  | 0 =>
    refine ⟨4, by omega, ?_⟩
    rw [b_0]
    apply a_eq_of_kMatch (x := 3) (r := 1)
    · intro i hi
      have : i = 0 := by omega
      subst this
      simp [kVal_0, kVal_3]
    · intro h
      have h1 := h 1 (by omega)
      simp [kVal_1, kVal_4] at h1
  | 1 =>
    refine ⟨5, by omega, ?_⟩
    rw [b_1]
    apply a_eq_of_kMatch (x := 4) (r := 2)
    · intro i hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · simp [kVal_0, kVal_4]
      · simp [kVal_1, kVal_5]
    · intro h
      have h2 := h 2 (by omega)
      simp [kVal_2, kVal_6] at h2
  | k' + 2 =>
    have hex : ∃ x : ℕ, 1 ≤ x ∧ kMatch x (b (k' + 2)) := hrec (b (k' + 2))
    let x₀ := Nat.find hex
    have hx₀ : 1 ≤ x₀ ∧ kMatch x₀ (b (k' + 2)) := Nat.find_spec hex
    have hnot : ¬ kMatch x₀ (b (k' + 2) + 1) := by
      intro hplus
      have hge4 : 4 ≤ b (k' + 2) := b_ge_four (by omega)
      have h5 : kMatch x₀ 5 := kMatch_mono (by omega) hplus
      obtain ⟨d, hd_pos, hd_lt, hd_even, hx_eq⟩ := kMatch_five_descent hx₀.1 h5
      rw [hx_eq] at hplus
      have hdesc : kMatch d (b (k' + 1) + 1) := by
        apply kMatch_step_descent hd_even
        simpa [b_succ, Nat.add_assoc] using hplus
      have hquant : kMatch d (b (k' + 2)) := kMatch_quantize (k' + 1) (by omega) d hd_pos hdesc
      exact Nat.find_min hex hd_lt ⟨hd_pos, hquant⟩
    refine ⟨x₀ + 1, by omega, a_eq_of_kMatch hx₀.2 hnot⟩

end OMA.R_oeis_a249093_R1
