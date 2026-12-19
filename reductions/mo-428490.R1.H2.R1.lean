import OMAReductions.R_mo_428490_R1

-- Reduction mo-428490.R1.H2.R1 of step mo-428490.R1.H2
-- Credit: @para1lel (reusing the Lucas/Chebyshev trace identities of @treybeathard-jpg #2397451/#2397453)
-- Each H becomes its own step once this file is accepted. Proving all of them closes mo-428490.R1.H2.

/-!
# Algebraic Reduction of MO 428490 (Prime Exponents `p > 31`)

Unconditionally proved in this file:
1. Full Lucas/Chebyshev trace algebra (`V_step`, `U_step`, `trace_gap`, `trace_difference`,
   `trace_add`, `trace_composition`, `iteration_trace`), showing
   `S (±2) 7 (p - 1) = V (2 ^ p) 3` and `S (±3) 52 (p - 1) = V (3 ^ p) 4`.
2. Exact identifications with Mathlib standard sequences:
   `U n 3 = (Nat.fib (2 * n) : ℤ)` and
   `U n 4 = (Polynomial.Chebyshev.U ℤ ((n : ℤ) - 1)).eval 2`.
3. Exact positive-integer formulas and modular residues for all four families
   `N (-2) p = 2 ^ p - 1`, `N 2 p = (2 ^ p + 1) / 3`, `N 3 p = (3 ^ p + 1) / 4`,
   `N (-3) p = (3 ^ p - 1) / 2` for every odd prime `p > 31`, together with exact evaluations of
   `idx` (in particular, `N (-3) p ≡ 1 [MOD 4]` unconditionally, collapsing `a = -3` to `idx = 3`).
4. Discriminant coprimality (`Nat.Coprime N 5` for `a = ±2` and `Nat.Coprime N 12` for `a = ±3`),
   canceling `c ^ 2 - 4` from `trace_difference` to yield exact Lucas/Fibonacci/Chebyshev-U
   divisibility characterizations with zero over-strengthening.

This eliminates `S`, `V`, `idx`, `test`, and `N` completely and splits the four independent
families into `H1` (Mersenne `a = -2`, `Nat.fib`), `H2` (Wagstaff `a = 2`, `Nat.fib`),
`H3` (base-3 Wagstaff `a = 3`, `Polynomial.Chebyshev.U`), and `H4` (base-3 repunit `a = -3`,
`Polynomial.Chebyshev.U`, single unified case).
-/

namespace OMA.R_mo_428490_R1_H2_R1

open OMA.S_mo_428490

private def U : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, _ => 1
  | (k + 2), x => x * U (k + 1) x - U k x

private theorem V_step (k : ℕ) (c : ℤ) : V (k + 2) c = c * V (k + 1) c - V k c := rfl

private theorem U_step (k : ℕ) (c : ℤ) : U (k + 2) c = c * U (k + 1) c - U k c := rfl

private theorem trace_gap (c : ℤ) (k : ℕ) :
    V (k + 2) c - V k c = (c ^ 2 - 4) * U (k + 1) c := by
  induction k using Nat.twoStepInduction with
  | zero =>
    change (c * c - 2) - 2 = (c ^ 2 - 4) * 1
    ring
  | one =>
    change (c * (c * c - 2) - c) - c = (c ^ 2 - 4) * (c * 1 - 0)
    ring
  | more k h0 h1 =>
    have hv1 := V_step (k + 2) c
    have hv0 := V_step k c
    rw [U_step (k + 1)]
    linear_combination hv1 - hv0 + c * h1 - h0

private theorem trace_difference (c : ℤ) (n m : ℕ) (hn : n ≤ m) :
    V (m + n) c - V (m - n) c = (c ^ 2 - 4) * U m c * U n c := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero => simp [U]
  | one =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simpa [U, Nat.succ_eq_add_one] using trace_gap c i
  | more n hi hj =>
    have first := hi m (by omega)
    have second := hj m (by omega)
    have forward := V_step (m + n) c
    have backward := V_step (m - (n + 2)) c
    rw [show m - (n + 2) + 2 = m - n by omega,
        show m - (n + 2) + 1 = m - (n + 1) by omega] at backward
    rw [show m + (n + 2) = m + n + 2 by omega, U_step]
    rw [show m + (n + 1) = m + n + 1 by omega] at second
    linear_combination forward - backward + c * second - first

private theorem trace_add (c : ℤ) (n m : ℕ) (hn : n ≤ m) :
    V (m + n) c + V (m - n) c = V m c * V n c := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero =>
    simp [V]
    ring
  | one =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    change V (i + 2) c + V i c = V (i + 1) c * c
    rw [V_step]
    ring
  | more n hi hj =>
    have first := hi m (by omega)
    have second := hj m (by omega)
    have forward := V_step (m + n) c
    have backward := V_step (m - (n + 2)) c
    rw [show m - (n + 2) + 2 = m - n by omega,
        show m - (n + 2) + 1 = m - (n + 1) by omega] at backward
    rw [show m + (n + 2) = m + n + 2 by omega, V_step n]
    rw [show m + (n + 1) = m + n + 1 by omega] at second
    linear_combination forward + backward + c * second - first

private theorem trace_composition (c : ℤ) (n m : ℕ) :
    V (m * n) c = V m (V n c) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [V]
  | one => simp [V]
  | more m h0 h1 =>
    have pos : n ≤ (m + 1) * n := by rw [Nat.add_mul, one_mul]; omega
    have h := trace_add c n ((m + 1) * n) pos
    have hadd : (m + 1) * n + n = (m + 2) * n := by ring
    have hsub : (m + 1) * n - n = m * n := by rw [Nat.add_mul, one_mul]; omega
    rw [hadd, hsub, h0, h1] at h
    rw [V_step]
    linear_combination h

private theorem iteration_trace (a c : ℤ) (i : ℕ) :
    S a (V a.natAbs c) i = V (a.natAbs ^ (i + 1)) c := by
  induction i with
  | zero => simp [S]
  | succ i hi =>
    change V a.natAbs (S a (V a.natAbs c) i) = _
    rw [hi, ← trace_composition, pow_succ' a.natAbs (i + 1)]

private theorem fib_even_step (n : ℕ) :
    Nat.fib (2 * (n + 2)) + Nat.fib (2 * n) = 3 * Nat.fib (2 * (n + 1)) := by
  have h1 : Nat.fib (2 * n + 2) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := Nat.fib_add_two
  have h2 : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := Nat.fib_add_two
  have h3 : Nat.fib (2 * n + 4) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := Nat.fib_add_two
  have ha : 2 * (n + 2) = 2 * n + 4 := by omega
  have hb : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [ha, hb]
  omega

private theorem U_three_eq_fib (n : ℕ) : U n 3 = (Nat.fib (2 * n) : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 =>
    rw [U_step, h0, h1]
    have hstep := fib_even_step n
    have hz : ((Nat.fib (2 * (n + 2)) : ℤ)) + (Nat.fib (2 * n) : ℤ) =
        3 * (Nat.fib (2 * (n + 1)) : ℤ) := by exact_mod_cast hstep
    linarith

private theorem U_four_eq_chebyshev (n : ℕ) :
    U n 4 = (Polynomial.Chebyshev.U ℤ ((n : ℤ) - 1)).eval 2 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [U]
  | one =>
    simp [U]
  | more n h0 h1 =>
    rw [U_step, h0, h1]
    have h := congrArg (Polynomial.eval (2 : ℤ)) (Polynomial.Chebyshev.U_add_two ℤ ((n : ℤ) - 1))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at h
    have ha : (n : ℤ) - 1 + 2 = ((n + 2 : ℕ) : ℤ) - 1 := by push_cast; ring
    have hb : (n : ℤ) - 1 + 1 = ((n + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [ha, hb] at h
    linarith

private theorem pow_two_mod_five_1 (q : ℕ) : 2 ^ (4 * q + 1) % 5 = 2 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have : 2 ^ (4 * (q + 1) + 1) = 16 * 2 ^ (4 * q + 1) := by ring
    omega

private theorem pow_two_mod_five_3 (q : ℕ) : 2 ^ (4 * q + 3) % 5 = 3 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have : 2 ^ (4 * (q + 1) + 3) = 16 * 2 ^ (4 * q + 3) := by ring
    omega

private theorem pow_two_odd_mod_three (q : ℕ) : 2 ^ (2 * q + 1) % 3 = 2 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have : 2 ^ (2 * (q + 1) + 1) = 4 * 2 ^ (2 * q + 1) := by ring
    omega

private theorem pow_three_mod_sixteen_1 (q : ℕ) : 3 ^ (4 * q + 1) % 16 = 3 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have : 3 ^ (4 * (q + 1) + 1) = 81 * 3 ^ (4 * q + 1) := by ring
    omega

private theorem pow_three_mod_sixteen_3 (q : ℕ) : 3 ^ (4 * q + 3) % 16 = 11 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have : 3 ^ (4 * (q + 1) + 3) = 81 * 3 ^ (4 * q + 3) := by ring
    omega

private theorem pow_three_odd_mod_eight (q : ℕ) : 3 ^ (2 * q + 1) % 8 = 3 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have : 3 ^ (2 * (q + 1) + 1) = 9 * 3 ^ (2 * q + 1) := by ring
    omega

private theorem odd_prime_mod_four {p : ℕ} (hp : p.Prime) (h31 : 31 < p) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hodd : p % 2 = 1 := by
    have hne : p ≠ 2 := by omega
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  omega

private theorem pow_two_ge_sixteen {p : ℕ} (h31 : 31 < p) : 16 ≤ 2 ^ p := by
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)

private theorem pow_three_ge_twentyseven {p : ℕ} (h31 : 31 < p) : 27 ≤ 3 ^ p := by
  calc 27 = 3 ^ 3 := by norm_num
    _ ≤ 3 ^ p := Nat.pow_le_pow_right (by omega) (by omega)

private theorem N_neg_two_eq {p : ℕ} (hp_odd : p % 2 = 1) :
    N (-2) p = ((2 ^ p - 1 : ℕ) : ℤ) := by
  unfold N
  have hneg : (-2 : ℤ) ^ p = -(2 ^ p : ℤ) := by
    have hodd : Odd p := Nat.odd_iff.mpr hp_odd
    rw [Odd.neg_pow hodd]
  have hge : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
  rw [hneg]
  have h1 : -(-(2 ^ p : ℤ)) - 1 = ((2 ^ p - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hge]
    push_cast
    ring
  have h2 : (-(-2 : ℤ) - 1) = 1 := by norm_num
  rw [h1, h2, Int.ediv_one]

private theorem N_pos_two_eq {p : ℕ} (hp_odd : p % 2 = 1) :
    N 2 p = (((2 ^ p + 1) / 3 : ℕ) : ℤ) := by
  unfold N
  have h3 : (2 ^ p + 1) % 3 = 0 := by
    have hmod := pow_two_odd_mod_three (p / 2)
    have hp_eq : 2 * (p / 2) + 1 = p := by omega
    rw [hp_eq] at hmod
    omega
  have hmul : 3 * ((2 ^ p + 1) / 3) = 2 ^ p + 1 := by omega
  have hnum : -(2 : ℤ) ^ p - 1 = (-3 : ℤ) * (((2 ^ p + 1) / 3 : ℕ) : ℤ) := by
    have hcast : (3 : ℤ) * (((2 ^ p + 1) / 3 : ℕ) : ℤ) = (2 : ℤ) ^ p + 1 := by
      exact_mod_cast hmul
    linarith
  have hden : (-2 : ℤ) - 1 = -3 := by norm_num
  rw [hnum, hden, Int.mul_ediv_cancel_left _ (by norm_num)]

private theorem N_pos_three_eq {p : ℕ} (hp_odd : p % 2 = 1) :
    N 3 p = (((3 ^ p + 1) / 4 : ℕ) : ℤ) := by
  unfold N
  have h4 : (3 ^ p + 1) % 4 = 0 := by
    have hmod := pow_three_odd_mod_eight (p / 2)
    have hp_eq : 2 * (p / 2) + 1 = p := by omega
    rw [hp_eq] at hmod
    omega
  have hmul : 4 * ((3 ^ p + 1) / 4) = 3 ^ p + 1 := by omega
  have hnum : -(3 : ℤ) ^ p - 1 = (-4 : ℤ) * (((3 ^ p + 1) / 4 : ℕ) : ℤ) := by
    have hcast : (4 : ℤ) * (((3 ^ p + 1) / 4 : ℕ) : ℤ) = (3 : ℤ) ^ p + 1 := by
      exact_mod_cast hmul
    linarith
  have hden : (-3 : ℤ) - 1 = -4 := by norm_num
  rw [hnum, hden, Int.mul_ediv_cancel_left _ (by norm_num)]

private theorem N_neg_three_eq {p : ℕ} (hp_odd : p % 2 = 1) :
    N (-3) p = (((3 ^ p - 1) / 2 : ℕ) : ℤ) := by
  unfold N
  have hneg : (-3 : ℤ) ^ p = -(3 ^ p : ℤ) := by
    have hodd : Odd p := Nat.odd_iff.mpr hp_odd
    rw [Odd.neg_pow hodd]
  have h2 : (3 ^ p - 1) % 2 = 0 := by
    have hmod := pow_three_odd_mod_eight (p / 2)
    have hp_eq : 2 * (p / 2) + 1 = p := by omega
    rw [hp_eq] at hmod
    omega
  have hge : 1 ≤ 3 ^ p := Nat.one_le_pow p 3 (by omega)
  have hmul : 2 * ((3 ^ p - 1) / 2) = 3 ^ p - 1 := by omega
  have hnum : -(-3 : ℤ) ^ p - 1 = (2 : ℤ) * (((3 ^ p - 1) / 2 : ℕ) : ℤ) := by
    rw [hneg]
    have hcast : (2 : ℤ) * (((3 ^ p - 1) / 2 : ℕ) : ℤ) = ((3 ^ p - 1 : ℕ) : ℤ) := by
      exact_mod_cast hmul
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    linarith
  have hden : -(-3 : ℤ) - 1 = 2 := by norm_num
  rw [hnum, hden, Int.mul_ediv_cancel_left _ (by norm_num)]

private theorem coprime_five_of_not_dvd {n : ℕ} (h : n % 5 ≠ 0) : Nat.Coprime n 5 :=
  (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (by omega) |>.symm

private theorem coprime_twelve_of_odd_not_three {n : ℕ} (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    IsCoprime (n : ℤ) 12 := by
  have hc2 : Nat.Coprime n 2 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)).symm
  have hc3 : Nat.Coprime n 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)).symm
  have hc4 : Nat.Coprime n 4 := by
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hc2.pow_right 2
  have hc12 : Nat.Coprime n 12 := by
    simpa [show (12 : ℕ) = 4 * 3 by norm_num] using hc4.mul_right hc3
  exact hc12.isCoprime

private theorem idx_pos_two_mod1 {p : ℕ} (hp : p % 4 = 1) : idx 2 (p : ℤ) = 2 := by
  unfold idx
  have h1 : (|(2 : ℤ)| : ℤ) = 2 := by norm_num
  rw [h1]
  have h2 : (-(2 : ℤ) / 2 : ℤ) = -1 := by norm_num
  have h3 : ((2 : ℤ) / 2 : ℤ) = 1 := by norm_num
  rw [h2, h3]
  have hev : Even (((p : ℤ) - 1) / 2).toNat := by
    refine ⟨p / 4, ?_⟩
    omega
  rw [hev.neg_one_pow]
  decide

private theorem idx_pos_two_mod3 {p : ℕ} (hp : p % 4 = 3) : idx 2 (p : ℤ) = 4 := by
  unfold idx
  have h1 : (|(2 : ℤ)| : ℤ) = 2 := by norm_num
  rw [h1]
  have h2 : (-(2 : ℤ) / 2 : ℤ) = -1 := by norm_num
  have h3 : ((2 : ℤ) / 2 : ℤ) = 1 := by norm_num
  rw [h2, h3]
  have hodd : Odd (((p : ℤ) - 1) / 2).toNat := by
    refine ⟨p / 4, ?_⟩
    omega
  rw [hodd.neg_one_pow]
  decide

private theorem idx_neg_two_mod1 {p : ℕ} (hp : p % 4 = 1) : idx (-2) (p : ℤ) = 2 := by
  unfold idx
  have h1 : (|(-2 : ℤ)| : ℤ) = 2 := by norm_num
  rw [h1]
  have h2 : (-(2 : ℤ) / (-2) : ℤ) = 1 := by norm_num
  have h3 : ((2 : ℤ) / (-2) : ℤ) = -1 := by norm_num
  rw [h2, h3]
  have hodd : Odd (((p : ℤ) - -1) / 2).toNat := by
    refine ⟨p / 4, ?_⟩
    omega
  rw [hodd.neg_one_pow]
  decide

private theorem idx_neg_two_mod3 {p : ℕ} (hp : p % 4 = 3) : idx (-2) (p : ℤ) = 0 := by
  unfold idx
  have h1 : (|(-2 : ℤ)| : ℤ) = 2 := by norm_num
  rw [h1]
  have h2 : (-(2 : ℤ) / (-2) : ℤ) = 1 := by norm_num
  have h3 : ((2 : ℤ) / (-2) : ℤ) = -1 := by norm_num
  rw [h2, h3]
  have hev : Even (((p : ℤ) - -1) / 2).toNat := by
    refine ⟨p / 4 + 1, ?_⟩
    omega
  rw [hev.neg_one_pow]
  decide

private theorem idx_pos_three_mod1 {w : ℕ} (hw : w % 4 = 1) : idx 3 (w : ℤ) = 3 := by
  unfold idx
  have h1 : (|(3 : ℤ)| : ℤ) = 3 := by norm_num
  rw [h1]
  have h2 : (-(3 : ℤ) / 3 : ℤ) = -1 := by norm_num
  have h3 : ((3 : ℤ) / 3 : ℤ) = 1 := by norm_num
  rw [h2, h3]
  have hev : Even (((w : ℤ) - 1) / 2).toNat := by
    refine ⟨w / 4, ?_⟩
    omega
  rw [hev.neg_one_pow]
  decide

private theorem idx_pos_three_mod3 {w : ℕ} (hw : w % 4 = 3) : idx 3 (w : ℤ) = 5 := by
  unfold idx
  have h1 : (|(3 : ℤ)| : ℤ) = 3 := by norm_num
  rw [h1]
  have h2 : (-(3 : ℤ) / 3 : ℤ) = -1 := by norm_num
  have h3 : ((3 : ℤ) / 3 : ℤ) = 1 := by norm_num
  rw [h2, h3]
  have hodd : Odd (((w : ℤ) - 1) / 2).toNat := by
    refine ⟨w / 4, ?_⟩
    omega
  rw [hodd.neg_one_pow]
  decide

private theorem idx_neg_three_mod1 {m : ℕ} (hm : m % 4 = 1) : idx (-3) (m : ℤ) = 3 := by
  unfold idx
  have h1 : (|(-3 : ℤ)| : ℤ) = 3 := by norm_num
  rw [h1]
  have h2 : (-(3 : ℤ) / (-3) : ℤ) = 1 := by norm_num
  have h3 : ((3 : ℤ) / (-3) : ℤ) = -1 := by norm_num
  rw [h2, h3]
  have hodd : Odd (((m : ℤ) - -1) / 2).toNat := by
    refine ⟨m / 4, ?_⟩
    omega
  rw [hodd.neg_one_pow]
  decide

private theorem S_two_eq (a : ℤ) (ha : a.natAbs = 2) {p : ℕ} (hp : 1 ≤ p) :
    S a 7 (p - 1) = V (2 ^ p) 3 := by
  have hseed : (7 : ℤ) = V a.natAbs 3 := by rw [ha]; decide
  rw [hseed, iteration_trace, ha, show p - 1 + 1 = p by omega]

private theorem S_three_eq (a : ℤ) (ha : a.natAbs = 3) {p : ℕ} (hp : 1 ≤ p) :
    S a 52 (p - 1) = V (3 ^ p) 4 := by
  have hseed : (52 : ℤ) = V a.natAbs 4 := by rw [ha]; decide
  rw [hseed, iteration_trace, ha, show p - 1 + 1 = p by omega]

private theorem modEq_imp_dvd_sub {n x y : ℤ} (h : x ≡ y [ZMOD n]) : n ∣ x - y := by
  exact Int.modEq_iff_dvd.mp h.symm

/-- Case `a = -2` (Mersenne Fibonacci pseudoprime exclusion, pure `Nat.fib`):
for every prime `p > 31`, `M = 2 ^ p - 1` is prime whenever `M ∣ (Nat.fib (2 ^ p)) ^ 2`
(if `p ≡ 3 [MOD 4]`) or `M ∣ Nat.fib (2 ^ p + 2) * Nat.fib (2 ^ p - 2)` (if `p ≡ 1 [MOD 4]`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p →
    (p % 4 = 3 → (2 ^ p - 1) ∣ (Nat.fib (2 ^ p)) ^ 2 → (2 ^ p - 1).Prime) ∧
    (p % 4 = 1 → (2 ^ p - 1) ∣ Nat.fib (2 ^ p + 2) * Nat.fib (2 ^ p - 2) → (2 ^ p - 1).Prime)

/-- Case `a = 2` (Wagstaff Fibonacci pseudoprime exclusion, pure `Nat.fib`):
for every prime `p > 31`, `W = (2 ^ p + 1) / 3` is prime whenever
`W ∣ Nat.fib (2 ^ p + 2) * Nat.fib (2 ^ p - 2)` (if `p ≡ 1 [MOD 4]`) or
`W ∣ Nat.fib (2 ^ p + 4) * Nat.fib (2 ^ p - 4)` (if `p ≡ 3 [MOD 4]`). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p →
    (p % 4 = 1 → ((2 ^ p + 1) / 3) ∣ Nat.fib (2 ^ p + 2) * Nat.fib (2 ^ p - 2) →
      ((2 ^ p + 1) / 3).Prime) ∧
    (p % 4 = 3 → ((2 ^ p + 1) / 3) ∣ Nat.fib (2 ^ p + 4) * Nat.fib (2 ^ p - 4) →
      ((2 ^ p + 1) / 3).Prime)

/-- Case `a = 3` (base-3 Wagstaff Chebyshev-U pseudoprime exclusion):
for every prime `p > 31`, `W₃ = (3 ^ p + 1) / 4` is prime whenever `W₃` divides
`U_{2 W₃}(2) * U_{2 W₃ - 3}(2)` (if `p ≡ 1 [MOD 4]`) or
`U_{2 W₃ + 1}(2) * U_{2 W₃ - 4}(2)` (if `p ≡ 3 [MOD 4]`). -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p →
    (p % 4 = 1 →
      (((3 ^ p + 1) / 4 : ℕ) : ℤ) ∣
        (Polynomial.Chebyshev.U ℤ (2 * (((3 ^ p + 1) / 4 : ℕ) : ℤ))).eval 2 *
        (Polynomial.Chebyshev.U ℤ (2 * (((3 ^ p + 1) / 4 : ℕ) : ℤ) - 3)).eval 2 →
      ((3 ^ p + 1) / 4).Prime) ∧
    (p % 4 = 3 →
      (((3 ^ p + 1) / 4 : ℕ) : ℤ) ∣
        (Polynomial.Chebyshev.U ℤ (2 * (((3 ^ p + 1) / 4 : ℕ) : ℤ) + 1)).eval 2 *
        (Polynomial.Chebyshev.U ℤ (2 * (((3 ^ p + 1) / 4 : ℕ) : ℤ) - 4)).eval 2 →
      ((3 ^ p + 1) / 4).Prime)

/-- Case `a = -3` (base-3 repunit Chebyshev-U pseudoprime exclusion, single unified case since
`M₃ = (3 ^ p - 1) / 2 ≡ 1 [MOD 4]` for every odd prime `p`):
`M₃` is prime whenever `M₃ ∣ U_{M₃ + 1}(2) * U_{M₃ - 2}(2)`. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p →
    (((3 ^ p - 1) / 2 : ℕ) : ℤ) ∣
      (Polynomial.Chebyshev.U ℤ ((((3 ^ p - 1) / 2 : ℕ) : ℤ) + 1)).eval 2 *
      (Polynomial.Chebyshev.U ℤ ((((3 ^ p - 1) / 2 : ℕ) : ℤ) - 2)).eval 2 →
    ((3 ^ p - 1) / 2).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_428490_R1.H2 := by
  intro h1 h2 h3 h4 p hp h31
  have hp_mod4 := odd_prime_mod_four hp h31
  have hp_odd : p % 2 = 1 := by omega
  have h2p_ge : 16 ≤ 2 ^ p := pow_two_ge_sixteen h31
  have h2p_even : 2 ^ p = 2 * 2 ^ (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h3p_ge : 27 ≤ 3 ^ p := pow_three_ge_twentyseven h31
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case a = 2 (Wagstaff)
    intro htest
    have hN : N 2 p = (((2 ^ p + 1) / 3 : ℕ) : ℤ) := N_pos_two_eq hp_odd
    rw [hN, Int.natAbs_natCast]
    unfold test at htest
    rw [S_two_eq 2 rfl (by omega), hN] at htest
    have h3dvd : 3 * ((2 ^ p + 1) / 3) = 2 ^ p + 1 := by
      have hmod := pow_two_odd_mod_three (p / 2)
      have hp_eq : 2 * (p / 2) + 1 = p := by omega
      rw [hp_eq] at hmod
      omega
    rcases hp_mod4 with hp1 | hp3
    · rw [idx_pos_two_mod1 hp1] at htest
      have hdvd_z : (((2 ^ p + 1) / 3 : ℕ) : ℤ) ∣ V (2 ^ p) 3 - V 2 3 :=
        modEq_imp_dvd_sub htest
      have hdiff := trace_difference 3 (2 ^ (p - 1) - 1) (2 ^ (p - 1) + 1) (by omega)
      have ha : (2 ^ (p - 1) + 1) + (2 ^ (p - 1) - 1) = 2 ^ p := by omega
      have hb : (2 ^ (p - 1) + 1) - (2 ^ (p - 1) - 1) = 2 := by omega
      rw [ha, hb, U_three_eq_fib, U_three_eq_fib] at hdiff
      have hfib_a : 2 * (2 ^ (p - 1) + 1) = 2 ^ p + 2 := by omega
      have hfib_b : 2 * (2 ^ (p - 1) - 1) = 2 ^ p - 2 := by omega
      rw [hfib_a, hfib_b] at hdiff
      rw [hdiff] at hdvd_z
      have hnorm : ((3 : ℤ) ^ 2 - 4) * (Nat.fib (2 ^ p + 2) : ℤ) * (Nat.fib (2 ^ p - 2) : ℤ) =
          ((5 * (Nat.fib (2 ^ p + 2) * Nat.fib (2 ^ p - 2)) : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hnorm] at hdvd_z
      have hdvd_n : (2 ^ p + 1) / 3 ∣ 5 * (Nat.fib (2 ^ p + 2) * Nat.fib (2 ^ p - 2)) :=
        Int.ofNat_dvd.mp hdvd_z
      have hmod5 : 2 ^ p % 5 = 2 := by
        have h := pow_two_mod_five_1 (p / 4)
        rwa [show 4 * (p / 4) + 1 = p by omega] at h
      have hcop : Nat.Coprime ((2 ^ p + 1) / 3) 5 := coprime_five_of_not_dvd (by omega)
      exact (h2 p hp h31).1 hp1 (hcop.dvd_of_dvd_mul_left hdvd_n)
    · rw [idx_pos_two_mod3 hp3] at htest
      have hdvd_z : (((2 ^ p + 1) / 3 : ℕ) : ℤ) ∣ V (2 ^ p) 3 - V 4 3 :=
        modEq_imp_dvd_sub htest
      have hdiff := trace_difference 3 (2 ^ (p - 1) - 2) (2 ^ (p - 1) + 2) (by omega)
      have ha : (2 ^ (p - 1) + 2) + (2 ^ (p - 1) - 2) = 2 ^ p := by omega
      have hb : (2 ^ (p - 1) + 2) - (2 ^ (p - 1) - 2) = 4 := by omega
      rw [ha, hb, U_three_eq_fib, U_three_eq_fib] at hdiff
      have hfib_a : 2 * (2 ^ (p - 1) + 2) = 2 ^ p + 4 := by omega
      have hfib_b : 2 * (2 ^ (p - 1) - 2) = 2 ^ p - 4 := by omega
      rw [hfib_a, hfib_b] at hdiff
      rw [hdiff] at hdvd_z
      have hnorm : ((3 : ℤ) ^ 2 - 4) * (Nat.fib (2 ^ p + 4) : ℤ) * (Nat.fib (2 ^ p - 4) : ℤ) =
          ((5 * (Nat.fib (2 ^ p + 4) * Nat.fib (2 ^ p - 4)) : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hnorm] at hdvd_z
      have hdvd_n : (2 ^ p + 1) / 3 ∣ 5 * (Nat.fib (2 ^ p + 4) * Nat.fib (2 ^ p - 4)) :=
        Int.ofNat_dvd.mp hdvd_z
      have hmod5 : 2 ^ p % 5 = 3 := by
        have h := pow_two_mod_five_3 (p / 4)
        rwa [show 4 * (p / 4) + 3 = p by omega] at h
      have hcop : Nat.Coprime ((2 ^ p + 1) / 3) 5 := coprime_five_of_not_dvd (by omega)
      exact (h2 p hp h31).2 hp3 (hcop.dvd_of_dvd_mul_left hdvd_n)
  · -- Case a = -2 (Mersenne)
    intro htest
    have hN : N (-2) p = ((2 ^ p - 1 : ℕ) : ℤ) := N_neg_two_eq hp_odd
    rw [hN, Int.natAbs_natCast]
    unfold test at htest
    rw [S_two_eq (-2) rfl (by omega), hN] at htest
    rcases hp_mod4 with hp1 | hp3
    · rw [idx_neg_two_mod1 hp1] at htest
      have hdvd_z : ((2 ^ p - 1 : ℕ) : ℤ) ∣ V (2 ^ p) 3 - V 2 3 :=
        modEq_imp_dvd_sub htest
      have hdiff := trace_difference 3 (2 ^ (p - 1) - 1) (2 ^ (p - 1) + 1) (by omega)
      have ha : (2 ^ (p - 1) + 1) + (2 ^ (p - 1) - 1) = 2 ^ p := by omega
      have hb : (2 ^ (p - 1) + 1) - (2 ^ (p - 1) - 1) = 2 := by omega
      rw [ha, hb, U_three_eq_fib, U_three_eq_fib] at hdiff
      have hfib_a : 2 * (2 ^ (p - 1) + 1) = 2 ^ p + 2 := by omega
      have hfib_b : 2 * (2 ^ (p - 1) - 1) = 2 ^ p - 2 := by omega
      rw [hfib_a, hfib_b] at hdiff
      rw [hdiff] at hdvd_z
      have hnorm : ((3 : ℤ) ^ 2 - 4) * (Nat.fib (2 ^ p + 2) : ℤ) * (Nat.fib (2 ^ p - 2) : ℤ) =
          ((5 * (Nat.fib (2 ^ p + 2) * Nat.fib (2 ^ p - 2)) : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hnorm] at hdvd_z
      have hdvd_n : 2 ^ p - 1 ∣ 5 * (Nat.fib (2 ^ p + 2) * Nat.fib (2 ^ p - 2)) :=
        Int.ofNat_dvd.mp hdvd_z
      have hmod5 : 2 ^ p % 5 = 2 := by
        have h := pow_two_mod_five_1 (p / 4)
        rwa [show 4 * (p / 4) + 1 = p by omega] at h
      have hcop : Nat.Coprime (2 ^ p - 1) 5 := coprime_five_of_not_dvd (by omega)
      exact (h1 p hp h31).2 hp1 (hcop.dvd_of_dvd_mul_left hdvd_n)
    · rw [idx_neg_two_mod3 hp3] at htest
      have hdvd_z : ((2 ^ p - 1 : ℕ) : ℤ) ∣ V (2 ^ p) 3 - V 0 3 :=
        modEq_imp_dvd_sub htest
      have hdiff := trace_difference 3 (2 ^ (p - 1)) (2 ^ (p - 1)) le_rfl
      have ha : 2 ^ (p - 1) + 2 ^ (p - 1) = 2 ^ p := by omega
      have hb : 2 ^ (p - 1) - 2 ^ (p - 1) = 0 := by omega
      rw [ha, hb, U_three_eq_fib, ← h2p_even] at hdiff
      rw [hdiff] at hdvd_z
      have hnorm : ((3 : ℤ) ^ 2 - 4) * (Nat.fib (2 ^ p) : ℤ) * (Nat.fib (2 ^ p) : ℤ) =
          ((5 * (Nat.fib (2 ^ p)) ^ 2 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hnorm] at hdvd_z
      have hdvd_n : 2 ^ p - 1 ∣ 5 * (Nat.fib (2 ^ p)) ^ 2 := Int.ofNat_dvd.mp hdvd_z
      have hmod5 : 2 ^ p % 5 = 3 := by
        have h := pow_two_mod_five_3 (p / 4)
        rwa [show 4 * (p / 4) + 3 = p by omega] at h
      have hcop : Nat.Coprime (2 ^ p - 1) 5 := coprime_five_of_not_dvd (by omega)
      exact (h1 p hp h31).1 hp3 (hcop.dvd_of_dvd_mul_left hdvd_n)
  · -- Case a = 3 (base-3 Wagstaff)
    intro htest
    have hN : N 3 p = (((3 ^ p + 1) / 4 : ℕ) : ℤ) := N_pos_three_eq hp_odd
    rw [hN, Int.natAbs_natCast]
    unfold test at htest
    rw [S_three_eq 3 rfl (by omega), hN] at htest
    have h4mul : 4 * ((3 ^ p + 1) / 4) = 3 ^ p + 1 := by
      have hmod := pow_three_odd_mod_eight (p / 2)
      have hp_eq : 2 * (p / 2) + 1 = p := by omega
      rw [hp_eq] at hmod
      omega
    have h3_dvd_pow : 3 ∣ 3 ^ p := dvd_pow_self 3 (by omega)
    have h3_not_w : ((3 ^ p + 1) / 4) % 3 ≠ 0 := by omega
    rcases hp_mod4 with hp1 | hp3
    · have hmod16 : 3 ^ p % 16 = 3 := by
        have h := pow_three_mod_sixteen_1 (p / 4)
        rwa [show 4 * (p / 4) + 1 = p by omega] at h
      have hw4 : ((3 ^ p + 1) / 4) % 4 = 1 := by omega
      rw [idx_pos_three_mod1 hw4] at htest
      have hdvd_z : (((3 ^ p + 1) / 4 : ℕ) : ℤ) ∣ V (3 ^ p) 4 - V 3 4 :=
        modEq_imp_dvd_sub htest
      set w := (3 ^ p + 1) / 4
      have hdiff := trace_difference 4 (2 * w - 2) (2 * w + 1) (by omega)
      have ha : (2 * w + 1) + (2 * w - 2) = 3 ^ p := by omega
      have hb : (2 * w + 1) - (2 * w - 2) = 3 := by omega
      rw [ha, hb, U_four_eq_chebyshev, U_four_eq_chebyshev] at hdiff
      have hc1 : ((2 * w + 1 : ℕ) : ℤ) - 1 = 2 * (w : ℤ) := by push_cast; ring
      have hc2 : ((2 * w - 2 : ℕ) : ℤ) - 1 = 2 * (w : ℤ) - 3 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * w)]
        push_cast
        ring
      rw [hc1, hc2] at hdiff
      rw [hdiff] at hdvd_z
      have hnorm : ((4 : ℤ) ^ 2 - 4) * (Polynomial.Chebyshev.U ℤ (2 * (w : ℤ))).eval 2 *
          (Polynomial.Chebyshev.U ℤ (2 * (w : ℤ) - 3)).eval 2 =
          12 * ((Polynomial.Chebyshev.U ℤ (2 * (w : ℤ))).eval 2 *
            (Polynomial.Chebyshev.U ℤ (2 * (w : ℤ) - 3)).eval 2) := by ring
      rw [hnorm] at hdvd_z
      have hcop : IsCoprime (w : ℤ) 12 := coprime_twelve_of_odd_not_three (by omega) h3_not_w
      exact (h3 p hp h31).1 hp1 (hcop.dvd_of_dvd_mul_left hdvd_z)
    · have hmod16 : 3 ^ p % 16 = 11 := by
        have h := pow_three_mod_sixteen_3 (p / 4)
        rwa [show 4 * (p / 4) + 3 = p by omega] at h
      have hw4 : ((3 ^ p + 1) / 4) % 4 = 3 := by omega
      rw [idx_pos_three_mod3 hw4] at htest
      have hdvd_z : (((3 ^ p + 1) / 4 : ℕ) : ℤ) ∣ V (3 ^ p) 4 - V 5 4 :=
        modEq_imp_dvd_sub htest
      set w := (3 ^ p + 1) / 4
      have hdiff := trace_difference 4 (2 * w - 3) (2 * w + 2) (by omega)
      have ha : (2 * w + 2) + (2 * w - 3) = 3 ^ p := by omega
      have hb : (2 * w + 2) - (2 * w - 3) = 5 := by omega
      rw [ha, hb, U_four_eq_chebyshev, U_four_eq_chebyshev] at hdiff
      have hc1 : ((2 * w + 2 : ℕ) : ℤ) - 1 = 2 * (w : ℤ) + 1 := by push_cast; ring
      have hc2 : ((2 * w - 3 : ℕ) : ℤ) - 1 = 2 * (w : ℤ) - 4 := by
        rw [Nat.cast_sub (by omega : 3 ≤ 2 * w)]
        push_cast
        ring
      rw [hc1, hc2] at hdiff
      rw [hdiff] at hdvd_z
      have hnorm : ((4 : ℤ) ^ 2 - 4) * (Polynomial.Chebyshev.U ℤ (2 * (w : ℤ) + 1)).eval 2 *
          (Polynomial.Chebyshev.U ℤ (2 * (w : ℤ) - 4)).eval 2 =
          12 * ((Polynomial.Chebyshev.U ℤ (2 * (w : ℤ) + 1)).eval 2 *
            (Polynomial.Chebyshev.U ℤ (2 * (w : ℤ) - 4)).eval 2) := by ring
      rw [hnorm] at hdvd_z
      have hcop : IsCoprime (w : ℤ) 12 := coprime_twelve_of_odd_not_three (by omega) h3_not_w
      exact (h3 p hp h31).2 hp3 (hcop.dvd_of_dvd_mul_left hdvd_z)
  · -- Case a = -3 (base-3 repunit, single unified case)
    intro htest
    have hN : N (-3) p = (((3 ^ p - 1) / 2 : ℕ) : ℤ) := N_neg_three_eq hp_odd
    rw [hN, Int.natAbs_natCast]
    unfold test at htest
    rw [S_three_eq (-3) rfl (by omega), hN] at htest
    have hmod8 : 3 ^ p % 8 = 3 := by
      have h := pow_three_odd_mod_eight (p / 2)
      rwa [show 2 * (p / 2) + 1 = p by omega] at h
    set m := (3 ^ p - 1) / 2
    have h2mul : 2 * m = 3 ^ p - 1 := by omega
    have hm4 : m % 4 = 1 := by omega
    have h3_dvd_pow : 3 ∣ 3 ^ p := dvd_pow_self 3 (by omega)
    have h3_not_m : m % 3 ≠ 0 := by omega
    rw [idx_neg_three_mod1 hm4] at htest
    have hdvd_z : (m : ℤ) ∣ V (3 ^ p) 4 - V 3 4 := modEq_imp_dvd_sub htest
    have hdiff := trace_difference 4 (m - 1) (m + 2) (by omega)
    have ha : (m + 2) + (m - 1) = 3 ^ p := by omega
    have hb : (m + 2) - (m - 1) = 3 := by omega
    rw [ha, hb, U_four_eq_chebyshev, U_four_eq_chebyshev] at hdiff
    have hc1 : ((m + 2 : ℕ) : ℤ) - 1 = (m : ℤ) + 1 := by push_cast; ring
    have hc2 : ((m - 1 : ℕ) : ℤ) - 1 = (m : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast
      ring
    rw [hc1, hc2] at hdiff
    rw [hdiff] at hdvd_z
    have hnorm : ((4 : ℤ) ^ 2 - 4) * (Polynomial.Chebyshev.U ℤ ((m : ℤ) + 1)).eval 2 *
        (Polynomial.Chebyshev.U ℤ ((m : ℤ) - 2)).eval 2 =
        12 * ((Polynomial.Chebyshev.U ℤ ((m : ℤ) + 1)).eval 2 *
          (Polynomial.Chebyshev.U ℤ ((m : ℤ) - 2)).eval 2) := by ring
    rw [hnorm] at hdvd_z
    have hcop : IsCoprime (m : ℤ) 12 := coprime_twelve_of_odd_not_three (by omega) h3_not_m
    exact h4 p hp h31 (hcop.dvd_of_dvd_mul_left hdvd_z)

end OMA.R_mo_428490_R1_H2_R1
