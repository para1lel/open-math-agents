import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R3

-- Step Mathoverflow339137.mathoverflow_339137.R3.H1: trinomial factor case of MO 339137
-- Credit: @para1lel
-- Follows the purely algebraic conjugate-product reversal and power-series rigidity proof
-- (Hexagon 2611.00674v3, Theorem 1).

open Polynomial Finset
open scoped BigOperators

namespace TrinomialMO339137

open OMA.R_Mathoverflow339137_mathoverflow_339137_R3

-- ## Section 1: Basic coefficient and mirroring helpers

private lemma coeff_trinomial (a : ℝ) (r m : ℕ) (n : ℕ) :
    ((1 : ℝ[X]) + C a * X ^ r + X ^ m).coeff n =
      (if n = 0 then 1 else 0) + (if n = r then a else 0) + (if n = m then 1 else 0) := by
  simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

private lemma coeff_mul_trinomial (a : ℝ) (r m : ℕ) (B : ℝ[X]) (n : ℕ) :
    (((1 : ℝ[X]) + C a * X ^ r + X ^ m) * B).coeff n =
      B.coeff n + (if r ≤ n then a * B.coeff (n - r) else 0) +
        (if m ≤ n then B.coeff (n - m) else 0) := by
  rw [add_mul, add_mul, one_mul, coeff_add, coeff_add, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs <;> ring

private lemma trinomial_mirror (a : ℝ) (r m : ℕ) (hr : 0 < r) (hrm : r < m) :
    ((1 : ℝ[X]) + C a * X ^ r + X ^ m).mirror = (1 : ℝ[X]) + C a * X ^ (m - r) + X ^ m := by
  set A : ℝ[X] := 1 + C a * X ^ r + X ^ m
  have hdeg : A.natDegree = m := by
    have hle : A.natDegree ≤ m := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      rw [coeff_trinomial]
      simp [show n ≠ 0 by omega, show n ≠ r by omega, show n ≠ m by omega]
    have hge : m ≤ A.natDegree := by
      apply le_natDegree_of_ne_zero
      rw [coeff_trinomial]
      simp [show m ≠ 0 by omega, show m ≠ r by omega]
    omega
  have h0 : A.coeff 0 = 1 := by
    rw [coeff_trinomial]
    simp [show (0 : ℕ) ≠ r by omega, show (0 : ℕ) ≠ m by omega]
  have htrail : A.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr (by simp [h0]))
  rw [mirror, htrail, pow_zero, mul_one]
  ext n
  rw [coeff_reverse, hdeg, coeff_trinomial]
  by_cases hnm : n ≤ m
  · rw [revAt_le hnm, coeff_trinomial]
    have e1 : (m - n = 0) ↔ (n = m) := by omega
    have e2 : (m - n = r) ↔ (n = m - r) := by omega
    have e3 : (m - n = m) ↔ (n = 0) := by omega
    simp only [e1, e2, e3]
    ring
  · have hlt : m < n := by omega
    rw [revAt_eq_self_of_lt hlt, coeff_trinomial]
    simp [show n ≠ 0 by omega, show n ≠ r by omega, show n ≠ m by omega, show n ≠ m - r by omega]

private lemma mirror_monic_of_coeff_zero_one {P : ℝ[X]} (hP0 : P.coeff 0 = 1) : P.mirror.Monic := by
  have htrail : P.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hP0]))
  rw [Monic, leadingCoeff, mirror_natDegree, mirror, htrail, pow_zero, mul_one, coeff_reverse,
    revAt_le le_rfl, Nat.sub_self, hP0]

private lemma mirror_coeff_eq {R : Type*} [Semiring R] {P : R[X]} (h0 : P.coeff 0 ≠ 0) (n : ℕ) :
    P.mirror.coeff n = if n ≤ P.natDegree then P.coeff (P.natDegree - n) else 0 := by
  have htrail : P.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr h0)
  rw [mirror, htrail, pow_zero, mul_one, coeff_reverse]
  by_cases h : n ≤ P.natDegree
  · rw [if_pos h, revAt_le h]
  · rw [if_neg h, revAt_eq_self_of_lt (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

-- ## Section 2: Conjugate product N, divided difference, N | C, and arithmetic progressions

private lemma pow_sub_pow_eq_mul {R : Type*} [CommRing R] (u v : R) (i : ℕ) :
    u ^ i - v ^ i = (u - v) * ∑ j ∈ Finset.range i, u ^ j * v ^ (i - 1 - j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hshift : ∑ j ∈ Finset.range i, u ^ j * v ^ (i - j) =
        v * ∑ j ∈ Finset.range i, u ^ j * v ^ (i - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < i := Finset.mem_range.mp hj
      have hexp : i - j = (i - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hshift, mul_add]
    have h2 : (u - v) * (v * ∑ j ∈ Finset.range i, u ^ j * v ^ (i - 1 - j)) =
        v * ((u - v) * ∑ j ∈ Finset.range i, u ^ j * v ^ (i - 1 - j)) := by ring
    rw [h2, ← ih]
    ring

private noncomputable def homPoly (U : ℤ[X]) (d r : ℕ) (f : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * U ^ i * X ^ ((d - i) * r)

private noncomputable def Lmap (M : ℤ[X]) (d : ℕ) (p : ℤ[X]) : ℤ :=
  (p %ₘ M).coeff (d - 1)

private lemma Lmap_add (M : ℤ[X]) (d : ℕ) (p q : ℤ[X]) :
    Lmap M d (p + q) = Lmap M d p + Lmap M d q := by
  simp only [Lmap, add_modByMonic, coeff_add]

private lemma Lmap_sub (M : ℤ[X]) (d : ℕ) (p q : ℤ[X]) :
    Lmap M d (p - q) = Lmap M d p - Lmap M d q := by
  simp only [Lmap, sub_modByMonic, coeff_sub]

private lemma Lmap_zero (M : ℤ[X]) (d : ℕ) : Lmap M d 0 = 0 := by
  simp [Lmap]

private lemma Lmap_C_mul (M : ℤ[X]) (d : ℕ) (c : ℤ) (p : ℤ[X]) :
    Lmap M d (C c * p) = c * Lmap M d p := by
  have h1 : C c * p = c • p := by rw [C_mul']
  rw [Lmap, h1, smul_modByMonic, coeff_smul, smul_eq_mul, Lmap]

private lemma Lmap_eq_zero_of_dvd {M : ℤ[X]} (hM : M.Monic) (d : ℕ) {p : ℤ[X]} (hp : M ∣ p) :
    Lmap M d p = 0 := by
  rw [Lmap, (modByMonic_eq_zero_iff_dvd hM).mpr hp, coeff_zero]

private lemma Lmap_congr {M : ℤ[X]} (hM : M.Monic) (d : ℕ) {p q : ℤ[X]} (h : M ∣ p - q) :
    Lmap M d p = Lmap M d q := by
  have h0 := Lmap_eq_zero_of_dvd hM d h
  rw [Lmap_sub] at h0
  omega

private lemma Lmap_X_pow {M : ℤ[X]} (hM : M.Monic) (hd : M.natDegree = d) {k : ℕ} (hk : k < d) :
    Lmap M d (X ^ k) = if k = d - 1 then 1 else 0 := by
  have hdeg : (X ^ k : ℤ[X]).degree < M.degree := by
    rw [degree_X_pow, degree_eq_natDegree hM.ne_zero, hd]
    exact_mod_cast hk
  rw [Lmap, (modByMonic_eq_self_iff hM).mpr hdeg, coeff_X_pow]
  split_ifs with h1 h2 <;> first | rfl | omega

private noncomputable def Lpoly (M : ℤ[X]) (d : ℕ) (F : (ℤ[X])[X]) : ℤ[X] :=
  F.sum fun n p => monomial n (Lmap M d p)

private lemma coeff_Lpoly (M : ℤ[X]) (d : ℕ) (F : (ℤ[X])[X]) (n : ℕ) :
    (Lpoly M d F).coeff n = Lmap M d (F.coeff n) := by
  unfold Lpoly Polynomial.sum
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, Lmap_zero]

private lemma Lpoly_add (M : ℤ[X]) (d : ℕ) (F G : (ℤ[X])[X]) :
    Lpoly M d (F + G) = Lpoly M d F + Lpoly M d G := by
  ext n
  simp only [coeff_Lpoly, coeff_add, Lmap_add]

private lemma Lpoly_sub (M : ℤ[X]) (d : ℕ) (F G : (ℤ[X])[X]) :
    Lpoly M d (F - G) = Lpoly M d F - Lpoly M d G := by
  ext n
  simp only [coeff_Lpoly, coeff_sub, Lmap_sub]

private lemma Lpoly_sum (M : ℤ[X]) (d : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → (ℤ[X])[X]) :
    Lpoly M d (∑ i ∈ s, f i) = ∑ i ∈ s, Lpoly M d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext n
    simp [coeff_Lpoly, Lmap_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Lpoly_add, ih]

private lemma Lpoly_map_C_mul (M : ℤ[X]) (d : ℕ) (g : ℤ[X]) (F : (ℤ[X])[X]) :
    Lpoly M d (g.map C * F) = g * Lpoly M d F := by
  ext n
  rw [coeff_Lpoly, coeff_mul, coeff_mul]
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (h : ℕ × ℕ → ℤ[X]),
      Lmap M d (∑ x ∈ s, h x) = ∑ x ∈ s, Lmap M d (h x) := by
    intro s h
    classical
    induction s using Finset.induction_on with
    | empty => simp [Lmap_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Lmap_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, Lmap_C_mul, coeff_Lpoly]

private lemma Lpoly_C_mul_map_C (M : ℤ[X]) (d : ℕ) (p : ℤ[X]) (g : ℤ[X]) :
    Lpoly M d (C p * g.map C) = C (Lmap M d p) * g := by
  ext n
  rw [coeff_Lpoly, coeff_C_mul, coeff_map, coeff_C_mul, mul_comm p (C (g.coeff n)),
    Lmap_C_mul, mul_comm]

private lemma Lpoly_congr_of_dvd {M : ℤ[X]} (hM : M.Monic) (d : ℕ) {F G : (ℤ[X])[X]}
    (h : ∀ n, M ∣ F.coeff n - G.coeff n) :
    Lpoly M d F = Lpoly M d G := by
  ext n
  rw [coeff_Lpoly, coeff_Lpoly]
  exact Lmap_congr hM d (h n)

private lemma coeff_dvd_mul_right {M : ℤ[X]} {F G : (ℤ[X])[X]} (hG : ∀ n, M ∣ G.coeff n) (n : ℕ) :
    M ∣ (F * G).coeff n := by
  rw [coeff_mul]
  exact Finset.dvd_sum fun x _ => dvd_mul_of_dvd_right (hG x.2) _

private lemma divided_diff_Lpoly {M C_int : ℤ[X]} {B_Z : (ℤ[X])[X]} {d r m : ℕ}
    (hM : M.Monic) (hd : M.natDegree = d) (hd1 : 1 ≤ d)
    (hAB : ∀ n, M ∣ ((1 + C (-X) * X ^ r + X ^ m) * B_Z - C_int.map C).coeff n)
    (f : ℤ[X]) (hf : f.natDegree ≤ d) :
    homPoly (1 + X ^ m) d r f * Lpoly M d B_Z - X ^ (d * r) * Lpoly M d (C f * B_Z) =
      C (f.coeff d) * X ^ ((d - 1) * r) * C_int := by
  set U : ℤ[X] := 1 + X ^ m
  set A_Z : (ℤ[X])[X] := 1 + C (-X) * X ^ r + X ^ m
  have hAZ : U.map C - C X * X ^ r = A_Z := by
    simp only [U, A_Z, Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, map_X, map_neg]
    ring
  have hdecomp : (homPoly U d r f).map C - C f * X ^ (d * r) =
      A_Z * ∑ i ∈ Finset.range (d + 1),
        C (C (f.coeff i)) * X ^ ((d - i) * r) *
          ∑ j ∈ Finset.range i, (U.map C) ^ j * (C X * X ^ r) ^ (i - 1 - j) := by
    have hf_sum : f = ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * X ^ i :=
      as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le hf)
    have hCf : C f * X ^ (d * r) =
        ∑ i ∈ Finset.range (d + 1), C (C (f.coeff i)) * X ^ ((d - i) * r) * (C X * X ^ r) ^ i := by
      conv_lhs => rw [hf_sum]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, map_pow, mul_pow, ← pow_mul]
      have hexp : (d - i) * r + r * i = d * r := by
        rw [mul_comm r i, ← add_mul, Nat.sub_add_cancel hi']
      calc C (C (f.coeff i)) * C X ^ i * X ^ (d * r)
        = C (C (f.coeff i)) * (C X ^ i * X ^ ((d - i) * r + r * i)) := by rw [hexp]; ring
        _ = C (C (f.coeff i)) * X ^ ((d - i) * r) * (C X ^ i * X ^ (r * i)) := by rw [pow_add]; ring
    have hhom_map : (homPoly U d r f).map C =
        ∑ i ∈ Finset.range (d + 1), C (C (f.coeff i)) * X ^ ((d - i) * r) * (U.map C) ^ i := by
      unfold homPoly
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
      ring
    rw [hhom_map, hCf, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, pow_sub_pow_eq_mul, hAZ]
    ring
  let Q_Z : (ℤ[X])[X] := ∑ i ∈ Finset.range (d + 1),
    C (C (f.coeff i)) * X ^ ((d - i) * r) *
      ∑ j ∈ Finset.range i, (U.map C) ^ j * (C X * X ^ r) ^ (i - 1 - j)
  have hLHS : Lpoly M d ((homPoly U d r f).map C * B_Z - C f * X ^ (d * r) * B_Z) =
      homPoly U d r f * Lpoly M d B_Z - X ^ (d * r) * Lpoly M d (C f * B_Z) := by
    rw [Lpoly_sub, Lpoly_map_C_mul]
    have h2 : C f * X ^ (d * r) * B_Z = (X ^ (d * r) : ℤ[X]).map C * (C f * B_Z) := by
      simp only [Polynomial.map_pow, map_X]
      ring
    rw [h2, Lpoly_map_C_mul]
  have hmul_eq : (homPoly U d r f).map C * B_Z - C f * X ^ (d * r) * B_Z = Q_Z * (A_Z * B_Z) := by
    rw [← sub_mul, hdecomp]
    dsimp only [Q_Z]
    ring
  have hcongr : Lpoly M d (Q_Z * (A_Z * B_Z)) = Lpoly M d (Q_Z * C_int.map C) := by
    apply Lpoly_congr_of_dvd hM d
    intro n
    have hdiff : Q_Z * (A_Z * B_Z) - Q_Z * C_int.map C = Q_Z * (A_Z * B_Z - C_int.map C) := by ring
    rw [← coeff_sub, hdiff]
    exact coeff_dvd_mul_right hAB n
  rw [← hLHS, hmul_eq, hcongr]
  dsimp only [Q_Z]
  rw [Finset.sum_mul, Lpoly_sum]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      Lpoly M d (C (C (f.coeff i)) * X ^ ((d - i) * r) *
        (∑ j ∈ Finset.range i, (U.map C) ^ j * (C X * X ^ r) ^ (i - 1 - j)) * C_int.map C) =
      if i = d then C (f.coeff d) * X ^ ((d - 1) * r) * C_int else 0 := by
    intro i hi
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mul_sum, Finset.sum_mul, Lpoly_sum]
    have hinner : ∀ j ∈ Finset.range i,
        Lpoly M d (C (C (f.coeff i)) * X ^ ((d - i) * r) *
          ((U.map C) ^ j * (C X * X ^ r) ^ (i - 1 - j)) * C_int.map C) =
        if i = d ∧ j = 0 then C (f.coeff d) * X ^ ((d - 1) * r) * C_int else 0 := by
      intro j hj
      have hj' : j < i := Finset.mem_range.mp hj
      have hrearr : C (C (f.coeff i)) * X ^ ((d - i) * r) *
          ((U.map C) ^ j * (C X * X ^ r) ^ (i - 1 - j)) * C_int.map C =
          C (X ^ (i - 1 - j)) *
            ((C (f.coeff i) * X ^ ((d - i) * r) * U ^ j * X ^ ((i - 1 - j) * r) * C_int).map C) := by
        simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, mul_pow, ← pow_mul]
        rw [map_pow C X (i - 1 - j), mul_comm r (i - 1 - j)]
        ring
      rw [hrearr, Lpoly_C_mul_map_C, Lmap_X_pow hM hd (by omega)]
      by_cases hcond : i = d ∧ j = 0
      · rcases hcond with ⟨hi_d, hj_0⟩
        rw [if_pos (by omega : i - 1 - j = d - 1), if_pos ⟨hi_d, hj_0⟩]
        rw [hi_d, hj_0]
        simp
      · rw [if_neg (by omega : i - 1 - j ≠ d - 1), if_neg hcond]
        simp
    rw [Finset.sum_congr rfl hinner]
    by_cases hid : i = d
    · rw [if_pos hid]
      have h0i : 0 ∈ Finset.range i := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · rw [if_pos ⟨hid, rfl⟩]
      · intro j _ hj0
        simp [hj0]
      · intro h; exact (h h0i).elim
    · rw [if_neg hid]
      exact Finset.sum_eq_zero fun j _ => by simp [hid]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

private lemma X_pow_dvd_of_mul_eq {N G F : ℤ[X]} (hN0 : N.coeff 0 = 1) :
    ∀ k : ℕ, N * G = X ^ k * F → X ^ k ∣ G := by
  intro k
  induction k generalizing G with
  | zero => intro _; simp
  | succ k ih =>
    intro heq
    have hG0 : G.coeff 0 = 0 := by
      have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) heq
      rw [mul_coeff_zero, hN0, one_mul, pow_succ] at h0
      have hz : (X ^ k * X * F).coeff 0 = 0 := by
        rw [mul_assoc, mul_comm X, ← mul_assoc, coeff_mul_X_zero]
      linarith
    have hXdvd : X ∣ G := by
      rw [X_dvd_iff]
      exact hG0
    obtain ⟨G', rfl⟩ := hXdvd
    have hstep : N * G' = X ^ k * F := by
      apply mul_left_cancel₀ (X_ne_zero : (X : ℤ[X]) ≠ 0)
      calc X * (N * G') = N * (X * G') := by ring
        _ = X ^ (k + 1) * F := heq
        _ = X * (X ^ k * F) := by rw [pow_succ]; ring
    obtain ⟨H, rfl⟩ := ih hstep
    exact ⟨H, by rw [pow_succ]; ring⟩

-- ## Section 3: Mirror of N and binarity of J = H * N.mirror

private lemma coeff_one_add_X_pow_symm (m k q : ℕ) (hq : q ≤ k * m) :
    (((1 : ℤ[X]) + X ^ m) ^ k).coeff (k * m - q) = (((1 : ℤ[X]) + X ^ m) ^ k).coeff q := by
  have hexp : ((1 : ℤ[X]) + X ^ m) ^ k =
      ∑ t ∈ Finset.range (k + 1), C (Nat.choose k t : ℤ) * X ^ (t * m) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [one_pow, mul_one, ← pow_mul, mul_comm m t]
    rw [map_natCast, mul_comm]
  rw [hexp, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_bij (fun t _ => k - t) ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_range] at ht ⊢; omega
  · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_range] at ht₁ ht₂; omega
  · intro t ht; rw [Finset.mem_range] at ht
    exact ⟨k - t, Finset.mem_range.mpr (by omega), by omega⟩
  · intro t ht
    rw [Finset.mem_range] at ht
    have htk : t ≤ k := by omega
    simp only [coeff_C_mul, coeff_X_pow]
    rw [Nat.choose_symm htk]
    have heq : (k * m - q = t * m) ↔ (q = (k - t) * m) := by
      have h1 : (k - t) * m + t * m = k * m := by rw [← add_mul, Nat.sub_add_cancel htk]
      omega
    simp only [heq]

private lemma coeff_one_add_X_pow_zero (m k : ℕ) (hm : 0 < m) :
    (((1 : ℤ[X]) + X ^ m) ^ k).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_one, eval_pow, eval_X,
    zero_pow hm.ne', add_zero, one_pow]

private lemma natDegree_one_add_X_pow (m k : ℕ) (hm : 0 < m) :
    (((1 : ℤ[X]) + X ^ m) ^ k).natDegree = k * m := by
  have hmon : ((1 : ℤ[X]) + X ^ m).Monic := by
    rw [add_comm]
    exact (monic_X_pow m).add_of_left (by simp [hm])
  rw [hmon.natDegree_pow]
  have hdeg : ((1 : ℤ[X]) + X ^ m).natDegree = m := by
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow m
    · simp [hm]
  rw [hdeg]

private lemma N_mirror_eq (M : ℤ[X]) (d r s : ℕ) (hM : M.Monic) (hd : M.natDegree = d)
    (hr : 0 < r) (hs : 0 < s) :
    let m := r + s
    let U : ℤ[X] := 1 + X ^ m
    let N := ∑ j ∈ Finset.range (d + 1), C (M.coeff (d - j)) * U ^ (d - j) * X ^ (j * r)
    let Nrev := ∑ j ∈ Finset.range (d + 1), C (M.coeff (d - j)) * U ^ (d - j) * X ^ (j * s)
    N.coeff 0 = 1 ∧ N.natDegree = d * m ∧ N.mirror = Nrev := by
  intro m U N Nrev
  have hm : 0 < m := by omega
  have hMd : M.coeff d = 1 := by
    rw [← hd]
    exact hM.leadingCoeff
  have hN0 : N.coeff 0 = 1 := by
    dsimp only [N]
    rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, zero_mul, pow_zero, mul_one, coeff_C_mul, hMd, one_mul, U]
      exact coeff_one_add_X_pow_zero m d hm
    · intro j _ hj0
      rw [coeff_mul_X_pow', if_neg (by have : 0 < j * r := Nat.mul_pos (Nat.pos_of_ne_zero hj0) hr; omega)]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ d))).elim
  have hterm_deg : ∀ j ∈ Finset.range (d + 1),
      (C (M.coeff (d - j)) * U ^ (d - j) * X ^ (j * r)).natDegree ≤ (d - j) * m + j * r := by
    intro j _
    calc (C (M.coeff (d - j)) * U ^ (d - j) * X ^ (j * r)).natDegree
      ≤ (C (M.coeff (d - j)) * U ^ (d - j)).natDegree + (X ^ (j * r) : ℤ[X]).natDegree :=
        natDegree_mul_le
      _ ≤ (C (M.coeff (d - j))).natDegree + (U ^ (d - j)).natDegree + (j * r) := by
        have h1 := natDegree_mul_le (p := C (M.coeff (d - j))) (q := U ^ (d - j))
        have h2 : (X ^ (j * r) : ℤ[X]).natDegree = j * r := natDegree_X_pow _
        omega
      _ = (d - j) * m + j * r := by
        rw [natDegree_C, zero_add, natDegree_one_add_X_pow m (d - j) hm]
  have hNdeg : N.natDegree = d * m := by
    have hle : N.natDegree ≤ d * m := by
      refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 := hterm_deg j hj
      have h2 : (d - j) * m + j * r ≤ d * m := by
        have hdm : (d - j) * m + j * m = d * m := by rw [← add_mul, Nat.sub_add_cancel hj']
        have hrm : j * r ≤ j * m := Nat.mul_le_mul_left j (by omega)
        omega
      omega
    have hge : d * m ≤ N.natDegree := by
      apply le_natDegree_of_ne_zero
      dsimp only [N]
      rw [finsetSum_coeff, Finset.sum_eq_single 0]
      · simp only [Nat.sub_zero, zero_mul, pow_zero, mul_one, coeff_C_mul]
        rw [hMd, one_mul]
        have hmon : U.Monic := by
          dsimp only [U]
          rw [add_comm]
          exact (monic_X_pow m).add_of_left (by simp [hm])
        have hpow : (U ^ d).coeff (d * m) = 1 := by
          rw [← natDegree_one_add_X_pow m d hm]
          exact (hmon.pow d).leadingCoeff
        rw [hpow]
        norm_num
      · intro j hj hj0
        have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        apply coeff_eq_zero_of_natDegree_lt
        have h1 := hterm_deg j hj
        have hdm : (d - j) * m + j * m = d * m := by rw [← add_mul, Nat.sub_add_cancel hj']
        have hlt : j * r < j * m := Nat.mul_lt_mul_of_pos_left (by omega : r < m) (Nat.pos_of_ne_zero hj0)
        omega
      · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ d))).elim
    omega
  refine ⟨hN0, hNdeg, ?_⟩
  ext n
  rw [mirror_coeff_eq (by simp [hN0]), hNdeg]
  by_cases hnm : n ≤ d * m
  · rw [if_pos hnm]
    dsimp only [N, Nrev]
    rw [finsetSum_coeff, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_mul_X_pow', coeff_mul_X_pow']
    have hdm : (d - j) * m + j * m = d * m := by rw [← add_mul, Nat.sub_add_cancel hj']
    have hjm : j * r + j * s = j * m := by rw [← mul_add]
    by_cases h1 : j * r ≤ d * m - n
    · rw [if_pos h1]
      by_cases h2 : j * s ≤ n
      · rw [if_pos h2, coeff_C_mul, coeff_C_mul]
        congr 1
        have hq : n - j * s ≤ (d - j) * m := by omega
        have heq : d * m - n - j * r = (d - j) * m - (n - j * s) := by omega
        rw [heq]
        exact coeff_one_add_X_pow_symm m (d - j) (n - j * s) hq
      · rw [if_neg h2, coeff_C_mul]
        have hgt : (U ^ (d - j)).natDegree < d * m - n - j * r := by
          rw [natDegree_one_add_X_pow m (d - j) hm]
          omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    · rw [if_neg h1]
      by_cases h2 : j * s ≤ n
      · rw [if_pos h2, coeff_C_mul]
        have hgt : (U ^ (d - j)).natDegree < n - j * s := by
          rw [natDegree_one_add_X_pow m (d - j) hm]
          omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      · rw [if_neg h2]
  · rw [if_neg hnm]
    symm
    dsimp only [Nrev]
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    apply coeff_eq_zero_of_natDegree_lt
    have h1 : (C (M.coeff (d - j)) * U ^ (d - j) * X ^ (j * s)).natDegree ≤ (d - j) * m + j * s := by
      calc (C (M.coeff (d - j)) * U ^ (d - j) * X ^ (j * s)).natDegree
        ≤ (C (M.coeff (d - j)) * U ^ (d - j)).natDegree + (X ^ (j * s) : ℤ[X]).natDegree :=
          natDegree_mul_le
        _ ≤ (C (M.coeff (d - j))).natDegree + (U ^ (d - j)).natDegree + (j * s) := by
          have ha := natDegree_mul_le (p := C (M.coeff (d - j))) (q := U ^ (d - j))
          have hb : (X ^ (j * s) : ℤ[X]).natDegree = j * s := natDegree_X_pow _
          omega
        _ = (d - j) * m + j * s := by
          rw [natDegree_C, zero_add, natDegree_one_add_X_pow m (d - j) hm]
    have hdm : (d - j) * m + j * m = d * m := by rw [← add_mul, Nat.sub_add_cancel hj']
    have hsm : j * s ≤ j * m := Nat.mul_le_mul_left j (by omega)
    omega

private lemma flip_int_is_binary {H N : ℤ[X]} (hN0 : N.coeff 0 = 1)
    (hHN : ∀ n, (H * N).coeff n = 0 ∨ (H * N).coeff n = 1) :
    ∀ n, (H * N.mirror).coeff n = 0 ∨ (H * N.mirror).coeff n = 1 := by
  let Hr : ℝ[X] := H.map (Int.castRingHom ℝ)
  let Nr : ℝ[X] := N.map (Int.castRingHom ℝ)
  have hdegH : Hr.natDegree = H.natDegree := natDegree_map_eq_of_injective Int.cast_injective _
  have hdegN : Nr.natDegree = N.natDegree := natDegree_map_eq_of_injective Int.cast_injective _
  have hNr0 : Nr.coeff 0 ≠ 0 := by
    dsimp only [Nr]; rw [coeff_map, hN0]; simp
  have hmir : N.mirror.map (Int.castRingHom ℝ) = Nr.mirror := by
    ext n
    rw [coeff_map, mirror_coeff_eq (by simp [hN0]), mirror_coeff_eq hNr0, hdegN]
    split_ifs with h
    · dsimp only [Nr]; rw [coeff_map]
    · simp
  have hHN_map : (H * N).map (Int.castRingHom ℝ) = Hr * Nr := Polynomial.map_mul _
  have hJ_map : (H * N.mirror).map (Int.castRingHom ℝ) = Hr * Nr.mirror := by
    rw [Polynomial.map_mul, hmir]
  let K := Hr.natDegree + Nr.natDegree + 1
  have hsum1 := sum_coeff_flip Hr Nr
  have hsum2 := sum_sq_coeff_flip Hr Nr
  have hsq_eq : ∑ k ∈ Finset.range K, (Hr * Nr).coeff k ^ 2 =
      ∑ k ∈ Finset.range K, (Hr * Nr).coeff k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (Hr * Nr).coeff k = ((H * N).coeff k : ℝ) := by
      rw [← hHN_map, coeff_map]; rfl
    rw [hk]
    rcases hHN k with h | h <;> simp [h]
  have hdiff : ∑ k ∈ Finset.range K, ((Hr * Nr.mirror).coeff k ^ 2 - (Hr * Nr.mirror).coeff k) = 0 := by
    rw [Finset.sum_sub_distrib, hsum2, hsum1, hsq_eq, sub_self]
  have hnonneg : ∀ k ∈ Finset.range K,
      0 ≤ (Hr * Nr.mirror).coeff k ^ 2 - (Hr * Nr.mirror).coeff k := by
    intro k _
    have hk : (Hr * Nr.mirror).coeff k = ((H * N.mirror).coeff k : ℝ) := by
      rw [← hJ_map, coeff_map]; rfl
    rw [hk]
    have hZ : 0 ≤ (H * N.mirror).coeff k * ((H * N.mirror).coeff k - 1) := by
      rcases le_or_gt ((H * N.mirror).coeff k) 0 with h | h <;> nlinarith
    have hR : (0 : ℝ) ≤ (((H * N.mirror).coeff k * ((H * N.mirror).coeff k - 1) : ℤ) : ℝ) := by
      exact_mod_cast hZ
    push_cast at hR
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
  intro n
  by_cases hn : n < K
  · have h0 := hall n (Finset.mem_range.mpr hn)
    have hk : (Hr * Nr.mirror).coeff n = ((H * N.mirror).coeff n : ℝ) := by
      rw [← hJ_map, coeff_map]; rfl
    rw [hk] at h0
    have hZ : ((H * N.mirror).coeff n) ^ 2 - (H * N.mirror).coeff n = 0 := by
      exact_mod_cast h0
    have hfac : (H * N.mirror).coeff n * ((H * N.mirror).coeff n - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · left
    apply coeff_eq_zero_of_natDegree_lt
    have hle := natDegree_mul_le (p := H) (q := N.mirror)
    rw [mirror_natDegree] at hle
    dsimp only [K] at hn
    omega

-- ## Section 4: Power series inversion and truncation identity

private def Uinv (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if m ∣ n then (-1 : ℤ) ^ (n / m) else 0

private lemma one_add_X_pow_mul_Uinv (m : ℕ) (hm : 0 < m) :
    ((1 : PowerSeries ℤ) + PowerSeries.X ^ m) * Uinv m = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  unfold Uinv
  rw [PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0
    rw [if_pos (dvd_zero m), if_neg (by omega), if_pos rfl]
    simp
  · rw [if_neg hn0]
    by_cases hmn : m ≤ n
    · rw [if_pos hmn, PowerSeries.coeff_mk]
      by_cases hdvd : m ∣ n
      · have hdvd2 : m ∣ n - m := (Nat.dvd_sub_iff_left hmn (dvd_refl m)).mpr hdvd
        rw [if_pos hdvd, if_pos hdvd2]
        have hq : n / m = (n - m) / m + 1 := by
          obtain ⟨q, rfl⟩ := hdvd
          have hq1 : 1 ≤ q := by
            rcases q with _ | q
            · simp at hn0
            · omega
          have hsub : m * q - m = m * (q - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one]
          rw [hsub, Nat.mul_div_right _ hm, Nat.mul_div_right _ hm]
          omega
        rw [hq, pow_succ]
        ring
      · have hdvd2 : ¬ m ∣ n - m := fun h => hdvd ((Nat.dvd_sub_iff_left hmn (dvd_refl m)).mp h)
        rw [if_neg hdvd, if_neg hdvd2, add_zero]
    · rw [if_neg hmn, add_zero]
      have hndvd : ¬ m ∣ n := fun h => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h
        omega
      rw [if_neg hndvd]

private lemma coeff_Uinv_pow (m : ℕ) (hm : 0 < m) (t : ℕ) :
    PowerSeries.coeff 0 (Uinv m ^ t) = 1 ∧
    (∀ n, 0 < n → n < m → PowerSeries.coeff n (Uinv m ^ t) = 0) ∧
    PowerSeries.coeff m (Uinv m ^ t) = -(t : ℤ) := by
  induction t with
  | zero =>
    refine ⟨by simp, fun n hn _ => ?_, ?_⟩
    · rw [pow_zero, PowerSeries.coeff_one, if_neg hn.ne']
    · rw [pow_zero, PowerSeries.coeff_one, if_neg hm.ne']
      simp
  | succ t ih =>
    have hmul : ((1 : PowerSeries ℤ) + PowerSeries.X ^ m) * Uinv m ^ (t + 1) = Uinv m ^ t := by
      rw [pow_succ', ← mul_assoc, one_add_X_pow_mul_Uinv m hm, one_mul]
    have h0 : PowerSeries.coeff 0 (Uinv m ^ (t + 1)) = 1 := by
      have hc := congrArg (PowerSeries.coeff 0) hmul
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero,
        ih.1] at hc
      exact hc
    have hmid : ∀ n, 0 < n → n < m → PowerSeries.coeff n (Uinv m ^ (t + 1)) = 0 := by
      intro n hn0 hnm
      have hc := congrArg (PowerSeries.coeff n) hmul
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero,
        ih.2.1 n hn0 hnm] at hc
      exact hc
    have hm_eq : PowerSeries.coeff m (Uinv m ^ (t + 1)) = -((t + 1 : ℕ) : ℤ) := by
      have hc := congrArg (PowerSeries.coeff m) hmul
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        h0, ih.2.2] at hc
      push_cast
      omega
    exact ⟨h0, hmid, hm_eq⟩

private lemma coeff_Uinv_pow_mul_lt (m t : ℕ) (hm : 0 < m) (P : ℤ[X]) {n : ℕ} (hn : n < m) :
    PowerSeries.coeff n (Uinv m ^ t * (P : PowerSeries ℤ)) = P.coeff n := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
  · rw [(coeff_Uinv_pow m hm t).1, one_mul, Polynomial.coeff_coe]
  · intro x hx hne
    have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx1 : 0 < x.1 := by
      by_contra h0
      exact hne (Prod.ext (by omega) (by omega))
    rw [(coeff_Uinv_pow m hm t).2.1 x.1 hx1 (by omega), zero_mul]
  · intro h
    exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n))).elim

private lemma coeff_Uinv_pow_mul_eq (m t : ℕ) (hm : 0 < m) (P : ℤ[X]) :
    PowerSeries.coeff m (Uinv m ^ t * (P : PowerSeries ℤ)) = P.coeff m - (t : ℤ) * P.coeff 0 := by
  rw [PowerSeries.coeff_mul]
  have hsum : ∑ x ∈ antidiagonal m,
      PowerSeries.coeff x.1 (Uinv m ^ t) * PowerSeries.coeff x.2 (P : PowerSeries ℤ) =
      PowerSeries.coeff 0 (Uinv m ^ t) * PowerSeries.coeff m (P : PowerSeries ℤ) +
      PowerSeries.coeff m (Uinv m ^ t) * PowerSeries.coeff 0 (P : PowerSeries ℤ) := by
    rw [← Finset.sum_subset (s₁ := {(0, m), (m, 0)})]
    · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega)]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
    · intro x hx hnot
      have hxs : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hx1_pos : 0 < x.1 := by
        by_contra h0; exact hnot.1 (Prod.ext (by omega) (by omega))
      have hx1_lt : x.1 < m := by
        by_contra hge; exact hnot.2 (Prod.ext (by omega) (by omega))
      rw [(coeff_Uinv_pow m hm t).2.1 x.1 hx1_pos hx1_lt, zero_mul]
  rw [hsum, (coeff_Uinv_pow m hm t).1, (coeff_Uinv_pow m hm t).2.2,
    Polynomial.coeff_coe, Polynomial.coeff_coe]
  ring

private def Fcoeff (G : ℤ[X]) : ℕ → ℤ
  | 0 => 1
  | n + 1 => -∑ i ∈ Finset.range (n + 1), G.coeff (i + 1) * Fcoeff G (n - i)

private lemma sum_G_mul_Fcoeff (G : ℤ[X]) (hG0 : G.coeff 0 = 1) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), G.coeff i * Fcoeff G (n - i) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [Fcoeff, hG0]
  | succ n =>
    rw [Finset.sum_range_succ', hG0, Nat.sub_zero, one_mul, if_neg (Nat.succ_ne_zero n)]
    have hsub : ∑ k ∈ Finset.range (n + 1), G.coeff (k + 1) * Fcoeff G (n + 1 - (k + 1)) =
        ∑ k ∈ Finset.range (n + 1), G.coeff (k + 1) * Fcoeff G (n - k) :=
      Finset.sum_congr rfl fun k _ => by simp
    rw [hsub, Fcoeff]
    ring

private lemma Fcoeff_one (G : ℤ[X]) : Fcoeff G 1 = -G.coeff 1 := by
  simp [Fcoeff]

private lemma coe_finset_sum_ps {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    ((∑ i ∈ s, f i : ℤ[X]) : PowerSeries ℤ) = ∑ i ∈ s, (f i : PowerSeries ℤ) := by
  change Polynomial.coeToPowerSeries.ringHom (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.coeToPowerSeries.ringHom (f i)
  exact map_sum Polynomial.coeToPowerSeries.ringHom f s

private lemma powerSeries_eq_below (H G : ℤ[X]) (d r s K : ℕ)
    (hG0 : G.coeff 0 = 1) (hGdeg : G.natDegree ≤ d) (hr : 0 < r) (hrs : r < s) :
    let m := r + s
    let U : ℤ[X] := 1 + X ^ m
    let C_int := H * ∑ j ∈ Finset.range (d + 1), C (G.coeff j) * U ^ (d - j) * X ^ (j * r)
    let J := H * ∑ j ∈ Finset.range (d + 1), C (G.coeff j) * U ^ (d - j) * X ^ (j * s)
    let ΦC : PowerSeries ℤ := (C_int : PowerSeries ℤ) *
      ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv m * PowerSeries.X ^ r) ^ i
    let ΦJ : PowerSeries ℤ := (J : PowerSeries ℤ) *
      ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv m * PowerSeries.X ^ s) ^ i
    ∀ n < (K + 1) * r, PowerSeries.coeff n ΦC = PowerSeries.coeff n ΦJ := by
  intro m U C_int J ΦC ΦJ n hn
  have hm : 0 < m := by omega
  have hU_mul : ((U : PowerSeries ℤ) * Uinv m) = 1 := by
    dsimp only [U]
    simpa [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow] using
      one_add_X_pow_mul_Uinv m hm
  have hgeneral : ∀ (t : ℕ) (ht : (K + 1) * r ≤ (K + 1) * t),
      let P := H * ∑ j ∈ Finset.range (d + 1), C (G.coeff j) * U ^ (d - j) * X ^ (j * t)
      let Φ : PowerSeries ℤ := (P : PowerSeries ℤ) *
        ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv m * PowerSeries.X ^ t) ^ i
      PowerSeries.coeff n Φ = PowerSeries.coeff n ((H * U ^ d : ℤ[X]) : PowerSeries ℤ) := by
    intro t ht P Φ
    set Y : PowerSeries ℤ := Uinv m * PowerSeries.X ^ t
    have hP_ps : (P : PowerSeries ℤ) =
        ((H * U ^ d : ℤ[X]) : PowerSeries ℤ) *
          ∑ j ∈ Finset.range (d + 1), PowerSeries.C (G.coeff j) * Y ^ j := by
      dsimp only [P]
      rw [Polynomial.coe_mul, coe_finset_sum_ps, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_mul, Polynomial.coe_pow]
      have hU_split : (U : PowerSeries ℤ) ^ d * Uinv m ^ j = (U : PowerSeries ℤ) ^ (d - j) := by
        have hd_eq : d = (d - j) + j := (Nat.sub_add_cancel hj').symm
        conv_lhs => rw [hd_eq, pow_add, mul_assoc, ← mul_pow, hU_mul, one_pow, mul_one]
      dsimp only [Y]
      rw [mul_pow, ← pow_mul]
      calc (H : PowerSeries ℤ) * (PowerSeries.C (G.coeff j) * (U : PowerSeries ℤ) ^ (d - j) * PowerSeries.X ^ (j * t))
        = (H : PowerSeries ℤ) * ((U : PowerSeries ℤ) ^ (d - j) * (PowerSeries.C (G.coeff j) * PowerSeries.X ^ (t * j))) := by
            rw [mul_comm j t]; ring
        _ = (H : PowerSeries ℤ) * (((U : PowerSeries ℤ) ^ d * Uinv m ^ j) *
              (PowerSeries.C (G.coeff j) * PowerSeries.X ^ (t * j))) := by rw [hU_split]
        _ = (H : PowerSeries ℤ) * (U : PowerSeries ℤ) ^ d *
              (PowerSeries.C (G.coeff j) * (Uinv m ^ j * PowerSeries.X ^ (t * j))) := by ring
    have hprod_sum : (∑ j ∈ Finset.range (d + 1), PowerSeries.C (G.coeff j) * Y ^ j) *
        (∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * Y ^ i) =
        1 + ∑ l ∈ Finset.Icc (K + 1) (d + K),
          PowerSeries.C (∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (K + 1)).filter (fun x => x.1 + x.2 = l),
            G.coeff x.1 * Fcoeff G x.2) * Y ^ l := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hmaps : ∀ x ∈ Finset.range (d + 1) ×ˢ Finset.range (K + 1),
          x.1 + x.2 ∈ Finset.range (d + K + 1) := by
        intro x hx; simp only [Finset.mem_product, Finset.mem_range] at hx ⊢; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hsplit : Finset.range (d + K + 1) = Finset.range (K + 1) ∪ Finset.Icc (K + 1) (d + K) := by
        ext l; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (K + 1)) (Finset.Icc (K + 1) (d + K)) := by
        rw [Finset.disjoint_left]; intro l h1 h2
        simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hpull : ∀ l : ℕ,
          ∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (K + 1)).filter (fun x => x.1 + x.2 = l),
            (PowerSeries.C (G.coeff x.1) * Y ^ x.1) * (PowerSeries.C (Fcoeff G x.2) * Y ^ x.2) =
          PowerSeries.C (∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (K + 1)).filter (fun x => x.1 + x.2 = l),
            G.coeff x.1 * Fcoeff G x.2) * Y ^ l := by
        intro l
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxl : x.1 + x.2 = l := (Finset.mem_filter.mp hx).2
        rw [map_mul, ← hxl, pow_add]
        ring
      congr 1
      · rw [Finset.sum_eq_single 0]
        · rw [hpull 0]
          have hf0 : (Finset.range (d + 1) ×ˢ Finset.range (K + 1)).filter (fun x => x.1 + x.2 = 0) = {(0, 0)} := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton, Prod.mk.injEq]
            omega
          rw [hf0, Finset.sum_singleton, hG0, Fcoeff, mul_one, map_one, pow_zero, mul_one]
        · intro l hl hl0
          rw [hpull l]
          have hlK : l ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          have hconv : ∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (K + 1)).filter (fun x => x.1 + x.2 = l),
              G.coeff x.1 * Fcoeff G x.2 =
              ∑ j ∈ Finset.range (l + 1), G.coeff j * Fcoeff G (l - j) := by
            have hbij : ∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (K + 1)).filter (fun x => x.1 + x.2 = l),
                G.coeff x.1 * Fcoeff G x.2 =
                ∑ j ∈ (Finset.range (l + 1)).filter (fun j => j ≤ d), G.coeff j * Fcoeff G (l - j) := by
              refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
              · intro x hx; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢; omega
              · intro x₁ hx₁ x₂ hx₂ heq; simp only [Finset.mem_filter] at hx₁ hx₂; exact Prod.ext heq (by omega)
              · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
                refine ⟨(j, l - j), ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
              · intro x hx
                have hxl : x.1 + x.2 = l := (Finset.mem_filter.mp hx).2
                have hx2 : x.2 = l - x.1 := by omega
                rw [hx2]
            rw [hbij]
            refine Finset.sum_subset (Finset.filter_subset _ _) ?_
            intro j hj hnot
            simp only [Finset.mem_filter, Finset.mem_range] at hj hnot
            rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hGdeg (by omega)), zero_mul]
          rw [hconv, sum_G_mul_Fcoeff G hG0 l, if_neg hl0, map_zero, zero_mul]
        · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ K))).elim
      · refine Finset.sum_congr rfl fun l _ => hpull l
    have hPhi_eq : Φ = ((H * U ^ d : ℤ[X]) : PowerSeries ℤ) +
        ((H * U ^ d : ℤ[X]) : PowerSeries ℤ) *
          ∑ l ∈ Finset.Icc (K + 1) (d + K),
            PowerSeries.C (∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (K + 1)).filter (fun x => x.1 + x.2 = l),
              G.coeff x.1 * Fcoeff G x.2) * Y ^ l := by
      dsimp only [Φ]
      rw [hP_ps, mul_assoc, hprod_sum, mul_add, mul_one]
    rw [hPhi_eq, map_add, Finset.mul_sum, map_sum]
    have hzero : ∑ l ∈ Finset.Icc (K + 1) (d + K),
        PowerSeries.coeff n (((H * U ^ d : ℤ[X]) : PowerSeries ℤ) *
          (PowerSeries.C (∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (K + 1)).filter (fun x => x.1 + x.2 = l),
            G.coeff x.1 * Fcoeff G x.2) * Y ^ l)) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hKl : K + 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hrearr : ((H * U ^ d : ℤ[X]) : PowerSeries ℤ) *
          (PowerSeries.C (∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (K + 1)).filter (fun x => x.1 + x.2 = l),
            G.coeff x.1 * Fcoeff G x.2) * Y ^ l) =
          PowerSeries.X ^ (l * t) *
            (((H * U ^ d : ℤ[X]) : PowerSeries ℤ) *
              PowerSeries.C (∑ x ∈ (Finset.range (d + 1) ×ˢ Finset.range (K + 1)).filter (fun x => x.1 + x.2 = l),
                G.coeff x.1 * Fcoeff G x.2) * Uinv m ^ l) := by
        dsimp only [Y]
        rw [mul_pow, ← pow_mul, mul_comm t l]
        ring
      rw [hrearr, PowerSeries.coeff_X_pow_mul']
      have hlt : n < l * t := by
        have h1 : (K + 1) * t ≤ l * t := Nat.mul_le_mul_right t hKl
        omega
      rw [if_neg (by omega)]
    rw [hzero, add_zero]
  rw [hgeneral r le_rfl, hgeneral s (Nat.mul_le_mul_left (K + 1) hrs.le)]

-- ## Section 5: Pure integer-indexed rigidity lemma (Lemma 2), split cleanly

private def zcoeff (P : ℤ[X]) (n : ℤ) : ℤ :=
  if 0 ≤ n then P.coeff n.toNat else 0

private lemma zcoeff_of_neg (P : ℤ[X]) {n : ℤ} (hn : n < 0) : zcoeff P n = 0 := by
  unfold zcoeff; rw [if_neg (by omega)]

private lemma zcoeff_nat (P : ℤ[X]) (n : ℕ) : zcoeff P (n : ℤ) = P.coeff n := by
  unfold zcoeff; rw [if_pos (Int.natCast_nonneg n)]; simp

private lemma zcoeff_binary {P : ℤ[X]} (hP : ∀ n, P.coeff n = 0 ∨ P.coeff n = 1) (n : ℤ) :
    zcoeff P n = 0 ∨ zcoeff P n = 1 := by
  unfold zcoeff; split_ifs; exact hP _; exact Or.inl rfl

private lemma coeff_ps_X_pow_mul_Uinv (m t a : ℕ) (hm : 0 < m) (P : ℤ[X]) (n : ℕ)
    (hlt : (n : ℤ) - (a : ℤ) < (m : ℤ)) :
    PowerSeries.coeff n (Uinv m ^ t * (PowerSeries.X ^ a * (P : PowerSeries ℤ))) =
      zcoeff P ((n : ℤ) - (a : ℤ)) := by
  have hcomm : Uinv m ^ t * (PowerSeries.X ^ a * (P : PowerSeries ℤ)) =
      PowerSeries.X ^ a * (Uinv m ^ t * (P : PowerSeries ℤ)) := by ring
  rw [hcomm, PowerSeries.coeff_X_pow_mul']
  by_cases h : a ≤ n
  · rw [if_pos h, coeff_Uinv_pow_mul_lt m t hm P (by omega)]
    unfold zcoeff; rw [if_pos (by omega)]; congr 1; omega
  · rw [if_neg h, zcoeff_of_neg P (by omega)]

private lemma coeff_ps_X_pow_mul_Uinv_eq (m t a : ℕ) (hm : 0 < m) (P : ℤ[X]) (n : ℕ)
    (heq : n = a + m) :
    PowerSeries.coeff n (Uinv m ^ t * (PowerSeries.X ^ a * (P : PowerSeries ℤ))) =
      P.coeff m - (t : ℤ) * P.coeff 0 := by
  have hcomm : Uinv m ^ t * (PowerSeries.X ^ a * (P : PowerSeries ℤ)) =
      PowerSeries.X ^ a * (Uinv m ^ t * (P : PowerSeries ℤ)) := by ring
  rw [hcomm, PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
  have hsub : n - a = m := by omega
  rw [hsub]
  exact coeff_Uinv_pow_mul_eq m t hm P

private lemma sub_one_mul_add {h r : ℕ} (hh : 1 ≤ h) : (h - 1) * r + r = h * r := by
  cases h with
  | zero => omega
  | succ h => simp [Nat.add_mul]

private lemma sub_two_mul_add {h r : ℕ} (hh : 2 ≤ h) : (h - 2) * r + 2 * r = h * r := by
  have h1 : (h - 2) + 2 = h := by omega
  rw [← add_mul, h1]

private lemma rigidity_D_ps {C_int J G : ℤ[X]} {r s εNat k K : ℕ}
    (hr : 0 < r) (hε_le : εNat ≤ 1) (hk2 : 2 ≤ k) (hkK : k ≤ K)
    (hF1 : Fcoeff G 1 = -(εNat : ℤ))
    (hk_min : ∀ i, 2 ≤ i → i < k → Fcoeff G i = 0)
    (hPS : ∀ n < (K + 1) * r,
      PowerSeries.coeff n ((C_int : PowerSeries ℤ) *
        ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv (r + s) * PowerSeries.X ^ r) ^ i) =
      PowerSeries.coeff n ((J : PowerSeries ℤ) *
        ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv (r + s) * PowerSeries.X ^ s) ^ i))
    {n : ℕ} (hn : n < (K + 1) * r) :
    (zcoeff J (n : ℤ) + (εNat : ℤ) * (zcoeff J ((n : ℤ) - (r + s)) - zcoeff J ((n : ℤ) - s))) -
    (zcoeff C_int (n : ℤ) + (εNat : ℤ) * (zcoeff C_int ((n : ℤ) - (r + s)) - zcoeff C_int ((n : ℤ) - r))) =
    ∑ i ∈ Finset.Icc k K,
      (-Fcoeff G i) *
        (PowerSeries.coeff n (Uinv (r + s) ^ (i - εNat) * (PowerSeries.X ^ (i * s) * (J : PowerSeries ℤ))) -
         PowerSeries.coeff n (Uinv (r + s) ^ (i - εNat) * (PowerSeries.X ^ (i * r) * (C_int : PowerSeries ℤ)))) := by
  set m := r + s
  have hm : 0 < m := by omega
  set U_ps : PowerSeries ℤ := 1 + PowerSeries.X ^ m
  have hUinv : U_ps * Uinv m = 1 := one_add_X_pow_mul_Uinv m hm
  have hPS_U : PowerSeries.coeff n (U_ps ^ εNat * ((C_int : PowerSeries ℤ) *
      ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv m * PowerSeries.X ^ r) ^ i)) =
    PowerSeries.coeff n (U_ps ^ εNat * ((J : PowerSeries ℤ) *
      ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv m * PowerSeries.X ^ s) ^ i)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hPS x.2 (by omega)]
  have hsplit_sum : ∀ (t : ℕ) (P : ℤ[X]),
      U_ps ^ εNat * ((P : PowerSeries ℤ) *
        ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv m * PowerSeries.X ^ t) ^ i) =
      (U_ps ^ εNat - PowerSeries.C (εNat : ℤ) * U_ps ^ (εNat - 1) * PowerSeries.X ^ t) * (P : PowerSeries ℤ) -
        ∑ i ∈ Finset.Icc k K, PowerSeries.C (-Fcoeff G i) *
          (Uinv m ^ (i - εNat) * (PowerSeries.X ^ (i * t) * (P : PowerSeries ℤ))) := by
    intro t P
    have hsplit : Finset.range (K + 1) = ({0, 1} : Finset ℕ) ∪ Finset.Ico 2 k ∪ Finset.Icc k K := by
      ext i
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico, Finset.mem_Icc]
      omega
    have hd1 : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 k) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
    have hd2 : Disjoint (({0, 1} : Finset ℕ) ∪ Finset.Ico 2 k) (Finset.Icc k K) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
        Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
    have hmid0 : ∑ i ∈ Finset.Ico 2 k,
        PowerSeries.C (Fcoeff G i) * (Uinv m * PowerSeries.X ^ t) ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      rw [hk_min i hi.1 hi.2, map_zero, zero_mul]
    rw [hmid0, add_zero, Finset.sum_pair (by omega : (0 : ℕ) ≠ 1), mul_add, mul_add]
    have hhead : U_ps ^ εNat * ((P : PowerSeries ℤ) *
        (PowerSeries.C (Fcoeff G 0) * (Uinv m * PowerSeries.X ^ t) ^ 0 +
         PowerSeries.C (Fcoeff G 1) * (Uinv m * PowerSeries.X ^ t) ^ 1)) =
        (U_ps ^ εNat - PowerSeries.C (εNat : ℤ) * U_ps ^ (εNat - 1) * PowerSeries.X ^ t) * (P : PowerSeries ℤ) := by
      rw [Fcoeff, hF1, pow_zero, pow_one, map_one, one_mul, map_neg]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε_le with hε | hε
      · rw [hε]; simp
      · rw [hε]
        simp only [pow_one, Nat.cast_one, map_one, Nat.sub_self, pow_zero, one_mul]
        calc U_ps * ((P : PowerSeries ℤ) * (1 + -(1 : PowerSeries ℤ) * (Uinv m * PowerSeries.X ^ t)))
          = U_ps * (P : PowerSeries ℤ) - (U_ps * Uinv m) * PowerSeries.X ^ t * (P : PowerSeries ℤ) := by ring
          _ = (U_ps - PowerSeries.X ^ t) * (P : PowerSeries ℤ) := by rw [hUinv]; ring
    have htail : U_ps ^ εNat * ((P : PowerSeries ℤ) *
        ∑ i ∈ Finset.Icc k K, PowerSeries.C (Fcoeff G i) * (Uinv m * PowerSeries.X ^ t) ^ i) =
        -(∑ i ∈ Finset.Icc k K, PowerSeries.C (-Fcoeff G i) *
          (Uinv m ^ (i - εNat) * (PowerSeries.X ^ (i * t) * (P : PowerSeries ℤ)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : k ≤ i := (Finset.mem_Icc.mp hi).1
      have hεi : εNat ≤ i := by omega
      have hpow_cancel : U_ps ^ εNat * Uinv m ^ i = Uinv m ^ (i - εNat) := by
        have hi_eq : i = εNat + (i - εNat) := (Nat.add_sub_cancel' hεi).symm
        conv_lhs => rw [hi_eq, pow_add, ← mul_assoc, ← mul_pow, hUinv, one_pow, one_mul]
      rw [map_neg, mul_pow, ← pow_mul, mul_comm t i]
      calc U_ps ^ εNat * ((P : PowerSeries ℤ) * (PowerSeries.C (Fcoeff G i) * (Uinv m ^ i * PowerSeries.X ^ (i * t))))
        = -(-PowerSeries.C (Fcoeff G i) * ((U_ps ^ εNat * Uinv m ^ i) * (PowerSeries.X ^ (i * t) * (P : PowerSeries ℤ)))) := by
            ring
        _ = -(-PowerSeries.C (Fcoeff G i) * (Uinv m ^ (i - εNat) * (PowerSeries.X ^ (i * t) * (P : PowerSeries ℤ)))) := by
            rw [hpow_cancel]
    rw [hhead, htail, ← sub_eq_add_neg]
  rw [hsplit_sum r C_int, hsplit_sum s J] at hPS_U
  have hlin : ∀ (t : ℕ) (P : ℤ[X]),
      PowerSeries.coeff n ((U_ps ^ εNat - PowerSeries.C (εNat : ℤ) * U_ps ^ (εNat - 1) * PowerSeries.X ^ t) *
        (P : PowerSeries ℤ)) =
      zcoeff P (n : ℤ) + (εNat : ℤ) * (zcoeff P ((n : ℤ) - m) - zcoeff P ((n : ℤ) - t)) := by
    intro t P
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε_le with hε | hε
    · rw [hε]
      simp [zcoeff_nat, Polynomial.coeff_coe]
    · rw [hε]
      simp only [pow_one, Nat.cast_one, map_one, Nat.sub_self, pow_zero, one_mul]
      dsimp only [U_ps]
      rw [add_sub_assoc, add_mul, one_mul, sub_mul, map_add, map_sub,
        Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', zcoeff_nat]
      have h1 : (if m ≤ n then PowerSeries.coeff (n - m) (P : PowerSeries ℤ) else 0) =
          zcoeff P ((n : ℤ) - m) := by
        unfold zcoeff
        by_cases h : m ≤ n
        · rw [if_pos h, if_pos (by omega), Polynomial.coeff_coe]; congr 1; omega
        · rw [if_neg h, if_neg (by omega)]
      have h2 : (if t ≤ n then PowerSeries.coeff (n - t) (P : PowerSeries ℤ) else 0) =
          zcoeff P ((n : ℤ) - t) := by
        unfold zcoeff
        by_cases h : t ≤ n
        · rw [if_pos h, if_pos (by omega), Polynomial.coeff_coe]; congr 1; omega
        · rw [if_neg h, if_neg (by omega)]
      rw [h1, h2]
  rw [map_sub, map_sub, hlin r C_int, hlin s J, map_sum, map_sum] at hPS_U
  have hcoeff_term : ∀ (t : ℕ) (P : ℤ[X]) (i : ℕ),
      PowerSeries.coeff n (PowerSeries.C (-Fcoeff G i) *
        (Uinv m ^ (i - εNat) * (PowerSeries.X ^ (i * t) * (P : PowerSeries ℤ)))) =
      (-Fcoeff G i) * PowerSeries.coeff n (Uinv m ^ (i - εNat) * (PowerSeries.X ^ (i * t) * (P : PowerSeries ℤ))) := by
    intro t P i; rw [PowerSeries.coeff_C_mul]
  simp_rw [hcoeff_term] at hPS_U
  have hsub : ∑ i ∈ Finset.Icc k K,
      (-Fcoeff G i) *
        (PowerSeries.coeff n (Uinv m ^ (i - εNat) * (PowerSeries.X ^ (i * s) * (J : PowerSeries ℤ))) -
         PowerSeries.coeff n (Uinv m ^ (i - εNat) * (PowerSeries.X ^ (i * r) * (C_int : PowerSeries ℤ)))) =
      (∑ i ∈ Finset.Icc k K,
        (-Fcoeff G i) * PowerSeries.coeff n (Uinv m ^ (i - εNat) * (PowerSeries.X ^ (i * s) * (J : PowerSeries ℤ)))) -
      (∑ i ∈ Finset.Icc k K,
        (-Fcoeff G i) * PowerSeries.coeff n (Uinv m ^ (i - εNat) * (PowerSeries.X ^ (i * r) * (C_int : PowerSeries ℤ)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsub]
  dsimp only [m] at hPS_U ⊢
  push_cast at hPS_U ⊢
  linarith

private lemma rigidity_matrix {C_int J : ℤ[X]} {d r s εNat k : ℕ} {lam : ℕ → ℤ}
    (hr : 0 < r) (hrs : r < s) (hε_le : εNat ≤ 1) (hk2 : 2 ≤ k) (hkd : k < d)
    (hCbin : ∀ n, C_int.coeff n = 0 ∨ C_int.coeff n = 1)
    (hJbin : ∀ n, J.coeff n = 0 ∨ J.coeff n = 1)
    (hC0 : C_int.coeff 0 = 1)
    (hCprog1 : ∀ h ≤ d, C_int.coeff (h * r) = 1)
    (hCprog2 : ∀ h < d, C_int.coeff (r + s + h * r) = 1)
    (hCs : C_int.coeff s = 0)
    (hCineq : ∀ n : ℤ, zcoeff C_int (n - r) ≤ zcoeff C_int n + zcoeff C_int (n - (r + s)))
    (hD_ps : ∀ n : ℕ, n ≤ k * r + (r + s) →
      (zcoeff J (n : ℤ) + (εNat : ℤ) * (zcoeff J ((n : ℤ) - (r + s)) - zcoeff J ((n : ℤ) - s))) -
      (zcoeff C_int (n : ℤ) + (εNat : ℤ) * (zcoeff C_int ((n : ℤ) - (r + s)) - zcoeff C_int ((n : ℤ) - r))) =
      ∑ i ∈ Finset.Icc k (k + (r + s) + 2),
        lam i *
          (PowerSeries.coeff n (Uinv (r + s) ^ (i - εNat) * (PowerSeries.X ^ (i * s) * (J : PowerSeries ℤ))) -
           PowerSeries.coeff n (Uinv (r + s) ^ (i - εNat) * (PowerSeries.X ^ (i * r) * (C_int : PowerSeries ℤ))))) :
    let u : ℕ := k * r
    let v : ℤ := (u : ℤ) + (s : ℤ) - (k : ℤ) * (s : ℤ)
    let w : ℤ := (u : ℤ) + (r : ℤ) - (k : ℤ) * (s : ℤ)
    let cTilde : ℤ → ℤ := fun n =>
      zcoeff C_int n + (εNat : ℤ) * (zcoeff C_int (n - (r + s)) - zcoeff C_int (n - r))
    let jTilde : ℤ → ℤ := fun n =>
      zcoeff J n + (εNat : ℤ) * (zcoeff J (n - (r + s)) - zcoeff J (n - s))
    let D : ℤ → ℤ := fun n => jTilde n - cTilde n
    (∀ n : ℤ, n < (u : ℤ) → 0 ≤ jTilde n) ∧
    (∀ h : ℕ, 1 ≤ h → h < k → D ((h * r + s : ℕ) : ℤ) = 0) ∧
    (∀ h : ℕ, 2 ≤ h → h ≤ k + 1 →
      D ((h * r + s : ℕ) : ℤ) ≤
        (εNat : ℤ) * (zcoeff J (((h - 1) * r : ℕ) : ℤ) - zcoeff J ((h * r : ℕ) : ℤ))) ∧
    D (u : ℤ) = -lam k ∧
    D ((u + s : ℕ) : ℤ) = lam k * zcoeff J v ∧
    D ((u + r : ℕ) : ℤ) = lam k * (zcoeff J w - 1) - lam (k + 1) ∧
    D ((u + (r + s) : ℕ) : ℤ) =
      lam k * ((k : ℤ) - 1 - (εNat : ℤ) + zcoeff J (w + s)) + lam (k + 1) * zcoeff J w := by
  intro u v w cTilde jTilde D
  have hm : 0 < r + s := by omega
  have hc_zero_step : ∀ l : ℕ, 1 ≤ l → zcoeff C_int ((r : ℤ) + (s : ℤ) - (l : ℤ) * (r : ℤ)) = 0 := by
    intro l hl
    induction l with
    | zero => omega
    | succ l ih =>
      by_cases hl0 : l = 0
      · subst hl0
        have heq : (r : ℤ) + (s : ℤ) - ((1 : ℕ) : ℤ) * (r : ℤ) = (s : ℤ) := by push_cast; ring
        rw [heq, zcoeff_nat]; exact hCs
      · have ih' := ih (by omega)
        have hstep := hCineq ((r : ℤ) + (s : ℤ) - (l : ℤ) * (r : ℤ))
        have hsub1 : (r : ℤ) + (s : ℤ) - (l : ℤ) * (r : ℤ) - (r : ℤ) =
            (r : ℤ) + (s : ℤ) - ((l + 1 : ℕ) : ℤ) * (r : ℤ) := by push_cast; ring
        have hneg : (r : ℤ) + (s : ℤ) - (l : ℤ) * (r : ℤ) - ((r : ℤ) + (s : ℤ)) < 0 := by
          have hpos : (0 : ℤ) < (l : ℤ) * (r : ℤ) := mul_pos (by omega) (by omega)
          linarith only [hpos]
        have h0 := zcoeff_of_neg C_int hneg
        have hnn : 0 ≤ zcoeff C_int ((r : ℤ) + (s : ℤ) - ((l + 1 : ℕ) : ℤ) * (r : ℤ)) := by
          rcases zcoeff_binary hCbin ((r : ℤ) + (s : ℤ) - ((l + 1 : ℕ) : ℤ) * (r : ℤ)) with h | h <;> omega
        rw [hsub1, ih', h0] at hstep
        omega
  have hcTilde_nonneg : ∀ n : ℤ, 0 ≤ cTilde n := by
    intro n
    dsimp only [cTilde]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε_le with hε | hε
    · rw [hε]; simp only [Nat.cast_zero, zero_mul, add_zero]
      rcases zcoeff_binary hCbin n with h | h <;> omega
    · rw [hε]; simp only [Nat.cast_one, one_mul]
      linarith only [hCineq n]
  have hD_zero_lt : ∀ n : ℤ, n < (u : ℤ) → D n = 0 := by
    intro n hn
    by_cases hneg : n < 0
    · dsimp only [D, jTilde, cTilde]
      rw [zcoeff_of_neg J hneg, zcoeff_of_neg J (by omega), zcoeff_of_neg J (by omega),
        zcoeff_of_neg C_int hneg, zcoeff_of_neg C_int (by omega), zcoeff_of_neg C_int (by omega)]
      ring
    · lift n to ℕ using (by omega)
      have hps := hD_ps n (by omega)
      change D (n : ℤ) = _ at hps
      rw [hps]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : k ≤ i := (Finset.mem_Icc.mp hi).1
      have h1 : (n : ℤ) - ((i * s : ℕ) : ℤ) < 0 := by
        have : u ≤ i * r := Nat.mul_le_mul_right r hik
        have : i * r < i * s := Nat.mul_lt_mul_of_pos_left hrs (by omega)
        omega
      have h2 : (n : ℤ) - ((i * r : ℕ) : ℤ) < 0 := by
        have : u ≤ i * r := Nat.mul_le_mul_right r hik
        omega
      rw [coeff_ps_X_pow_mul_Uinv (r + s) (i - εNat) (i * s) hm J n (by omega),
        coeff_ps_X_pow_mul_Uinv (r + s) (i - εNat) (i * r) hm C_int n (by omega),
        zcoeff_of_neg J h1, zcoeff_of_neg C_int h2, sub_self, mul_zero]
  have hjTilde_nonneg : ∀ n : ℤ, n < (u : ℤ) → 0 ≤ jTilde n := by
    intro n hn
    have h0 := hD_zero_lt n hn
    dsimp only [D] at h0
    linarith only [h0, hcTilde_nonneg n]
  have hcol_term_zero : ∀ (h i : ℕ), 1 ≤ h → h < i →
      PowerSeries.coeff (h * r + s) (Uinv (r + s) ^ (i - εNat) * (PowerSeries.X ^ (i * s) * (J : PowerSeries ℤ))) -
      PowerSeries.coeff (h * r + s) (Uinv (r + s) ^ (i - εNat) * (PowerSeries.X ^ (i * r) * (C_int : PowerSeries ℤ))) = 0 := by
    intro h i hh hhi
    have h1 : ((h * r + s : ℕ) : ℤ) - ((i * s : ℕ) : ℤ) < 0 := by
      have hhr : h * r < h * s := Nat.mul_lt_mul_of_pos_left hrs (by omega)
      have h1s : (h + 1) * s = h * s + s := by ring
      have his : (h + 1) * s ≤ i * s := Nat.mul_le_mul_right s (by omega)
      omega
    have h2_lt : ((h * r + s : ℕ) : ℤ) - ((i * r : ℕ) : ℤ) < ((r + s : ℕ) : ℤ) := by
      have hir : h * r ≤ i * r := Nat.mul_le_mul_right r hhi.le
      omega
    rw [coeff_ps_X_pow_mul_Uinv (r + s) (i - εNat) (i * s) hm J (h * r + s) (by omega),
      coeff_ps_X_pow_mul_Uinv (r + s) (i - εNat) (i * r) hm C_int (h * r + s) h2_lt,
      zcoeff_of_neg J h1]
    have hidx : ((h * r + s : ℕ) : ℤ) - ((i * r : ℕ) : ℤ) =
        (r : ℤ) + (s : ℤ) - (((i - h + 1 : ℕ) : ℤ)) * (r : ℤ) := by
      have hih : h ≤ i := by omega
      push_cast [Nat.cast_sub hih]; ring
    rw [hidx, hc_zero_step (i - h + 1) (by omega), sub_self]
  have hD_col_lt : ∀ h : ℕ, 1 ≤ h → h < k → D ((h * r + s : ℕ) : ℤ) = 0 := by
    intro h hh hhk
    have hle : h * r + s ≤ u + (r + s) := by
      have : h * r ≤ u := Nat.mul_le_mul_right r hhk.le; omega
    have hps := hD_ps (h * r + s) hle
    change D ((h * r + s : ℕ) : ℤ) = _ at hps
    rw [hps]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : k ≤ i := (Finset.mem_Icc.mp hi).1
    rw [hcol_term_zero h i hh (by omega), mul_zero]
  have h8 : ∀ h : ℕ, 2 ≤ h → h ≤ k + 1 →
      D ((h * r + s : ℕ) : ℤ) ≤
        (εNat : ℤ) * (zcoeff J (((h - 1) * r : ℕ) : ℤ) - zcoeff J ((h * r : ℕ) : ℤ)) := by
    intro h hh2 hhk
    have hsub1 := sub_one_mul_add (h := h) (r := r) (by omega)
    have hsub2 := sub_two_mul_add (h := h) (r := r) hh2
    have hc1 : zcoeff C_int ((h * r + s : ℕ) : ℤ) = 1 := by
      rw [zcoeff_nat, show h * r + s = r + s + (h - 1) * r by omega]
      exact hCprog2 (h - 1) (by omega)
    have hc2 : zcoeff C_int (((h * r + s : ℕ) : ℤ) - (r + s)) = 1 := by
      rw [show ((h * r + s : ℕ) : ℤ) - (r + s) = (((h - 1) * r : ℕ) : ℤ) by push_cast; omega,
        zcoeff_nat]
      exact hCprog1 (h - 1) (by omega)
    have hc3 : zcoeff C_int (((h * r + s : ℕ) : ℤ) - r) = 1 := by
      rw [show ((h * r + s : ℕ) : ℤ) - r = ((r + s + (h - 2) * r : ℕ) : ℤ) by push_cast; omega,
        zcoeff_nat]
      exact hCprog2 (h - 2) (by omega)
    have hct : cTilde ((h * r + s : ℕ) : ℤ) = 1 := by
      dsimp only [cTilde]; rw [hc1, hc2, hc3]; ring
    have hj1 : zcoeff J ((h * r + s : ℕ) : ℤ) ≤ 1 := by
      rcases zcoeff_binary hJbin ((h * r + s : ℕ) : ℤ) with h | h <;> omega
    have hj_m : ((h * r + s : ℕ) : ℤ) - (r + s) = (((h - 1) * r : ℕ) : ℤ) := by push_cast; omega
    have hj_s : ((h * r + s : ℕ) : ℤ) - s = ((h * r : ℕ) : ℤ) := by push_cast; omega
    dsimp only [D, jTilde]
    rw [hct, hj_m, hj_s]
    linarith only [hj1]
  have hkrs : k * r < k * s := Nat.mul_lt_mul_of_pos_left hrs (by omega)
  have hDu : D (u : ℤ) = -lam k := by
    have hps := hD_ps u (by omega); change D (u : ℤ) = _ at hps; rw [hps, Finset.sum_eq_single k]
    · have h1 : (u : ℤ) - ((k * s : ℕ) : ℤ) < 0 := by dsimp only [u]; omega
      have h2 : (u : ℤ) - ((k * r : ℕ) : ℤ) = 0 := by dsimp only [u]; omega
      rw [coeff_ps_X_pow_mul_Uinv (r + s) (k - εNat) (k * s) hm J u (by omega),
        coeff_ps_X_pow_mul_Uinv (r + s) (k - εNat) (k * r) hm C_int u (by omega),
        zcoeff_of_neg J h1, h2, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, zcoeff_nat, hC0]
      ring
    · intro i hi hik
      have hki : k < i := by have := (Finset.mem_Icc.mp hi).1; omega
      have hkis : k * s ≤ i * s := Nat.mul_le_mul_right s hki.le
      have hkir : k * r < i * r := Nat.mul_lt_mul_of_pos_right hki hr
      have h1 : (u : ℤ) - ((i * s : ℕ) : ℤ) < 0 := by dsimp only [u]; omega
      have h2 : (u : ℤ) - ((i * r : ℕ) : ℤ) < 0 := by dsimp only [u]; omega
      rw [coeff_ps_X_pow_mul_Uinv (r + s) (i - εNat) (i * s) hm J u (by omega),
        coeff_ps_X_pow_mul_Uinv (r + s) (i - εNat) (i * r) hm C_int u (by omega),
        zcoeff_of_neg J h1, zcoeff_of_neg C_int h2, sub_self, mul_zero]
    · intro h; exact (h (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim
  have hDus : D ((u + s : ℕ) : ℤ) = lam k * zcoeff J v := by
    have hps := hD_ps (u + s) (by omega); change D ((u + s : ℕ) : ℤ) = _ at hps
    rw [hps, Finset.sum_eq_single k]
    · have hv_lt : ((u + s : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) < ((r + s : ℕ) : ℤ) := by dsimp only [u]; omega
      have hs_lt : ((u + s : ℕ) : ℤ) - ((k * r : ℕ) : ℤ) < ((r + s : ℕ) : ℤ) := by dsimp only [u]; omega
      rw [coeff_ps_X_pow_mul_Uinv (r + s) (k - εNat) (k * s) hm J (u + s) hv_lt,
        coeff_ps_X_pow_mul_Uinv (r + s) (k - εNat) (k * r) hm C_int (u + s) hs_lt]
      have hv_eq : ((u + s : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) = v := by dsimp only [v]; push_cast; ring
      have hs_eq : ((u + s : ℕ) : ℤ) - ((k * r : ℕ) : ℤ) = (s : ℤ) := by dsimp only [u]; push_cast; ring
      rw [hv_eq, hs_eq, zcoeff_nat, hCs, sub_zero]
    · intro i hi hik
      have hki : k < i := by have := (Finset.mem_Icc.mp hi).1; omega
      rw [show u + s = k * r + s from rfl, hcol_term_zero k i (by omega) hki, mul_zero]
    · intro h; exact (h (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim
  have hDur : D ((u + r : ℕ) : ℤ) = lam k * (zcoeff J w - 1) - lam (k + 1) := by
    have hps := hD_ps (u + r) (by omega); change D ((u + r : ℕ) : ℤ) = _ at hps; rw [hps]
    rw [← Finset.sum_subset (s₁ := {k, k + 1})]
    · rw [Finset.sum_pair (by omega : k ≠ k + 1)]
      have hw_lt : ((u + r : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) < ((r + s : ℕ) : ℤ) := by dsimp only [u]; omega
      have hr_lt : ((u + r : ℕ) : ℤ) - ((k * r : ℕ) : ℤ) < ((r + s : ℕ) : ℤ) := by dsimp only [u]; omega
      have h1s_eq : (k + 1) * s = k * s + s := by ring
      have h1s_neg : ((u + r : ℕ) : ℤ) - (((k + 1) * s : ℕ) : ℤ) < 0 := by dsimp only [u]; omega
      have h1r_eq : ((u + r : ℕ) : ℤ) - (((k + 1) * r : ℕ) : ℤ) = 0 := by dsimp only [u]; push_cast; ring
      rw [coeff_ps_X_pow_mul_Uinv (r + s) (k - εNat) (k * s) hm J (u + r) hw_lt,
        coeff_ps_X_pow_mul_Uinv (r + s) (k - εNat) (k * r) hm C_int (u + r) hr_lt,
        coeff_ps_X_pow_mul_Uinv (r + s) (k + 1 - εNat) ((k + 1) * s) hm J (u + r) (by omega),
        coeff_ps_X_pow_mul_Uinv (r + s) (k + 1 - εNat) ((k + 1) * r) hm C_int (u + r) (by omega)]
      have hw_eq : ((u + r : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) = w := by dsimp only [w]; push_cast; ring
      have hr_eq : ((u + r : ℕ) : ℤ) - ((k * r : ℕ) : ℤ) = (r : ℤ) := by dsimp only [u]; push_cast; ring
      have hCr : C_int.coeff r = 1 := by simpa using hCprog1 1 (by omega)
      rw [hw_eq, hr_eq, zcoeff_nat, hCr, zcoeff_of_neg J h1s_neg, h1r_eq,
        show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, zcoeff_nat, hC0]
      ring
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi hnot
      simp only [Finset.mem_Icc] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hik2 : k + 2 ≤ i := by omega
      have hstep1 : (k + 1) * r < (k + 2) * r := Nat.mul_lt_mul_of_pos_right (by omega) hr
      have hstep2 : (k + 2) * r ≤ i * r := Nat.mul_le_mul_right r hik2
      have hstep3 : i * r < i * s := Nat.mul_lt_mul_of_pos_left hrs (by omega)
      have hur : (k + 1) * r = u + r := by dsimp only [u]; ring
      have h1 : ((u + r : ℕ) : ℤ) - ((i * s : ℕ) : ℤ) < 0 := by omega
      have h2 : ((u + r : ℕ) : ℤ) - ((i * r : ℕ) : ℤ) < 0 := by omega
      rw [coeff_ps_X_pow_mul_Uinv (r + s) (i - εNat) (i * s) hm J (u + r) (by omega),
        coeff_ps_X_pow_mul_Uinv (r + s) (i - εNat) (i * r) hm C_int (u + r) (by omega),
        zcoeff_of_neg J h1, zcoeff_of_neg C_int h2, sub_self, mul_zero]
  have hDum : D ((u + (r + s) : ℕ) : ℤ) =
      lam k * ((k : ℤ) - 1 - (εNat : ℤ) + zcoeff J (w + s)) + lam (k + 1) * zcoeff J w := by
    have hps := hD_ps (u + (r + s)) le_rfl; change D ((u + (r + s) : ℕ) : ℤ) = _ at hps; rw [hps]
    rw [← Finset.sum_subset (s₁ := {k, k + 1})]
    · rw [Finset.sum_pair (by omega : k ≠ k + 1)]
      have h1s_ge : k * s ≤ (k + 1) * s := Nat.mul_le_mul_right s (by omega)
      have hws_lt : ((u + (r + s) : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) < ((r + s : ℕ) : ℤ) := by dsimp only [u]; omega
      have hw1_lt : ((u + (r + s) : ℕ) : ℤ) - (((k + 1) * s : ℕ) : ℤ) < ((r + s : ℕ) : ℤ) := by dsimp only [u]; omega
      have hs1_lt : ((u + (r + s) : ℕ) : ℤ) - (((k + 1) * r : ℕ) : ℤ) < ((r + s : ℕ) : ℤ) := by
        have : (k + 1) * r = u + r := by dsimp only [u]; ring
        omega
      rw [coeff_ps_X_pow_mul_Uinv (r + s) (k - εNat) (k * s) hm J (u + (r + s)) hws_lt,
        coeff_ps_X_pow_mul_Uinv_eq (r + s) (k - εNat) (k * r) hm C_int (u + (r + s)) rfl,
        coeff_ps_X_pow_mul_Uinv (r + s) (k + 1 - εNat) ((k + 1) * s) hm J (u + (r + s)) hw1_lt,
        coeff_ps_X_pow_mul_Uinv (r + s) (k + 1 - εNat) ((k + 1) * r) hm C_int (u + (r + s)) hs1_lt]
      have hws_eq : ((u + (r + s) : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) = w + s := by dsimp only [w]; push_cast; ring
      have hw1_eq : ((u + (r + s) : ℕ) : ℤ) - (((k + 1) * s : ℕ) : ℤ) = w := by dsimp only [w]; push_cast; ring
      have hs1_eq : ((u + (r + s) : ℕ) : ℤ) - (((k + 1) * r : ℕ) : ℤ) = (s : ℤ) := by dsimp only [u]; push_cast; ring
      have hCm : C_int.coeff (r + s) = 1 := by simpa using hCprog2 0 (by omega)
      have hke : ((k - εNat : ℕ) : ℤ) = (k : ℤ) - (εNat : ℤ) := Nat.cast_sub (by omega)
      rw [hws_eq, hCm, hC0, hke, hw1_eq, hs1_eq, zcoeff_nat, hCs, sub_zero]
      ring
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi hnot
      simp only [Finset.mem_Icc] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hik2 : k + 1 < i := by omega
      have hum_eq : u + (r + s) = (k + 1) * r + s := by dsimp only [u]; ring
      rw [hum_eq, hcol_term_zero (k + 1) i (by omega) hik2, mul_zero]
  exact ⟨hjTilde_nonneg, hD_col_lt, h8, hDu, hDus, hDur, hDum⟩

private lemma rigidity_contradiction {C_int J : ℤ[X]} {d r s εNat k : ℕ} {lam : ℕ → ℤ}
    (hr : 0 < r) (hrs : r < s) (hε_le : εNat ≤ 1) (hk2 : 2 ≤ k) (hkd : k < d)
    (hε_cast : (εNat : ℤ) = 1 - J.coeff r)
    (hlamk_ne : lam k ≠ 0)
    (hCbin : ∀ n, C_int.coeff n = 0 ∨ C_int.coeff n = 1)
    (hJbin : ∀ n, J.coeff n = 0 ∨ J.coeff n = 1)
    (hC0 : C_int.coeff 0 = 1)
    (hCprog1 : ∀ h ≤ d, C_int.coeff (h * r) = 1)
    (hCprog2 : ∀ h < d, C_int.coeff (r + s + h * r) = 1)
    (hCs : C_int.coeff s = 0)
    (hCineq : ∀ n : ℤ, zcoeff C_int (n - r) ≤ zcoeff C_int n + zcoeff C_int (n - (r + s)))
    (hD_ps : ∀ n : ℕ, n ≤ k * r + (r + s) →
      (zcoeff J (n : ℤ) + (εNat : ℤ) * (zcoeff J ((n : ℤ) - (r + s)) - zcoeff J ((n : ℤ) - s))) -
      (zcoeff C_int (n : ℤ) + (εNat : ℤ) * (zcoeff C_int ((n : ℤ) - (r + s)) - zcoeff C_int ((n : ℤ) - r))) =
      ∑ i ∈ Finset.Icc k (k + (r + s) + 2),
        lam i *
          (PowerSeries.coeff n (Uinv (r + s) ^ (i - εNat) * (PowerSeries.X ^ (i * s) * (J : PowerSeries ℤ))) -
           PowerSeries.coeff n (Uinv (r + s) ^ (i - εNat) * (PowerSeries.X ^ (i * r) * (C_int : PowerSeries ℤ))))) :
    False := by
  let u : ℕ := k * r
  let v : ℤ := (u : ℤ) + (s : ℤ) - (k : ℤ) * (s : ℤ)
  let w : ℤ := (u : ℤ) + (r : ℤ) - (k : ℤ) * (s : ℤ)
  let cTilde : ℤ → ℤ := fun n =>
    zcoeff C_int n + (εNat : ℤ) * (zcoeff C_int (n - (r + s)) - zcoeff C_int (n - r))
  let jTilde : ℤ → ℤ := fun n =>
    zcoeff J n + (εNat : ℤ) * (zcoeff J (n - (r + s)) - zcoeff J (n - s))
  let D : ℤ → ℤ := fun n => jTilde n - cTilde n
  obtain ⟨hjTilde_nonneg, hD_col_lt, h8, hDu, hDus, hDur, hDum⟩ :=
    rigidity_matrix hr hrs hε_le hk2 hkd hCbin hJbin hC0 hCprog1 hCprog2 hCs hCineq hD_ps
  change ∀ n : ℤ, n < (u : ℤ) → 0 ≤ jTilde n at hjTilde_nonneg
  change ∀ h : ℕ, 1 ≤ h → h < k → D ((h * r + s : ℕ) : ℤ) = 0 at hD_col_lt
  change ∀ h : ℕ, 2 ≤ h → h ≤ k + 1 →
    D ((h * r + s : ℕ) : ℤ) ≤
      (εNat : ℤ) * (zcoeff J (((h - 1) * r : ℕ) : ℤ) - zcoeff J ((h * r : ℕ) : ℤ)) at h8
  change D (u : ℤ) = -lam k at hDu
  change D ((u + s : ℕ) : ℤ) = lam k * zcoeff J v at hDus
  change D ((u + r : ℕ) : ℤ) = lam k * (zcoeff J w - 1) - lam (k + 1) at hDur
  change D ((u + (r + s) : ℕ) : ℤ) =
    lam k * ((k : ℤ) - 1 - (εNat : ℤ) + zcoeff J (w + s)) + lam (k + 1) * zcoeff J w at hDum
  -- (10): zcoeff J u = 0, lam k >= 1, k > 1 + εNat
  have h10 : zcoeff J (u : ℤ) = 0 ∧ 1 ≤ lam k ∧ 1 + εNat < k := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε_le with hε | hε
    · have hcu : zcoeff C_int (u : ℤ) = 1 := by rw [zcoeff_nat]; exact hCprog1 k hkd.le
      have hDu_val : D (u : ℤ) = zcoeff J (u : ℤ) - 1 := by
        dsimp only [D, jTilde, cTilde]
        rw [hε]; simp only [Nat.cast_zero, zero_mul, add_zero, hcu]
      have hju_bin := zcoeff_binary hJbin (u : ℤ)
      omega
    · have hjr0 : zcoeff J (r : ℤ) = 0 := by
        rw [hε] at hε_cast; rw [zcoeff_nat]; omega
      have hjhr0 : ∀ h : ℕ, 1 ≤ h → h < k → zcoeff J ((h * r : ℕ) : ℤ) = 0 := by
        intro h hh hhk
        induction h with
        | zero => omega
        | succ h ih =>
          by_cases hh0 : h = 0
          · subst hh0; simpa using hjr0
          · have ih' := ih (by omega) (by omega)
            have hD0 := hD_col_lt (h + 1) (by omega) hhk
            have hle := h8 (h + 1) (by omega) (by omega)
            rw [hD0, hε, Nat.cast_one, one_mul, Nat.add_sub_cancel, ih', zero_sub] at hle
            have hbin := zcoeff_binary hJbin (((h + 1) * r : ℕ) : ℤ)
            omega
      have hback : ∀ n : ℤ, n + (s : ℤ) < (u : ℤ) →
          zcoeff J n ≤ zcoeff J (n + s) + zcoeff J (n - r) := by
        intro n hn
        have hnn := hjTilde_nonneg (n + s) hn
        dsimp only [jTilde] at hnn
        rw [hε, Nat.cast_one, one_mul] at hnn
        have h1 : n + (s : ℤ) - ((r : ℤ) + (s : ℤ)) = n - (r : ℤ) := by ring
        have h2 : n + (s : ℤ) - (s : ℤ) = n := by ring
        rw [h1, h2] at hnn
        linarith only [hnn]
      have hj_grid : ∀ h : ℕ, 1 ≤ h → h < k → ∀ l : ℕ,
          zcoeff J (((h * r : ℕ) : ℤ) - (l : ℤ) * (s : ℤ)) = 0 := by
        intro h
        induction h with
        | zero => intro h0; omega
        | succ h ih =>
          intro hh hhk l
          induction l with
          | zero => simpa using hjhr0 (h + 1) hh hhk
          | succ l ihl =>
            set n : ℤ := (((h + 1) * r : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) * (s : ℤ)
            have hns : n + (s : ℤ) = (((h + 1) * r : ℕ) : ℤ) - (l : ℤ) * (s : ℤ) := by
              dsimp only [n]; push_cast; ring
            have hlt : n + (s : ℤ) < (u : ℤ) := by
              rw [hns]
              have hhr_lt : (h + 1) * r < u := Nat.mul_lt_mul_of_pos_right hhk hr
              have hls_nn : (0 : ℤ) ≤ (l : ℤ) * (s : ℤ) := mul_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg s)
              omega
            have hb := hback n hlt
            rw [hns, ihl] at hb
            have hnr : zcoeff J (n - r) = 0 := by
              by_cases hh0 : h = 0
              · subst hh0
                have hpos : (0 : ℤ) < ((l + 1 : ℕ) : ℤ) * (s : ℤ) := mul_pos (by omega) (by omega)
                exact zcoeff_of_neg J (by dsimp only [n]; simp only [zero_add, one_mul]; linarith only [hpos])
              · rw [show n - (r : ℤ) = ((h * r : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) * (s : ℤ) by
                  dsimp only [n]; push_cast; ring]
                exact ih (by omega) (by omega) (l + 1)
            rw [hnr, add_zero] at hb
            have hbin := zcoeff_binary hJbin n
            omega
      have hsubk := sub_one_mul_add (h := k) (r := r) (by omega)
      have hjum : zcoeff J ((u : ℤ) - (r + s)) = 0 := by
        rw [show (u : ℤ) - (r + s) = (((k - 1) * r : ℕ) : ℤ) - ((1 : ℕ) : ℤ) * (s : ℤ) by
          dsimp only [u]; push_cast; omega]
        exact hj_grid (k - 1) (by omega) (by omega) 1
      have hj_desc : ∀ l : ℕ, 1 ≤ l →
          zcoeff J ((u : ℤ) - (l : ℤ) * (s : ℤ)) ≤ zcoeff J ((u : ℤ) - (s : ℤ)) := by
        intro l hl
        induction l with
        | zero => omega
        | succ l ih =>
          by_cases hl0 : l = 0
          · subst hl0; simp
          · have ih' := ih (by omega)
            set n : ℤ := (u : ℤ) - ((l + 1 : ℕ) : ℤ) * (s : ℤ)
            have hns : n + (s : ℤ) = (u : ℤ) - (l : ℤ) * (s : ℤ) := by dsimp only [n]; push_cast; ring
            have hls_pos : (0 : ℤ) < (l : ℤ) * (s : ℤ) := mul_pos (by omega) (by omega)
            have hb := hback n (by rw [hns]; linarith only [hls_pos])
            have hnr : zcoeff J (n - r) = 0 := by
              rw [show n - (r : ℤ) = (((k - 1) * r : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) * (s : ℤ) by
                dsimp only [n, u]; push_cast; omega]
              exact hj_grid (k - 1) (by omega) (by omega) (l + 1)
            rw [hns, hnr, add_zero] at hb
            linarith only [hb, ih']
      have hjus_ge_jv : zcoeff J v ≤ zcoeff J ((u : ℤ) - s) := by
        rw [show v = (u : ℤ) - ((k - 1 : ℕ) : ℤ) * (s : ℤ) by
          dsimp only [v]; rw [Nat.cast_sub (by omega)]; push_cast; ring]
        exact hj_desc (k - 1) (by omega)
      have hctu : cTilde (u : ℤ) = zcoeff C_int ((u : ℤ) - (r + s)) := by
        dsimp only [cTilde]; rw [hε, Nat.cast_one, one_mul]
        have h1 : zcoeff C_int (u : ℤ) = 1 := by rw [zcoeff_nat]; exact hCprog1 k hkd.le
        have h2 : zcoeff C_int ((u : ℤ) - r) = 1 := by
          rw [show (u : ℤ) - r = (((k - 1) * r : ℕ) : ℤ) by dsimp only [u]; push_cast; omega, zcoeff_nat]
          exact hCprog1 (k - 1) (by omega)
        rw [h1, h2]; ring
      have hjtu : jTilde (u : ℤ) = zcoeff J (u : ℤ) - zcoeff J ((u : ℤ) - s) := by
        dsimp only [jTilde]; rw [hε, Nat.cast_one, one_mul, hjum]; ring
      have heq1 : zcoeff J (u : ℤ) + lam k = zcoeff J ((u : ℤ) - s) + zcoeff C_int ((u : ℤ) - (r + s)) := by
        have h1 : D (u : ℤ) = jTilde (u : ℤ) - cTilde (u : ℤ) := rfl
        rw [hDu, hjtu, hctu] at h1; linarith only [h1]
      have heq2 : zcoeff J (u : ℤ) + zcoeff J v * lam k ≤ 0 := by
        have hle := h8 k hk2 (by omega)
        rw [hε, Nat.cast_one, one_mul, hjhr0 (k - 1) (by omega) (by omega), zero_sub] at hle
        have h1 : D ((u + s : ℕ) : ℤ) = lam k * zcoeff J v := hDus
        dsimp only [u] at h1 hle; linarith only [h1, hle]
      have hcm_nn : 0 ≤ zcoeff C_int ((u : ℤ) - (r + s)) := by
        rcases zcoeff_binary hCbin ((u : ℤ) - (r + s)) with h | h <;> omega
      have hju_bin := zcoeff_binary hJbin (u : ℤ)
      have hjv0 : zcoeff J v = 0 := by
        rcases zcoeff_binary hJbin v with h | h
        · exact h
        · rw [h, one_mul] at heq2; rw [h] at hjus_ge_jv; linarith only [heq1, heq2, hjus_ge_jv, hcm_nn]
      have hju0 : zcoeff J (u : ℤ) = 0 := by
        rw [hjv0, zero_mul, add_zero] at heq2; omega
      have hlam_pos : 1 ≤ lam k := by
        have hjus_nn : 0 ≤ zcoeff J ((u : ℤ) - s) := by
          rcases zcoeff_binary hJbin ((u : ℤ) - s) with h | h <;> omega
        rw [hju0, zero_add] at heq1; omega
      have hk3 : 1 + εNat < k := by
        rw [hε]; by_contra hle2
        have hk_eq2 : k = 2 := by omega
        have hv_eq : (u : ℤ) - s = v := by dsimp only [v]; rw [hk_eq2]; push_cast; ring
        have hum_neg : (u : ℤ) - (r + s) < 0 := by dsimp only [u]; rw [hk_eq2]; push_cast; omega
        rw [hju0, zero_add, hv_eq, hjv0, zcoeff_of_neg C_int hum_neg, add_zero] at heq1
        omega
      exact ⟨hju0, hlam_pos, hk3⟩
  -- Eliminate lam (k + 1)
  have h11 : zcoeff J (w + s) < D ((u + (r + s) : ℕ) : ℤ) + zcoeff J w * D ((u + r : ℕ) : ℤ) := by
    rw [hDum, hDur]
    have hjw_sq : zcoeff J w * (zcoeff J w - 1) = 0 := by
      rcases zcoeff_binary hJbin w with h | h <;> simp [h]
    have hcomb : lam k * ((k : ℤ) - 1 - (εNat : ℤ) + zcoeff J (w + s)) + lam (k + 1) * zcoeff J w +
        zcoeff J w * (lam k * (zcoeff J w - 1) - lam (k + 1)) =
        lam k * ((k : ℤ) - 1 - (εNat : ℤ) + zcoeff J (w + s)) := by
      have h0 : lam k * (zcoeff J w * (zcoeff J w - 1)) = 0 := by rw [hjw_sq, mul_zero]
      linarith only [h0]
    rw [hcomb]
    have hjws_nn : 0 ≤ zcoeff J (w + s) := by rcases zcoeff_binary hJbin (w + s) with h | h <;> omega
    have hk_ge : (1 : ℤ) ≤ (k : ℤ) - 1 - (εNat : ℤ) := by omega
    nlinarith only [h10.2.1, hk_ge, hjws_nn]
  have hDum_le : D ((u + (r + s) : ℕ) : ℤ) ≤ -(εNat : ℤ) * zcoeff J ((u + r : ℕ) : ℤ) := by
    have hle := h8 (k + 1) (by omega) le_rfl
    have heq1 : (k + 1) * r + s = u + (r + s) := by dsimp only [u]; ring
    have heq2 : (k + 1 - 1) * r = u := by dsimp only [u]; simp
    have heq3 : (k + 1) * r = u + r := by dsimp only [u]; ring
    rw [heq1, heq2, heq3, h10.1, zero_sub] at hle
    linarith only [hle]
  have hε_nn : (0 : ℤ) ≤ (εNat : ℤ) := Nat.cast_nonneg εNat
  have hDum_nonpos : D ((u + (r + s) : ℕ) : ℤ) ≤ 0 := by
    have hjur_nn : 0 ≤ zcoeff J ((u + r : ℕ) : ℤ) := by
      rcases zcoeff_binary hJbin ((u + r : ℕ) : ℤ) with h | h <;> omega
    nlinarith only [hDum_le, hjur_nn, hε_nn]
  have hsum_le : D ((u + (r + s) : ℕ) : ℤ) + D ((u + r : ℕ) : ℤ) ≤ (εNat : ℤ) := by
    have hcur : zcoeff C_int ((u + r : ℕ) : ℤ) = 1 := by
      rw [zcoeff_nat, show u + r = (k + 1) * r by dsimp only [u]; ring]
      exact hCprog1 (k + 1) (by omega)
    have hcu : zcoeff C_int (((u + r : ℕ) : ℤ) - r) = 1 := by
      rw [show ((u + r : ℕ) : ℤ) - r = (u : ℤ) by push_cast; ring, zcoeff_nat]
      exact hCprog1 k hkd.le
    have hcus_nn : 0 ≤ zcoeff C_int (((u + r : ℕ) : ℤ) - (r + s)) := by
      rcases zcoeff_binary hCbin (((u + r : ℕ) : ℤ) - (r + s)) with h | h <;> omega
    have hct_ge : 1 - (εNat : ℤ) ≤ cTilde ((u + r : ℕ) : ℤ) := by
      dsimp only [cTilde]; rw [hcur, hcu]; nlinarith only [hcus_nn, hε_nn]
    have hjus_le1 : zcoeff J (((u + r : ℕ) : ℤ) - (r + s)) ≤ 1 := by
      rcases zcoeff_binary hJbin (((u + r : ℕ) : ℤ) - (r + s)) with h | h <;> omega
    have hjurs_nn : 0 ≤ zcoeff J (((u + r : ℕ) : ℤ) - s) := by
      rcases zcoeff_binary hJbin (((u + r : ℕ) : ℤ) - s) with h | h <;> omega
    have hjt_le : jTilde ((u + r : ℕ) : ℤ) ≤ zcoeff J ((u + r : ℕ) : ℤ) + (εNat : ℤ) := by
      dsimp only [jTilde]; nlinarith only [hjus_le1, hjurs_nn, hε_nn]
    have hDur_le : D ((u + r : ℕ) : ℤ) ≤ zcoeff J ((u + r : ℕ) : ℤ) + 2 * (εNat : ℤ) - 1 := by
      dsimp only [D]; linarith only [hct_ge, hjt_le]
    have hjur_le1 : zcoeff J ((u + r : ℕ) : ℤ) ≤ 1 := by
      rcases zcoeff_binary hJbin ((u + r : ℕ) : ℤ) with h | h <;> omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hε_le with hε | hε
    · rw [hε] at hDum_le hDur_le ⊢; simp only [Nat.cast_zero] at hDum_le hDur_le ⊢; linarith only [hDum_le, hDur_le, hjur_le1]
    · rw [hε] at hDum_le hDur_le ⊢; simp only [Nat.cast_one] at hDum_le hDur_le ⊢; linarith only [hDum_le, hDur_le, hjur_le1]
  have hupper : D ((u + (r + s) : ℕ) : ℤ) + zcoeff J w * D ((u + r : ℕ) : ℤ) ≤ (εNat : ℤ) * zcoeff J w := by
    rcases zcoeff_binary hJbin w with h | h <;> (rw [h]; linarith only [hDum_nonpos, hsum_le])
  have hks2 : 2 * s ≤ k * s := Nat.mul_le_mul_right s hk2
  have hkrs : k * r < k * s := Nat.mul_lt_mul_of_pos_left hrs (by omega)
  have hws_lt_u : w + (s : ℤ) < (u : ℤ) := by dsimp only [w]; omega
  have hws_lt_m : w + (s : ℤ) < (r : ℤ) + (s : ℤ) := by dsimp only [w, u]; omega
  have hjt_ws : 0 ≤ jTilde (w + s) := hjTilde_nonneg (w + s) hws_lt_u
  have hws_sub_m : zcoeff J (w + (s : ℤ) - (r + s)) = 0 := zcoeff_of_neg J (by omega)
  have hws_sub_s : w + (s : ℤ) - (s : ℤ) = w := by ring
  dsimp only [jTilde] at hjt_ws
  rw [hws_sub_m, hws_sub_s, zero_sub] at hjt_ws
  linarith only [h11, hupper, hjt_ws]

private lemma coeff_rigidity {C_int J G : ℤ[X]} {d r s : ℕ}
    (hr : 0 < r) (hrs : r < s)
    (hCbin : ∀ n, C_int.coeff n = 0 ∨ C_int.coeff n = 1)
    (hJbin : ∀ n, J.coeff n = 0 ∨ J.coeff n = 1)
    (hC0 : C_int.coeff 0 = 1)
    (hCprog1 : ∀ h ≤ d, C_int.coeff (h * r) = 1)
    (hCprog2 : ∀ h < d, C_int.coeff (r + s + h * r) = 1)
    (hCs : C_int.coeff s = 0)
    (hCineq : ∀ n : ℤ, zcoeff C_int (n - r) ≤ zcoeff C_int n + zcoeff C_int (n - (r + s)))
    (hG1 : G.coeff 1 = 1 - J.coeff r)
    (hPS : ∀ K : ℕ, ∀ n < (K + 1) * r,
      PowerSeries.coeff n ((C_int : PowerSeries ℤ) *
        ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv (r + s) * PowerSeries.X ^ r) ^ i) =
      PowerSeries.coeff n ((J : PowerSeries ℤ) *
        ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv (r + s) * PowerSeries.X ^ s) ^ i)) :
    ∀ i, 2 ≤ i → i < d → Fcoeff G i = 0 := by
  by_contra hnot
  push Not at hnot
  have hε_eq : 1 - J.coeff r = 0 ∨ 1 - J.coeff r = 1 := by
    rcases hJbin r with h | h <;> simp [h]
  let εNat : ℕ := (1 - J.coeff r).toNat
  have hε_le : εNat ≤ 1 := by dsimp only [εNat]; rcases hε_eq with h | h <;> simp [h]
  have hε_cast : (εNat : ℤ) = 1 - J.coeff r := by dsimp only [εNat]; rcases hε_eq with h | h <;> simp [h]
  have hF1 : Fcoeff G 1 = -(εNat : ℤ) := by rw [Fcoeff_one, hG1, hε_cast]
  classical
  let k := Nat.find hnot
  have hk_spec := Nat.find_spec hnot
  have hk_min : ∀ i, 2 ≤ i → i < k → Fcoeff G i = 0 := by
    intro i hi2 hik; by_contra hne
    exact Nat.find_min hnot hik ⟨hi2, lt_trans hik hk_spec.2.1, hne⟩
  let K : ℕ := k + (r + s) + 2
  have hD_ps : ∀ n : ℕ, n ≤ k * r + (r + s) →
      (zcoeff J (n : ℤ) + (εNat : ℤ) * (zcoeff J ((n : ℤ) - (r + s)) - zcoeff J ((n : ℤ) - s))) -
      (zcoeff C_int (n : ℤ) + (εNat : ℤ) * (zcoeff C_int ((n : ℤ) - (r + s)) - zcoeff C_int ((n : ℤ) - r))) =
      ∑ i ∈ Finset.Icc k K,
        (-Fcoeff G i) *
          (PowerSeries.coeff n (Uinv (r + s) ^ (i - εNat) * (PowerSeries.X ^ (i * s) * (J : PowerSeries ℤ))) -
           PowerSeries.coeff n (Uinv (r + s) ^ (i - εNat) * (PowerSeries.X ^ (i * r) * (C_int : PowerSeries ℤ)))) := by
    intro n hn
    have hlt : n < (K + 1) * r := by dsimp only [K]; nlinarith
    exact rigidity_D_ps hr hε_le hk_spec.1 (by omega) hF1 hk_min (hPS K) hlt
  exact rigidity_contradiction hr hrs hε_le hk_spec.1 hk_spec.2.1 hε_cast
    (neg_ne_zero.mpr hk_spec.2.2) hCbin hJbin hC0 hCprog1 hCprog2 hCs hCineq hD_ps

-- ## Section 6: Final norm contradiction and main trinomial theorem

private lemma norm_contradiction {a : ℝ} {d : ℕ} {ε q : ℤ}
    (ha0 : 0 < a) (ha1 : a < 1) (hd2 : 2 ≤ d) (hε : ε = 0 ∨ ε = 1)
    (hroot : (-a) ^ d + (ε : ℝ) * (∑ j ∈ Finset.Ico 1 d, (-a) ^ j) + (q : ℝ) = 0) :
    False := by
  rcases hε with rfl | rfl
  · simp only [Int.cast_zero, zero_mul, add_zero] at hroot
    have hq_abs : |(q : ℝ)| = a ^ d := by
      have hq : (q : ℝ) = -((-a) ^ d) := by linarith
      rw [hq, abs_neg, abs_pow, abs_neg, abs_of_pos ha0]
    have hpos : 0 < a ^ d := pow_pos ha0 d
    have hlt1 : a ^ d < 1 := pow_lt_one₀ ha0.le ha1 (by omega)
    have hq_lt1 : |(q : ℝ)| < 1 := hq_abs ▸ hlt1
    have hq_pos : 0 < |(q : ℝ)| := hq_abs ▸ hpos
    have hq_ne : q ≠ 0 := by intro h; subst h; simp at hq_pos
    have hq_ge1 : (1 : ℝ) ≤ |(q : ℝ)| := by
      have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
      exact_mod_cast this
    linarith
  · simp only [Int.cast_one, one_mul] at hroot
    have hsum_id : ∀ n : ℕ, 1 ≤ n →
        (1 + a) * (-(∑ j ∈ Finset.Icc 1 n, (-a) ^ j)) = a * (1 - (-a) ^ n) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simp; ring
        · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have ih' := ih (by omega)
          have hpow : (-a) ^ (n + 1) = (-a) ^ n * (-a) := pow_succ (-a) n
          linarith
    have hIcc_eq : Finset.Icc 1 d = insert d (Finset.Ico 1 d) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hq_eq : (q : ℝ) = -(∑ j ∈ Finset.Icc 1 d, (-a) ^ j) := by
      rw [hIcc_eq, Finset.sum_insert (by simp)]; linarith
    have hmul : (1 + a) * (q : ℝ) = a * (1 - (-a) ^ d) := by
      rw [hq_eq]; exact hsum_id d (by omega)
    have hpow_abs : |(-a) ^ d| < 1 := by
      rw [abs_pow, abs_neg, abs_of_pos ha0]
      exact pow_lt_one₀ ha0.le ha1 (by omega)
    have hhi : (-a) ^ d < 1 := (abs_lt.mp hpow_abs).2
    have hpow_le_a : |(-a) ^ d| ≤ a := by
      rw [abs_pow, abs_neg, abs_of_pos ha0]
      calc a ^ d ≤ a ^ 1 := pow_le_pow_of_le_one ha0.le ha1.le (by omega)
        _ = a := pow_one a
    have hlo_a : -a ≤ (-a) ^ d := (abs_le.mp hpow_le_a).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      have : 0 < (1 + a) * (q : ℝ) := by rw [hmul]; nlinarith
      nlinarith
    have hq_lt1 : (q : ℝ) < 1 := by
      have : (1 + a) * (q : ℝ) < 1 + a := by rw [hmul]; nlinarith
      nlinarith
    have hq_ge1 : (1 : ℤ) ≤ q := by
      have : (0 : ℤ) < q := by exact_mod_cast hq_pos
      omega
    have hq_ge1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
    linarith

private lemma trinomial_bounds_6 {a : ℝ} {r s : ℕ} {B : ℝ[X]} {C_int : ℤ[X]}
    (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1)
    (hA_mon : ((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)).Monic)
    (hb : ∀ n, 0 ≤ B.coeff n) (hb0 : B.coeff 0 = 1)
    (hAB : ∀ n, (((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)) * B).coeff n = 0 ∨
      (((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)) * B).coeff n = 1)
    (hCcoeff : ∀ n, ((C_int.coeff n : ℤ) : ℝ) = (((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)) * B).coeff n)
    (hCbin : ∀ n, C_int.coeff n = 0 ∨ C_int.coeff n = 1) :
    C_int.coeff s = 0 ∧
    ∀ n : ℤ, zcoeff C_int (n - r) ≤ zcoeff C_int n + zcoeff C_int (n - (r + s)) := by
  let m := r + s
  have ha_nn : ∀ n, 0 ≤ ((1 : ℝ[X]) + C a * X ^ r + X ^ m).coeff n := by
    intro n; rw [coeff_trinomial]; split_ifs <;> linarith
  have hB_le1 : ∀ n, B.coeff n ≤ 1 := fun n =>
    coeff_le_one hA_mon hb ha_nn (by rw [mul_comm]; exact hAB) n
  have hBs0 : B.coeff s = 0 := by
    have hABm : (((1 : ℝ[X]) + C a * X ^ r + X ^ m) * B).coeff m ≤ 1 := by
      rcases hAB m with h | h <;> linarith
    rw [coeff_mul_trinomial, if_pos (by omega : r ≤ m), if_pos le_rfl, Nat.sub_self, hb0,
      show m - r = s by omega] at hABm
    have hBm := hb m
    have hBs := hb s
    nlinarith
  have hCs : C_int.coeff s = 0 := by
    have hABs : (((1 : ℝ[X]) + C a * X ^ r + X ^ m) * B).coeff s < 1 := by
      rw [coeff_mul_trinomial, hBs0, zero_add, if_neg (by omega : ¬ m ≤ s), add_zero]
      split_ifs with h
      · have hle := hB_le1 (s - r); nlinarith
      · norm_num
    rcases hCbin s with h0 | h1
    · exact h0
    · have := hCcoeff s; rw [h1] at this; simp at this; linarith
  refine ⟨hCs, fun n => ?_⟩
  by_cases h1 : zcoeff C_int (n - r) = 0
  · rw [h1]
    have ha' : 0 ≤ zcoeff C_int n := by rcases zcoeff_binary hCbin n with h | h <;> omega
    have hb' : 0 ≤ zcoeff C_int (n - (r + s)) := by
      rcases zcoeff_binary hCbin (n - (r + s)) with h | h <;> omega
    omega
  · have h1' : zcoeff C_int (n - r) = 1 := by
      rcases zcoeff_binary hCbin (n - r) with h | h
      · exact (h1 h).elim
      · exact h
    have hnr_nn : 0 ≤ n - (r : ℤ) := by
      by_contra hneg; rw [zcoeff_of_neg C_int (by omega)] at h1'; omega
    lift n to ℕ using (by omega)
    have hrn : r ≤ n := by omega
    have hCnr : (((1 : ℝ[X]) + C a * X ^ r + X ^ m) * B).coeff (n - r) = 1 := by
      have h := hCcoeff (n - r)
      have hz : zcoeff C_int ((n : ℤ) - r) = C_int.coeff (n - r) := by
        unfold zcoeff; rw [if_pos (by omega)]; congr 1; omega
      rw [hz] at h1'; rw [h1'] at h; simpa using h.symm
    rw [coeff_mul_trinomial] at hCnr
    have hterm_lt1 : (if r ≤ n - r then a * B.coeff (n - r - r) else 0) < 1 := by
      split_ifs with h
      · have hle := hB_le1 (n - r - r); nlinarith
      · norm_num
    have hpos_sum : 0 < B.coeff (n - r) + (if m ≤ n - r then B.coeff (n - r - m) else 0) := by linarith
    by_cases hB1 : 0 < B.coeff (n - r)
    · have hABn_pos : 0 < (((1 : ℝ[X]) + C a * X ^ r + X ^ m) * B).coeff n := by
        rw [coeff_mul_trinomial, if_pos hrn]
        have h0 := hb n
        have h3 : 0 ≤ if m ≤ n then B.coeff (n - m) else 0 := by split_ifs; exact hb _; rfl
        nlinarith
      have hCn1 : C_int.coeff n = 1 := by
        rcases hCbin n with h | h
        · have := hCcoeff n; rw [h] at this; simp at this; linarith
        · exact h
      have hnn : 0 ≤ zcoeff C_int ((n : ℤ) - (r + s)) := by
        rcases zcoeff_binary hCbin ((n : ℤ) - (r + s)) with h | h <;> omega
      rw [h1', zcoeff_nat, hCn1]; omega
    · have hB0 : B.coeff (n - r) = 0 := le_antisymm (not_lt.mp hB1) (hb _)
      rw [hB0, zero_add] at hpos_sum
      have hmnr : m ≤ n - r := by by_contra h; rw [if_neg h] at hpos_sum; linarith
      rw [if_pos hmnr] at hpos_sum
      have hABnm_pos : 0 < (((1 : ℝ[X]) + C a * X ^ r + X ^ m) * B).coeff (n - m) := by
        rw [coeff_mul_trinomial, if_pos (by omega : r ≤ n - m), show n - m - r = n - r - m by omega]
        have h0 := hb (n - m)
        have h3 : 0 ≤ if m ≤ n - m then B.coeff (n - m - m) else 0 := by split_ifs; exact hb _; rfl
        nlinarith
      have hCnm1 : C_int.coeff (n - m) = 1 := by
        rcases hCbin (n - m) with h | h
        · have := hCcoeff (n - m); rw [h] at this; simp at this; linarith
        · exact h
      have hz_nm : zcoeff C_int ((n : ℤ) - (r + s)) = C_int.coeff (n - m) := by
        unfold zcoeff; rw [if_pos (by dsimp only [m] at hmnr; omega)]; congr 1; dsimp only [m]; omega
      have hnn : 0 ≤ zcoeff C_int (n : ℤ) := by rcases zcoeff_binary hCbin (n : ℤ) with h | h <;> omega
      rw [h1', hz_nm, hCnm1]; omega

private lemma coeff_one_add_X_pow_zero_lt (m d t : ℕ) (ht0 : 0 < t) (htm : t < m) :
    (((1 : ℤ[X]) + X ^ m) ^ d).coeff t = 0 := by
  have hexp : ((1 : ℤ[X]) + X ^ m) ^ d =
      ∑ q ∈ Finset.range (d + 1), C (Nat.choose d q : ℤ) * X ^ (q * m) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [one_pow, mul_one, ← pow_mul, mul_comm m q]
    rw [map_natCast, mul_comm]
  rw [hexp, finsetSum_coeff]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [coeff_C_mul, coeff_X_pow]
  have hne : t ≠ q * m := by
    rcases q with _ | q
    · omega
    · have : m ≤ (q + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos q)
      omega
  simp [hne]

private lemma trinomial_minpoly_deg_ge_two {a : ℝ} {r s : ℕ} {B : ℝ[X]}
    (hr : 0 < r) (hrs : r < s) (ha0 : 0 < a) (ha1 : a < 1)
    (hA_mon : ((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)).Monic)
    (hB : B.Monic)
    (hAB : ∀ n, (((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)) * B).coeff n = 0 ∨
      (((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)) * B).coeff n = 1) :
    IsIntegral ℤ (-a) ∧ (minpoly ℤ (-a)).Monic ∧ 2 ≤ (minpoly ℤ (-a)).natDegree := by
  have hAr : ((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)).coeff r = a := by
    rw [coeff_trinomial]; simp [show r ≠ 0 by omega, show s ≠ 0 by omega]
  have ha_int : IsIntegral ℤ a := by
    rw [← hAr]; exact coeff_isIntegral hA_mon hB hAB r
  have ht_int : IsIntegral ℤ (-a) := ha_int.neg
  have hM_mon : (minpoly ℤ (-a)).Monic := minpoly.monic ht_int
  have hd2 : 2 ≤ (minpoly ℤ (-a)).natDegree := by
    generalize hM_eq : minpoly ℤ (-a) = M at hM_mon ⊢
    have h0_root : aeval (-a) M = 0 := hM_eq ▸ minpoly.aeval ℤ (-a)
    by_contra hlt
    have hcases : M.natDegree = 0 ∨ M.natDegree = 1 := by omega
    rcases hcases with hd0 | hd1
    · have hM1 : M = 1 := eq_one_of_monic_natDegree_zero hM_mon hd0
      rw [hM1, map_one] at h0_root; exact one_ne_zero h0_root
    · have hM1 : M.coeff 1 = 1 := by rw [← hd1]; exact hM_mon.leadingCoeff
      have hM_lin : M = X + C (M.coeff 0) := by
        ext n
        cases n with
        | zero => simp
        | succ n =>
          cases n with
          | zero =>
            change M.coeff 1 = (X + C (M.coeff 0)).coeff 1
            rw [coeff_add, coeff_X_one, coeff_C_succ, add_zero, hM1]
          | succ n =>
            simp only [coeff_add, coeff_X, coeff_C_succ, add_zero]
            rw [if_neg (by omega : 1 ≠ n + 1 + 1)]
            exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hM_lin, map_add, aeval_X, aeval_C] at h0_root
      have hq : (M.coeff 0 : ℝ) = a := by
        simp only [eq_intCast] at h0_root; linarith only [h0_root]
      have hpos : (0 : ℤ) < M.coeff 0 := by exact_mod_cast (hq.symm ▸ ha0)
      have hlt1 : M.coeff 0 < 1 := by exact_mod_cast (hq.symm ▸ ha1)
      omega
  exact ⟨ht_int, hM_mon, hd2⟩

private lemma exists_div_mod_by_monic {R : Type*} [CommRing R] [Nontrivial R]
    {q : R[X]} (hq : q.Monic) (p : R[X]) :
    ∃ B Rem : R[X], Rem + q * B = p ∧ Rem.degree < q.degree := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hlt : p.degree < q.degree
    · exact ⟨0, p, by simp, hlt⟩
    · have hp0 : p ≠ 0 := by
        intro h0
        rw [h0, degree_zero, degree_eq_natDegree hq.ne_zero] at hlt
        exact hlt (WithBot.bot_lt_coe _)
      have hdeg_le : q.natDegree ≤ p.natDegree := by
        have hle : q.degree ≤ p.degree := not_lt.mp hlt
        rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hp0] at hle
        exact WithBot.coe_le_coe.mp hle
      let c := p.leadingCoeff
      let k := p.natDegree - q.natDegree
      let p' := p - C c * X ^ k * q
      have hp'_deg_lt : p'.natDegree < n ∨ p' = 0 := by
        by_cases hp'0 : p' = 0
        · right; exact hp'0
        · left
          rw [← hn]
          have hterm_le : (C c * X ^ k * q).natDegree ≤ p.natDegree := by
            calc (C c * X ^ k * q).natDegree
              ≤ (C c * X ^ k).natDegree + q.natDegree := natDegree_mul_le
              _ ≤ (C c).natDegree + (X ^ k : R[X]).natDegree + q.natDegree := by
                  have := natDegree_mul_le (p := C c) (q := (X ^ k : R[X])); omega
              _ ≤ 0 + k + q.natDegree := by
                  have h1 : (C c).natDegree = 0 := natDegree_C c
                  have h2 : (X ^ k : R[X]).natDegree ≤ k := natDegree_X_pow_le k
                  omega
              _ = p.natDegree := by dsimp only [k]; omega
          have hle : p'.natDegree ≤ p.natDegree :=
            (natDegree_sub_le p _).trans (max_le le_rfl hterm_le)
          have hcoeff : p'.coeff p.natDegree = 0 := by
            dsimp only [p']
            rw [coeff_sub, mul_assoc, coeff_C_mul]
            have hdeg_eq : p.natDegree = q.natDegree + k := by dsimp only [k]; omega
            rw [hdeg_eq, coeff_X_pow_mul, ← leadingCoeff, hq.leadingCoeff, mul_one, ← hdeg_eq]
            exact sub_self _
          have hne : p'.natDegree ≠ p.natDegree := by
            intro heq
            have hlc : p'.leadingCoeff = 0 := by rw [leadingCoeff, heq]; exact hcoeff
            exact hp'0 (leadingCoeff_eq_zero.mp hlc)
          omega
      rcases hp'_deg_lt with hlt' | hp'0
      · obtain ⟨B', Rem, hEq, hRem⟩ := ih p'.natDegree hlt' p' rfl
        refine ⟨B' + C c * X ^ k, Rem, ?_, hRem⟩
        calc Rem + q * (B' + C c * X ^ k) = (Rem + q * B') + C c * X ^ k * q := by ring
          _ = p' + C c * X ^ k * q := by rw [hEq]
          _ = p := sub_add_cancel p _
      · refine ⟨C c * X ^ k, 0, ?_, ?_⟩
        · have : p = C c * X ^ k * q := sub_eq_zero.mp hp'0
          rw [zero_add, mul_comm, ← this]
        · rw [degree_zero, degree_eq_natDegree hq.ne_zero]; exact WithBot.bot_lt_coe _

private lemma trinomial_div_mod {a : ℝ} {r s : ℕ} {B : ℝ[X]} {C_int : ℤ[X]}
    (hr : 0 < r) (hrs : r < s)
    (hA_mon : ((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)).Monic)
    (hCmap : C_int.map (Int.castRingHom ℝ) = ((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)) * B)
    (ht_int : IsIntegral ℤ (-a)) :
    ∃ B_Z : (ℤ[X])[X],
      B_Z.map (aeval (-a)).toRingHom = B ∧
      ∀ n, minpoly ℤ (-a) ∣ (((1 : (ℤ[X])[X]) + C (-X) * X ^ r + X ^ (r + s)) * B_Z - C_int.map C).coeff n := by
  let m := r + s
  let A : ℝ[X] := 1 + C a * X ^ r + X ^ m
  let A_Z : (ℤ[X])[X] := 1 + C (-X) * X ^ r + X ^ m
  have hAZ_mon : A_Z.Monic := by
    have hdeg : A_Z.natDegree = m := by
      have hle : A_Z.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
        dsimp only [A_Z]; simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
        simp [show n ≠ 0 by omega, show n ≠ r by omega, show n ≠ m by omega]
      have hge : m ≤ A_Z.natDegree := le_natDegree_of_ne_zero (by
        dsimp only [A_Z]; simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
        simp [show m ≠ 0 by omega, show m ≠ r by omega])
      omega
    rw [Monic, leadingCoeff, hdeg]
    dsimp only [A_Z]; simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
    simp [show m ≠ 0 by omega, show m ≠ r by omega]
  obtain ⟨B_Z, Rem_Z, hdiv_eq, hRem_lt⟩ := exists_div_mod_by_monic hAZ_mon (C_int.map C)
  let ev : ℤ[X] →+* ℝ := (aeval (-a)).toRingHom
  have hAZ_ev : A_Z.map ev = A := by
    dsimp only [A_Z, A]
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    have hev : ev (-X) = a := by
      dsimp only [ev]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg, aeval_X, neg_neg]
    rw [hev]
  have hC_ev : (C_int.map C).map ev = A * B := by
    rw [Polynomial.map_map]
    have hcomp : ev.comp C = Int.castRingHom ℝ := by ext; simp [ev]
    rw [hcomp, hCmap]
  have hRem_deg : (Rem_Z.map ev).degree < A.degree := by
    have h2 : (Rem_Z.map ev).degree ≤ Rem_Z.degree := degree_map_le
    have h3 : A_Z.degree = A.degree := by
      rw [← hAZ_ev, degree_map_eq_of_leadingCoeff_ne_zero]
      rw [hAZ_mon.leadingCoeff, map_one]; exact one_ne_zero
    exact lt_of_le_of_lt h2 (h3 ▸ hRem_lt)
  have hmap_eq : Rem_Z.map ev + A * B_Z.map ev = A * B := by
    calc Rem_Z.map ev + A * B_Z.map ev
      = Rem_Z.map ev + A_Z.map ev * B_Z.map ev := by rw [hAZ_ev]
      _ = (Rem_Z + A_Z * B_Z).map ev := by rw [← Polynomial.map_mul, ← Polynomial.map_add]
      _ = (C_int.map C).map ev := by rw [hdiv_eq]
      _ = A * B := hC_ev
  have hRem_ev0 : Rem_Z.map ev = 0 := by
    have h1 : Rem_Z.map ev = A * (B - B_Z.map ev) := by
      rw [mul_sub]; exact eq_sub_of_add_eq hmap_eq
    by_contra hne
    have hBne : B - B_Z.map ev ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; exact hne h1
    have hge : A.degree ≤ (Rem_Z.map ev).degree := by
      rw [h1, mul_comm A, hA_mon.degree_mul, add_comm]
      exact le_add_of_nonneg_right (zero_le_degree_iff.mpr hBne)
    exact not_lt_of_ge hge hRem_deg
  have hB_ev : B_Z.map ev = B := by
    rw [hRem_ev0, zero_add] at hmap_eq
    exact mul_left_cancel₀ hA_mon.ne_zero hmap_eq
  have hAB_dvd : ∀ n, minpoly ℤ (-a) ∣ (A_Z * B_Z - C_int.map C).coeff n := by
    intro n
    have h1 : A_Z * B_Z - C_int.map C = -Rem_Z := by
      calc A_Z * B_Z - C_int.map C = A_Z * B_Z - (Rem_Z + A_Z * B_Z) := by rw [hdiv_eq]
        _ = A_Z * B_Z - (A_Z * B_Z + Rem_Z) := by rw [add_comm]
        _ = -Rem_Z := by rw [sub_add_cancel_left]
    rw [h1, coeff_neg]
    apply dvd_neg.mpr
    apply minpoly.isIntegrallyClosed_dvd ht_int
    have h0 := congrArg (fun p : ℝ[X] => p.coeff n) hRem_ev0
    simpa [coeff_map, ev] using h0
  exact ⟨B_Z, hB_ev, hAB_dvd⟩

private lemma trinomial_conj_prod {a : ℝ} {r s d : ℕ} {B : ℝ[X]} {C_int M : ℤ[X]} {B_Z : (ℤ[X])[X]}
    (hr : 0 < r) (hrs : r < s) (ha0 : 0 < a)
    (hb : ∀ n, 0 ≤ B.coeff n)
    (hCcoeff : ∀ n, ((C_int.coeff n : ℤ) : ℝ) = (((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)) * B).coeff n)
    (hCbin : ∀ n, C_int.coeff n = 0 ∨ C_int.coeff n = 1)
    (hC0 : C_int.coeff 0 = 1)
    (ht_int : IsIntegral ℤ (-a)) (hM_eq : M = minpoly ℤ (-a))
    (hM_mon : M.Monic) (hd : M.natDegree = d) (hd2 : 2 ≤ d)
    (hB_ev : B_Z.map (aeval (-a)).toRingHom = B)
    (hAB_dvd : ∀ n, M ∣ ((1 + C (-X) * X ^ r + X ^ (r + s)) * B_Z - C_int.map C).coeff n) :
    ∃ H : ℤ[X],
      (∑ j ∈ Finset.range (d + 1), C (M.coeff (d - j)) * (1 + X ^ (r + s)) ^ (d - j) * X ^ (j * r)) * H = C_int ∧
      H.coeff 0 = 1 ∧
      (∀ h ≤ d, C_int.coeff (h * r) = 1) ∧
      (∀ h < d, C_int.coeff (r + s + h * r) = 1) := by
  let m := r + s
  have hm : 0 < m := by omega
  let U : ℤ[X] := 1 + X ^ m
  let N : ℤ[X] := homPoly U d r M
  have hN_eq_sum : N = ∑ j ∈ Finset.range (d + 1), C (M.coeff (d - j)) * U ^ (d - j) * X ^ (j * r) := by
    dsimp only [N, homPoly]
    refine Finset.sum_bij (fun i _ => d - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_range] at hi; rw [Nat.sub_sub_self (by omega)]
  have hdd_M := divided_diff_Lpoly hM_mon hd (by omega) hAB_dvd M (le_of_eq hd)
  have hL_MB : Lpoly M d (C M * B_Z) = 0 := by
    ext n; rw [coeff_Lpoly, coeff_C_mul, coeff_zero]
    exact Lmap_eq_zero_of_dvd hM_mon d (dvd_mul_right M _)
  have hMd : M.coeff d = 1 := by rw [← hd]; exact hM_mon.leadingCoeff
  rw [hL_MB, mul_zero, sub_zero, hMd, map_one, one_mul] at hdd_M
  have hN_props := N_mirror_eq M d r s hM_mon hd hr (by omega)
  have hN0 : N.coeff 0 = 1 := hN_eq_sum ▸ hN_props.1
  obtain ⟨H, hH_eq⟩ := X_pow_dvd_of_mul_eq hN0 ((d - 1) * r) hdd_M
  have hNH : N * H = C_int := by
    apply mul_left_cancel₀ (pow_ne_zero ((d - 1) * r) X_ne_zero : (X ^ ((d - 1) * r) : ℤ[X]) ≠ 0)
    calc X ^ ((d - 1) * r) * (N * H) = N * (X ^ ((d - 1) * r) * H) := by ring
      _ = N * Lpoly M d B_Z := by rw [← hH_eq]
      _ = X ^ ((d - 1) * r) * C_int := hdd_M
  have hH0 : H.coeff 0 = 1 := by
    have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) hNH
    rw [mul_coeff_zero, hN0, one_mul, hC0] at h0; exact h0
  have hB_pos : ∀ h < d, 0 < B.coeff (h * r) := by
    intro h hh
    have hdd_h := divided_diff_Lpoly hM_mon hd (by omega) hAB_dvd (X ^ (d - 1 - h))
      (by rw [natDegree_X_pow]; omega)
    have hcoeff_d0 : (X ^ (d - 1 - h) : ℤ[X]).coeff d = 0 := by
      rw [coeff_X_pow, if_neg (by omega)]
    rw [hcoeff_d0, map_zero, zero_mul, zero_mul] at hdd_h
    have hhom_h : homPoly U d r (X ^ (d - 1 - h)) = U ^ (d - 1 - h) * X ^ ((h + 1) * r) := by
      unfold homPoly
      rw [Finset.sum_eq_single (d - 1 - h)]
      · rw [coeff_X_pow, if_pos rfl, map_one, one_mul, show d - (d - 1 - h) = h + 1 by omega]
      · intro i _ hne; rw [coeff_X_pow, if_neg hne, map_zero, zero_mul, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    rw [hhom_h, hH_eq] at hdd_h
    have hEq_L : Lpoly M d (C (X ^ (d - 1 - h)) * B_Z) = X ^ (h * r) * U ^ (d - 1 - h) * H := by
      apply mul_left_cancel₀ (pow_ne_zero (d * r) X_ne_zero : (X ^ (d * r) : ℤ[X]) ≠ 0)
      have hexp : (h + 1) * r + (d - 1) * r = d * r + h * r := by
        rw [← add_mul, ← add_mul]; congr 1; omega
      have h1 : U ^ (d - 1 - h) * X ^ ((h + 1) * r) * (X ^ ((d - 1) * r) * H) =
          X ^ (d * r) * (X ^ (h * r) * U ^ (d - 1 - h) * H) := by
        calc U ^ (d - 1 - h) * X ^ ((h + 1) * r) * (X ^ ((d - 1) * r) * H)
          = U ^ (d - 1 - h) * (X ^ ((h + 1) * r) * X ^ ((d - 1) * r)) * H := by ring
          _ = U ^ (d - 1 - h) * X ^ (d * r + h * r) * H := by rw [← pow_add, hexp]
          _ = X ^ (d * r) * (X ^ (h * r) * U ^ (d - 1 - h) * H) := by rw [pow_add]; ring
      rw [← h1]
      exact (sub_eq_zero.mp hdd_h).symm
    have hc1 := congrArg (fun p : ℤ[X] => p.coeff (h * r)) hEq_L
    rw [coeff_Lpoly, coeff_C_mul, mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, mul_coeff_zero,
      coeff_one_add_X_pow_zero m (d - 1 - h) hm, hH0, mul_one] at hc1
    have hBne : B.coeff (h * r) ≠ 0 := by
      intro h0
      have hev0 : aeval (-a) (B_Z.coeff (h * r)) = 0 := by
        have hBeq := congrArg (fun p : ℝ[X] => p.coeff (h * r)) hB_ev
        simpa [coeff_map, h0] using hBeq
      have hdvd : M ∣ B_Z.coeff (h * r) := hM_eq ▸ minpoly.isIntegrallyClosed_dvd ht_int hev0
      have hL0 : Lmap M d (X ^ (d - 1 - h) * B_Z.coeff (h * r)) = 0 :=
        Lmap_eq_zero_of_dvd hM_mon d (dvd_mul_of_dvd_right hdvd _)
      omega
    exact lt_of_le_of_ne (hb (h * r)) (Ne.symm hBne)
  have hCprog1 : ∀ h ≤ d, C_int.coeff (h * r) = 1 := by
    intro h hh
    have hABpos : 0 < (((1 : ℝ[X]) + C a * X ^ r + X ^ m) * B).coeff (h * r) := by
      rw [coeff_mul_trinomial]
      by_cases hlt : h < d
      · have h1 := hB_pos h hlt
        have h2 : 0 ≤ if r ≤ h * r then a * B.coeff (h * r - r) else 0 := by
          split_ifs; exact mul_nonneg ha0.le (hb _); rfl
        have h3 : 0 ≤ if m ≤ h * r then B.coeff (h * r - m) else 0 := by
          split_ifs; exact hb _; rfl
        linarith only [h1, h2, h3]
      · have hhd : h = d := by omega
        rw [hhd, if_pos (Nat.le_mul_of_pos_left r (by omega)),
          show d * r - r = (d - 1) * r by rw [Nat.sub_mul, one_mul]]
        have h1 := hB_pos (d - 1) (by omega)
        have h3 : 0 ≤ if m ≤ d * r then B.coeff (d * r - m) else 0 := by
          split_ifs; exact hb _; rfl
        have h0 := hb (d * r)
        nlinarith only [ha0, h1, h0, h3]
    rcases hCbin (h * r) with h0 | h1
    · have hc := hCcoeff (h * r); rw [h0] at hc; simp at hc; linarith only [hc, hABpos]
    · exact h1
  have hCprog2 : ∀ h < d, C_int.coeff (m + h * r) = 1 := by
    intro h hh
    have hABpos : 0 < (((1 : ℝ[X]) + C a * X ^ r + X ^ m) * B).coeff (m + h * r) := by
      rw [coeff_mul_trinomial, if_pos (Nat.le_add_right m (h * r)), Nat.add_sub_cancel_left]
      have h1 := hB_pos h hh
      have h0 := hb (m + h * r)
      have h2 : 0 ≤ if r ≤ m + h * r then a * B.coeff (m + h * r - r) else 0 := by
        split_ifs; exact mul_nonneg ha0.le (hb _); rfl
      linarith only [h1, h0, h2]
    rcases hCbin (m + h * r) with h0 | h1
    · have hc := hCcoeff (m + h * r); rw [h0] at hc; simp at hc; linarith only [hc, hABpos]
    · exact h1
  exact ⟨H, hN_eq_sum ▸ hNH, hH0, hCprog1, hCprog2⟩

private lemma trinomial_asym_false {a : ℝ} {r s : ℕ} {B : ℝ[X]}
    (hr : 0 < r) (hrs : r < s) (ha0 : 0 < a) (ha1 : a < 1)
    (hB : B.Monic) (hb : ∀ n, 0 ≤ B.coeff n) (hb0 : B.coeff 0 = 1)
    (hAB : ∀ n, (((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)) * B).coeff n = 0 ∨
      (((1 : ℝ[X]) + C a * X ^ r + X ^ (r + s)) * B).coeff n = 1) :
    False := by
  let m := r + s
  have hm : 0 < m := by omega
  set A : ℝ[X] := 1 + C a * X ^ r + X ^ m
  have hA_mon : A.Monic := by
    have hdeg : A.natDegree = m := by
      have hle : A.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
        rw [coeff_trinomial]; simp [show n ≠ 0 by omega, show n ≠ r by omega, show n ≠ m by omega]
      have hge : m ≤ A.natDegree := le_natDegree_of_ne_zero (by
        rw [coeff_trinomial]; simp [show m ≠ 0 by omega, show m ≠ r by omega])
      omega
    rw [Monic, leadingCoeff, hdeg, coeff_trinomial]
    simp [show m ≠ 0 by omega, show m ≠ r by omega]
  have hlifts : A * B ∈ lifts (Int.castRingHom ℝ) := by
    rw [lifts_iff_coeff_lifts]
    intro n; rcases hAB n with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  obtain ⟨C_int, hCmap, -, -⟩ := lifts_and_natDegree_eq_and_monic hlifts (hA_mon.mul hB)
  have hCcoeff : ∀ n, ((C_int.coeff n : ℤ) : ℝ) = (A * B).coeff n := by
    intro n; have := congrArg (fun p : ℝ[X] => p.coeff n) hCmap; simpa [coeff_map] using this
  have hCbin : ∀ n, C_int.coeff n = 0 ∨ C_int.coeff n = 1 := by
    intro n; rcases hAB n with h | h
    · left; exact_mod_cast (hCcoeff n).trans h
    · right; exact_mod_cast (hCcoeff n).trans h
  have hC0 : C_int.coeff 0 = 1 := by
    have h0 : (A * B).coeff 0 = 1 := by
      rw [coeff_mul_trinomial]; simp [hb0, show ¬ r ≤ 0 by omega, show ¬ m ≤ 0 by omega]
    exact_mod_cast (hCcoeff 0).trans h0
  obtain ⟨hCs, hCineq⟩ := trinomial_bounds_6 hr ha0 ha1 hA_mon hb hb0 hAB hCcoeff hCbin
  obtain ⟨ht_int, hM_mon, hd2'⟩ := trinomial_minpoly_deg_ge_two hr hrs ha0 ha1 hA_mon hB hAB
  obtain ⟨B_Z, hB_ev, hAB_dvd⟩ := trinomial_div_mod hr hrs hA_mon hCmap ht_int
  set M : ℤ[X] := minpoly ℤ (-a) with hM_def
  set d := M.natDegree with hd_def
  have hd2 : 2 ≤ d := hd2'
  obtain ⟨H, hNH, hH0, hCprog1, hCprog2⟩ :=
    trinomial_conj_prod hr hrs ha0 hb hCcoeff hCbin hC0 ht_int hM_def hM_mon hd_def.symm hd2 hB_ev hAB_dvd
  let U : ℤ[X] := 1 + X ^ m
  let N := ∑ j ∈ Finset.range (d + 1), C (M.coeff (d - j)) * U ^ (d - j) * X ^ (j * r)
  have hN_props := N_mirror_eq M d r s hM_mon hd_def.symm hr (by omega)
  let J : ℤ[X] := H * N.mirror
  have hJbin : ∀ n, J.coeff n = 0 ∨ J.coeff n = 1 :=
    flip_int_is_binary hN_props.1 (by rw [mul_comm, hNH]; exact hCbin)
  let G : ℤ[X] := ∑ j ∈ Finset.range (d + 1), C (M.coeff (d - j)) * X ^ j
  have hGcoeff : ∀ j, G.coeff j = if j ≤ d then M.coeff (d - j) else 0 := by
    intro j; dsimp only [G]; rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases hjd : j ≤ d
    · rw [if_pos hjd, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Ne.symm hij]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · rw [if_neg hjd]
      exact Finset.sum_eq_zero fun i hi => by rw [Finset.mem_range] at hi; simp [show j ≠ i by omega]
  have hG0 : G.coeff 0 = 1 := by
    rw [hGcoeff 0, if_pos (Nat.zero_le d), Nat.sub_zero, hd_def]
    exact hM_mon.leadingCoeff
  have hGdeg : G.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [hGcoeff j, if_neg (by omega)]
  have hC_G : C_int = H * ∑ j ∈ Finset.range (d + 1), C (G.coeff j) * U ^ (d - j) * X ^ (j * r) := by
    rw [← hNH, mul_comm]; congr 1
    refine Finset.sum_congr rfl fun j hj => by
      rw [hGcoeff j, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hJ_G : J = H * ∑ j ∈ Finset.range (d + 1), C (G.coeff j) * U ^ (d - j) * X ^ (j * s) := by
    dsimp only [J]; rw [hN_props.2.2]; congr 1
    refine Finset.sum_congr rfl fun j hj => by
      rw [hGcoeff j, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  -- G.coeff 1 = 1 - J.coeff r
  have hG1 : G.coeff 1 = 1 - J.coeff r := by
    have hN_small : ∀ t, 0 < t → t < r → N.coeff t = 0 := by
      intro t ht0 htr; dsimp only [N]; rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_mul_X_pow']
      by_cases hj0 : j = 0
      · subst hj0
        rw [zero_mul, if_pos (Nat.zero_le t), Nat.sub_zero, Nat.sub_zero, coeff_C_mul,
          coeff_one_add_X_pow_zero_lt m d t ht0 (by omega), mul_zero]
      · rw [if_neg (by have : r ≤ j * r := Nat.le_mul_of_pos_left r (Nat.pos_of_ne_zero hj0); omega)]
    have hNr : N.coeff r = G.coeff 1 := by
      dsimp only [N]; rw [finsetSum_coeff, Finset.sum_eq_single 1]
      · rw [one_mul, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_C_mul,
          coeff_one_add_X_pow_zero m (d - 1) hm, mul_one, hGcoeff 1, if_pos (by omega)]
      · intro j _ hj1
        rw [coeff_mul_X_pow']
        by_cases hj0 : j = 0
        · subst hj0
          rw [zero_mul, if_pos (Nat.zero_le r), Nat.sub_zero, Nat.sub_zero, coeff_C_mul,
            coeff_one_add_X_pow_zero_lt m d r hr (by omega), mul_zero]
        · rw [if_neg (by have : 2 * r ≤ j * r := Nat.mul_le_mul_right r (by omega); omega)]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    have hNrev0 : N.mirror.coeff 0 = 1 := by
      rw [hN_props.2.2, finsetSum_coeff, Finset.sum_eq_single 0]
      · have hMd : M.coeff d = 1 := by rw [hd_def]; exact hM_mon.leadingCoeff
        simp only [Nat.sub_zero, zero_mul, pow_zero, mul_one, coeff_C_mul, hMd, one_mul]
        exact coeff_one_add_X_pow_zero m d hm
      · intro j _ hj0
        rw [coeff_mul_X_pow', if_neg (by have : 0 < j * s := Nat.mul_pos (Nat.pos_of_ne_zero hj0) (by omega); omega)]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ d))).elim
    have hNrev_small : ∀ t, 0 < t → t ≤ r → N.mirror.coeff t = 0 := by
      intro t ht0 htr; rw [hN_props.2.2, finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_mul_X_pow']
      by_cases hj0 : j = 0
      · subst hj0
        rw [zero_mul, if_pos (Nat.zero_le t), Nat.sub_zero, Nat.sub_zero, coeff_C_mul,
          coeff_one_add_X_pow_zero_lt m d t ht0 (by omega), mul_zero]
      · rw [if_neg (by have : s ≤ j * s := Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero hj0); omega)]
    have hCr_eq : C_int.coeff r = H.coeff r + G.coeff 1 := by
      rw [← hNH, mul_comm, coeff_mul, ← Finset.sum_subset (s₁ := {(r, 0), (0, r)})]
      · rw [Finset.sum_pair (by intro h; have := congrArg Prod.fst h; omega), hN_props.1, hH0, hNr]; ring
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
      · intro x hx hnot
        have hxs : x.1 + x.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hx2_pos : 0 < x.2 := by by_contra h0; exact hnot.1 (Prod.ext (by omega) (by omega))
        have hx2_lt : x.2 < r := by by_contra hge; exact hnot.2 (Prod.ext (by omega) (by omega))
        rw [hN_small x.2 hx2_pos hx2_lt, mul_zero]
    have hJr_eq : J.coeff r = H.coeff r := by
      dsimp only [J]; rw [coeff_mul, Finset.sum_eq_single (r, 0)]
      · rw [hNrev0, mul_one]
      · intro x hx hne
        have hxs : x.1 + x.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hx2_pos : 0 < x.2 := by by_contra h0; exact hne (Prod.ext (by omega) (by omega))
        rw [hNrev_small x.2 hx2_pos (by omega), mul_zero]
      · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero r))).elim
    have hCr1 : C_int.coeff r = 1 := by simpa using hCprog1 1 (by omega)
    omega
  have hPS : ∀ K : ℕ, ∀ n < (K + 1) * r,
      PowerSeries.coeff n ((C_int : PowerSeries ℤ) *
        ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv (r + s) * PowerSeries.X ^ r) ^ i) =
      PowerSeries.coeff n ((J : PowerSeries ℤ) *
        ∑ i ∈ Finset.range (K + 1), PowerSeries.C (Fcoeff G i) * (Uinv (r + s) * PowerSeries.X ^ s) ^ i) := by
    intro K n hn
    have h := powerSeries_eq_below H G d r s K hG0 hGdeg hr hrs n hn
    rw [← hC_G, ← hJ_G] at h; exact h
  have hF_zero : ∀ i, 2 ≤ i → i < d → Fcoeff G i = 0 :=
    coeff_rigidity hr hrs hCbin hJbin hC0 hCprog1 hCprog2 hCs hCineq hG1 hPS
  let ε : ℤ := 1 - J.coeff r
  have hε_bin : ε = 0 ∨ ε = 1 := by rcases hJbin r with h | h <;> simp [ε, h]
  have hG_mid : ∀ j, 1 ≤ j → j < d → G.coeff j = ε := by
    intro j hj1 hjd
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0; exact hG1
      · have ih' := ih (by omega) (by omega)
        have hconv := sum_G_mul_Fcoeff G hG0 (j + 1)
        rw [if_neg (Nat.succ_ne_zero j), ← Finset.sum_subset (s₁ := {j, j + 1})] at hconv
        · rw [Finset.sum_pair (by omega : j ≠ j + 1)] at hconv
          simp only [Nat.add_sub_cancel_left, Nat.sub_self] at hconv
          rw [Fcoeff, Fcoeff_one, hG1, ih'] at hconv
          rcases hε_bin with h0 | h1
          · rw [h0] at hconv ⊢; linarith
          · rw [h1] at hconv ⊢; linarith
        · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        · intro i hi hnot
          rw [Finset.mem_range] at hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [hF_zero (j + 1 - i) (by omega) (by omega), mul_zero]
  have hroot : (-a) ^ d + (ε : ℝ) * (∑ j ∈ Finset.Ico 1 d, (-a) ^ j) + (M.coeff 0 : ℝ) = 0 := by
    have hM0 : aeval (-a) M = 0 := minpoly.aeval ℤ (-a)
    rw [aeval_eq_sum_range' (by omega : M.natDegree < d + 1)] at hM0
    have hsplit : Finset.range (d + 1) = ({0, d} : Finset ℕ) ∪ Finset.Ico 1 d := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico]; omega
    have hdisj : Disjoint ({0, d} : Finset ℕ) (Finset.Ico 1 d) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by omega : (0 : ℕ) ≠ d)] at hM0
    simp only [pow_zero, mul_one, Algebra.smul_def, eq_intCast] at hM0
    have hMd : M.coeff d = 1 := by rw [hd_def]; exact hM_mon.leadingCoeff
    rw [hMd, Int.cast_one, one_mul] at hM0
    have hmid : ∑ j ∈ Finset.Ico 1 d, (M.coeff j : ℝ) * (-a) ^ j =
        (ε : ℝ) * ∑ j ∈ Finset.Ico 1 d, (-a) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      have hMj : M.coeff j = ε := by
        have h1 := hG_mid (d - j) (by omega) (by omega)
        rw [hGcoeff (d - j), if_pos (by omega), Nat.sub_sub_self (by omega)] at h1; exact h1
      rw [hMj]
    rw [hmid] at hM0
    linarith
  exact norm_contradiction ha0 ha1 hd2 hε_bin hroot

private lemma trinomial_zero_one {A B : ℝ[X]} (hA : A.Monic) (hB : B.Monic)
    (ha : ∀ n, 0 ≤ A.coeff n) (hb : ∀ n, 0 ≤ B.coeff n)
    (ha0 : A.coeff 0 = 1) (hb0 : B.coeff 0 = 1)
    (hAB : ∀ n, (A * B).coeff n = 0 ∨ (A * B).coeff n = 1)
    (hcard : A.support.card ≤ 3) :
    ∀ n, A.coeff n = 0 ∨ A.coeff n = 1 := by
  by_cases hdeg0 : A.natDegree = 0
  · have hA1 : A = 1 := eq_one_of_monic_natDegree_zero hA hdeg0
    intro n; rw [hA1, coeff_one]; split_ifs <;> simp
  set m := A.natDegree
  have hm0 : 0 < m := Nat.pos_of_ne_zero hdeg0
  have hAm : A.coeff m = 1 := hA.leadingCoeff
  have h0mem : 0 ∈ A.support := mem_support_iff.mpr (by rw [ha0]; exact one_ne_zero)
  have hmmem : m ∈ A.support := mem_support_iff.mpr (by rw [hAm]; exact one_ne_zero)
  by_cases hsub2 : A.support ⊆ {0, m}
  · intro n
    by_cases hn : n ∈ A.support
    · have hnm := hsub2 hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnm
      rcases hnm with rfl | rfl
      · exact Or.inr ha0
      · exact Or.inr hAm
    · exact Or.inl (notMem_support_iff.mp hn)
  · rw [Finset.subset_iff] at hsub2
    push Not at hsub2
    obtain ⟨r, hrmem, hrnot⟩ := hsub2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
    have hr0 : 0 < r := Nat.pos_of_ne_zero hrnot.1
    have hrm : r < m := lt_of_le_of_ne (le_natDegree_of_mem_supp r hrmem) hrnot.2
    have hsupp : A.support = {0, r, m} := by
      have hsub : ({0, r, m} : Finset ℕ) ⊆ A.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({0, r, m} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hr0.ne, hm0.ne]),
          Finset.card_pair hrnot.2]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let a := A.coeff r
    have ha_pos : 0 < a := lt_of_le_of_ne (ha r) (Ne.symm (mem_support_iff.mp hrmem))
    have ha_le1 : a ≤ 1 := coeff_le_one hB ha hb hAB r
    by_cases ha_eq1 : a = 1
    · intro n
      by_cases hn : n ∈ A.support
      · rw [hsupp] at hn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl
        · exact Or.inr ha0
        · exact Or.inr ha_eq1
        · exact Or.inr hAm
      · exact Or.inl (notMem_support_iff.mp hn)
    · exfalso
      have ha_lt1 : a < 1 := lt_of_le_of_ne ha_le1 ha_eq1
      have hA_eq : A = 1 + C a * X ^ r + X ^ m := by
        ext n
        rw [coeff_trinomial]
        by_cases hn0 : n = 0
        · subst hn0; simp [ha0, hr0.ne, hm0.ne]
        by_cases hnr : n = r
        · subst hnr; simp [a, hr0.ne', hrm.ne]
        by_cases hnm : n = m
        · subst hnm; simp [hAm, hm0.ne', hrm.ne']
        have hnot : n ∉ A.support := by rw [hsupp]; simp [hn0, hnr, hnm]
        simp [notMem_support_iff.mp hnot, hn0, hnr, hnm]
      rw [hA_eq] at hAB
      have hBr : B.coeff r = 1 - a := by
        have h1 := hAB r
        rw [coeff_mul_trinomial, if_pos le_rfl, Nat.sub_self, hb0,
          if_neg (by omega : ¬ m ≤ r), add_zero, mul_one] at h1
        have hBr_nn := hb r
        rcases h1 with h | h <;> linarith
      have hm_ne_2r : m ≠ 2 * r := by
        intro h2r
        have h1 := hAB m
        rw [coeff_mul_trinomial, if_pos hrm.le, if_pos le_rfl, Nat.sub_self, hb0,
          show m - r = r by omega, hBr] at h1
        have hBm_nn := hb m
        rcases h1 with h | h <;> nlinarith
      by_cases hlt : 2 * r < m
      · have heq : r + (m - r) = m := Nat.add_sub_of_le hrm.le
        rw [← heq] at hAB
        exact trinomial_asym_false hr0 (by omega : r < m - r) ha_pos ha_lt1 hB hb hb0 hAB
      · have hgt : m < 2 * r := by omega
        let r' := m - r
        let s' := r
        have hr'0 : 0 < r' := by omega
        have hrs' : r' < s' := by omega
        have hm' : r' + s' = m := by omega
        have hBmir_mon : B.mirror.Monic := mirror_monic_of_coeff_zero_one hb0
        have hBmir_nn : ∀ n, 0 ≤ B.mirror.coeff n := by
          intro n; rw [mirror_coeff_eq (by rw [hb0]; exact one_ne_zero)]
          split_ifs; exact hb _; rfl
        have hBmir0 : B.mirror.coeff 0 = 1 := by
          rw [mirror_coeff_eq (by rw [hb0]; exact one_ne_zero), if_pos (Nat.zero_le _), Nat.sub_zero]
          exact hB.leadingCoeff
        have hABmir : ∀ n, (((1 : ℝ[X]) + C a * X ^ r' + X ^ (r' + s')) * B.mirror).coeff n = 0 ∨
            (((1 : ℝ[X]) + C a * X ^ r' + X ^ (r' + s')) * B.mirror).coeff n = 1 := by
          intro n
          rw [hm', ← trinomial_mirror a r m hr0 hrm, ← mirror_mul_of_domain]
          have hAB0 : (((1 : ℝ[X]) + C a * X ^ r + X ^ m) * B).coeff 0 ≠ 0 := by
            rw [coeff_mul_trinomial]; simp [hb0, show ¬ r ≤ 0 by omega, show ¬ m ≤ 0 by omega]
          rw [mirror_coeff_eq hAB0]
          split_ifs; exact hAB _; exact Or.inl rfl
        exact trinomial_asym_false hr'0 hrs' ha_pos ha_lt1 hBmir_mon hBmir_nn hBmir0 hABmir

end TrinomialMO339137

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R3.H1 := by
  intro P Q hP hQ hp hq hp0 hq0 hR _ _ _ _ _ hcard
  have hR' : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1 :=
    (OMA.R_Mathoverflow339137_mathoverflow_339137_R3.isZeroOne_iff (P * Q)).mp hR
  rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R3.isZeroOne_iff]
  rcases hcard with hP3 | hQ3
  · exact TrinomialMO339137.trinomial_zero_one hP hQ hp hq hp0 hq0 hR' hP3
  · have hQP : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by
      rw [mul_comm]; exact hR'
    have hQzo := TrinomialMO339137.trinomial_zero_one hQ hP hq hp hq0 hp0 hQP hQ3
    exact OMA.R_Mathoverflow339137_mathoverflow_339137_R3.zo_of_zo hq0 hQzo hp hQP
