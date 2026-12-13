import OMAStatements.S_mo_261409

/-!
For each fixed degree n, replace all odd iteration indices by a finite divisor test.
Substitution by the double iterate is identity plus an operator raising order by
at least two. Its Newton expansion therefore stops at floor ((n - 1) / 2).
The lowest nonzero coefficient after clearing denominators bounds all possible
positive integer roots, even if the root at zero is multiple.

The iteration polynomials were suggested in the answer to MO 261409 and the
finite-difference approach in the notes by @brennanmceachran.
Source: https://mathoverflow.net/questions/261409
-/

namespace OMA.R_mo_261409_R2

open OMA.S_mo_261409 (E B)
open PowerSeries Finset

/-- At least one Newton coefficient survives in each degree above two. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let U := fun P : PowerSeries ℚ => subst (E 1) P - P
    ∃ j ≤ (n - 1) / 2, coeff n (U^[j] X) ≠ 0

/-- For each degree, exclude just the divisors of the lowest nonzero coefficient.
The divisor set of zero is empty, so this test does not subsume H1. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    let U := fun P : PowerSeries ℚ => subst (E 1) P - P
    let P := ∑ j ∈ range ((n - 1) / 2 + 1),
      Polynomial.C (coeff n (U^[j] X) / (j.factorial : ℚ)) * descPochhammer ℚ j
    let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
    ∀ m ∈ (Q.coeff Q.natTrailingDegree).natAbs.divisors, Q.eval (m : ℤ) ≠ 0

/-- Ordinary finite coefficient formula when the inner series has no constant term. -/
theorem finite_subst {F : PowerSeries ℚ} (hF : constantCoeff F = 0)
    (P : PowerSeries ℚ) (n : ℕ) :
    coeff n (subst F P) = ∑ i ∈ range (n+1), coeff i P * coeff n (F ^ i) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hF),
    finsum_eq_sum_of_support_subset (s := range (n+1)) _ ?_]
  · simp only [smul_eq_mul]
  intro i hi
  change i ∈ range (n+1)
  rw [mem_range]
  by_contra! h
  apply hi
  have hx : X ^ i ∣ F ^ i := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hF) i
  exact show coeff i P • coeff n (F ^ i) = 0 by
    rw [X_pow_dvd_iff.mp hx n (by omega), smul_zero]

private theorem inner_zero : constantCoeff (E 0) = 0 := by simp [E]

private theorem double_zero : constantCoeff (E 1) = 0 := by
  change constantCoeff (subst (E 0) (E 0)) = 0
  rw [← coeff_zero_eq_constantCoeff, finite_subst inner_zero]
  simp [coeff_zero_eq_constantCoeff, inner_zero]

private theorem double_jet : X ^ 3 ∣ E 1 - X := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub, show E 1 = subst (E 0) (E 0) from rfl, finite_subst inner_zero]
  interval_cases i <;>
    norm_num [sum_range_succ, E, pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one, coeff_X,
      Nat.factorial, Algebra.algebraMap_self]

private theorem power_gap (i : ℕ) : X ^ (i + 2) ∣ E 1 ^ i - X ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show E 1 ^ (i+1) - X ^ (i+1) =
        (E 1 ^ i - X ^ i) * E 1 + X ^ i * (E 1 - X) by ring]
    apply dvd_add
    · rw [show i+1+2 = (i+2)+1 by omega, pow_succ]
      exact mul_dvd_mul ih (X_dvd_iff.mpr double_zero)
    · rw [show i+1+2 = i+3 by omega, pow_add]
      exact mul_dvd_mul (dvd_refl _) double_jet

/-- An order bound for a forward difference, including infinite series. -/
theorem order_jump (P : PowerSeries ℚ) (d : ℕ) (h : X ^ d ∣ P) :
    X ^ (d+2) ∣ subst (E 1) P - P := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  have hx := finite_subst (F := X) (by simp) P n
  rw [X_subst] at hx
  rw [map_sub, finite_subst double_zero, hx, sub_eq_zero]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < d
  · simp [X_pow_dvd_iff.mp h i hi]
  · have eq := X_pow_dvd_iff.mp (power_gap i) n (by omega)
    rw [map_sub, sub_eq_zero] at eq
    rw [eq]

private theorem newton_order (j : ℕ) :
    X ^ (2*j+1) ∣ (fun P : PowerSeries ℚ => subst (E 1) P - P)^[j] X := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', show 2*(j+1)+1 = 2*j+1+2 by omega]
    exact order_jump _ _ ih

private theorem subst_step (k : ℕ) : subst (E 0) (E k) = E (k+1) := by
  have h0 := HasSubst.of_constantCoeff_zero' inner_zero
  have hs : ∀ i, HasSubst (E i) := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hs := h0.comp ih
      rw [coe_substAlgHom] at hs
      exact hs
  induction k with
  | zero => rfl
  | succ k ih =>
    change subst (E 0) (subst (E k) (E 0)) = subst (E (k+1)) (E 0)
    rw [subst_comp_subst_apply (hs k) h0, ih]

private theorem double_iterate (m : ℕ) :
    (fun P : PowerSeries ℚ => subst (E 1) P)^[m+1] X = E (2*m+1) := by
  induction m with
  | zero => exact subst_X (HasSubst.of_constantCoeff_zero' double_zero)
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have h := HasSubst.of_constantCoeff_zero' inner_zero
    change subst (subst (E 0) (E 0)) (E (2*m+1)) = _
    rw [← subst_comp_subst_apply h h, subst_step, subst_step]
    congr 1

private theorem diff_orbit (j m : ℕ) :
    (fwdDiff 1)^[j] (fun r : ℕ => (fun P : PowerSeries ℚ => subst (E 1) P)^[r] X) m =
      (fun P : PowerSeries ℚ => subst (E 1) P - P)^[j]
        ((fun P : PowerSeries ℚ => subst (E 1) P)^[m] X) := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    let S := fun P : PowerSeries ℚ => subst (E 1) P
    have hd : fwdDiff 1 (fun r : ℕ => S^[r] X) =
        fun r => S^[r] X |> fun P => S P - P := by
      funext r
      simp only [fwdDiff, Function.iterate_succ_apply']
    have comm (k : ℕ) (f : ℕ → PowerSeries ℚ) :
        (fwdDiff 1)^[k] (fun r => S (f r) - f r) =
          fun r => S ((fwdDiff 1)^[k] f r) - (fwdDiff 1)^[k] f r := by
      induction k with
      | zero => rfl
      | succ k hk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk]
        funext r
        simp only [fwdDiff, S, subst_sub (HasSubst.of_constantCoeff_zero' double_zero)]
        abel
    rw [hd, comm]
    dsimp only [S]
    rw [ih]
    exact (Function.iterate_succ_apply' (fun P => S P - P) j (S^[m] X)).symm.trans
      (Function.iterate_succ_apply (fun P => S P - P) j (S^[m] X))

/-- The number of terms here depends on n alone. -/
theorem finite_expansion (m n : ℕ) (hn : 0 < n) :
    coeff n ((fun P : PowerSeries ℚ => subst (E 1) P)^[m] X) =
      ∑ j ∈ range ((n-1)/2+1), (m.choose j : ℚ) *
        coeff n ((fun P : PowerSeries ℚ => subst (E 1) P - P)^[j] X) := by
  have h := shift_eq_sum_fwdDiff_iter 1
    (fun r : ℕ => (fun P : PowerSeries ℚ => subst (E 1) P)^[r] X) m 0
  simp only [smul_eq_mul, mul_one, zero_add, diff_orbit, Function.iterate_zero,
    id_eq] at h
  rw [h, map_sum]
  apply sum_congr_of_eq_on_inter
  · intro j _ hj
    rw [mem_range, not_lt] at hj
    rw [map_nsmul, X_pow_dvd_iff.mp (newton_order j) n (by omega), smul_zero]
  · intro j _ hj
    rw [mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · intro j _ _
    rw [map_nsmul, nsmul_eq_mul]

private theorem eval_newton (d m : ℕ) (c : ℕ → ℚ) :
    (∑ j ∈ range (d+1), Polynomial.C (c j / (j.factorial : ℚ)) *
        descPochhammer ℚ j).eval (m : ℚ) =
      ∑ j ∈ range (d+1), (m.choose j : ℚ) * c j := by
  rw [Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  field_simp

private theorem newton_nonzero (d : ℕ) (c : ℕ → ℚ) (h : ∃ j ≤ d, c j ≠ 0) :
    (∑ j ∈ range (d+1), Polynomial.C (c j / (j.factorial : ℚ)) *
        descPochhammer ℚ j) ≠ 0 := by
  intro hzero
  suffices hz : ∀ m ≤ d, c m = 0 by
    obtain ⟨j, hj, he⟩ := h
    exact he (hz j hj)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have e := eval_newton d m c
    rw [hzero, Polynomial.eval_zero, sum_eq_single m] at e
    · simpa using e.symm
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · rw [ih j hlt (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
    · simp [hm]

/-- Cancel the entire power of the known root at zero before applying divisibility. -/
theorem root_divisor (Q : Polynomial ℤ) (hQ : Q ≠ 0) (m : ℕ) (hm : 0 < m)
    (hr : Q.IsRoot (m : ℤ)) : m ∈ (Q.coeff Q.natTrailingDegree).natAbs.divisors := by
  refine Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp ?_, Int.natAbs_ne_zero.mpr
    (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ)⟩
  have hm' : (m : ℤ) ≠ 0 := by positivity
  apply (mul_dvd_mul_iff_right (pow_ne_zero Q.natTrailingDegree hm')).mp
  apply Polynomial.dvd_term_of_isRoot_of_dvd_terms _ hr
  intro j hj
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_mul]
    exact dvd_zero _
  · rw [mul_comm (m : ℤ), ← pow_succ]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hgt) _

private theorem positive_eval (P : Polynomial ℚ) (hp : P ≠ 0) (m : ℕ) (hm : 0 < m)
    (h : let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
         ∀ a ∈ (Q.coeff Q.natTrailingDegree).natAbs.divisors, Q.eval (a : ℤ) ≠ 0) :
    P.eval (m : ℚ) ≠ 0 := by
  intro he
  let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  have hQ : Q ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp hp
  have hr : Q.eval (m : ℤ) = 0 := by
    obtain ⟨b, _, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
    have eq := Polynomial.eval_natCast_map (algebraMap ℤ ℚ) Q m
    rw [show Q.map (algebraMap ℤ ℚ) = b • P from hb, Polynomial.eval_smul, he, smul_zero] at eq
    exact (IsFractionRing.injective ℤ ℚ) (by rw [map_zero, ← eq])
  exact h m (root_divisor Q hQ m hm hr) hr

theorem main : H1 → H2 → type_of% @OMA.S_mo_261409.main := by
  rintro h1 h2 _ ⟨m, rfl⟩ n
  unfold B
  rw [mul_eq_zero, or_iff_right (by positivity : (n.factorial : ℚ) ≠ 0), map_sub,
    coeff_one, ← double_iterate]
  by_cases hn : n = 0
  · subst n
    rw [double_iterate]
    have hc : ∀ k, constantCoeff (E k) = 0 := by
      intro k
      induction k with
      | zero => exact inner_zero
      | succ k ih =>
        change constantCoeff (subst (E k) (E 0)) = 0
        rw [← coeff_zero_eq_constantCoeff, finite_subst ih]
        simp [coeff_zero_eq_constantCoeff, inner_zero]
    simp [coeff_zero_eq_constantCoeff, hc]
  rw [if_neg hn, zero_sub, neg_eq_zero, finite_expansion _ _ (by omega)]
  by_cases hl : n ≤ 2
  · have hd : (n-1)/2 = 0 := by omega
    rw [hd]
    interval_cases n <;> simp_all [coeff_X]
  have hlarge : 3 ≤ n := by omega
  rw [iff_false_intro (by omega : n ≠ 2), iff_false]
  let c := fun j : ℕ => coeff n ((fun P : PowerSeries ℚ => subst (E 1) P - P)^[j] X)
  have he := positive_eval _ (newton_nonzero _ c (h1 n hlarge)) (m+1) (by omega) (h2 n hlarge)
  rw [eval_newton] at he
  exact he

end OMA.R_mo_261409_R2
