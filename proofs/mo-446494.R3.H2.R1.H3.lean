import OMAReductions.R_mo_446494_R3_H2_R1

open Polynomial
open scoped BigOperators Function Polynomial

private theorem eval_eq_newton_sum (P : ℚ[X]) {d : ℕ} (hP : P.natDegree ≤ d) (j : ℕ) :
    P.eval (j : ℚ) = ∑ k : Fin (d + 1), ((fwdDiff (1 : ℚ))^[k.val] P.eval) 0 *
      (j.choose k.val : ℚ) := by
  let term (k : ℕ) : ℚ := ((fwdDiff (1 : ℚ))^[k] P.eval) 0 * (j.choose k : ℚ)
  change P.eval (j : ℚ) = ∑ k : Fin (d + 1), term k.val
  rw [Fin.sum_univ_eq_sum_range term]
  have hsum : P.eval (j : ℚ) = ∑ k ∈ Finset.range (j + 1), term k := by
    simpa [term, nsmul_eq_mul, mul_comm] using shift_eq_sum_fwdDiff_iter (1 : ℚ) P.eval j 0
  rw [hsum]
  rcases le_total j d with hjd | hdj
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjd))
    intro k _ hk
    have hjk : j < k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp [term, Nat.choose_eq_zero_of_lt hjk]
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdj))
    intro k _ hk
    have hdk : d < k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp [term, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (hP.trans_lt hdk)]

private theorem fwdDiff_int_of_prefix (g : ℚ → ℚ) {d : ℕ}
    (hg : ∀ j : ℕ, j ≤ d → ∃ a : ℤ, g (j : ℚ) = (a : ℚ)) (k : ℕ) (hk : k ≤ d) :
    ∃ a : ℤ, ((fwdDiff (1 : ℚ))^[k] g) 0 = (a : ℚ) := by
  classical
  let sample (j : ℕ) : ℤ := if hj : j ≤ d then Classical.choose (hg j hj) else 0
  refine ⟨∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) * sample j, ?_⟩
  rw [fwdDiff_iter_eq_sum_shift, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
  have hs : g (j : ℚ) = (sample j : ℚ) := by
    simpa only [sample, dif_pos hjd] using Classical.choose_spec (hg j hjd)
  rw [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, hs]
  simp only [Int.cast_mul]

theorem OMA.solution : OMA.R_mo_446494_R3_H2_R1.H3 := by
  intro d f c hdeg hsample
  classical
  let P : ℚ[X] := C (c : ℚ) * f
  have he (x : ℚ) : P.eval x = (c : ℚ) * f.eval x := by
    simp only [P, eval_mul, eval_C]
  have hP : P.natDegree ≤ d := (natDegree_C_mul_le (c : ℚ) f).trans hdeg
  have hg (j : ℕ) (hj : j ≤ d) : ∃ a : ℤ, P.eval (j : ℚ) = (a : ℚ) := by
    rw [he]
    exact hsample j hj
  choose a ha using fun k : Fin (d + 1) =>
    fwdDiff_int_of_prefix P.eval hg k.val (Nat.lt_succ_iff.mp k.isLt)
  refine ⟨a, fun j => ?_⟩
  rw [← he, eval_eq_newton_sum P hP j]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ha]
