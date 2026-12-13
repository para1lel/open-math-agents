import OMAReductions.R_mo_446494_R2_H2_R1_H1_R1

-- Step mo-446494.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction mo-446494.R2.H2.R1.H1.R1
-- Credit: @para1lel
-- The normalization follows @damred, reduction #269427, and the original
-- MathOverflow question 446494. We use a different local coefficient argument.

open Polynomial Finset

namespace LocalCubes

open OMA.R_mo_446494_R2_H2_R1_H1_R1

/- For an integer-valued polynomial f of degree at most 17, the polynomial
   3 M f(3X) has integer coefficients, where M = 17! / 3⁶ is prime to 3.
   In each Lagrange numerator at least five factors 3X − j admit cancellation
   of 3. The weights incorporate a sixth cancellation when available. -/
private abbrev M : ℤ := 487911424000

private def weight (i : Fin 18) : ℤ :=
  (-1) ^ (17 - i.val) * (Nat.choose 17 i.val : ℤ) * (if i.val % 3 = 0 then 1 else 3)

private noncomputable def factor (j : Fin 18) : ℤ[X] :=
  if j.val % 3 = 0 then X - C ((j.val / 3 : ℕ) : ℤ) else C 3 * X - C (j.val : ℤ)

private def value (i j : Fin 18) : ℤ :=
  (if j.val % 3 = 0 then 1 else 3) * ((i.val : ℤ) - j.val)

set_option maxHeartbeats 2000000 in
private lemma diagonal : ∀ i : Fin 18,
    weight i * (∏ j ∈ univ.erase i, value i j) = 3 ^ 17 * (3 * M) := by decide +kernel

private noncomputable def node (i : Fin 18) : ℚ := (i.val : ℚ) / 3

private lemma factor_eval (i j : Fin 18) :
    3 * ((factor j).map (Int.castRingHom ℚ)).eval (node i) = (value i j : ℚ) := by
  unfold factor node value
  split_ifs with h
  · have hj : (j.val : ℚ) = 3 * ((j.val / 3 : ℕ) : ℚ) := by
      exact_mod_cast (show j.val = 3 * (j.val / 3) by omega)
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, Int.coe_castRingHom]
    simp only [Int.cast_one, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    rw [hj]
    ring
  · simp only [Polynomial.map_sub, Polynomial.map_mul, map_X, map_C, eval_sub, eval_mul,
      eval_X, eval_C, Int.coe_castRingHom]
    push_cast
    ring

private noncomputable def basis (i : Fin 18) : ℤ[X] :=
  C (weight i) * ∏ j ∈ univ.erase i, factor j

private lemma basis_eval (i k : Fin 18) :
    ((basis i).map (Int.castRingHom ℚ)).eval (node k) =
      if i = k then 3 * (M : ℚ) else 0 := by
  unfold basis
  rw [Polynomial.map_mul, map_C, Polynomial.map_prod, eval_mul, eval_C, eval_prod]
  apply mul_left_cancel₀ (show (3 : ℚ) ^ 17 ≠ 0 by norm_num)
  rw [mul_left_comm, show (3 : ℚ) ^ 17 = ∏ _j ∈ (univ.erase i), (3 : ℚ) by simp,
    ← Finset.prod_mul_distrib]
  simp only [factor_eval, Int.coe_castRingHom]
  split_ifs with he
  · subst k
    rw [Finset.prod_const, card_erase_of_mem (mem_univ i)]
    norm_num only [card_univ, Fintype.card_fin, Nat.reduceSub]
    exact_mod_cast diagonal i
  · rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm he, mem_univ k⟩)
      (show (value k k : ℚ) = 0 by simp [value]), mul_zero, mul_zero]

private lemma basis_degree (i : Fin 18) : (basis i).natDegree ≤ 17 := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ _j ∈ univ.erase i, 1 := by
      refine sum_le_sum fun j _ => ?_
      unfold factor
      split_ifs
      · rw [natDegree_X_sub_C]
      · exact (natDegree_sub_le _ _).trans (max_le
          ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    _ = 17 := by simp

private lemma integral (f : ℚ[X]) (hd : f.natDegree ≤ 17)
    (hv : ∀ z : ℤ, ∃ w : ℤ, f.eval (z : ℚ) = (w : ℚ)) :
    ∃ F : ℤ[X], F.map (Int.castRingHom ℚ) = C (3 * (M : ℚ)) * f.comp (C 3 * X) := by
  choose a ha using hv
  let F := ∑ i : Fin 18, C (a i.val) * basis i
  have hF : F.natDegree ≤ 17 := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (basis_degree i)
  have hn : Function.Injective node := by
    intro i j h
    apply Fin.ext
    unfold node at h
    exact_mod_cast (div_left_inj' (by norm_num : (3 : ℚ) ≠ 0)).mp h
  refine ⟨F, eq_of_degrees_lt_of_eval_index_eq univ hn.injOn ?_ ?_ ?_⟩
  · apply degree_le_natDegree.trans_lt
    apply Nat.cast_lt.mpr
    simpa using (show (F.map (Int.castRingHom ℚ)).natDegree < 18 from
      lt_of_le_of_lt (natDegree_map_le.trans hF) (by decide))
  · apply degree_le_natDegree.trans_lt
    apply Nat.cast_lt.mpr
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans
      (Nat.mul_le_mul hd ((natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X))))) (by decide)
  · intro k _
    unfold F
    rw [Polynomial.map_sum, eval_finsetSum, sum_eq_single k]
    · rw [Polynomial.map_mul, map_C, eval_mul, eval_C, basis_eval, if_pos rfl,
        eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
        show 3 * node k = ((k.val : ℤ) : ℚ) by simp [node]; ring, ha]
      exact mul_comm _ _
    · intro i _ h
      rw [Polynomial.map_mul, eval_mul, basis_eval, if_neg h, mul_zero]
    · simp

/- A vector of four integers whose cubes add to 0 modulo 9 has equally
   many +1 and −1 residues. If their squares add to 0 modulo 3, none
   can occur, since the number would then be both even and a multiple of 3. -/
private lemma residue (x : ℤ) :
    (x % 3 = 0 ∧ x ^ 2 % 3 = 0 ∧ x ^ 3 % 9 = 0) ∨
    (x ^ 2 % 3 = 1 ∧ (x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8)) := by
  have hs : x ^ 2 % 3 = (x % 3) ^ 2 % 3 :=
    (show x ≡ x % 3 [ZMOD 3] by unfold Int.ModEq; omega).pow 2
  rcases cube9 x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> norm_num [hs, h, h']

private lemma vector_zero (v : Fin 4 → ℤ)
    (hs : 3 ∣ ∑ i, v i ^ 2) (hc : 9 ∣ ∑ i, v i ^ 3) : ∀ i, 3 ∣ v i := by
  rw [Fin.sum_univ_four] at hs hc
  have h0 := residue (v 0)
  have h1 := residue (v 1)
  have h2 := residue (v 2)
  have h3 := residue (v 3)
  suffices 3 ∣ v 0 ∧ 3 ∣ v 1 ∧ 3 ∣ v 2 ∧ 3 ∣ v 3 by
    intro i
    fin_cases i <;> simp_all only [Fin.zero_eta, Fin.reduceFinMk]
  omega

private lemma decompose (f : ℤ[X]) (k : ℕ) (hl : ∀ j < k, 3 ∣ f.coeff j) :
    ∃ A G : ℤ[X], f = 3 * A + X ^ k * G ∧ G.coeff 0 = f.coeff k := by
  let A := ∑ j ∈ range k, monomial j (f.coeff j / 3)
  have ha (n : ℕ) : A.coeff n = if n < k then f.coeff n / 3 else 0 := by
    simp [A, finsetSum_coeff, coeff_monomial]
  have hd : X ^ k ∣ f - 3 * A := by
    refine X_pow_dvd_iff.mpr fun j hj => ?_
    rw [coeff_sub, coeff_ofNat_mul, ha, if_pos hj, Int.mul_ediv_cancel' (hl j hj), sub_self]
  obtain ⟨G, hG⟩ := hd
  have he := sub_eq_iff_eq_add'.mp hG
  refine ⟨A, G, he, ?_⟩
  conv_rhs => rw [he, coeff_add, coeff_ofNat_mul, ha, if_neg (lt_irrefl k),
    coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, mul_zero, zero_add]

/- If all coefficients below k are divisible by 3, write F = 3 A + X^k G.
   Two coefficients of F³ isolate G(0)² modulo 3 and G(0)³ modulo 9. -/
private lemma two_coeffs (f : ℤ[X]) (k : ℕ) (hk : 0 < k)
    (h0 : f.coeff 0 % 9 = 3) (hl : ∀ j < k, 3 ∣ f.coeff j) :
    (f ^ 3).coeff (2 * k) ≡ 9 * f.coeff k ^ 2 [ZMOD 27] ∧
    (f ^ 3).coeff (3 * k) ≡ f.coeff k ^ 3 [ZMOD 9] := by
  obtain ⟨A, G, he, hg⟩ := decompose f k hl
  have ha : A.coeff 0 ≡ 1 [ZMOD 3] := by
    rw [he, coeff_add, coeff_ofNat_mul, coeff_X_pow_mul', if_neg (by omega)] at h0
    change A.coeff 0 % 3 = 1 % 3
    omega
  have hexp : f ^ 3 = 27 * (A ^ 3 + X ^ k * (A ^ 2 * G)) +
      9 * (X ^ (2 * k) * (A * G ^ 2)) + X ^ (3 * k) * G ^ 3 := by
    rw [he, mul_comm 2 k, mul_comm 3 k, pow_mul, pow_mul]
    ring
  constructor
  · rw [hexp, coeff_add, coeff_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_X_pow_mul',
        if_pos le_rfl, Nat.sub_self, coeff_X_pow_mul', if_neg (by omega),
        coeff_zero_eq_eval_zero, eval_mul, eval_pow, ← coeff_zero_eq_eval_zero,
        ← coeff_zero_eq_eval_zero, hg]
    have h : A.coeff 0 * f.coeff k ^ 2 ≡ f.coeff k ^ 2 [ZMOD 3] := by
      simpa using ha.mul_right (f.coeff k ^ 2)
    unfold Int.ModEq at h ⊢
    omega
  · rw [hexp, coeff_add, coeff_add, coeff_ofNat_mul, coeff_ofNat_mul,
        coeff_X_pow_mul' (G ^ 3), if_pos le_rfl, Nat.sub_self,
        coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hg]
    unfold Int.ModEq
    omega

private lemma descent (F : Fin 4 → ℤ[X]) (h0 : ∀ i, (F i).coeff 0 % 9 = 3)
    (hs : ∀ n : ℕ, 1 < n → ∑ i, (F i ^ 3).coeff n = 0) :
    ∀ k i, 3 ∣ (F i).coeff k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : 0 < k
    · have aux (i : Fin 4) := two_coeffs (F i) k hk (h0 i) (fun j hj => ih j hj i)
      have sq : ∑ i, (F i ^ 3).coeff (2 * k) ≡ ∑ i, 9 * (F i).coeff k ^ 2 [ZMOD 27] :=
        Int.ModEq.sum fun i _ => (aux i).1
      have cu : ∑ i, (F i ^ 3).coeff (3 * k) ≡ ∑ i, (F i).coeff k ^ 3 [ZMOD 9] :=
        Int.ModEq.sum fun i _ => (aux i).2
      rw [hs _ (by omega), ← Finset.mul_sum] at sq
      rw [hs _ (by omega)] at cu
      apply vector_zero (fun i => (F i).coeff k)
      · unfold Int.ModEq at sq
        omega
      · exact Int.modEq_zero_iff_dvd.mp cu.symm
    · have hk' : k = 0 := by omega
      subst k
      intro i
      have := h0 i
      omega

/- After descent write the first coefficients as 3a,3b,3c,3d. Since
   a ≡ 1 and b³ ≡ b modulo 3, the linear coefficient of the cube is
   congruent to three times its cubic coefficient modulo 3⁵. -/
private lemma slope (f : ℤ[X]) (h0 : f.coeff 0 % 9 = 3)
    (hd : ∀ k, 3 ∣ f.coeff k) :
    (f ^ 3).coeff 1 ≡ 3 * (f ^ 3).coeff 3 [ZMOD 243] := by
  have h1 : (f ^ 3).coeff 1 = 3 * f.coeff 0 ^ 2 * f.coeff 1 := by
    norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ]
    ring
  have h3 : (f ^ 3).coeff 3 = f.coeff 1 ^ 3 + 3 *
      (f.coeff 0 ^ 2 * f.coeff 3 + 2 * f.coeff 0 * f.coeff 1 * f.coeff 2) := by
    norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ]
    ring
  obtain ⟨a, ha⟩ := hd 0
  obtain ⟨b, hb⟩ := hd 1
  obtain ⟨c, hc⟩ := hd 2
  obtain ⟨d, he⟩ := hd 3
  have ha' : a ≡ 1 [ZMOD 3] := by unfold Int.ModEq; omega
  have hab : a ^ 2 * b ≡ b [ZMOD 3] := by simpa using (ha'.pow 2).mul_right b
  have e : a ^ 2 * b ≡ b ^ 3 [ZMOD 3] := hab.trans (Int.modEq_iff_dvd.mpr (cubeInt b))
  obtain ⟨k, hk⟩ := e.dvd
  rw [h1, h3, ha, hb, hc, he]
  refine Int.modEq_iff_dvd.mpr ⟨k + a ^ 2 * d + 2 * a * b * c, ?_⟩
  linear_combination 81 * hk

private lemma normalized (α : Fin 4 → ℚ[X]) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ))
    (hd : ∀ i, (α i).natDegree ≤ 17)
    (hs : ∑ i, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ)) (hQ : Q % 9 = 4) : 3 ∣ P := by
  choose F hF using fun i => integral (α i) (hd i) (hv i)
  have hZ : ∑ i, F i ^ 3 = C (81 * M ^ 3 * P) * X + C (27 * M ^ 3 * Q) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_sum, Polynomial.map_pow, hF, mul_pow, ← Finset.mul_sum,
      ← pow_comp, ← Polynomial.sum_comp, hs, add_comp, mul_comp, C_comp, X_comp, Polynomial.map_add,
      Polynomial.map_mul, map_X, map_C, Int.coe_castRingHom]
    push_cast
    simp only [C_mul, C_pow, C_ofNat]
    ring
  choose u hu using fun i => hv i 0
  have sum_u : ∑ i, u i ^ 3 = Q := by
    have eq := congrArg (fun p : ℚ[X] => p.eval 0) hs
    simp only [Int.cast_zero] at hu
    simp only [eval_finsetSum, eval_pow, hu, eval_add, eval_mul, eval_C, eval_X,
      mul_zero, zero_add] at eq
    exact_mod_cast eq
  have hu1 (i : Fin 4) : u i % 3 = 1 := by
    rw [Fin.sum_univ_four] at sum_u
    have h := pt4 (u 0) (u 1) (u 2) (u 3) (by rw [sum_u, hQ])
    fin_cases i <;> simp_all only [Fin.zero_eta, Fin.reduceFinMk]
  have h0 (i : Fin 4) : (F i).coeff 0 % 9 = 3 := by
    have he : (F i).coeff 0 = 3 * M * u i := by
      have eq := congrArg (fun p : ℚ[X] => p.coeff 0) (hF i)
      have hz : (α i).eval 0 = (u i : ℚ) := by simpa using hu i
      simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul] at eq
      simp only [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_C, eval_X, mul_zero, hz] at eq
      rw [coeff_zero_eq_eval_zero]
      exact_mod_cast eq
    rw [he]
    have := hu1 i
    unfold M
    omega
  have hhigh (n : ℕ) (hn : 1 < n) : ∑ i, (F i ^ 3).coeff n = 0 := by
    rw [← finsetSum_coeff, hZ, coeff_add, coeff_C_mul_X, coeff_C,
      if_neg (by omega), if_neg (by omega), add_zero]
  have hlow : ∑ i, (F i ^ 3).coeff 1 = 81 * M ^ 3 * P := by
    rw [← finsetSum_coeff, hZ, coeff_add, coeff_C_mul_X, coeff_C,
      if_pos rfl, if_neg (by decide), add_zero]
  have e : ∑ i, (F i ^ 3).coeff 1 ≡ ∑ i, 3 * (F i ^ 3).coeff 3 [ZMOD 243] :=
    Int.ModEq.sum fun i _ => slope (F i) (h0 i) (fun k => descent F h0 hhigh k i)
  rw [hlow, ← Finset.mul_sum, hhigh 3 (by decide), mul_zero] at e
  rw [mul_assoc] at e
  have hdiv : M ^ 3 * P ≡ 0 [ZMOD 3] :=
    Int.ModEq.mul_left_cancel' (c := 81) (by decide) (by rw [mul_zero]; exact e)
  have hM : M ^ 3 ≡ 1 [ZMOD 3] := by decide
  exact Int.modEq_zero_iff_dvd.mp ((show P ≡ M ^ 3 * P [ZMOD 3] by
    simpa using hM.symm.mul_right P).trans hdiv)

end LocalCubes

open LocalCubes OMA.R_mo_446494_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_mo_446494_R2_H2_R1_H1_R1.H1 := by
  intro α P Q hv _ hd _ hs
  by_contra hP
  let t := (4 - Q) * P ^ 5
  let q : ℚ[X] := X + C (t : ℚ)
  apply hP
  refine normalized (fun i => (α i).comp q) P (P * t + Q) ?_ ?_ ?_ ?_
  · intro i z
    obtain ⟨w, hw⟩ := hv i (z + t)
    exact ⟨w, by simpa [q, eval_comp] using hw⟩
  · intro i
    have hq : q.natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (hd i) hq).trans (by decide))
  · have he := congrArg (fun p : ℚ[X] => p.comp q) hs
    simp only [Polynomial.sum_comp, pow_comp, add_comp, mul_comp, C_comp, X_comp] at he
    rw [he]
    unfold q
    push_cast
    simp only [C_add, C_mul]
    ring
  · have hu := sixthPow P hP
    suffices h : ((P * t + Q : ℤ) : ZMod 9) = ((4 : ℤ) : ZMod 9) by
      simpa using intModNine _ _ h
    unfold t
    push_cast
    linear_combination (4 - (Q : ZMod 9)) * hu

