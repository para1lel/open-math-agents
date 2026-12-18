import OMAReductions.R_mo_469174_R1

-- Step mo-469174.R1.H2: hypothesis H2 of reduction mo-469174.R1
-- Credit: @para1lel

namespace Mo469174H2

open OMA.S_mo_469174 (SL wordMap entries)
open Matrix.SpecialLinearGroup (map)
open Matrix

private def word2 : Fin 2 → FreeGroup (Fin 3) :=
  fun j => (FreeGroup.of 0)⁻¹ * FreeGroup.of j.succ

private noncomputable def poly2 (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2 × Fin 2 × Fin 2) R :=
  let a0 := MvPolynomial.X (R := R) (0, 0, 0)
  let b0 := MvPolynomial.X (R := R) (0, 0, 1)
  let c0 := MvPolynomial.X (R := R) (0, 1, 0)
  let d0 := MvPolynomial.X (R := R) (0, 1, 1)
  let a1 := MvPolynomial.X (R := R) (1, 0, 0)
  let b1 := MvPolynomial.X (R := R) (1, 0, 1)
  let c1 := MvPolynomial.X (R := R) (1, 1, 0)
  let d1 := MvPolynomial.X (R := R) (1, 1, 1)
  let delta := c0 * b1 - b0 * c1
  let u1 := (a1 - d1) * b0 - (a0 - d0) * b1
  let v1 := (a0 - d0) * c1 - (a1 - d1) * c0
  delta * (delta ^ 2 + u1 * v1)

private lemma map_poly2 {F E : Type*} [Field F] [Field E] (f : F →+* E) :
    MvPolynomial.map f (poly2 F) = poly2 E := by
  simp [poly2]

private lemma wordMap_word2_zero {E : Type*} [Field E] (x : Fin 3 → SL 2 E) :
    wordMap word2 x 0 = (x 0)⁻¹ * x 1 := by
  simp [wordMap, word2]

private lemma wordMap_word2_one {E : Type*} [Field E] (x : Fin 3 → SL 2 E) :
    wordMap word2 x 1 = (x 0)⁻¹ * x 2 := by
  simp [wordMap, word2]

private lemma trace_eq_of_isConj {E : Type*} [Field E] {x g : SL 2 E} (h : IsConj x g) :
    Matrix.trace (x : Matrix (Fin 2) (Fin 2) E) = Matrix.trace (g : Matrix (Fin 2) (Fin 2) E) := by
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  have hmat : ((u : Matrix (Fin 2) (Fin 2) E) * (x : Matrix (Fin 2) (Fin 2) E)) *
      ((u⁻¹ : SL 2 E) : Matrix (Fin 2) (Fin 2) E) = (g : Matrix (Fin 2) (Fin 2) E) := by
    exact_mod_cast congrArg Subtype.val hu
  have hinv : ((u⁻¹ : SL 2 E) : Matrix (Fin 2) (Fin 2) E) * (u : Matrix (Fin 2) (Fin 2) E) = 1 := by
    exact_mod_cast congrArg Subtype.val (inv_mul_cancel u)
  rw [← hmat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

private lemma trace_fin2 {E : Type*} [CommRing E] (M : Matrix (Fin 2) (Fin 2) E) :
    Matrix.trace M = M 0 0 + M 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

private lemma quad_at_most_two_roots {E : Type*} [Field E] {Q B C : E} (hQ : Q ≠ 0)
    {p1 p2 p3 : E}
    (h1 : Q * p1 ^ 2 + B * p1 + C = 0)
    (h2 : Q * p2 ^ 2 + B * p2 + C = 0)
    (h3 : Q * p3 ^ 2 + B * p3 + C = 0) :
    p1 = p2 ∨ p1 = p3 ∨ p2 = p3 := by
  by_contra h
  push Not at h
  obtain ⟨h12, h13, h23⟩ := h
  have hd12 : (p1 - p2) * (Q * (p1 + p2) + B) = 0 := by linear_combination h1 - h2
  have hd13 : (p1 - p3) * (Q * (p1 + p3) + B) = 0 := by linear_combination h1 - h3
  have hlin12 : Q * (p1 + p2) + B = 0 :=
    (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
  have hlin13 : Q * (p1 + p3) + B = 0 :=
    (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13)
  have hdiff : Q * (p2 - p3) = 0 := by linear_combination hlin12 - hlin13
  exact h23 (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hQ))

private lemma fiber_bound {E : Type*} [Field E] (g : SL 2 E) (y : Fin 2 → SL 2 E)
    (hP : MvPolynomial.eval (entries y) (poly2 E) ≠ 0) :
    ({x : Fin 3 → SL 2 E | (∀ i, IsConj (x i) g) ∧ wordMap word2 x = y} : Set _).encard ≤ 2 := by
  classical
  set t : E := Matrix.trace (g : Matrix (Fin 2) (Fin 2) E)
  set a0 : E := (y 0 : Matrix (Fin 2) (Fin 2) E) 0 0
  set b0 : E := (y 0 : Matrix (Fin 2) (Fin 2) E) 0 1
  set c0 : E := (y 0 : Matrix (Fin 2) (Fin 2) E) 1 0
  set d0 : E := (y 0 : Matrix (Fin 2) (Fin 2) E) 1 1
  set a1 : E := (y 1 : Matrix (Fin 2) (Fin 2) E) 0 0
  set b1 : E := (y 1 : Matrix (Fin 2) (Fin 2) E) 0 1
  set c1 : E := (y 1 : Matrix (Fin 2) (Fin 2) E) 1 0
  set d1 : E := (y 1 : Matrix (Fin 2) (Fin 2) E) 1 1
  set delta : E := c0 * b1 - b0 * c1
  set u1 : E := (a1 - d1) * b0 - (a0 - d0) * b1
  set v1 : E := (a0 - d0) * c1 - (a1 - d1) * c0
  set u0 : E := t * ((1 - d0) * b1 - (1 - d1) * b0)
  set v0 : E := t * ((1 - d1) * c0 - (1 - d0) * c1)
  set Q : E := delta ^ 2 + u1 * v1
  set B : E := -(delta ^ 2 * t - u1 * v0 - u0 * v1)
  set C : E := u0 * v0 + delta ^ 2
  have hPQ : delta * Q ≠ 0 := by
    simpa only [poly2, entries, map_mul, map_add, map_sub, map_pow, MvPolynomial.eval_X,
      delta, Q, u1, v1, a0, b0, c0, d0, a1, b1, c1, d1] using hP
  have hdelta : delta ≠ 0 := left_ne_zero_of_mul hPQ
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hPQ
  let S : Set (Fin 3 → SL 2 E) := {x | (∀ i, IsConj (x i) g) ∧ wordMap word2 x = y}
  have heq_mem : ∀ x ∈ S,
      let p := (x 0 : Matrix (Fin 2) (Fin 2) E) 0 0
      let q := (x 0 : Matrix (Fin 2) (Fin 2) E) 0 1
      let r := (x 0 : Matrix (Fin 2) (Fin 2) E) 1 0
      let s := (x 0 : Matrix (Fin 2) (Fin 2) E) 1 1
      p + s = t ∧ delta * q = u1 * p + u0 ∧ delta * r = v1 * p + v0 ∧
      Q * p ^ 2 + B * p + C = 0 := by
    intro x hx
    obtain ⟨hconj, hw⟩ := hx
    set p : E := (x 0 : Matrix (Fin 2) (Fin 2) E) 0 0
    set q : E := (x 0 : Matrix (Fin 2) (Fin 2) E) 0 1
    set r : E := (x 0 : Matrix (Fin 2) (Fin 2) E) 1 0
    set s : E := (x 0 : Matrix (Fin 2) (Fin 2) E) 1 1
    have htr0 : p + s = t := by
      have h := trace_eq_of_isConj (hconj 0)
      rw [trace_fin2] at h
      exact h
    have hdet0 : p * s - q * r = 1 := by
      have h := (x 0).prop
      rw [Matrix.det_fin_two] at h
      exact h
    have hx1 : x 1 = x 0 * y 0 := by
      have h0 := congrFun hw 0
      rw [wordMap_word2_zero] at h0
      rw [← h0, mul_inv_cancel_left]
    have hx2 : x 2 = x 0 * y 1 := by
      have h1 := congrFun hw 1
      rw [wordMap_word2_one] at h1
      rw [← h1, mul_inv_cancel_left]
    have htr1 : a0 * p + c0 * q + b0 * r + d0 * s = t := by
      have h := trace_eq_of_isConj (hconj 1)
      rw [hx1, Matrix.SpecialLinearGroup.coe_mul, trace_fin2] at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
      linear_combination h
    have htr2 : a1 * p + c1 * q + b1 * r + d1 * s = t := by
      have h := trace_eq_of_isConj (hconj 2)
      rw [hx2, Matrix.SpecialLinearGroup.coe_mul, trace_fin2] at h
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
      linear_combination h
    have hq : delta * q = u1 * p + u0 := by
      dsimp only [delta, u1, u0]
      linear_combination b1 * htr1 - b0 * htr2 - (d0 * b1 - d1 * b0) * htr0
    have hr : delta * r = v1 * p + v0 := by
      dsimp only [delta, v1, v0]
      linear_combination c0 * htr2 - c1 * htr1 - (c0 * d1 - c1 * d0) * htr0
    have hquad : Q * p ^ 2 + B * p + C = 0 := by
      dsimp only [Q, B, C]
      linear_combination -delta ^ 2 * hdet0 + delta ^ 2 * p * htr0 -
        delta * r * hq - (u1 * p + u0) * hr
    exact ⟨htr0, hq, hr, hquad⟩
  have hinj : ∀ x1 ∈ S, ∀ x2 ∈ S,
      (x1 0 : Matrix (Fin 2) (Fin 2) E) 0 0 = (x2 0 : Matrix (Fin 2) (Fin 2) E) 0 0 →
      x1 = x2 := by
    intro x1 hx1 x2 hx2 hp
    obtain ⟨hs1, hq1, hr1, _⟩ := heq_mem x1 hx1
    obtain ⟨hs2, hq2, hr2, _⟩ := heq_mem x2 hx2
    have hs : (x1 0 : Matrix (Fin 2) (Fin 2) E) 1 1 = (x2 0 : Matrix (Fin 2) (Fin 2) E) 1 1 := by
      linear_combination hs1 - hs2 - hp
    have hq : (x1 0 : Matrix (Fin 2) (Fin 2) E) 0 1 = (x2 0 : Matrix (Fin 2) (Fin 2) E) 0 1 :=
      mul_left_cancel₀ hdelta (by rw [hq1, hq2, hp])
    have hr : (x1 0 : Matrix (Fin 2) (Fin 2) E) 1 0 = (x2 0 : Matrix (Fin 2) (Fin 2) E) 1 0 :=
      mul_left_cancel₀ hdelta (by rw [hr1, hr2, hp])
    have h0 : x1 0 = x2 0 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
    have h1 : x1 1 = x2 1 := by
      have e1 := congrFun hx1.2 0
      have e2 := congrFun hx2.2 0
      rw [wordMap_word2_zero] at e1 e2
      calc x1 1 = x1 0 * ((x1 0)⁻¹ * x1 1) := by rw [mul_inv_cancel_left]
        _ = x1 0 * y 0 := by rw [e1]
        _ = x2 0 * ((x2 0)⁻¹ * x2 1) := by rw [h0, e2]
        _ = x2 1 := by rw [mul_inv_cancel_left]
    have h2 : x1 2 = x2 2 := by
      have e1 := congrFun hx1.2 1
      have e2 := congrFun hx2.2 1
      rw [wordMap_word2_one] at e1 e2
      calc x1 2 = x1 0 * ((x1 0)⁻¹ * x1 2) := by rw [mul_inv_cancel_left]
        _ = x1 0 * y 1 := by rw [e1]
        _ = x2 0 * ((x2 0)⁻¹ * x2 2) := by rw [h0, e2]
        _ = x2 2 := by rw [mul_inv_cancel_left]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  change S.encard ≤ 2
  by_cases hne1 : S.Nonempty
  · obtain ⟨x1, hx1⟩ := hne1
    by_cases hne2 : ∃ x2 ∈ S, x2 ≠ x1
    · obtain ⟨x2, hx2, hx21⟩ := hne2
      have hsub : S ⊆ ({x1, x2} : Set (Fin 3 → SL 2 E)) := by
        intro x3 hx3
        have hq1 := (heq_mem x1 hx1).2.2.2
        have hq2 := (heq_mem x2 hx2).2.2.2
        have hq3 := (heq_mem x3 hx3).2.2.2
        rcases quad_at_most_two_roots hQ hq1 hq2 hq3 with h12 | h13 | h23
        · exact (hx21 (hinj x1 hx1 x2 hx2 h12).symm).elim
        · exact Or.inl (hinj x3 hx3 x1 hx1 h13.symm)
        · exact Or.inr (hinj x3 hx3 x2 hx2 h23.symm)
      calc S.encard ≤ ({x1, x2} : Set (Fin 3 → SL 2 E)).encard := Set.encard_le_encard hsub
        _ ≤ ({x2} : Set (Fin 3 → SL 2 E)).encard + 1 := Set.encard_insert_le _ _
        _ = 2 := by rw [Set.encard_singleton]; rfl
    · push Not at hne2
      have hsub : S ⊆ ({x1} : Set (Fin 3 → SL 2 E)) := fun x hx => hne2 x hx
      calc S.encard ≤ ({x1} : Set (Fin 3 → SL 2 E)).encard := Set.encard_le_encard hsub
        _ = 1 := Set.encard_singleton x1
        _ ≤ 2 := by norm_num
  · rw [Set.not_nonempty_iff_eq_empty.mp hne1, Set.encard_empty]
    exact bot_le

private lemma mkSL2_conj {F : Type*} [Field F] (g d Q : SL 2 F)
    (h : (g : Matrix (Fin 2) (Fin 2) F) * (Q : Matrix (Fin 2) (Fin 2) F) =
         (Q : Matrix (Fin 2) (Fin 2) F) * (d : Matrix (Fin 2) (Fin 2) F)) :
    IsConj d g := by
  have hSL : g * Q = Q * d := Subtype.ext (by simpa using h)
  refine isConj_iff.mpr ⟨Q, ?_⟩
  calc Q * d * Q⁻¹ = (g * Q) * Q⁻¹ := by rw [hSL]
    _ = g := by rw [mul_inv_cancel_right]

private lemma exists_diag_conj {F : Type*} [Field F] [IsAlgClosed F] (g : SL 2 F)
    (hg : Squarefree (Matrix.charpoly (g : Matrix (Fin 2) (Fin 2) F))) :
    ∃ (lam : F) (d : SL 2 F), lam ≠ 0 ∧ lam ^ 2 ≠ 1 ∧
      (d : Matrix (Fin 2) (Fin 2) F) = !![lam, 0; 0, lam⁻¹] ∧ IsConj d g := by
  set M : Matrix (Fin 2) (Fin 2) F := (g : Matrix (Fin 2) (Fin 2) F)
  set a : F := M 0 0
  set b : F := M 0 1
  set c : F := M 1 0
  set d' : F := M 1 1
  have hdet : a * d' - b * c = 1 := by
    have h := g.prop
    rw [Matrix.det_fin_two] at h
    exact h
  have hchar : M.charpoly = Polynomial.X ^ 2 - Polynomial.C (a + d') * Polynomial.X + 1 := by
    rw [Matrix.charpoly_fin_two, trace_fin2, g.prop, map_one]
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]
    simp
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  have hlam_eq : lam ^ 2 - (a + d') * lam + 1 = 0 := by
    have h := hlam.eq_zero
    rw [hchar] at h
    simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using h
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0] at hlam_eq
    norm_num at hlam_eq
  have hsum : a + d' = lam + lam⁻¹ := by
    apply mul_right_cancel₀ hlam0
    have hinv : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam0
    linear_combination -hlam_eq - hinv
  have hfac : M.charpoly = (Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C lam⁻¹) := by
    rw [hchar, hsum, Polynomial.C_add]
    have hinv : Polynomial.C lam * Polynomial.C lam⁻¹ = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hlam0, map_one]
    linear_combination -hinv
  have hlam_ne_inv : lam ≠ lam⁻¹ := by
    intro heq
    rw [← heq] at hfac
    have hu : IsUnit (Polynomial.X - Polynomial.C lam) := hg _ (hfac ▸ dvd_rfl)
    have hdeg0 : (Polynomial.X - Polynomial.C lam).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg1 : (Polynomial.X - Polynomial.C lam).natDegree = 1 := Polynomial.natDegree_X_sub_C lam
    omega
  have hlam_sq_ne : lam ^ 2 ≠ 1 := by
    intro hsq
    apply hlam_ne_inv
    apply mul_left_cancel₀ hlam0
    rw [mul_inv_cancel₀ hlam0]
    linear_combination hsq
  have hdiff_ne : lam - lam⁻¹ ≠ 0 := sub_ne_zero.mpr hlam_ne_inv
  let dmat : Matrix (Fin 2) (Fin 2) F := !![lam, 0; 0, lam⁻¹]
  have hd_det : dmat.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [dmat, mul_inv_cancel₀ hlam0]
  let d : SL 2 F := ⟨dmat, hd_det⟩
  refine ⟨lam, d, hlam0, hlam_sq_ne, rfl, ?_⟩
  by_cases hb : b = 0
  · have had : a * d' = 1 := by linear_combination hdet + hb * c
    have hroots : (a - lam) * (a - lam⁻¹) = 0 := by
      have hinv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0
      linear_combination a * hsum - had + hinv
    rcases mul_eq_zero.mp hroots with hal | hali
    · have ha : a = lam := sub_eq_zero.mp hal
      have hd' : d' = lam⁻¹ := by linear_combination hsum - ha
      let t0 : F := c / (lam - lam⁻¹)
      have ht0 : t0 * (lam - lam⁻¹) = c := div_mul_cancel₀ c hdiff_ne
      let Qmat : Matrix (Fin 2) (Fin 2) F := !![1, 0; t0, 1]
      have hQdet : Qmat.det = 1 := by simp [Qmat, Matrix.det_fin_two]
      let Q : SL 2 F := ⟨Qmat, hQdet⟩
      apply mkSL2_conj g d Q
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, d, dmat, Q, Qmat, Matrix.mul_apply, Fin.sum_univ_two, a, b, d', hb, ha, hd']
      linear_combination -ht0
    · have ha : a = lam⁻¹ := sub_eq_zero.mp hali
      have hd' : d' = lam := by linear_combination hsum - ha
      let t0 : F := c / (lam - lam⁻¹)
      have ht0 : t0 * (lam - lam⁻¹) = c := div_mul_cancel₀ c hdiff_ne
      let Qmat : Matrix (Fin 2) (Fin 2) F := !![0, -1; 1, t0]
      have hQdet : Qmat.det = 1 := by simp [Qmat, Matrix.det_fin_two]
      let Q : SL 2 F := ⟨Qmat, hQdet⟩
      apply mkSL2_conj g d Q
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, d, dmat, Q, Qmat, Matrix.mul_apply, Fin.sum_univ_two, a, b, d', hb, ha, hd']
      linear_combination ht0
  · set detP : F := b * (lam⁻¹ - lam)
    have hdetP : detP ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr hlam_ne_inv.symm)
    have hsq_deg : (Polynomial.X ^ 2 - Polynomial.C detP⁻¹).degree ≠ 0 := by
      have hn : (Polynomial.X ^ 2 - Polynomial.C detP⁻¹).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨delta, hdelta⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C detP⁻¹) hsq_deg
    have hdelta_sq : delta ^ 2 = detP⁻¹ := by
      have h := hdelta.eq_zero
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
      exact sub_eq_zero.mp h
    have hdd : delta ^ 2 * detP = 1 := by rw [hdelta_sq, inv_mul_cancel₀ hdetP]
    let Qmat : Matrix (Fin 2) (Fin 2) F :=
      !![delta * b, delta * b; delta * (lam - a), delta * (lam⁻¹ - a)]
    have hQdet : Qmat.det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [Qmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hdd
    let Q : SL 2 F := ⟨Qmat, hQdet⟩
    apply mkSL2_conj g d Q
    have hbc : b * c = a * d' - 1 := by linear_combination -hdet
    have hinv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, dmat, Q, Qmat, Matrix.mul_apply, Fin.sum_univ_two]
    · change a * (delta * b) + b * (delta * (lam - a)) = delta * b * lam
      ring
    · change a * (delta * b) + b * (delta * (lam⁻¹ - a)) = delta * b * lam⁻¹
      ring
    · change c * (delta * b) + d' * (delta * (lam - a)) = delta * (lam - a) * lam
      linear_combination delta * hbc + delta * lam * hsum + delta * hinv
    · change c * (delta * b) + d' * (delta * (lam⁻¹ - a)) = delta * (lam⁻¹ - a) * lam⁻¹
      linear_combination delta * hbc + delta * lam⁻¹ * hsum + delta * hinv

private lemma exists_witness {F : Type*} [Field F] [IsAlgClosed F] (g : SL 2 F)
    (hg : Squarefree (Matrix.charpoly (g : Matrix (Fin 2) (Fin 2) F))) :
    ∃ x : Fin 3 → SL 2 F,
      (∀ i, IsConj (x i) g) ∧ MvPolynomial.eval (entries (wordMap word2 x)) (poly2 F) ≠ 0 := by
  obtain ⟨lam, d, hlam0, hlam_sq, hdmat, hdg⟩ := exists_diag_conj g hg
  let u1 : SL 2 F := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let u2 : SL 2 F := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  let x : Fin 3 → SL 2 F := ![d, u1 * d * u1⁻¹, u2 * d * u2⁻¹]
  have hxconj : ∀ i : Fin 3, IsConj (x i) g := by
    intro i
    fin_cases i
    · exact hdg
    · exact (isConj_iff.mpr ⟨u1⁻¹, by simp [x, mul_assoc]⟩).trans hdg
    · exact (isConj_iff.mpr ⟨u2⁻¹, by simp [x, mul_assoc]⟩).trans hdg
  have hd_inv : ((d⁻¹ : SL 2 F) : Matrix (Fin 2) (Fin 2) F) = !![lam⁻¹, 0; 0, lam] := by
    have hmul : (!![lam⁻¹, 0; 0, lam] : Matrix (Fin 2) (Fin 2) F) *
        (d : Matrix (Fin 2) (Fin 2) F) = 1 := by
      rw [hdmat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hlam0, mul_inv_cancel₀ hlam0]
    have hSL : (⟨!![lam⁻¹, 0; 0, lam], by
        rw [Matrix.det_fin_two]; simp [inv_mul_cancel₀ hlam0]⟩ : SL 2 F) = d⁻¹ := by
      apply mul_right_cancel (b := d)
      rw [inv_mul_cancel]
      exact Subtype.ext hmul
    exact congrArg Subtype.val hSL.symm
  have hu1_inv : ((u1⁻¹ : SL 2 F) : Matrix (Fin 2) (Fin 2) F) = !![1, -1; 0, 1] := by
    have hmul : (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) F) *
        (u1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u1, Matrix.mul_apply, Fin.sum_univ_two]
    have hSL : (⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two]⟩ : SL 2 F) = u1⁻¹ := by
      apply mul_right_cancel (b := u1)
      rw [inv_mul_cancel]
      exact Subtype.ext hmul
    exact congrArg Subtype.val hSL.symm
  have hu2_inv : ((u2⁻¹ : SL 2 F) : Matrix (Fin 2) (Fin 2) F) = !![1, 0; -1, 1] := by
    have hmul : (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) F) *
        (u2 : Matrix (Fin 2) (Fin 2) F) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u2, Matrix.mul_apply, Fin.sum_univ_two]
    have hSL : (⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩ : SL 2 F) = u2⁻¹ := by
      apply mul_right_cancel (b := u2)
      rw [inv_mul_cancel]
      exact Subtype.ext hmul
    exact congrArg Subtype.val hSL.symm
  have hy0 : ((wordMap word2 x 0 : SL 2 F) : Matrix (Fin 2) (Fin 2) F) = !![1, (lam⁻¹) ^ 2 - 1; 0, 1] := by
    rw [wordMap_word2_zero]
    change ((d⁻¹ * (u1 * d * u1⁻¹) : SL 2 F) : Matrix (Fin 2) (Fin 2) F) = _
    simp only [Matrix.SpecialLinearGroup.coe_mul, hd_inv, hdmat, hu1_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u1, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hlam0, mul_inv_cancel₀ hlam0]
    linear_combination -mul_inv_cancel₀ hlam0
  have hy1 : ((wordMap word2 x 1 : SL 2 F) : Matrix (Fin 2) (Fin 2) F) = !![1, 0; lam ^ 2 - 1, 1] := by
    rw [wordMap_word2_one]
    change ((d⁻¹ * (u2 * d * u2⁻¹) : SL 2 F) : Matrix (Fin 2) (Fin 2) F) = _
    simp only [Matrix.SpecialLinearGroup.coe_mul, hd_inv, hdmat, hu2_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u2, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hlam0, mul_inv_cancel₀ hlam0]
    linear_combination -mul_inv_cancel₀ hlam0
  refine ⟨x, hxconj, ?_⟩
  simp only [poly2, entries, map_mul, map_add, map_sub, map_pow, MvPolynomial.eval_X, hy0, hy1,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  have hinv_sq : (lam⁻¹) ^ 2 - 1 ≠ 0 := by
    intro h0
    apply hlam_sq
    have h1 : (lam⁻¹) ^ 2 = 1 := sub_eq_zero.mp h0
    have h2 : (lam⁻¹) ^ 2 * lam ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hlam0, one_pow]
    rw [h1, one_mul] at h2
    exact h2
  have hsq : lam ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hlam_sq
  have hd : -(((lam⁻¹) ^ 2 - 1) * (lam ^ 2 - 1)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hinv_sq hsq)
  have hval : (0 * 0 - ((lam⁻¹) ^ 2 - 1) * (lam ^ 2 - 1)) *
      ((0 * 0 - ((lam⁻¹) ^ 2 - 1) * (lam ^ 2 - 1)) ^ 2 +
        ((1 - 1) * ((lam⁻¹) ^ 2 - 1) - (1 - 1) * 0) *
          ((1 - 1) * (lam ^ 2 - 1) - (1 - 1) * 0)) =
      (-(((lam⁻¹) ^ 2 - 1) * (lam ^ 2 - 1))) ^ 3 := by ring
  rw [hval]
  exact pow_ne_zero 3 hd

end Mo469174H2

theorem OMA.solution : OMA.R_mo_469174_R1.H2 := by
  refine ⟨2, ?_⟩
  intro F _ _ g hg _
  refine ⟨Mo469174H2.word2, Mo469174H2.poly2 F, Mo469174H2.exists_witness g hg, ?_⟩
  intro E _ f y hy
  rw [Mo469174H2.map_poly2] at hy
  exact Mo469174H2.fiber_bound (Matrix.SpecialLinearGroup.map f g) y hy
