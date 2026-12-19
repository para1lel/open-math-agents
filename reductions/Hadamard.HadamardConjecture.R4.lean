import FormalConjectures.Wikipedia.Hadamard

-- Reduction Hadamard.HadamardConjecture.R4 of Hadamard's conjecture
-- Credit: @para1lel

/-
# Hadamard's conjecture: Paley, Miyamoto prime powers, Twin Prime Powers, Goethals-Seidel, and prime-factorization core

This reduction is orthogonal to R1 (Paley I/II split), R2 (multiplicative closure + Miyamoto primes),
and R3 (punctured sign-array energy). We prove unconditionally inside this file:

1. **Equivalence & Sylvester/Kronecker closure**: passage from `M * Mᵀ = n • 1` to the upstream
   determinant form `Hadamard.IsHadamard`, plus `H(0)`, `H(1)`, `H(2)`, `H(m) ∧ H(n) → H(m * n)`.
2. **Paley I & Paley II over all finite fields** (`GaloisField p e`): order `q + 1` for every prime
   power `q ≡ 3 (mod 4)`, and order `2(q + 1)` for every prime power `q ≡ 1 (mod 4)`.
3. **Miyamoto's theorem for ALL prime powers `q ≡ 1 (mod 4)`** (extending the prime case to every
   prime power `q = p^e ≡ 1 (mod 4)` via `GaloisField p e` and strong induction).
4. **Stanton-Sprott Twin Prime Power theorem (1958)**: order `(q + 1)^2` whenever `q` and `q + 2`
   are both odd prime powers (proved via a 3-term separable tensor-product factorization over
   `GaloisField p₁ e₁ × GaloisField p₂ e₂`, discharging infinitely many non-Paley odd orders such as
   `k = 81 (n = 324)`, `k = 225 (n = 900)`, `k = 441 (n = 1764)`).
5. **Goethals-Seidel 4-circulant array theorem (1970)**: for every `k ≥ 1`, any four `±1`-sequences
   on `ZMod k` whose nontrivial periodic autocorrelations sum to `0` yield a Hadamard matrix of
   order `4k` via the explicit 4x4 block array with reversal matrix `R`.
6. **Explicit Goethals-Seidel certificates for `k = 23` (`n = 92`), `k = 39` (`n = 156`), and
   `k = 43` (`n = 172`)**, unconditionally settling every Hadamard order `n = 4k` with `k < 47`
   (all 47 orders `0, 4, 8, ..., 184`).

The remaining open odd core (`47 ≤ k`, `Odd k`, not Paley I/II, not Twin Prime Power, no 4-circulant
Goethals-Seidel array, with strong induction `∀ j < k, ∃ M, IsHadamard' (4 * j) M`) is partitioned
orthogonally and disjointly by the prime-factorization structure of `k` (without assuming universal
multiplicative closure `4a, 4b → 4ab`):

* `H1`: residual prime orders `k ≡ 3 (mod 4)` (e.g. `k = 47, 59, 67, ..., 167 (n = 668)`).
* `H2`: residual proper prime-power orders `k = p^(2m+1) ≡ 3 (mod 4)` (`IsPrimePow k ∧ ¬ k.Prime`,
  e.g. `k = 7^3 = 343, 19^3 = 6859`, carrying finite-field and proper-subfield structure).
* `H3`: residual coprime-composite odd orders `k = a * b` (`¬ IsPrimePow k`, `3 ≤ a, 3 ≤ b`,
  `Nat.Coprime a b`, e.g. `k = 65, 93, 119, 133, 153`).
-/

namespace OMA.R_Hadamard_HadamardConjecture_R4

open Matrix

-- ============================================================================
-- Section 1: Basic Hadamard Predicates, Sylvester/Kronecker, Paley I & II,
-- and Miyamoto's Decoupled Construction over Arbitrary Odd Finite Fields
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Hadamard.HadamardConjecture.R2.lean (via LTS Wiki)
-- ============================================================================

private def IsHad {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1) ∧
    M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)

private def HadOrder (n : ℕ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℝ, IsHad M

private def IsConf {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) : Prop :=
  (∀ i, C i i = 0) ∧
    (∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)) ∧
    C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)

private lemma abs_eq_rpow_half {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

private lemma isHadamard_of_isHad {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : IsHad M) :
    Hadamard.IsHadamard Mᵀ := by
  obtain ⟨hent, hmul⟩ := h
  refine ⟨fun i j => ?_, ?_⟩
  · rcases hent j i with h | h <;> simp [h]
  · apply abs_eq_rpow_half
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    rw [Matrix.det_transpose, sq]
    exact hd

private lemma exists_isHadamard_of_hadOrder {n : ℕ} (h : HadOrder n) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard M :=
  let ⟨M, hM⟩ := h; ⟨Mᵀ, isHadamard_of_isHad hM⟩

private lemma isHad_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι ι ℝ} (h : IsHad M) (e : κ ≃ ι) : IsHad (M.submatrix e e) := by
  obtain ⟨hent, hmul⟩ := h
  refine ⟨fun i j => hent _ _, ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hmul, Fintype.card_congr e]
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

private lemma hadOrder_of_isHad {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : IsHad M) {n : ℕ} (hn : Fintype.card ι = n) : HadOrder n :=
  ⟨_, isHad_reindex h (Fintype.equivFinOfCardEq hn).symm⟩

private lemma hadPrime_of_hadOrder {n : ℕ} (h : HadOrder n) :
    ∃ M, Hadamard.IsHadamard' (n := n) M := by
  obtain ⟨M, hent, hmul⟩ := h
  refine ⟨Mᵀ, ?_, ?_⟩
  · intro i j
    simp only [Matrix.transpose_apply, Finset.mem_insert, Finset.mem_singleton]
    exact hent j i
  · rw [Matrix.transpose_transpose, hmul, Fintype.card_fin, Matrix.smul_one_eq_diagonal,
      Matrix.diagonal_natCast]

private lemma hadOrder_of_hadPrime {n : ℕ} (h : ∃ M, Hadamard.IsHadamard' (n := n) M) :
    HadOrder n := by
  obtain ⟨M, hent, horth⟩ := h
  refine ⟨Mᵀ, ?_, ?_⟩
  · intro i j
    have h1 := hent j i
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    exact h1
  · rw [Matrix.transpose_transpose, horth, Fintype.card_fin, Matrix.smul_one_eq_diagonal,
      Matrix.diagonal_natCast]

private lemma isHad_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : IsHad A) (hB : IsHad B) :
    IsHad (Matrix.kroneckerMap (· * ·) A B) := by
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  refine ⟨fun i j => ?_, ?_⟩
  · rcases hA1 i.1 j.1 with h | h <;> rcases hB1 i.2 j.2 with h' | h' <;>
      simp [Matrix.kroneckerMap_apply, h, h']
  · rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hA2, hB2,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul,
      Fintype.card_prod, Nat.cast_mul]

private lemma hadOrder_mul {m n : ℕ} (hm : HadOrder m) (hn : HadOrder n) : HadOrder (m * n) := by
  obtain ⟨A, hA⟩ := hm
  obtain ⟨B, hB⟩ := hn
  exact hadOrder_of_isHad (isHad_kronecker hA hB) (by simp)

private lemma hadOrder_one : HadOrder 1 :=
  ⟨1, fun i j => by left; rw [Subsingleton.elim i j]; exact Matrix.one_apply_eq j, by simp⟩

private lemma hadOrder_two : HadOrder 2 := by
  refine ⟨!![1, 1; 1, -1], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma hadOrder_two_pow (a : ℕ) : HadOrder (2 ^ a) := by
  induction a with
  | zero => simpa using hadOrder_one
  | succ a ih => rw [pow_succ]; exact hadOrder_mul ih hadOrder_two

private lemma hadOrder_zero : HadOrder 0 :=
  ⟨0, fun i => i.elim0, by ext i; exact i.elim0⟩

private lemma isConf_isHad_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : IsConf C) (hs : Cᵀ = -C) : IsHad (C + 1) := by
  obtain ⟨h0, h1, h2⟩ := hC
  refine ⟨fun i j => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; left; simp [h0]
    · rcases h1 i j hij with h | h <;> simp [h, Matrix.one_apply_ne hij]
  · rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, h2, hs]
    simp only [Matrix.mul_one, Matrix.one_mul, sub_smul, one_smul]
    abel

private lemma isConf_isHad_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : IsConf C) (hs : Cᵀ = C) :
    IsHad (Matrix.fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1)) := by
  obtain ⟨h0, h1, h2⟩ := hC
  rw [hs] at h2
  refine ⟨?_, ?_⟩
  · have key : ∀ i j, ((C + 1) i j = 1 ∨ (C + 1) i j = -1) ∧
        ((C - 1) i j = 1 ∨ (C - 1) i j = -1) ∧
        ((-C - 1) i j = 1 ∨ (-C - 1) i j = -1) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [h0]
      · rcases h1 i j hij with h | h <;> simp [h, Matrix.one_apply_ne hij]
    rintro (i | i) (j | j)
    · exact (key i j).1
    · exact (key i j).2.1
    · exact (key i j).2.1
    · exact (key i j).2.2
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.transpose_one, hs]
    have e1 : (C + 1) * (C + 1) + (C - 1) * (C - 1) =
        ((Fintype.card (ι ⊕ ι) : ℕ) : ℝ) • (1 : Matrix ι ι ℝ) := by
      have : (C + 1) * (C + 1) + (C - 1) * (C - 1) = (2 : ℝ) • (C * C) + (2 : ℝ) • 1 := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
          Matrix.one_mul, two_smul]
        abel
      rw [this, h2, Fintype.card_sum]
      push_cast
      module
    have e2 : (C + 1) * (C - 1) + (C - 1) * (-C - 1) = 0 := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg]
      abel
    have e3 : (C - 1) * (C + 1) + (-C - 1) * (C - 1) = 0 := by
      simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.neg_mul]
      abel
    have e4 : (C - 1) * (C - 1) + (-C - 1) * (-C - 1) =
        ((Fintype.card (ι ⊕ ι) : ℕ) : ℝ) • (1 : Matrix ι ι ℝ) := by
      rw [← e1]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
      abel
    rw [e1, e2, e3, e4]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]

section Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def qchi (F : Type*) [Field F] [Fintype F] [DecidableEq F] (x : F) : ℝ :=
  ((quadraticChar F x : ℤ) : ℝ)

private lemma qchi_zero : qchi F 0 = 0 := by simp [qchi]

private lemma qchi_one : qchi F 1 = 1 := by simp [qchi]

private lemma qchi_mul (a b : F) : qchi F (a * b) = qchi F a * qchi F b := by
  simp only [qchi]; rw [map_mul]; push_cast; rfl

private lemma qchi_cases {a : F} (ha : a ≠ 0) : qchi F a = 1 ∨ qchi F a = -1 := by
  rcases quadraticChar_dichotomy ha with h | h <;> simp [qchi, h]

private lemma qchi_mul_self {a : F} (ha : a ≠ 0) : qchi F a * qchi F a = 1 := by
  rcases qchi_cases ha with h | h <;> simp [h]

private lemma qchi_sum (hF : ringChar F ≠ 2) : ∑ a : F, qchi F a = 0 := by
  have := quadraticChar_sum_zero hF
  have h2 : ((∑ a : F, quadraticChar F a : ℤ) : ℝ) = 0 := by rw [this]; simp
  simpa [qchi] using h2

private lemma qchi_neg_one (hF : ringChar F ≠ 2) :
    qchi F (-1 : F) = if Fintype.card F % 4 = 3 then -1 else 1 := by
  have h := quadraticChar_neg_one hF
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have h4 : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4] at h; simp [qchi, h, h4]
  · rw [ZMod.χ₄_nat_three_mod_four h4] at h; simp [qchi, h, h4]

private lemma qchi_neg (a : F) : qchi F (-a) = qchi F (-1 : F) * qchi F a := by
  rw [← qchi_mul]; simp

private lemma qchi_corr (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ y : F, qchi F (a - y) * qchi F (b - y) = -1 := by
  have hd0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : ∑ y : F, qchi F (a - y) * qchi F (b - y) =
      ∑ z : F, qchi F z * qchi F (z + (b - a)) := by
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun y => ?_
    simp only [Equiv.subLeft_apply]
    congr 2; ring
  have h2 : ∀ z : F, qchi F z * qchi F (z + (b - a)) =
      if z = 0 then 0 else qchi F (1 + (b - a) * z⁻¹) := by
    intro z
    by_cases hz : z = 0
    · simp [hz, qchi_zero]
    · rw [if_neg hz]
      have : z + (b - a) = z * (1 + (b - a) * z⁻¹) := by field_simp
      rw [this, qchi_mul, ← mul_assoc, qchi_mul_self hz, one_mul]
  have h3 : ∑ z : F, (if z = 0 then 0 else qchi F (1 + (b - a) * z⁻¹)) =
      ∑ u : F, (if u = 0 then 0 else qchi F (1 + (b - a) * u)) := by
    refine Fintype.sum_equiv (Equiv.inv F) _ _ fun z => ?_
    simp [Equiv.inv_apply]
  have h4 : ∀ u : F, (if u = 0 then 0 else qchi F (1 + (b - a) * u)) =
      qchi F (1 + (b - a) * u) - (if u = 0 then 1 else 0) := by
    intro u
    by_cases hu : u = 0
    · simp [hu, qchi_one]
    · simp [hu]
  have h5 : ∑ u : F, qchi F (1 + (b - a) * u) = ∑ w : F, qchi F w := by
    refine Fintype.sum_equiv ((Equiv.mulLeft₀ (b - a) hd0).trans (Equiv.addLeft 1)) _ _ fun u => ?_
    simp
  rw [h1, Finset.sum_congr rfl fun z _ => h2 z, h3, Finset.sum_congr rfl fun u _ => h4 u,
    Finset.sum_sub_distrib, h5, qchi_sum hF]
  simp

private lemma qchi_corr_self (a : F) :
    ∑ y : F, qchi F (a - y) * qchi F (a - y) = (Fintype.card F : ℝ) - 1 := by
  have h : ∀ y : F, qchi F (a - y) * qchi F (a - y) = 1 - (if y = a then 1 else 0) := by
    intro y
    by_cases hy : y = a
    · simp [hy, qchi_zero]
    · rw [qchi_mul_self (sub_ne_zero.mpr (Ne.symm hy))]; simp [hy]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_sub_distrib]
  simp

private lemma qchi_sum_sub (hF : ringChar F ≠ 2) (a : F) : ∑ z : F, qchi F (a - z) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subLeft a) (fun z => qchi F (a - z)) (fun w => qchi F w)
    (fun z => by simp), qchi_sum hF]

private def paleyConf (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℝ :=
  Matrix.of fun i j =>
    i.elim (j.elim 0 (fun _ => 1)) (fun x => j.elim (qchi F (-1 : F)) (fun y => qchi F (x - y)))

private lemma paleyConf_transpose :
    (paleyConf F)ᵀ = qchi F (-1 : F) • paleyConf F := by
  have hm : qchi F (-1 : F) * qchi F (-1 : F) = 1 := qchi_mul_self (by simp)
  ext i j
  rcases i with _ | x <;> rcases j with _ | y
  · simp [paleyConf, Option.elim, Matrix.transpose_apply]
  · simp [paleyConf, Option.elim, Matrix.transpose_apply]
  · simp [paleyConf, Option.elim, Matrix.transpose_apply, hm]
  · simp only [paleyConf, Matrix.of_apply, Option.elim, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [← qchi_neg]; simp

private lemma paleyConf_isConf (hF : ringChar F ≠ 2) : IsConf (paleyConf F) := by
  have hm : qchi F (-1 : F) * qchi F (-1 : F) = 1 := qchi_mul_self (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | x) <;> simp [paleyConf, Option.elim, qchi_zero]
  · rintro (_ | x) (_ | y) hij
    · exact absurd rfl hij
    · left; simp [paleyConf, Option.elim]
    · have h := qchi_cases (F := F) (a := (-1 : F)) (by simp)
      simpa [paleyConf, Option.elim] using h
    · have h := qchi_cases (F := F) (a := x - y) (sub_ne_zero.mpr (fun h => hij (by rw [h])))
      simpa [paleyConf, Option.elim] using h
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    rcases i with _ | x <;> rcases j with _ | y
    · simp [paleyConf, Option.elim, Matrix.transpose_apply, Fintype.card_option]
    · simp only [paleyConf, Matrix.of_apply, Option.elim, Matrix.transpose_apply,
        zero_mul, one_mul, zero_add]
      simp [qchi_sum_sub hF]
    · simp only [paleyConf, Matrix.of_apply, Option.elim, Matrix.transpose_apply,
        mul_zero, mul_one, zero_add]
      simp [qchi_sum_sub hF]
    · simp only [paleyConf, Matrix.of_apply, Option.elim, Matrix.transpose_apply, hm]
      by_cases hxy : x = y
      · subst hxy
        rw [qchi_corr_self]
        simp [Fintype.card_option]
      · rw [qchi_corr hF hxy]
        simp [hxy]

private lemma hadOrder_paleyI (hq : Fintype.card F % 4 = 3) :
    HadOrder (Fintype.card F + 1) := by
  have hF : ringChar F ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; omega
  have hneg : qchi F (-1 : F) = -1 := by rw [qchi_neg_one hF]; simp [hq]
  have hs : (paleyConf F)ᵀ = -paleyConf F := by
    rw [paleyConf_transpose, hneg]; simp
  exact hadOrder_of_isHad (isConf_isHad_of_skew (paleyConf_isConf hF) hs) (by simp)

private lemma hadOrder_paleyII (hq : Fintype.card F % 4 = 1) :
    HadOrder (2 * (Fintype.card F + 1)) := by
  have hF : ringChar F ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; omega
  have hneg : qchi F (-1 : F) = 1 := by rw [qchi_neg_one hF]; simp [hq]
  have hs : (paleyConf F)ᵀ = paleyConf F := by
    rw [paleyConf_transpose, hneg]; simp
  exact hadOrder_of_isHad (isConf_isHad_of_symm (paleyConf_isConf hF) hs)
    (by simp [Fintype.card_sum]; ring)

end Paley

private lemma hadOrder_paleyI_primePow (q : ℕ) (hq : IsPrimePow q) (h3 : q % 4 = 3) :
    HadOrder (q + 1) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have := hadOrder_paleyI (F := GaloisField p k) (by rw [hc]; exact h3)
  rwa [hc] at this

private lemma hadOrder_paleyII_primePow (q : ℕ) (hq : IsPrimePow q) (h1 : q % 4 = 1) :
    HadOrder (2 * (q + 1)) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have := hadOrder_paleyII (F := GaloisField p k) (by rw [hc]; exact h1)
  rwa [hc] at this

private lemma one_le_mul_self_of_odd {n : ℤ} (h : Odd n) : 1 ≤ n * n := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have := mul_self_pos.mpr hn
  linarith

private lemma hadOrder_iff_int_odd {n : ℕ} :
    HadOrder n ↔ ∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ i j, Odd (M i j)) ∧
      M * Mᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  classical
  constructor
  · rintro ⟨M, h1, h2⟩
    have hc : ∀ i j, (if M i j = 1 then (1 : ℝ) else -1) = M i j := by
      intro i j
      rcases h1 i j with h | h
      · simp [h]
      · rw [h]; norm_num
    refine ⟨Matrix.of fun i j => if M i j = 1 then 1 else -1, fun i j => ?_, ?_⟩
    · show Odd (if M i j = 1 then (1 : ℤ) else -1)
      split_ifs
      · exact odd_one
      · exact ⟨-1, by ring⟩
    · ext i k
      have := congrFun (congrFun h2 i) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.card_fin, Matrix.of_apply] at this ⊢
      have key : ((∑ j, (if M i j = 1 then (1 : ℤ) else -1) * (if M k j = 1 then (1 : ℤ) else -1) :
          ℤ) : ℝ) = (((n : ℤ) * (if i = k then (1 : ℤ) else 0) : ℤ) : ℝ) := by
        push_cast
        simp only [hc]
        rw [this]
      exact_mod_cast key
  · rintro ⟨M, hodd, h2⟩
    have hrow : ∀ i, ∑ j, M i j * M i j = n := by
      intro i
      have := congrFun (congrFun h2 i) i
      simpa [Matrix.mul_apply] using this
    have hsq : ∀ i j, M i j * M i j = 1 := by
      intro i
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ M i j * M i j - 1 := fun j _ => by
        have := one_le_mul_self_of_odd (hodd i j); linarith
      have hsum : ∑ j, (M i j * M i j - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hrow i]; simp
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
      linarith
    refine ⟨Matrix.of fun i j => (M i j : ℝ), fun i j => ?_, ?_⟩
    · rcases mul_self_eq_one_iff.mp (hsq i j) with h | h <;> simp [h]
    · ext i k
      have := congrFun (congrFun h2 i) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at this
      have h3 := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at h3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.card_fin, Matrix.of_apply]
      rw [h3]

private lemma one_le_mul_self_of_ne_zero {m : ℤ} (h : m ≠ 0) : 1 ≤ m * m := by
  have h1 : 0 < m * m := mul_self_pos.mpr h
  omega

private lemma four_le_mul_self_of_even {x : ℤ} (h2 : (2 : ℤ) ∣ x) (h0 : x ≠ 0) : 4 ≤ x * x := by
  obtain ⟨m, rfl⟩ := h2
  have hm : m ≠ 0 := by rintro rfl; simp at h0
  nlinarith [one_le_mul_self_of_ne_zero hm]

private lemma sixteen_le_mul_self_of_four_dvd {x : ℤ} (h4 : (4 : ℤ) ∣ x) (h0 : x ≠ 0) :
    16 ≤ x * x := by
  obtain ⟨m, rfl⟩ := h4
  have hm : m ≠ 0 := by rintro rfl; simp at h0
  nlinarith [one_le_mul_self_of_ne_zero hm]

private lemma four_types (w0 w1 w2 w3 : ℤ) (e0 : (2 : ℤ) ∣ w0) (e1 : (2 : ℤ) ∣ w1)
    (e2 : (2 : ℤ) ∣ w2) (e3 : (2 : ℤ) ∣ w3) (c1 : (4 : ℤ) ∣ w0 - w1)
    (c2 : (4 : ℤ) ∣ w0 - w2) (c3 : (4 : ℤ) ∣ w0 - w3)
    (hs : w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3 = 16) :
    (((w0 = 4 ∨ w0 = -4) ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ (w1 = 4 ∨ w1 = -4) ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ (w2 = 4 ∨ w2 = -4) ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ (w3 = 4 ∨ w3 = -4))) ∨
    ((w0 = 2 ∨ w0 = -2) ∧ (w1 = 2 ∨ w1 = -2) ∧ (w2 = 2 ∨ w2 = -2) ∧ (w3 = 2 ∨ w3 = -2)) := by
  obtain ⟨v0, rfl⟩ := e0
  obtain ⟨v1, rfl⟩ := e1
  obtain ⟨v2, rfl⟩ := e2
  obtain ⟨v3, rfl⟩ := e3
  have hs' : v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 = 4 := by nlinarith
  have b0l : -2 ≤ v0 := by nlinarith [mul_self_nonneg (v0 + 2), mul_self_nonneg v1, mul_self_nonneg v2, mul_self_nonneg v3]
  have b0u : v0 ≤ 2 := by nlinarith [mul_self_nonneg (v0 - 2), mul_self_nonneg v1, mul_self_nonneg v2, mul_self_nonneg v3]
  have b1l : -2 ≤ v1 := by nlinarith [mul_self_nonneg (v1 + 2), mul_self_nonneg v0, mul_self_nonneg v2, mul_self_nonneg v3]
  have b1u : v1 ≤ 2 := by nlinarith [mul_self_nonneg (v1 - 2), mul_self_nonneg v0, mul_self_nonneg v2, mul_self_nonneg v3]
  have b2l : -2 ≤ v2 := by nlinarith [mul_self_nonneg (v2 + 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v3]
  have b2u : v2 ≤ 2 := by nlinarith [mul_self_nonneg (v2 - 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v3]
  have b3l : -2 ≤ v3 := by nlinarith [mul_self_nonneg (v3 + 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v2]
  have b3u : v3 ≤ 2 := by nlinarith [mul_self_nonneg (v3 - 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v2]
  clear hs
  interval_cases v0 <;> interval_cases v1 <;> interval_cases v2 <;> interval_cases v3 <;> omega

private lemma parity_same (w0 w1 w2 w3 x0 x1 x2 x3 p : ℤ)
    (h0 : w0 = 2 ∨ w0 = -2) (h1 : w1 = 2 ∨ w1 = -2) (h2 : w2 = 2 ∨ w2 = -2) (h3 : w3 = 2 ∨ w3 = -2)
    (g0 : x0 = 2 ∨ x0 = -2) (g1 : x1 = 2 ∨ x1 = -2) (g2 : x2 = 2 ∨ x2 = -2) (g3 : x3 = 2 ∨ x3 = -2)
    (h : 4 * p = w0 * x0 + w1 * x1 + w2 * x2 + w3 * x3) (hd : (4 : ℤ) ∣ p) :
    w0 * w1 * w2 * w3 = x0 * x1 * x2 * x3 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases g0 with rfl | rfl <;> rcases g1 with rfl | rfl <;>
    rcases g2 with rfl | rfl <;> rcases g3 with rfl | rfl <;> omega

private lemma cubeB (σ w0 w1 w2 w3 : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h0 : w0 = 2 ∨ w0 = -2) (h1 : w1 = 2 ∨ w1 = -2) (h2 : w2 = 2 ∨ w2 = -2) (h3 : w3 = 2 ∨ w3 = -2)
    (hπ : w0 * w1 * w2 * w3 = -16 * σ) :
    (σ * w0 + w1 + w2 + w3 = 4 ∨ σ * w0 + w1 + w2 + w3 = -4) ∧
    (σ * w0 - w1 + w2 - w3 = 4 ∨ σ * w0 - w1 + w2 - w3 = -4) ∧
    (σ * w0 + w1 - w2 - w3 = 4 ∨ σ * w0 + w1 - w2 - w3 = -4) ∧
    (σ * w0 - w1 - w2 + w3 = 4 ∨ σ * w0 - w1 - w2 + w3 = -4) := by
  rcases hσ with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega

private lemma cubeA (σ w0 w1 w2 w3 : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h : ((w0 = 4 ∨ w0 = -4) ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ (w1 = 4 ∨ w1 = -4) ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ (w2 = 4 ∨ w2 = -4) ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ (w3 = 4 ∨ w3 = -4))) :
    (σ * w0 + w1 + w2 + w3 = 4 ∨ σ * w0 + w1 + w2 + w3 = -4) ∧
    (σ * w0 - w1 + w2 - w3 = 4 ∨ σ * w0 - w1 + w2 - w3 = -4) ∧
    (σ * w0 + w1 - w2 - w3 = 4 ∨ σ * w0 + w1 - w2 - w3 = -4) ∧
    (σ * w0 - w1 - w2 + w3 = 4 ∨ σ * w0 - w1 - w2 + w3 = -4) := by
  rcases hσ with rfl | rfl <;>
    rcases h with ⟨h0 | h0, h1, h2, h3⟩ | ⟨h0, h1 | h1, h2, h3⟩ | ⟨h0, h1, h2 | h2, h3⟩ |
      ⟨h0, h1, h2, h3 | h3⟩ <;>
    subst h0 h1 h2 h3 <;> omega

private def hallHs (σ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1]

private lemma hallHs_gram (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    (hallHs σ)ᵀ * hallHs σ = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  rcases hσ with rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [hallHs, Matrix.mul_apply, Fin.sum_univ_four]

private lemma hallHs_row (σ : ℤ) (w : Fin 4 → ℤ) :
    (hallHs σ 0 0 * w 0 + hallHs σ 0 1 * w 1 + hallHs σ 0 2 * w 2 + hallHs σ 0 3 * w 3 =
      σ * w 0 + w 1 + w 2 + w 3) ∧
    (hallHs σ 1 0 * w 0 + hallHs σ 1 1 * w 1 + hallHs σ 1 2 * w 2 + hallHs σ 1 3 * w 3 =
      σ * w 0 - w 1 + w 2 - w 3) ∧
    (hallHs σ 2 0 * w 0 + hallHs σ 2 1 * w 1 + hallHs σ 2 2 * w 2 + hallHs σ 2 3 * w 3 =
      σ * w 0 + w 1 - w 2 - w 3) ∧
    (hallHs σ 3 0 * w 0 + hallHs σ 3 1 * w 1 + hallHs σ 3 2 * w 2 + hallHs σ 3 3 * w 3 =
      σ * w 0 - w 1 - w 2 + w 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hallHs] <;> ring

private lemma extend_orth {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix κ κ ℤ) (n : ℤ) (hκ : (Fintype.card κ : ℤ) = n)
    (hdiag : ∀ a, P a a = 4) (hrow : ∀ c, ∑ j, P c j * P c j = 4 * n)
    (heven : ∀ a b, (2 : ℤ) ∣ P a b)
    (htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c)
    (T : Finset κ) (hT : ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → P c c' = 0) (hne : T.Nonempty)
    (hcard : T.card < 4) : ∃ j, j ∉ T ∧ ∀ c ∈ T, P c j = 0 := by
  by_contra hcon
  push Not at hcon
  have hcardZ : (T.card : ℤ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hcard
  have hposZ : (0 : ℤ) < T.card := by exact_mod_cast hne.card_pos
  have keyT : ∀ j ∈ T, 16 ≤ ∑ c ∈ T, P c j * P c j := by
    intro j hj
    calc (16 : ℤ) = P j j * P j j := by rw [hdiag]; norm_num
      _ ≤ ∑ c ∈ T, P c j * P c j :=
        Finset.single_le_sum (f := fun c => P c j * P c j) (fun c _ => mul_self_nonneg _) hj
  have key : ∀ j, 4 * (T.card : ℤ) ≤ ∑ c ∈ T, P c j * P c j := by
    intro j
    by_cases hj : j ∈ T
    · linarith [keyT j hj]
    · obtain ⟨c0, hc0, hne0⟩ := hcon j hj
      by_cases h4 : (4 : ℤ) ∣ P c0 j
      · have : 16 ≤ P c0 j * P c0 j := sixteen_le_mul_self_of_four_dvd h4 hne0
        have h2 : P c0 j * P c0 j ≤ ∑ c ∈ T, P c j * P c j :=
          Finset.single_le_sum (f := fun c => P c j * P c j) (fun c _ => mul_self_nonneg _) hc0
        linarith
      · have hall : ∀ c ∈ T, 4 ≤ P c j * P c j := by
          intro c hc
          apply four_le_mul_self_of_even (heven c j)
          intro h0
          by_cases hcc : c = c0
          · subst hcc; exact hne0 h0
          · have hcj : c ≠ j := fun h => hj (h ▸ hc)
            have hc0j : c0 ≠ j := fun h => hj (h ▸ hc0)
            have := htri c0 c j (Ne.symm hcc) hcj hc0j
            rw [hT c0 hc0 c hc (Ne.symm hcc), h0] at this
            simp at this
            exact h4 this
        calc 4 * (T.card : ℤ) = ∑ _c ∈ T, (4 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ c ∈ T, P c j * P c j := Finset.sum_le_sum hall
  have total : ∑ j, ∑ c ∈ T, P c j * P c j = 4 * n * T.card := by
    rw [Finset.sum_comm]
    simp only [hrow, Finset.sum_const, nsmul_eq_mul]
    ring
  have lower : ∑ j : κ, (4 * (T.card : ℤ) + if j ∈ T then 16 - 4 * (T.card : ℤ) else 0) ≤
      ∑ j, ∑ c ∈ T, P c j * P c j := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · linarith [keyT j hj]
    · linarith [key j]
  rw [total, Finset.sum_add_distrib] at lower
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter]
    at lower
  rw [hκ] at lower
  nlinarith

private lemma exists_cube_factor {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix κ κ ℤ) (n : ℤ) (hn : 0 < n) (hκ : (Fintype.card κ : ℤ) = n)
    (hsym : ∀ a b, P a b = P b a) (hdiag : ∀ a, P a a = 4) (hsq : P * P = n • P)
    (heven : ∀ a b, (2 : ℤ) ∣ P a b)
    (htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c) :
    ∃ R : Matrix (Fin 4) κ ℤ, (∀ t j, R t j = 1 ∨ R t j = -1) ∧ Rᵀ * R = P := by
  have hrow : ∀ c, ∑ j, P c j * P c j = 4 * n := by
    intro c
    have h : ∑ j, P c j * P j c = n * 4 := by
      have := congrFun (congrFun hsq c) c
      simpa [Matrix.mul_apply, hdiag] using this
    calc ∑ j, P c j * P c j = ∑ j, P c j * P j c :=
          Finset.sum_congr rfl fun j _ => by rw [hsym j c]
      _ = 4 * n := by rw [h]; ring
  have hne : Nonempty κ := by
    rcases isEmpty_or_nonempty κ with h | h
    · exfalso
      have : (Fintype.card κ : ℤ) = 0 := by simp
      linarith
    · exact h
  obtain ⟨x0⟩ := hne
  have ext1 := extend_orth P n hκ hdiag hrow heven htri
  obtain ⟨x1, -, o1⟩ := ext1 {x0}
    (by intro c hc d hd hcd; simp at hc hd; exact absurd (hc.trans hd.symm) hcd)
    (by simp) (by simp)
  have e01 : P x0 x1 = 0 := o1 x0 (by simp)
  obtain ⟨x2, -, o2⟩ := ext1 {x0, x1}
    (by
      intro c hc d hd hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
        first | exact absurd rfl hcd | assumption | (rw [hsym]; assumption))
    (by simp) (lt_of_le_of_lt Finset.card_le_two (by norm_num))
  have e02 : P x0 x2 = 0 := o2 x0 (by simp)
  have e12 : P x1 x2 = 0 := o2 x1 (by simp)
  obtain ⟨x3, -, o3⟩ := ext1 {x0, x1, x2}
    (by
      intro c hc d hd hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        first | exact absurd rfl hcd | assumption | (rw [hsym]; assumption))
    (by simp) (lt_of_le_of_lt Finset.card_le_three (by norm_num))
  have e03 : P x0 x3 = 0 := o3 x0 (by simp)
  have e13 : P x1 x3 = 0 := o3 x1 (by simp)
  have e23 : P x2 x3 = 0 := o3 x2 (by simp)
  set c : Fin 4 → κ := ![x0, x1, x2, x3] with hc
  have horth : ∀ a b, a ≠ b → P (c a) (c b) = 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | simp [hc, e01, e02, e12, e03, e13, e23, hsym x1 x0, hsym x2 x0, hsym x2 x1, hsym x3 x0,
          hsym x3 x1, hsym x3 x2]
  set N : Matrix κ (Fin 4) ℤ := Matrix.of fun j a => P j (c a) with hN
  have hPN : P * N = n • N := by
    ext j a
    have h := congrFun (congrFun hsq j) (c a)
    simpa [Matrix.mul_apply, hN] using h
  have hsymM : Pᵀ = P := by ext a b; exact hsym b a
  have hNP : Nᵀ * P = n • Nᵀ := by
    have := congrArg Matrix.transpose hPN
    rwa [Matrix.transpose_mul, hsymM, Matrix.transpose_smul] at this
  have hNN : Nᵀ * N = (4 * n) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext a b
    have h := congrFun (congrFun hsq (c a)) (c b)
    rw [Matrix.mul_apply] at h
    have e : ∀ j, P j (c a) * P j (c b) = P (c a) j * P j (c b) := fun j => by rw [hsym j (c a)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hN, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    rw [Finset.sum_congr rfl fun j _ => e j, h, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; rw [hdiag, if_pos rfl]; ring
    · rw [horth a b hab, if_neg hab]; ring
  set Q : Matrix κ κ ℤ := (4 : ℤ) • P - N * Nᵀ with hQ
  have e1 : P * (N * Nᵀ) = n • (N * Nᵀ) := by rw [← Matrix.mul_assoc, hPN, Matrix.smul_mul]
  have e2 : N * Nᵀ * P = n • (N * Nᵀ) := by rw [Matrix.mul_assoc, hNP, Matrix.mul_smul]
  have e3 : N * Nᵀ * (N * Nᵀ) = (4 * n) • (N * Nᵀ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Nᵀ, hNN, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hQQ : Q * Q = (4 * n) • Q := by
    rw [hQ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [hsq, e1, e2, e3]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hQsym : ∀ j k, Q j k = Q k j := by
    intro j k
    simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [hsym j k]
    congr 1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hQnonneg : ∀ j, 0 ≤ Q j j := by
    intro j
    have h := congrFun (congrFun hQQ j) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    have hpos : 0 ≤ ∑ k, Q j k * Q k j :=
      Finset.sum_nonneg fun k _ => by rw [hQsym k j]; exact mul_self_nonneg _
    rw [h] at hpos
    by_contra hneg
    push Not at hneg
    nlinarith
  have htrace : ∑ j, Q j j = 0 := by
    have t1 : ∑ j, (N * Nᵀ) j j = 16 * n := by
      have := Matrix.trace_mul_comm N Nᵀ
      simp only [Matrix.trace, Matrix.diag_apply] at this
      rw [this, hNN]
      simp [Matrix.smul_apply]
      ring
    have t0 : ∀ j, Q j j = 16 - (N * Nᵀ) j j := by
      intro j; rw [hQ, Matrix.sub_apply, Matrix.smul_apply, hdiag]; norm_num
    rw [Finset.sum_congr rfl fun j _ => t0 j, Finset.sum_sub_distrib, t1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hκ]; ring
  have hQdiag0 : ∀ j, Q j j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hQnonneg j).mp htrace j (Finset.mem_univ j)
  have hQ0 : ∀ j k, Q j k = 0 := by
    intro j k
    have h := congrFun (congrFun hQQ j) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul, hQdiag0, mul_zero] at h
    have hnn : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ Q j k * Q k j := fun k _ => by
      rw [hQsym k j]; exact mul_self_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h k (Finset.mem_univ k)
    rw [hQsym k j] at this
    exact mul_self_eq_zero.mp this
  have h4P : ∀ j k, 4 * P j k = ∑ a, N j a * N k a := by
    intro j k
    have := hQ0 j k
    simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply] at this
    linarith
  have hNapp : ∀ j a, N j a = P j (c a) := fun j a => rfl
  have hNev : ∀ j a, (2 : ℤ) ∣ N j a := fun j a => heven j (c a)
  have hNcong : ∀ j a b, (4 : ℤ) ∣ N j a - N j b := by
    intro j a b
    rw [hNapp, hNapp]
    by_cases hab : a = b
    · subst hab; simp
    · have hcab : c a ≠ c b := fun h => by
        have := horth a b hab; rw [h, hdiag] at this; norm_num at this
      by_cases hja : j = c a
      · subst hja; rw [hdiag, horth a b hab]; norm_num
      · by_cases hjb : j = c b
        · subst hjb; rw [hdiag, hsym (c b) (c a), horth a b hab]; norm_num
        · have h := htri (c a) (c b) j hcab (Ne.symm hjb) (Ne.symm hja)
          rw [horth a b hab, hsym (c b) j, hsym (c a) j] at h
          have h2 := heven j (c b)
          omega
  have hNsq : ∀ j, N j 0 * N j 0 + N j 1 * N j 1 + N j 2 * N j 2 + N j 3 * N j 3 = 16 := by
    intro j
    have := h4P j j
    rw [hdiag, Fin.sum_univ_four] at this
    linarith
  have htype := fun j => four_types (N j 0) (N j 1) (N j 2) (N j 3) (hNev j 0) (hNev j 1)
    (hNev j 2) (hNev j 3) (hNcong j 0 1) (hNcong j 0 2) (hNcong j 0 3) (hNsq j)
  have hpar : ∀ j k,
      ((N j 0 = 2 ∨ N j 0 = -2) ∧ (N j 1 = 2 ∨ N j 1 = -2) ∧ (N j 2 = 2 ∨ N j 2 = -2) ∧
        (N j 3 = 2 ∨ N j 3 = -2)) →
      ((N k 0 = 2 ∨ N k 0 = -2) ∧ (N k 1 = 2 ∨ N k 1 = -2) ∧ (N k 2 = 2 ∨ N k 2 = -2) ∧
        (N k 3 = 2 ∨ N k 3 = -2)) →
      N j 0 * N j 1 * N j 2 * N j 3 = N k 0 * N k 1 * N k 2 * N k 3 := by
    intro j k hj hk
    by_cases hjk : j = k
    · subst hjk; rfl
    · have hc0 : ∀ i, (N i 0 = 2 ∨ N i 0 = -2) → i ≠ c 0 := by
        intro i hi h; rw [h, hNapp, hdiag] at hi; norm_num at hi
      have h := htri (c 0) j k (Ne.symm (hc0 j hj.1)) hjk (Ne.symm (hc0 k hk.1))
      rw [hsym (c 0) j, hsym (c 0) k, ← hNapp, ← hNapp] at h
      have hd : (4 : ℤ) ∣ P j k := by
        rcases hj.1 with e | e <;> rcases hk.1 with f | f <;> rw [e, f] at h <;> omega
      have h4 := h4P j k
      rw [Fin.sum_univ_four] at h4
      exact parity_same _ _ _ _ _ _ _ _ (P j k) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 hk.1 hk.2.1
        hk.2.2.1 hk.2.2.2 h4 hd
  obtain ⟨σ, hσ, hσB⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ j,
      ((N j 0 = 2 ∨ N j 0 = -2) ∧ (N j 1 = 2 ∨ N j 1 = -2) ∧ (N j 2 = 2 ∨ N j 2 = -2) ∧
        (N j 3 = 2 ∨ N j 3 = -2)) → N j 0 * N j 1 * N j 2 * N j 3 = -16 * σ := by
    by_cases hex : ∃ j0, ((N j0 0 = 2 ∨ N j0 0 = -2) ∧ (N j0 1 = 2 ∨ N j0 1 = -2) ∧
        (N j0 2 = 2 ∨ N j0 2 = -2) ∧ (N j0 3 = 2 ∨ N j0 3 = -2))
    · obtain ⟨j0, hj0⟩ := hex
      have hprod : N j0 0 * N j0 1 * N j0 2 * N j0 3 = 16 ∨
          N j0 0 * N j0 1 * N j0 2 * N j0 3 = -16 := by
        obtain ⟨h0, h1, h2, h3⟩ := hj0
        rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
          rcases h3 with e3 | e3 <;> rw [e0, e1, e2, e3] <;> norm_num
      rcases hprod with hp | hp
      · exact ⟨-1, Or.inr rfl, fun j hj => by rw [hpar j j0 hj hj0, hp]; norm_num⟩
      · exact ⟨1, Or.inl rfl, fun j hj => by rw [hpar j j0 hj hj0, hp]; norm_num⟩
    · exact ⟨1, Or.inl rfl, fun j hj => absurd ⟨j, hj⟩ hex⟩
  have hcol : ∀ j,
      (σ * N j 0 + N j 1 + N j 2 + N j 3 = 4 ∨ σ * N j 0 + N j 1 + N j 2 + N j 3 = -4) ∧
      (σ * N j 0 - N j 1 + N j 2 - N j 3 = 4 ∨ σ * N j 0 - N j 1 + N j 2 - N j 3 = -4) ∧
      (σ * N j 0 + N j 1 - N j 2 - N j 3 = 4 ∨ σ * N j 0 + N j 1 - N j 2 - N j 3 = -4) ∧
      (σ * N j 0 - N j 1 - N j 2 + N j 3 = 4 ∨ σ * N j 0 - N j 1 - N j 2 + N j 3 = -4) := by
    intro j
    rcases htype j with hA | hB
    · exact cubeA σ _ _ _ _ hσ hA
    · exact cubeB σ _ _ _ _ hσ hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 (hσB j hB)
  set R4 : Matrix (Fin 4) κ ℤ := hallHs σ * Nᵀ with hR4
  have hR4app : ∀ t j, R4 t j = hallHs σ t 0 * N j 0 + hallHs σ t 1 * N j 1 +
      hallHs σ t 2 * N j 2 + hallHs σ t 3 * N j 3 := by
    intro t j; rw [hR4, Matrix.mul_apply, Fin.sum_univ_four]; rfl
  have hR4val : ∀ t j, R4 t j = 4 ∨ R4 t j = -4 := by
    intro t j
    obtain ⟨c0, c1, c2, c3⟩ := hcol j
    obtain ⟨r0, r1, r2, r3⟩ := hallHs_row σ (fun a => N j a)
    fin_cases t
    · change R4 0 j = 4 ∨ R4 0 j = -4; rw [hR4app, r0]; exact c0
    · change R4 1 j = 4 ∨ R4 1 j = -4; rw [hR4app, r1]; exact c1
    · change R4 2 j = 4 ∨ R4 2 j = -4; rw [hR4app, r2]; exact c2
    · change R4 3 j = 4 ∨ R4 3 j = -4; rw [hR4app, r3]; exact c3
  refine ⟨Matrix.of fun t j => R4 t j / 4, fun t j => ?_, ?_⟩
  · show R4 t j / 4 = 1 ∨ R4 t j / 4 = -1
    rcases hR4val t j with h | h <;> rw [h] <;> norm_num
  · have hR4R : ∀ t j, R4 t j = 4 * (R4 t j / 4) := by
      intro t j; rcases hR4val t j with h | h <;> rw [h] <;> norm_num
    have hm : R4ᵀ * R4 = (4 : ℤ) • (N * Nᵀ) := by
      rw [hR4, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (hallHs σ)ᵀ, hallHs_gram σ hσ, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul]
    ext j k
    have h16 := congrFun (congrFun hm j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h16
    rw [← h4P j k] at h16
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have e2 : ∑ t, R4 t j * R4 t k = 16 * ∑ t, (R4 t j / 4) * (R4 t k / 4) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      conv_lhs => rw [hR4R t j, hR4R t k]
      ring
    linarith

private lemma hadOrder_of_int_partial_four {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : Matrix ι (Fin n) ℤ) (h1 : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h2 : M * Mᵀ = (n : ℤ) • (1 : Matrix ι ι ℤ)) (hc : Fintype.card ι + 4 = n) (h4 : 4 ∣ n) :
    HadOrder n := by
  have hsq1 : ∀ i j, M i j * M i j = 1 := fun i j => by rcases h1 i j with h | h <;> simp [h]
  set P : Matrix (Fin n) (Fin n) ℤ := (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - Mᵀ * M with hP
  have hPapp : ∀ a b, P a b = (if a = b then (n : ℤ) else 0) - ∑ r, M r a * M r b := by
    intro a b
    rw [hP, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hcZ : (Fintype.card ι : ℤ) + 4 = n := by exact_mod_cast hc
  have h4Z : (4 : ℤ) ∣ (n : ℤ) := by exact_mod_cast h4
  have hn : (0 : ℤ) < n := by
    have : (0 : ℤ) ≤ Fintype.card ι := Int.natCast_nonneg _
    linarith
  have hsym : ∀ a b, P a b = P b a := by
    intro a b
    rw [hPapp, hPapp]
    congr 1
    · by_cases h : a = b
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hdiag : ∀ a, P a a = 4 := by
    intro a
    rw [hPapp, if_pos rfl]
    simp only [hsq1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hMM : Mᵀ * M * (Mᵀ * M) = (n : ℤ) • (Mᵀ * M) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h2, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hsq : P * P = (n : ℤ) • P := by
    rw [hP]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    rw [hMM]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have heven : ∀ a b, (2 : ℤ) ∣ P a b := by
    intro a b
    have hs : (2 : ℤ) ∣ ∑ r, (M r a * M r b + 1) := Finset.dvd_sum fun r _ => by
      rcases h1 r a with h | h <;> rcases h1 r b with g | g <;> rw [h, g] <;> norm_num
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    rw [hPapp]
    have hn2 : (2 : ℤ) ∣ (n : ℤ) := Dvd.dvd.trans (by norm_num) h4Z
    split_ifs <;> omega
  have htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c := by
    intro a b c hab hbc hac
    have hs : (4 : ℤ) ∣ ∑ r, (M r a * M r b + M r b * M r c + M r a * M r c + 1) :=
      Finset.dvd_sum fun r _ => by
        rcases h1 r a with h | h <;> rcases h1 r b with g | g <;> rcases h1 r c with f | f <;>
          rw [h, g, f] <;> norm_num
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hs
    rw [hPapp, hPapp, hPapp, if_neg hab, if_neg hbc, if_neg hac]
    omega
  obtain ⟨R, hR1, hR2⟩ := exists_cube_factor P n hn (by simp) hsym hdiag hsq heven htri
  set F : Matrix (ι ⊕ Fin 4) (Fin n) ℤ :=
    Matrix.of fun s j => Sum.elim (fun i => M i j) (fun t => R t j) s with hF
  have hFF : ∀ a b, ∑ s, F s a * F s b = if a = b then (n : ℤ) else 0 := by
    intro a b
    rw [Fintype.sum_sum_type]
    have hR := congrFun (congrFun hR2 a) b
    rw [Matrix.mul_apply] at hR
    simp only [Matrix.transpose_apply] at hR
    simp only [hF, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    rw [hR, hPapp]
    ring
  have hFentry : ∀ s a, F s a = 1 ∨ F s a = -1 := by
    intro s a
    rcases s with i | t
    · exact h1 i a
    · exact hR1 t a
  let e : ι ⊕ Fin 4 ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin]; exact hc)
  rw [hadOrder_iff_int_odd]
  refine ⟨Matrix.of fun a k => F (e.symm k) a, fun a k => ?_, ?_⟩
  · show Odd (F (e.symm k) a)
    rcases hFentry (e.symm k) a with h | h <;> rw [h]
    · exact odd_one
    · exact ⟨-1, by ring⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    rw [Equiv.sum_comp e.symm (fun s => F s a * F s b), hFF]
    split_ifs <;> simp

private lemma hadOrder_of_int_partial_four' {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [DecidableEq κ] {n : ℕ} (M : Matrix ρ κ ℤ) (h1 : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h2 : M * Mᵀ = (n : ℤ) • (1 : Matrix ρ ρ ℤ)) (hρ : Fintype.card ρ + 4 = n)
    (hκ : Fintype.card κ = n) (h4 : 4 ∣ n) : HadOrder n := by
  let e := Fintype.equivFinOfCardEq hκ
  refine hadOrder_of_int_partial_four (M.submatrix id e.symm) (fun i j => h1 _ _) ?_ hρ h4
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, h2]

private lemma hadOrder_of_decoupled {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ)
    (hs : Fintype.card ι = 2 * s) (U V : Matrix ι ι ℤ) (C0 : Matrix ι (Fin 4) ℤ)
    (hA : ∀ i j, U i j + V i j = 1 ∨ U i j + V i j = -1)
    (hB : ∀ i j, U i j - V i j = 1 ∨ U i j - V i j = -1)
    (hC : ∀ i t, C0 i t = 1 ∨ C0 i t = -1)
    (hV : V * Vᵀ = ((s : ℤ) + 1) • (1 : Matrix ι ι ℤ))
    (hU : (2 : ℤ) • (U * Uᵀ) + C0 * C0ᵀ = (2 * (s : ℤ) + 2) • (1 : Matrix ι ι ℤ)) :
    HadOrder (4 * s + 4) := by
  have hVe : ∀ i k, ∑ j, V i j * V k j = ((s : ℤ) + 1) * (if i = k then 1 else 0) := by
    intro i k
    have := congrFun (congrFun hV i) k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, smul_eq_mul] at this
    exact this
  have hUe : ∀ i k, 2 * ∑ j, U i j * U k j + ∑ t, C0 i t * C0 k t =
      (2 * (s : ℤ) + 2) * (if i = k then 1 else 0) := by
    intro i k
    have := congrFun (congrFun hU i) k
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, smul_eq_mul] at this
    exact this
  have same : ∀ i k, ∑ j, (U i j + V i j) * (U k j + V k j) + ∑ j, (U i j - V i j) * (U k j - V k j) =
      2 * ∑ j, U i j * U k j + 2 * ∑ j, V i j * V k j := by
    intro i k
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have cross : ∀ i k, ∑ j, (U i j + V i j) * (U k j - V k j) + ∑ j, (U i j - V i j) * (U k j + V k j) =
      2 * ∑ j, U i j * U k j - 2 * ∑ j, V i j * V k j := by
    intro i k
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  set M : Matrix (ι ⊕ ι) (Fin 4 ⊕ (ι ⊕ ι)) ℤ := Matrix.of fun r c =>
    Sum.elim
      (fun i => Sum.elim (fun t => C0 i t)
        (Sum.elim (fun j => U i j + V i j) (fun j => U i j - V i j)) c)
      (fun i => Sum.elim (fun t => C0 i t)
        (Sum.elim (fun j => U i j - V i j) (fun j => U i j + V i j)) c) r with hM
  refine hadOrder_of_int_partial_four' M ?_ ?_ ?_ ?_ ⟨s + 1, by ring⟩
  · rintro (i | i) (t | j | j) <;> simp only [hM, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact hC i t
    · exact hA i j
    · exact hB i j
    · exact hC i t
    · exact hB i j
    · exact hA i j
  · ext r r'
    rcases r with i | i <;> rcases r' with k | k <;>
      simp only [hM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, mul_zero]
    · have h1 := same i k; have h2 := hUe i k; have h3 := hVe i k
      push_cast; split_ifs at h2 h3 ⊢ <;> linarith
    · have h1 := cross i k; have h2 := hUe i k; have h3 := hVe i k
      linarith
    · have h1 := cross k i; have h2 := hUe i k; have h3 := hVe i k
      have e1 : ∑ j, (U i j - V i j) * (U k j + V k j) = ∑ j, (U k j + V k j) * (U i j - V i j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e2 : ∑ j, (U i j + V i j) * (U k j - V k j) = ∑ j, (U k j - V k j) * (U i j + V i j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e3 : ∑ j, U k j * U i j = ∑ j, U i j * U k j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e4 : ∑ j, V k j * V i j = ∑ j, V i j * V k j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      linarith
    · have h1 := same i k; have h2 := hUe i k; have h3 := hVe i k
      push_cast; split_ifs at h2 h3 ⊢ <;> linarith
  · rw [Fintype.card_sum, hs]; ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hs]; ring

private lemma exists_isHadZ_of_hadOrder {n : ℕ} (h : HadOrder n) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  obtain ⟨M, hodd, h2⟩ := hadOrder_iff_int_odd.mp h
  refine ⟨M, ?_, h2⟩
  have hrow : ∀ i, ∑ j, M i j * M i j = n := fun i => by
    have := congrFun (congrFun h2 i) i
    simpa [Matrix.mul_apply] using this
  intro i j
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ M i j * M i j - 1 := fun j _ => by
    have := one_le_mul_self_of_odd (hodd i j); linarith
  have hsum : ∑ j, (M i j * M i j - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hrow i]; simp
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
  exact mul_self_eq_one_iff.mp (by linarith)

private lemma int_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℤ)
    (n : ℤ) (hn : n ≠ 0) (h : K * Kᵀ = n • (1 : Matrix ι ι ℤ)) :
    Kᵀ * K = n • (1 : Matrix ι ι ℤ) := by
  set Kq : Matrix ι ι ℚ := K.map (Int.cast : ℤ → ℚ) with hKq
  have hq : Kq * Kqᵀ = (n : ℚ) • (1 : Matrix ι ι ℚ) := by
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hKq, Matrix.map_apply] at this ⊢
    have h2 := congrArg (Int.cast : ℤ → ℚ) this
    push_cast at h2
    exact h2
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have h1 : Kq * (((n : ℚ)⁻¹) • Kqᵀ) = 1 := by
    rw [Matrix.mul_smul, hq, smul_smul, inv_mul_cancel₀ hnq, one_smul]
  have h2 : (((n : ℚ)⁻¹) • Kqᵀ) * Kq = 1 := mul_eq_one_comm.mp h1
  have h3 : Kqᵀ * Kq = (n : ℚ) • (1 : Matrix ι ι ℚ) := by
    rw [Matrix.smul_mul] at h2
    rw [← h2, smul_smul, mul_inv_cancel₀ hnq, one_smul]
  ext i j
  have := congrFun (congrFun h3 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hKq, Matrix.map_apply] at this ⊢
  have key : ((∑ k, K k i * K k j : ℤ) : ℚ) = ((n * (if i = j then (1 : ℤ) else 0) : ℤ) : ℚ) := by
    push_cast
    exact this
  exact_mod_cast key

private lemma hadOrder_miyamoto {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hK : HadOrder (Fintype.card F - 1)) :
    HadOrder (4 * Fintype.card F) := by
  classical
  have hchiZ_cases : ∀ {a : F}, a ≠ 0 → quadraticChar F a = 1 ∨ quadraticChar F a = -1 :=
    fun ha => quadraticChar_dichotomy ha
  have hchiZ_sq : ∀ {a : F}, a ≠ 0 → quadraticChar F a * quadraticChar F a = 1 := fun ha => by
    rcases hchiZ_cases ha with h | h <;> rw [h] <;> norm_num
  have hchiZ_corr : ∀ {a b : F}, a ≠ b →
      ∑ y : F, quadraticChar F (a - y) * quadraticChar F (b - y) = -1 := by
    intro a b hab
    have h2 : ∑ y : F, ((quadraticChar F (a - y) : ℤ) : ℝ) * ((quadraticChar F (b - y) : ℤ) : ℝ) = -1 :=
      qchi_corr (F := F) hF hab
    exact_mod_cast h2
  have hchiZ_self : ∀ a : F,
      ∑ y : F, quadraticChar F (a - y) * quadraticChar F (a - y) = (Fintype.card F : ℤ) - 1 := by
    intro a
    have h2 : ∑ y : F, ((quadraticChar F (a - y) : ℤ) : ℝ) * ((quadraticChar F (a - y) : ℤ) : ℝ) =
        (Fintype.card F : ℝ) - 1 := qchi_corr_self (F := F) a
    exact_mod_cast h2
  have hcore_gram : ∀ x y : {x : F // x ≠ 0},
      ∑ z : {z : F // z ≠ 0}, quadraticChar F (x.1 - z.1) * quadraticChar F (y.1 - z.1) =
        if x = y then (Fintype.card F : ℤ) - 2 else -1 - quadraticChar F x.1 * quadraticChar F y.1 := by
    intro x y
    have key := Fintype.sum_eq_add_sum_subtype_ne
      (fun z : F => quadraticChar F (x.1 - z) * quadraticChar F (y.1 - z)) 0
    simp only [sub_zero] at key
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      rw [hchiZ_self, hchiZ_sq x.2] at key
      linarith
    · rw [if_neg hxy]
      have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      rw [hchiZ_corr hne] at key
      linarith
  have hcard0 : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
    simp [Fintype.card_subtype_compl]
  have hqpos : 1 ≤ Fintype.card F := Fintype.card_pos
  set s := Fintype.card F - 1 with hs
  obtain ⟨K0, hK0e, hK0g⟩ := exists_isHadZ_of_hadOrder hK
  have hsq : (Fintype.card F : ℤ) = (s : ℤ) + 1 := by
    have : Fintype.card F = s + 1 := by omega
    exact_mod_cast this
  let e : {x : F // x ≠ 0} ≃ Fin s := Fintype.equivFinOfCardEq hcard0
  set K : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℤ := K0.submatrix e e with hKdef
  have hKe : ∀ x y, K x y = 1 ∨ K x y = -1 := fun x y => hK0e _ _
  have hKK : K * Kᵀ = (s : ℤ) • (1 : Matrix _ _ ℤ) := by
    rw [hKdef, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hK0g]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff]
  set Cc : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℤ :=
    Matrix.of fun x y => quadraticChar F (x.1 - y.1) with hCc
  have hCc_diag : ∀ x, Cc x x = 0 := fun x => by simp [hCc]
  have hCc_off : ∀ x y, x ≠ y → (Cc x y = 1 ∨ Cc x y = -1) := fun x y hxy => by
    have : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr fun h => hxy (Subtype.ext h)
    simpa [hCc] using hchiZ_cases this
  have hCcG : ∀ x y, ∑ z, Cc x z * Cc y z =
      if x = y then (s : ℤ) - 1 else -1 - quadraticChar F x.1 * quadraticChar F y.1 := by
    intro x y
    have := hcore_gram x y
    simp only [hCc, Matrix.of_apply]
    rw [this, hsq]
    split_ifs <;> ring
  by_cases hs0 : s = 0
  · have : Fintype.card F = 1 := by omega
    rw [this]
    simpa using hadOrder_two_pow 2
  have hsZ : (s : ℤ) ≠ 0 := by exact_mod_cast hs0
  have hKtK : Kᵀ * K = (s : ℤ) • (1 : Matrix _ _ ℤ) := int_transpose_mul_self K s hsZ hKK
  set U : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ℤ :=
    Matrix.fromBlocks Cc 0 0 Cc with hU
  set V : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ℤ :=
    Matrix.fromBlocks 1 K (-Kᵀ) 1 with hV
  set C0 : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) (Fin 4) ℤ := Matrix.of fun r =>
    Sum.elim (fun x => ![1, 1, quadraticChar F x.1, quadraticChar F x.1])
      (fun x => ![1, -1, quadraticChar F x.1, -quadraticChar F x.1]) r with hC0
  have hres := hadOrder_of_decoupled (ι := {x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) s
    (by rw [Fintype.card_sum, hcard0]; ring) U V C0 ?_ ?_ ?_ ?_ ?_
  · have e4 : 4 * s + 4 = 4 * Fintype.card F := by omega
    rwa [e4] at hres
  · rintro (x | x) (y | y)
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
    · simpa [hU, hV] using hKe x y
    · rcases hKe y x with h | h <;> simp [hU, hV, h]
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
  · rintro (x | x) (y | y)
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
    · rcases hKe x y with h | h <;> simp [hU, hV, h]
    · rcases hKe y x with h | h <;> simp [hU, hV, h]
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
  · rintro (x | x) t
    · fin_cases t
      · left; rfl
      · left; rfl
      · exact hchiZ_cases x.2
      · exact hchiZ_cases x.2
    · fin_cases t
      · left; rfl
      · right; rfl
      · exact hchiZ_cases x.2
      · rcases hchiZ_cases x.2 with h | h
        · right
          change -(quadraticChar F x.1) = -1
          rw [h]
        · left
          change -(quadraticChar F x.1) = 1
          rw [h]; norm_num
  · rw [hV, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
    simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hKK, hKtK, smul_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [add_smul, one_smul, add_comm]
    · abel
    · abel
    · rw [add_smul, one_smul]
  · ext r r'
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_four]
    rcases r with x | x <;> rcases r' with y | y <;>
      simp only [hU, hC0, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        hCcG, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · by_cases hxy : x = y
      · subst hxy
        have := hchiZ_sq x.2
        rw [if_pos rfl, if_pos rfl]
        nlinarith
      · simp only [if_neg hxy]; ring
    · ring
    · ring
    · by_cases hxy : x = y
      · subst hxy
        have := hchiZ_sq x.2
        rw [if_pos rfl, if_pos rfl]
        nlinarith
      · simp only [if_neg hxy]; ring

-- ============================================================================
-- Section 2: Miyamoto's Theorem for ALL Prime Powers q ≡ 1 (mod 4)
-- ============================================================================

private lemma hadOrder_miyamoto_primePow (q : ℕ) (hq : IsPrimePow q) (h1 : q % 4 = 1)
    (hK : HadOrder (q - 1)) : HadOrder (4 * q) := by
  classical
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p e he.ne'
  have hchar : ringChar (GaloisField p e) ≠ 2 := by
    intro h
    have hev := FiniteField.even_card_iff_char_two.mp h
    rw [hc] at hev
    omega
  have hK' : HadOrder (Fintype.card (GaloisField p e) - 1) := by rwa [hc]
  have hres := hadOrder_miyamoto (F := GaloisField p e) hchar hK'
  rwa [hc] at hres

-- ============================================================================
-- Section 3: Stanton-Sprott Twin Prime Power Construction (1958)
-- Whenever q and q + 2 are odd prime powers, HadOrder ((q + 1)^2) holds.
-- ============================================================================

section TwinPrimePower

private lemma qchi_shift_corr {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a : F) :
    ∑ x : F, qchi F x * qchi F (x + a) = if a = 0 then (Fintype.card F : ℝ) - 1 else -1 := by
  by_cases ha : a = 0
  · subst ha
    rw [if_pos rfl]
    have h1 : ∀ x : F, qchi F x * qchi F (x + 0) = qchi F (0 - x) * qchi F (0 - x) := by
      intro x
      have hm : qchi F (-1 : F) * qchi F (-1 : F) = 1 := qchi_mul_self (by simp)
      simp only [add_zero, zero_sub]
      rw [qchi_neg]
      linear_combination (qchi F x * qchi F x) * hm.symm
    rw [Finset.sum_congr rfl fun x _ => h1 x, qchi_corr_self]
  · rw [if_neg ha]
    have hne : (0 : F) ≠ -a := by
      intro h; exact ha (neg_eq_zero.mp h.symm)
    have h1 : ∀ x : F, qchi F x * qchi F (x + a) = qchi F (0 - x) * qchi F ((-a) - x) := by
      intro x
      have hm : qchi F (-1 : F) * qchi F (-1 : F) = 1 := qchi_mul_self (by simp)
      have heq : (-a) - x = -(x + a) := by ring
      rw [zero_sub, heq, qchi_neg x, qchi_neg (x + a)]
      linear_combination (qchi F x * qchi F (x + a)) * hm.symm
    rw [Finset.sum_congr rfl fun x _ => h1 x, qchi_corr hF hne]

private lemma hadOrder_twin_fields {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁]
    [Field F₂] [Fintype F₂] [DecidableEq F₂]
    (hodd : Odd (Fintype.card F₁)) (hgap : Fintype.card F₂ = Fintype.card F₁ + 2) :
    HadOrder ((Fintype.card F₁ + 1) ^ 2) := by
  set q := Fintype.card F₁ with hqdef
  have hF₁ : ringChar F₁ ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; obtain ⟨r, hr⟩ := hodd; omega
  have hF₂ : ringChar F₂ ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; obtain ⟨r, hr⟩ := hodd; omega
  have hneg_prod : qchi F₁ (-1 : F₁) * qchi F₂ (-1 : F₂) = -1 := by
    rw [qchi_neg_one hF₁, qchi_neg_one hF₂, hgap, ← hqdef]
    obtain ⟨r, hr⟩ := hodd
    have hmod : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod with hm | hm
    · rw [if_neg (by omega), if_pos (by omega)]; norm_num
    · rw [if_pos hm, if_neg (by omega)]; norm_num
  let d₁ : F₁ → ℝ := fun x => if x = 0 then 1 else 0
  let d₂ : F₂ → ℝ := fun y => if y = 0 then 1 else 0
  let f : F₁ × F₂ → ℝ := fun p =>
    if p.2 = 0 then 1 else if p.1 = 0 then -1 else qchi F₁ p.1 * qchi F₂ p.2
  have hf_pm : ∀ p : F₁ × F₂, f p = 1 ∨ f p = -1 := by
    intro ⟨x, y⟩
    simp only [f]
    by_cases hy : y = 0
    · left; simp [hy]
    · by_cases hx : x = 0
      · right; simp [hy, hx]
      · simp only [hy, hx, if_false]
        rcases qchi_cases hx with h1 | h1 <;> rcases qchi_cases hy with h2 | h2 <;>
          simp [h1, h2]
  have hf_sq : ∀ p : F₁ × F₂, f p * f p = 1 := fun p => by
    rcases hf_pm p with h | h <;> rw [h] <;> norm_num
  have hf_alg : ∀ x y, f (x, y) = qchi F₁ x * qchi F₂ y + d₂ y - d₁ x * (1 - d₂ y) := by
    intro x y
    by_cases hy : y = 0 <;> by_cases hx : x = 0 <;> simp [f, d₁, d₂, hx, hy, qchi_zero]
  have hsum_d₁ : ∑ x : F₁, d₁ x = 1 := by simp [d₁]
  have hsum_d₂ : ∑ y : F₂, d₂ y = 1 := by simp [d₂]
  have hsum_1d₂ : ∑ y : F₂, (1 - d₂ y) = (q : ℝ) + 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hsum_d₂, hgap]
    push_cast; ring
  have hf_sum : ∑ p : F₁ × F₂, f p = -1 := by
    rw [Fintype.sum_prod_type]
    have step : ∀ x : F₁, ∑ y : F₂, f (x, y) =
        qchi F₁ x * (∑ y : F₂, qchi F₂ y) + (∑ y : F₂, d₂ y) - d₁ x * (∑ y : F₂, (1 - d₂ y)) := by
      intro x
      simp only [hf_alg]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [step, qchi_sum hF₂, hsum_d₂, hsum_1d₂, mul_zero, zero_add,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul, hsum_d₁, one_mul]
    ring
  have hf_corr : ∀ (a : F₁) (b : F₂), (a, b) ≠ (0, 0) →
      ∑ p : F₁ × F₂, f p * f (p + (a, b)) = -1 := by
    intro a b hab
    -- 1D shift sums on F₁
    have u11 : ∑ x : F₁, qchi F₁ x * qchi F₁ (x + a) = if a = 0 then (q : ℝ) - 1 else -1 :=
      qchi_shift_corr hF₁ a
    have u12 : ∑ x : F₁, qchi F₁ x * (1 : ℝ) = 0 := by simp [qchi_sum hF₁]
    have u21 : ∑ x : F₁, (1 : ℝ) * qchi F₁ (x + a) = 0 := by
      simp only [one_mul]
      have hs : ∑ x : F₁, qchi F₁ (x + a) = ∑ z : F₁, qchi F₁ z :=
        Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
      rw [hs, qchi_sum hF₁]
    have u13 : ∑ x : F₁, qchi F₁ x * d₁ (x + a) = qchi F₁ (-a) := by
      have h : ∀ x : F₁, qchi F₁ x * d₁ (x + a) = if x = -a then qchi F₁ x else 0 := by
        intro x; simp only [d₁, mul_ite, mul_one, mul_zero]
        by_cases hx : x = -a
        · subst hx; simp
        · have hxa : x + a ≠ 0 := fun h0 => hx (eq_neg_of_add_eq_zero_left h0)
          simp [hx, hxa]
      simp [h]
    have u31 : ∑ x : F₁, d₁ x * qchi F₁ (x + a) = qchi F₁ a := by
      have h : ∀ x : F₁, d₁ x * qchi F₁ (x + a) = if x = 0 then qchi F₁ (x + a) else 0 := by
        intro x; simp only [d₁, ite_mul, one_mul, zero_mul]
      simp [h]
    have u22 : ∑ _x : F₁, (1 : ℝ) * 1 = (q : ℝ) := by simp [hqdef]
    have u23 : ∑ x : F₁, (1 : ℝ) * d₁ (x + a) = 1 := by
      simp only [one_mul]
      have hs : ∑ x : F₁, d₁ (x + a) = ∑ z : F₁, d₁ z :=
        Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
      rw [hs, hsum_d₁]
    have u32 : ∑ x : F₁, d₁ x * (1 : ℝ) = 1 := by simp [hsum_d₁]
    have u33 : ∑ x : F₁, d₁ x * d₁ (x + a) = d₁ a := by
      have h : ∀ x : F₁, d₁ x * d₁ (x + a) = if x = 0 then d₁ (x + a) else 0 := by
        intro x; simp only [d₁, ite_mul, one_mul, zero_mul]
      simp [h]
    -- 1D shift sums on F₂
    have v11 : ∑ y : F₂, qchi F₂ y * qchi F₂ (y + b) = if b = 0 then (q : ℝ) + 1 else -1 := by
      rw [qchi_shift_corr hF₂ b, hgap]; push_cast; split_ifs <;> ring
    have v13 : ∑ y : F₂, qchi F₂ y * (1 - d₂ (y + b)) = -qchi F₂ (-b) := by
      have h : ∀ y : F₂, qchi F₂ y * (1 - d₂ (y + b)) =
          qchi F₂ y - (if y = -b then qchi F₂ y else 0) := by
        intro y; simp only [d₂, mul_sub, mul_one, mul_ite, mul_zero]
        by_cases hy : y = -b
        · subst hy; simp
        · have hyb : y + b ≠ 0 := fun h0 => hy (eq_neg_of_add_eq_zero_left h0)
          simp [hy, hyb]
      simp_rw [h, Finset.sum_sub_distrib, qchi_sum hF₂, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have v31 : ∑ y : F₂, (1 - d₂ y) * qchi F₂ (y + b) = -qchi F₂ b := by
      have h : ∀ y : F₂, (1 - d₂ y) * qchi F₂ (y + b) =
          qchi F₂ (y + b) - (if y = 0 then qchi F₂ (y + b) else 0) := by
        intro y; simp only [d₂, sub_mul, one_mul, ite_mul, zero_mul]
      simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hs : ∑ x : F₂, qchi F₂ (x + b) = ∑ z : F₂, qchi F₂ z :=
        Fintype.sum_equiv (Equiv.addRight b) _ _ (fun _ => rfl)
      rw [hs, qchi_sum hF₂, zero_add]
      ring
    have v22 : ∑ y : F₂, d₂ y * d₂ (y + b) = d₂ b := by
      have h : ∀ y : F₂, d₂ y * d₂ (y + b) = if y = 0 then d₂ (y + b) else 0 := by
        intro y; simp only [d₂, ite_mul, one_mul, zero_mul]
      simp [h]
    have v23 : ∑ y : F₂, d₂ y * (1 - d₂ (y + b)) = 1 - d₂ b := by
      have h : ∀ y : F₂, d₂ y * (1 - d₂ (y + b)) = if y = 0 then 1 - d₂ (y + b) else 0 := by
        intro y; simp only [d₂, ite_mul, one_mul, zero_mul]
      simp [h]
    have v32 : ∑ y : F₂, (1 - d₂ y) * d₂ (y + b) = 1 - d₂ b := by
      have h : ∀ y : F₂, (1 - d₂ y) * d₂ (y + b) = if y = -b then 1 - d₂ y else 0 := by
        intro y; simp only [d₂, mul_ite, mul_one, mul_zero]
        by_cases hy : y = -b
        · subst hy; simp
        · have hyb : y + b ≠ 0 := fun h0 => hy (eq_neg_of_add_eq_zero_left h0)
          simp [hy, hyb]
      simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true, d₂, neg_eq_zero]
    have v33 : ∑ y : F₂, (1 - d₂ y) * (1 - d₂ (y + b)) = (q : ℝ) + d₂ b := by
      have h : ∀ y : F₂, (1 - d₂ y) * (1 - d₂ (y + b)) =
          1 - d₂ y - d₂ (y + b) + d₂ y * d₂ (y + b) := fun y => by ring
      simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, hsum_d₂, v22]
      have hs : ∑ x : F₂, d₂ (x + b) = ∑ z : F₂, d₂ z :=
        Fintype.sum_equiv (Equiv.addRight b) _ _ (fun _ => rfl)
      rw [hs, hsum_d₂, hgap]
      push_cast; ring
    -- Expand 2D sum into 9 separable products
    have hexp : ∀ x y, f (x, y) * f (x + a, y + b) =
        (qchi F₁ x * qchi F₁ (x + a)) * (qchi F₂ y * qchi F₂ (y + b)) +
        (qchi F₁ x * 1) * (qchi F₂ y * d₂ (y + b)) -
        (qchi F₁ x * d₁ (x + a)) * (qchi F₂ y * (1 - d₂ (y + b))) +
        (1 * qchi F₁ (x + a)) * (d₂ y * qchi F₂ (y + b)) +
        ((1 : ℝ) * 1) * (d₂ y * d₂ (y + b)) -
        (1 * d₁ (x + a)) * (d₂ y * (1 - d₂ (y + b))) -
        (d₁ x * qchi F₁ (x + a)) * ((1 - d₂ y) * qchi F₂ (y + b)) -
        (d₁ x * 1) * ((1 - d₂ y) * d₂ (y + b)) +
        (d₁ x * d₁ (x + a)) * ((1 - d₂ y) * (1 - d₂ (y + b))) := by
      intro x y
      rw [hf_alg x y, hf_alg (x + a) (y + b)]
      ring
    have hprod_sum : ∀ (u : F₁ → ℝ) (v : F₂ → ℝ),
        ∑ x : F₁, ∑ y : F₂, u x * v y = (∑ x : F₁, u x) * (∑ y : F₂, v y) := by
      intro u v
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Fintype.sum_prod_type]
    have hstep : ∑ x : F₁, ∑ y : F₂, f (x, y) * f ((x, y) + (a, b)) =
        (∑ x : F₁, qchi F₁ x * qchi F₁ (x + a)) * (∑ y : F₂, qchi F₂ y * qchi F₂ (y + b)) +
        (∑ x : F₁, qchi F₁ x * (1 : ℝ)) * (∑ y : F₂, qchi F₂ y * d₂ (y + b)) -
        (∑ x : F₁, qchi F₁ x * d₁ (x + a)) * (∑ y : F₂, qchi F₂ y * (1 - d₂ (y + b))) +
        (∑ x : F₁, (1 : ℝ) * qchi F₁ (x + a)) * (∑ y : F₂, d₂ y * qchi F₂ (y + b)) +
        (∑ _x : F₁, (1 : ℝ) * 1) * (∑ y : F₂, d₂ y * d₂ (y + b)) -
        (∑ x : F₁, (1 : ℝ) * d₁ (x + a)) * (∑ y : F₂, d₂ y * (1 - d₂ (y + b))) -
        (∑ x : F₁, d₁ x * qchi F₁ (x + a)) * (∑ y : F₂, (1 - d₂ y) * qchi F₂ (y + b)) -
        (∑ x : F₁, d₁ x * (1 : ℝ)) * (∑ y : F₂, (1 - d₂ y) * d₂ (y + b)) +
        (∑ x : F₁, d₁ x * d₁ (x + a)) * (∑ y : F₂, (1 - d₂ y) * (1 - d₂ (y + b))) := by
      simp only [Prod.mk_add_mk, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hprod_sum]
    rw [hstep, u11, u12, u13, u21, u22, u23, u31, u32, u33, v11, v13, v31, v22, v23, v32, v33]
    have hcross : qchi F₁ (-a) * qchi F₂ (-b) + qchi F₁ a * qchi F₂ b = 0 := by
      rw [qchi_neg a, qchi_neg b]
      linear_combination (qchi F₁ a * qchi F₂ b) * hneg_prod
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exfalso; exact hab (Prod.ext ha hb)
    · simp only [d₁, d₂, if_pos ha, if_neg hb]; linarith [hcross]
    · simp only [d₁, d₂, if_neg ha, if_pos hb]; linarith [hcross]
    · simp only [d₁, d₂, if_neg ha, if_neg hb]; linarith [hcross]
  let M : Matrix (Option (F₁ × F₂)) (Option (F₁ × F₂)) ℝ :=
    Matrix.of fun i j => i.elim 1 (fun z => j.elim 1 (fun w => f (w - z)))
  have hcard : Fintype.card (Option (F₁ × F₂)) = (q + 1) ^ 2 := by
    rw [Fintype.card_option, Fintype.card_prod, ← hqdef, hgap]; ring
  refine hadOrder_of_isHad (M := M) ⟨?_, ?_⟩ hcard
  · rintro (_ | z) (_ | w)
    · left; simp [M]
    · left; simp [M]
    · left; simp [M]
    · exact hf_pm (w - z)
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hcard]
    rcases i with _ | z₁ <;> rcases j with _ | z₂
    · simp only [M, Matrix.of_apply, Matrix.transpose_apply, Option.elim, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, ← hqdef, hgap, if_true]
      push_cast; ring
    · simp only [M, Matrix.of_apply, Matrix.transpose_apply, Option.elim, one_mul, reduceCtorEq,
        if_false, mul_zero]
      have hs : ∑ w : F₁ × F₂, f (w - z₂) = ∑ p : F₁ × F₂, f p :=
        Fintype.sum_equiv (Equiv.subRight z₂) _ _ (fun _ => rfl)
      rw [hs, hf_sum]
      ring
    · simp only [M, Matrix.of_apply, Matrix.transpose_apply, Option.elim, mul_one, reduceCtorEq,
        if_false, mul_zero]
      have hs : ∑ w : F₁ × F₂, f (w - z₁) = ∑ p : F₁ × F₂, f p :=
        Fintype.sum_equiv (Equiv.subRight z₁) _ _ (fun _ => rfl)
      rw [hs, hf_sum]
      ring
    · simp only [M, Matrix.of_apply, Matrix.transpose_apply, Option.elim, mul_one, Option.some.injEq]
      by_cases hz : z₁ = z₂
      · subst hz
        simp only [if_true, hf_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_prod, ← hqdef, hgap]
        push_cast; ring
      · rw [if_neg hz, mul_zero]
        have hne : z₁ - z₂ ≠ (0, 0) := sub_ne_zero.mpr hz
        have hne' : ((z₁ - z₂).1, (z₁ - z₂).2) ≠ (0, 0) := by rwa [Prod.mk.eta]
        have hre : ∑ w : F₁ × F₂, f (w - z₁) * f (w - z₂) =
            ∑ p : F₁ × F₂, f p * f (p + (z₁ - z₂)) := by
          refine Fintype.sum_equiv (Equiv.subRight z₁) _ _ fun w => ?_
          simp only [Equiv.subRight_apply]
          congr 2; abel
        rw [hre, hf_corr (z₁ - z₂).1 (z₁ - z₂).2 hne']
        ring

private lemma hadOrder_twin_primePow (q : ℕ) (hodd : Odd q) (hq : IsPrimePow q)
    (hq2 : IsPrimePow (q + 2)) : HadOrder ((q + 1) ^ 2) := by
  classical
  obtain ⟨p₁, e₁, hp₁, he₁, hq_eq⟩ := (isPrimePow_nat_iff q).mp hq
  obtain ⟨p₂, e₂, hp₂, he₂, hq2_eq⟩ := (isPrimePow_nat_iff (q + 2)).mp hq2
  let _ : Fact p₁.Prime := ⟨hp₁⟩
  let _ : Fact p₂.Prime := ⟨hp₂⟩
  let _ : Fintype (GaloisField p₁ e₁) := Fintype.ofFinite _
  let _ : Fintype (GaloisField p₂ e₂) := Fintype.ofFinite _
  have hc₁ : Fintype.card (GaloisField p₁ e₁) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p₁ e₁ he₁.ne', hq_eq]
  have hc₂ : Fintype.card (GaloisField p₂ e₂) = q + 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p₂ e₂ he₂.ne', hq2_eq]
  have hres := hadOrder_twin_fields (F₁ := GaloisField p₁ e₁) (F₂ := GaloisField p₂ e₂)
    (by rwa [hc₁]) (by rw [hc₁, hc₂])
  rwa [hc₁] at hres

end TwinPrimePower

-- ============================================================================
-- Section 4: Goethals-Seidel 4-Circulant Array Theorem (1970) over ZMod k
-- ============================================================================

section GoethalsSeidel

private def circMat {k : ℕ} (f : ZMod k → ℝ) : Matrix (ZMod k) (ZMod k) ℝ :=
  Matrix.of fun i j => f (j - i)

private def revMat (k : ℕ) : Matrix (ZMod k) (ZMod k) ℝ :=
  Matrix.of fun i j => if i + j = 0 then 1 else 0

private lemma circMat_transpose {k : ℕ} (f : ZMod k → ℝ) :
    (circMat f)ᵀ = circMat (fun x => f (-x)) := by
  ext i j
  simp only [circMat, Matrix.transpose_apply, Matrix.of_apply, neg_sub]

private lemma circMat_mul_comm {k : ℕ} [NeZero k] (f g : ZMod k → ℝ) :
    circMat f * circMat g = circMat g * circMat f := by
  ext i j
  simp only [circMat, Matrix.mul_apply, Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (i + j)) _ _ fun z => ?_
  simp only [Equiv.subLeft_apply]
  have h1 : i + j - z - i = j - z := by ring
  have h2 : j - (i + j - z) = z - i := by ring
  rw [h1, h2, mul_comm]

private lemma revMat_transpose {k : ℕ} : (revMat k)ᵀ = revMat k := by
  ext i j
  simp only [revMat, Matrix.transpose_apply, Matrix.of_apply, add_comm]

private lemma revMat_mul_self {k : ℕ} [NeZero k] : revMat k * revMat k = 1 := by
  ext i j
  simp only [revMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have h : ∀ z : ZMod k,
      (if i + z = 0 then (1 : ℝ) else 0) * (if z + j = 0 then 1 else 0) =
        if z = -i then (if i = j then 1 else 0) else 0 := by
    intro z
    by_cases hz : z = -i
    · subst hz
      have h0 : i + -i = 0 := add_neg_cancel i
      have h1 : (-i + j = 0) ↔ (i = j) := by
        constructor
        · intro h; linear_combination -h
        · intro h; subst h; exact neg_add_cancel i
      simp [h0, h1]
    · have h0 : i + z ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_right h)
      simp [hz, h0]
  simp [h]

private lemma circMat_mul_revMat {k : ℕ} [NeZero k] (f : ZMod k → ℝ) :
    circMat f * revMat k = revMat k * (circMat f)ᵀ := by
  ext i j
  simp only [circMat, revMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hL : ∀ z : ZMod k, f (z - i) * (if z + j = 0 then (1 : ℝ) else 0) =
      if z = -j then f (-(i + j)) else 0 := by
    intro z
    by_cases hz : z = -j
    · subst hz
      have h0 : -j + j = 0 := neg_add_cancel j
      have h1 : -j - i = -(i + j) := by ring
      simp [h0, h1]
    · have h0 : z + j ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
      simp [hz, h0]
  have hR : ∀ z : ZMod k, (if i + z = 0 then (1 : ℝ) else 0) * f (z - j) =
      if z = -i then f (-(i + j)) else 0 := by
    intro z
    by_cases hz : z = -i
    · subst hz
      have h0 : i + -i = 0 := add_neg_cancel i
      have h1 : -i - j = -(i + j) := by ring
      simp [h0, h1]
    · have h0 : i + z ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_right h)
      simp [hz, h0]
  simp [hL, hR]

private lemma circMat_mul_revMat_apply {k : ℕ} [NeZero k] (f : ZMod k → ℝ) (i j : ZMod k) :
    (circMat f * revMat k) i j = f (-(i + j)) := by
  simp only [circMat, revMat, Matrix.mul_apply, Matrix.of_apply]
  have hL : ∀ z : ZMod k, f (z - i) * (if z + j = 0 then (1 : ℝ) else 0) =
      if z = -j then f (-(i + j)) else 0 := by
    intro z
    by_cases hz : z = -j
    · subst hz; simp [neg_add_cancel, show -j - i = -(i + j) by ring]
    · have h0 : z + j ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
      simp [hz, h0]
  simp [hL]

private lemma circMat_transpose_mul_revMat_apply {k : ℕ} [NeZero k] (f : ZMod k → ℝ) (i j : ZMod k) :
    ((circMat f)ᵀ * revMat k) i j = f (i + j) := by
  rw [circMat_transpose, circMat_mul_revMat_apply, neg_neg]

private lemma revMat_mul_circMat {k : ℕ} [NeZero k] (f : ZMod k → ℝ) :
    revMat k * circMat f = (circMat f)ᵀ * revMat k := by
  have h := circMat_mul_revMat (fun x => f (-x))
  rw [← circMat_transpose, Matrix.transpose_transpose] at h
  exact h.symm

private lemma circMat_revMat_transpose {k : ℕ} [NeZero k] (f : ZMod k → ℝ) :
    (circMat f * revMat k)ᵀ = circMat f * revMat k := by
  rw [Matrix.transpose_mul, revMat_transpose, ← circMat_mul_revMat]

private lemma circMat_revMat_mul_circMat_revMat {k : ℕ} [NeZero k] (f g : ZMod k → ℝ) :
    (circMat f * revMat k) * (circMat g * revMat k) = circMat f * (circMat g)ᵀ := by
  calc (circMat f * revMat k) * (circMat g * revMat k)
      = circMat f * ((revMat k * circMat g) * revMat k) := by simp only [Matrix.mul_assoc]
    _ = circMat f * (((circMat g)ᵀ * revMat k) * revMat k) := by rw [revMat_mul_circMat]
    _ = circMat f * ((circMat g)ᵀ * (revMat k * revMat k)) := by simp only [Matrix.mul_assoc]
    _ = circMat f * (circMat g)ᵀ := by rw [revMat_mul_self, Matrix.mul_one]

private lemma circMat_mul_transpose_eq {k : ℕ} [NeZero k] (f : ZMod k → ℝ) :
    (circMat f)ᵀ * circMat f = circMat f * (circMat f)ᵀ := by
  rw [circMat_transpose, circMat_mul_comm]

private lemma hadOrder_goethals_seidel {k : ℕ} [NeZero k] (a b c d : ZMod k → ℤ)
    (hpm : ∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
                (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1))
    (hcorr : ∀ t : ZMod k, t ≠ 0 →
      ∑ x : ZMod k, (a x * a (x + t) + b x * b (x + t) +
        c x * c (x + t) + d x * d (x + t)) = 0) :
    HadOrder (4 * k) := by
  let fa : ZMod k → ℝ := fun x => (a x : ℝ)
  let fb : ZMod k → ℝ := fun x => (b x : ℝ)
  let fc : ZMod k → ℝ := fun x => (c x : ℝ)
  let fd : ZMod k → ℝ := fun x => (d x : ℝ)
  let A := circMat fa
  let B := circMat fb
  let C := circMat fc
  let D := circMat fd
  let R := revMat k
  have hfa : ∀ x, fa x = 1 ∨ fa x = -1 := fun x => by
    rcases (hpm x).1 with h | h <;> simp [fa, h]
  have hfb : ∀ x, fb x = 1 ∨ fb x = -1 := fun x => by
    rcases (hpm x).2.1 with h | h <;> simp [fb, h]
  have hfc : ∀ x, fc x = 1 ∨ fc x = -1 := fun x => by
    rcases (hpm x).2.2.1 with h | h <;> simp [fc, h]
  have hfd : ∀ x, fd x = 1 ∨ fd x = -1 := fun x => by
    rcases (hpm x).2.2.2 with h | h <;> simp [fd, h]
  have hneg_pm : ∀ {v : ℝ}, (v = 1 ∨ v = -1) → (-v = 1 ∨ -v = -1) := fun h => by
    rcases h with rfl | rfl <;> norm_num
  -- Fundamental sum of autocorrelations: A Aᵀ + B Bᵀ + C Cᵀ + D Dᵀ = (4k) • 1
  have hgram_entry : ∀ (f : ZMod k → ℝ) (i j : ZMod k),
      (circMat f * (circMat f)ᵀ) i j = ∑ x : ZMod k, f x * f (x + (j - i)) := by
    intro f i j
    simp only [circMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun z => ?_
    simp only [Equiv.subRight_apply]
    have h1 : z - j + (j - i) = z - i := by ring
    rw [h1, mul_comm]
  have hsum4 : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = ((4 * k : ℕ) : ℝ) • (1 : Matrix (ZMod k) (ZMod k) ℝ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      A, B, C, D, hgram_entry]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, add_zero, if_true, mul_one]
      have h4 : ∀ x : ZMod k, fa x * fa x + fb x * fb x + fc x * fc x + fd x * fd x = 4 := by
        intro x
        have h1 : fa x * fa x = 1 := by rcases hfa x with h | h <;> rw [h] <;> norm_num
        have h2 : fb x * fb x = 1 := by rcases hfb x with h | h <;> rw [h] <;> norm_num
        have h3 : fc x * fc x = 1 := by rcases hfc x with h | h <;> rw [h] <;> norm_num
        have h4' : fd x * fd x = 1 := by rcases hfd x with h | h <;> rw [h] <;> norm_num
        linarith
      simp only [h4, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      push_cast; ring
    · rw [if_neg hij, mul_zero]
      have ht : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
      have h0 := congrArg (Int.cast : ℤ → ℝ) (hcorr (j - i) ht)
      push_cast at h0
      simpa [fa, fb, fc, fd] using h0
  -- Useful circulant-reversal identities
  have hBRt : (B * R)ᵀ = B * R := circMat_revMat_transpose fb
  have hCRt : (C * R)ᵀ = C * R := circMat_revMat_transpose fc
  have hDRt : (D * R)ᵀ = D * R := circMat_revMat_transpose fd
  have hBtRt : (Bᵀ * R)ᵀ = Bᵀ * R := by
    change ((circMat fb)ᵀ * revMat k)ᵀ = (circMat fb)ᵀ * revMat k
    rw [circMat_transpose]; exact circMat_revMat_transpose _
  have hCtRt : (Cᵀ * R)ᵀ = Cᵀ * R := by
    change ((circMat fc)ᵀ * revMat k)ᵀ = (circMat fc)ᵀ * revMat k
    rw [circMat_transpose]; exact circMat_revMat_transpose _
  have hDtRt : (Dᵀ * R)ᵀ = Dᵀ * R := by
    change ((circMat fd)ᵀ * revMat k)ᵀ = (circMat fd)ᵀ * revMat k
    rw [circMat_transpose]; exact circMat_revMat_transpose _
  have hRAt : R * Aᵀ = A * R := (circMat_mul_revMat fa).symm
  have hRA : R * A = Aᵀ * R := revMat_mul_circMat fa
  have hmul_sym : ∀ (X Y : ZMod k → ℝ),
      (circMat X * R) * (circMat Y * R) = circMat X * (circMat Y)ᵀ :=
    fun X Y => circMat_revMat_mul_circMat_revMat X Y
  have hmul_t_t : ∀ (X Y : ZMod k → ℝ),
      ((circMat X)ᵀ * R) * ((circMat Y)ᵀ * R) = (circMat X)ᵀ * circMat Y := by
    intro X Y
    rw [circMat_transpose X, circMat_transpose Y, hmul_sym]
    rw [← circMat_transpose X, ← circMat_transpose Y, Matrix.transpose_transpose]
  have hmul_p_t : ∀ (X Y : ZMod k → ℝ),
      (circMat X * R) * ((circMat Y)ᵀ * R) = circMat X * circMat Y := by
    intro X Y
    rw [circMat_transpose Y, hmul_sym, ← circMat_transpose Y, Matrix.transpose_transpose]
  have hmul_t_p : ∀ (X Y : ZMod k → ℝ),
      ((circMat X)ᵀ * R) * (circMat Y * R) = (circMat X)ᵀ * (circMat Y)ᵀ := by
    intro X Y
    rw [circMat_transpose X, hmul_sym, ← circMat_transpose X]
  -- Assemble the 4x4 Goethals-Seidel array
  let P := Matrix.fromBlocks A (B * R) (-(B * R)) A
  let Q := Matrix.fromBlocks (C * R) (D * R) (-(Dᵀ * R)) (Cᵀ * R)
  let U := Matrix.fromBlocks (-(C * R)) (Dᵀ * R) (-(D * R)) (-(Cᵀ * R))
  let V := Matrix.fromBlocks A (-(Bᵀ * R)) (Bᵀ * R) A
  let GS := Matrix.fromBlocks P Q U V
  have hcard : Fintype.card ((ZMod k ⊕ ZMod k) ⊕ (ZMod k ⊕ ZMod k)) = 4 * k := by
    simp only [Fintype.card_sum, ZMod.card]; ring
  refine hadOrder_of_isHad (M := GS) ⟨?_, ?_⟩ hcard
  · rintro ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp only [GS, P, Q, U, V, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, A, B, C, D, R]
    · exact hfa (j - i)
    · rw [circMat_mul_revMat_apply]; exact hfb _
    · rw [circMat_mul_revMat_apply]; exact hfc _
    · rw [circMat_mul_revMat_apply]; exact hfd _
    · rw [circMat_mul_revMat_apply]; exact hneg_pm (hfb _)
    · exact hfa (j - i)
    · rw [circMat_transpose_mul_revMat_apply]; exact hneg_pm (hfd _)
    · rw [circMat_transpose_mul_revMat_apply]; exact hfc _
    · rw [circMat_mul_revMat_apply]; exact hneg_pm (hfc _)
    · rw [circMat_transpose_mul_revMat_apply]; exact hfd _
    · exact hfa (j - i)
    · rw [circMat_transpose_mul_revMat_apply]; exact hneg_pm (hfb _)
    · rw [circMat_mul_revMat_apply]; exact hneg_pm (hfd _)
    · rw [circMat_transpose_mul_revMat_apply]; exact hneg_pm (hfc _)
    · rw [circMat_transpose_mul_revMat_apply]; exact hfb _
    · exact hfa (j - i)
  · -- Verify GS * GSᵀ = (4k) • 1 block by block
    have hPPQQ : P * Pᵀ + Q * Qᵀ = ((4 * k : ℕ) : ℝ) • (1 : Matrix (ZMod k ⊕ ZMod k) (ZMod k ⊕ ZMod k) ℝ) := by
      simp only [P, Q, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_neg, hBRt, hCRt, hDRt, hCtRt, hDtRt,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.fromBlocks_add,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hmul_sym fb fb, hmul_sym fc fc, hmul_sym fd fd]
        have : A * Aᵀ + B * Bᵀ + (C * Cᵀ + D * Dᵀ) = A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ := by abel
        rw [this, hsum4]
      · have e1 : -(A * (B * R)) + B * R * Aᵀ = 0 := by
          rw [Matrix.mul_assoc B R Aᵀ, hRAt, ← Matrix.mul_assoc B A R, circMat_mul_comm fb fa,
            Matrix.mul_assoc A B R]
          abel
        have e2 : -(C * R * (Dᵀ * R)) + D * R * (Cᵀ * R) = 0 := by
          rw [hmul_p_t fc fd, hmul_p_t fd fc, circMat_mul_comm fd fc]; abel
        rw [e1, e2, add_zero]
      · have e1 : -(B * R * Aᵀ) + A * (B * R) = 0 := by
          rw [Matrix.mul_assoc B R Aᵀ, hRAt, ← Matrix.mul_assoc B A R, circMat_mul_comm fb fa,
            Matrix.mul_assoc A B R]
          abel
        have e2 : -(Dᵀ * R * (C * R)) + Cᵀ * R * (D * R) = 0 := by
          rw [hmul_t_p fd fc, hmul_t_p fc fd, circMat_transpose fc, circMat_transpose fd,
            circMat_mul_comm]
          abel
        rw [e1, e2, add_zero]
      · rw [hmul_sym fb fb, hmul_t_t fd fd, hmul_t_t fc fc,
          circMat_mul_transpose_eq fd, circMat_mul_transpose_eq fc]
        have : B * Bᵀ + A * Aᵀ + (D * Dᵀ + C * Cᵀ) = A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ := by abel
        rw [this, hsum4]
    have hPUQV : P * Uᵀ + Q * Vᵀ = 0 := by
      simp only [P, Q, U, V, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_neg, hCRt, hDRt, hBtRt, hCtRt, hDtRt,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.fromBlocks_add,
        ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hmul_p_t fb fd, hmul_p_t fd fb, Matrix.mul_assoc C R Aᵀ, hRAt,
          ← Matrix.mul_assoc C A R, circMat_mul_comm fc fa, Matrix.mul_assoc A C R,
          circMat_mul_comm fd fb]
        abel
      · rw [hmul_p_t fb fc, hmul_p_t fc fb, Matrix.mul_assoc D R Aᵀ, hRAt,
          ← Matrix.mul_assoc D A R, circMat_mul_comm fd fa, Matrix.mul_assoc A D R,
          circMat_mul_comm fc fb]
        abel
      · rw [hmul_sym fb fc, hmul_t_t fc fb, Matrix.mul_assoc Dᵀ R Aᵀ, hRAt,
          ← Matrix.mul_assoc Dᵀ A R, circMat_transpose fd, circMat_mul_comm _ fa,
          ← circMat_transpose fd, Matrix.mul_assoc A Dᵀ R,
          circMat_transpose fc, circMat_mul_comm fb _]
        abel
      · rw [hmul_sym fb fd, hmul_t_t fd fb, Matrix.mul_assoc Cᵀ R Aᵀ, hRAt,
          ← Matrix.mul_assoc Cᵀ A R, circMat_transpose fc, circMat_mul_comm _ fa,
          ← circMat_transpose fc, Matrix.mul_assoc A Cᵀ R,
          circMat_transpose fd, circMat_mul_comm fb _]
        abel
    have hUPVQ : U * Pᵀ + V * Qᵀ = 0 := by
      have h := congrArg Matrix.transpose hPUQV
      simpa only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_zero] using h
    have hUUVV : U * Uᵀ + V * Vᵀ = ((4 * k : ℕ) : ℝ) • (1 : Matrix (ZMod k ⊕ ZMod k) (ZMod k ⊕ ZMod k) ℝ) := by
      simp only [U, V, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_neg, hCRt, hDRt, hBtRt, hCtRt, hDtRt,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.fromBlocks_add,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hmul_sym fc fc, hmul_t_t fd fd, hmul_t_t fb fb,
          circMat_mul_transpose_eq fd, circMat_mul_transpose_eq fb]
        have : C * Cᵀ + D * Dᵀ + (A * Aᵀ + B * Bᵀ) = A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ := by abel
        rw [this, hsum4]
      · rw [hmul_sym fc fd, hmul_t_t fd fc, Matrix.mul_assoc Bᵀ R Aᵀ, hRAt,
          ← Matrix.mul_assoc Bᵀ A R, circMat_transpose fb, circMat_mul_comm _ fa,
          ← circMat_transpose fb, Matrix.mul_assoc A Bᵀ R,
          circMat_transpose fd, circMat_mul_comm fc _]
        abel
      · rw [hmul_sym fd fc, hmul_t_t fc fd, Matrix.mul_assoc Bᵀ R Aᵀ, hRAt,
          ← Matrix.mul_assoc Bᵀ A R, circMat_transpose fb, circMat_mul_comm _ fa,
          ← circMat_transpose fb, Matrix.mul_assoc A Bᵀ R,
          circMat_transpose fc, circMat_mul_comm fd _]
        abel
      · rw [hmul_sym fd fd, hmul_t_t fc fc, hmul_t_t fb fb,
          circMat_mul_transpose_eq fc, circMat_mul_transpose_eq fb]
        have : D * Dᵀ + C * Cᵀ + (B * Bᵀ + A * Aᵀ) = A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ := by abel
        rw [this, hsum4]
    rw [show GS * GSᵀ = Matrix.fromBlocks (P * Pᵀ + Q * Qᵀ) (P * Uᵀ + Q * Vᵀ)
        (U * Pᵀ + V * Qᵀ) (U * Uᵀ + V * Vᵀ) by
      simp only [GS, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]]
    rw [hPPQQ, hPUQV, hUPVQ, hUUVV, hcard]
    ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [Matrix.one_apply]

-- ============================================================================
-- Section 5: Kernel-Verified Goethals-Seidel Certificates for k = 23, 39, 43
-- ============================================================================

private def cyclicDot (l : List ℤ) (t : ℕ) : ℤ :=
  (List.zipWith (· * ·) l (l.drop t ++ l.take t)).sum

private def checkGSLists (k : ℕ) (la lb lc ld : List ℤ) : Bool :=
  la.length == k && lb.length == k && lc.length == k && ld.length == k &&
  la.all (fun v => v == 1 || v == -1) &&
  lb.all (fun v => v == 1 || v == -1) &&
  lc.all (fun v => v == 1 || v == -1) &&
  ld.all (fun v => v == 1 || v == -1) &&
  (List.range (k - 1)).all (fun t0 =>
    let t := t0 + 1
    cyclicDot la t + cyclicDot lb t + cyclicDot lc t + cyclicDot ld t == 0)

private lemma zipWith_mul_sum_eq_fin_sum {k : ℕ} (u v : List ℤ)
    (hu : u.length = k) (hv : v.length = k) :
    (List.zipWith (· * ·) u v).sum = ∑ x : Fin k, u.getD x.val 0 * v.getD x.val 0 := by
  rw [Fin.sum_univ_def]
  congr 1
  refine List.ext_getElem ?_ ?_
  · simp [hu, hv]
  · intro i h1 h2
    simp only [List.length_map, List.length_finRange] at h2
    have hi1 : i < u.length := hu ▸ h2
    have hi2 : i < v.length := hv ▸ h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2]

private lemma drop_append_take_getD {k : ℕ} (l : List ℤ) (hl : l.length = k)
    (t : ℕ) (ht : t < k) (x : Fin k) :
    (l.drop t ++ l.take t).getD x.val 0 = l.getD ((x.val + t) % k) 0 := by
  have hlen : (l.drop t ++ l.take t).length = k := by simp [hl]; omega
  have hxd : x.val < (l.drop t ++ l.take t).length := hlen ▸ x.isLt
  have hxm : (x.val + t) % k < l.length := hl ▸ Nat.mod_lt _ (by omega)
  rw [List.getD_eq_getElem _ _ hxd, List.getD_eq_getElem _ _ hxm]
  by_cases hlt : x.val < (l.drop t).length
  · rw [List.getElem_append_left hlt, List.getElem_drop]
    have hmod : (x.val + t) % k = t + x.val := by
      simp only [List.length_drop, hl] at hlt
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hmod]
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_take]
    simp only [List.length_drop, hl] at hlt ⊢
    have hmod : (x.val + t) % k = x.val - (k - t) := by
      have hsub : x.val + t = (x.val - (k - t)) + k := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod]

private lemma sum_zmod_eq_cyclicDot {k : ℕ} [NeZero k] (l : List ℤ) (hl : l.length = k)
    (t : ZMod k) :
    ∑ x : ZMod k, l.getD x.val 0 * l.getD (x + t).val 0 = cyclicDot l t.val := by
  have hkpos : 0 < k := NeZero.pos k
  have ht : t.val < k := ZMod.val_lt t
  have hlen2 : (l.drop t.val ++ l.take t.val).length = k := by simp [hl]; omega
  rw [cyclicDot, zipWith_mul_sum_eq_fin_sum l (l.drop t.val ++ l.take t.val) hl hlen2]
  refine (Fintype.sum_equiv (ZMod.finEquiv k).toEquiv _ _ fun x => ?_).symm
  have hval : ((ZMod.finEquiv k).toEquiv x).val = x.val := by
    cases k with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m => rfl
  rw [drop_append_take_getD l hl t.val ht x, hval, ZMod.val_add, hval]

private lemma list_all_pm_getD {k : ℕ} (l : List ℤ) (hl : l.length = k)
    (hpm : l.all (fun v => v == 1 || v == -1) = true) (x : ZMod k) [NeZero k] :
    l.getD x.val 0 = 1 ∨ l.getD x.val 0 = -1 := by
  have hx : x.val < l.length := hl ▸ ZMod.val_lt x
  rw [List.getD_eq_getElem _ _ hx]
  have hmem : l[x.val] ∈ l := List.getElem_mem hx
  have h := List.all_eq_true.mp hpm l[x.val] hmem
  simpa [Bool.or_eq_true, beq_iff_eq] using h

private lemma exists_gs_of_checkGSLists {k : ℕ} [NeZero k] (la lb lc ld : List ℤ)
    (hcheck : checkGSLists k la lb lc ld = true) :
    ∃ a b c d : ZMod k → ℤ,
      (∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
            (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)) ∧
      ∀ t : ZMod k, t ≠ 0 →
        ∑ x : ZMod k, (a x * a (x + t) + b x * b (x + t) +
          c x * c (x + t) + d x * d (x + t)) = 0 := by
  simp only [checkGSLists, Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hla, hlb⟩, hlc⟩, hld⟩, hpa⟩, hpb⟩, hpc⟩, hpd⟩, hcorr⟩ := hcheck
  refine ⟨fun x => la.getD x.val 0, fun x => lb.getD x.val 0,
    fun x => lc.getD x.val 0, fun x => ld.getD x.val 0, ?_, ?_⟩
  · intro x
    exact ⟨list_all_pm_getD la hla hpa x, list_all_pm_getD lb hlb hpb x,
      list_all_pm_getD lc hlc hpc x, list_all_pm_getD ld hld hpd x⟩
  · intro t ht
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_zmod_eq_cyclicDot la hla t, sum_zmod_eq_cyclicDot lb hlb t,
      sum_zmod_eq_cyclicDot lc hlc t, sum_zmod_eq_cyclicDot ld hld t]
    have ht_pos : 0 < t.val := by
      rcases Nat.eq_zero_or_pos t.val with h0 | hp
      · exfalso; exact ht ((ZMod.val_eq_zero t).mp h0)
      · exact hp
    have ht_lt : t.val < k := ZMod.val_lt t
    have hmem : t.val - 1 ∈ List.range (k - 1) := List.mem_range.mpr (by omega)
    have h0 := List.all_eq_true.mp hcorr (t.val - 1) hmem
    simp only [beq_iff_eq, show t.val - 1 + 1 = t.val by omega] at h0
    exact h0

private lemma exists_gs_23 :
    ∃ a b c d : ZMod 23 → ℤ,
      (∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
            (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)) ∧
      ∀ t : ZMod 23, t ≠ 0 →
        ∑ x : ZMod 23, (a x * a (x + t) + b x * b (x + t) +
          c x * c (x + t) + d x * d (x + t)) = 0 :=
  exists_gs_of_checkGSLists
    [1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1]
    [-1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1]
    [1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1]
    [1, 1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1]
    (by decide)

private lemma exists_gs_39 :
    ∃ a b c d : ZMod 39 → ℤ,
      (∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
            (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)) ∧
      ∀ t : ZMod 39, t ≠ 0 →
        ∑ x : ZMod 39, (a x * a (x + t) + b x * b (x + t) +
          c x * c (x + t) + d x * d (x + t)) = 0 :=
  exists_gs_of_checkGSLists
    [-1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1]
    [1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1]
    [1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1]
    [1, 1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1]
    (by decide)

private lemma exists_gs_43 :
    ∃ a b c d : ZMod 43 → ℤ,
      (∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
            (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)) ∧
      ∀ t : ZMod 43, t ≠ 0 →
        ∑ x : ZMod 43, (a x * a (x + t) + b x * b (x + t) +
          c x * c (x + t) + d x * d (x + t)) = 0 :=
  exists_gs_of_checkGSLists
    [-1, 1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1]
    [1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1]
    [-1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, -1]
    [-1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1]
    (by decide)

end GoethalsSeidel

-- ============================================================================
-- Section 6: Arithmetic Discharge of All k < 47 and Coprime Factorization
-- ============================================================================

private lemma isPrimePow_of_prime {p : ℕ} (hp : p.Prime) : IsPrimePow p :=
  hp.isPrimePow

private lemma odd_lt_47_cases {k : ℕ} (hk : Odd k) (hlt : k < 47) :
    IsPrimePow (4 * k - 1) ∨ IsPrimePow (2 * k - 1) ∨
      (IsPrimePow k ∧ k % 4 = 1) ∨ k = 23 ∨ k = 39 ∨ k = 43 := by
  obtain ⟨m, rfl⟩ := hk
  have hm : m < 23 := by omega
  interval_cases m
  · left; exact isPrimePow_of_prime (by norm_num)
  · left; exact isPrimePow_of_prime (by norm_num)
  · left; exact isPrimePow_of_prime (by norm_num)
  · left; exact (isPrimePow_nat_iff 27).mpr ⟨3, 3, by norm_num, by norm_num, by norm_num⟩
  · right; left; exact isPrimePow_of_prime (by norm_num)
  · left; exact isPrimePow_of_prime (by norm_num)
  · right; left; exact (isPrimePow_nat_iff 25).mpr ⟨5, 2, by norm_num, by norm_num, by norm_num⟩
  · left; exact isPrimePow_of_prime (by norm_num)
  · left; exact isPrimePow_of_prime (by norm_num)
  · right; left; exact isPrimePow_of_prime (by norm_num)
  · left; exact isPrimePow_of_prime (by norm_num)
  · right; right; right; left; rfl
  · right; left; exact (isPrimePow_nat_iff 49).mpr ⟨7, 2, by norm_num, by norm_num, by norm_num⟩
  · left; exact isPrimePow_of_prime (by norm_num)
  · right; right; left; exact ⟨isPrimePow_of_prime (by norm_num), by norm_num⟩
  · right; left; exact isPrimePow_of_prime (by norm_num)
  · left; exact isPrimePow_of_prime (by norm_num)
  · left; exact isPrimePow_of_prime (by norm_num)
  · right; left; exact isPrimePow_of_prime (by norm_num)
  · right; right; right; right; left; rfl
  · left; exact isPrimePow_of_prime (by norm_num)
  · right; right; right; right; right; rfl
  · left; exact isPrimePow_of_prime (by norm_num)

private lemma coprime_factor_of_odd_not_isPrimePow {k : ℕ} (hk3 : 3 ≤ k) (hodd : Odd k)
    (hnpp : ¬ IsPrimePow k) :
    ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ Nat.Coprime a b ∧ k = a * b := by
  have hk1 : k ≠ 1 := by omega
  have hk0 : k ≠ 0 := by omega
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk1
  have hpk : p ∣ k := Nat.minFac_dvd k
  let e := k.factorization p
  have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp hk0 hpk
  have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
  let b := k / p ^ e
  have hmul : k = p ^ e * b := (Nat.mul_div_cancel' hpe_dvd).symm
  have hnot_dvd : ¬ p ∣ b := by
    intro hpb
    have hpe1 : p ^ (e + 1) ∣ k := by
      rw [pow_succ, hmul]
      exact Nat.mul_dvd_mul_left (p ^ e) hpb
    have hle := (hp.pow_dvd_iff_le_factorization hk0).mp hpe1
    omega
  have hcop : Nat.Coprime (p ^ e) b := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left e
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    by_contra hlt
    have hp_eq2 : p = 2 := by omega
    rw [hp_eq2] at hpk
    obtain ⟨r, hr⟩ := hodd
    obtain ⟨s, hs⟩ := hpk
    omega
  have ha3 : 3 ≤ p ^ e := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he_pos
  have hb_ne0 : b ≠ 0 := by
    intro hb0; rw [hb0, mul_zero] at hmul; omega
  have hb_ne1 : b ≠ 1 := by
    intro hb1
    rw [hb1, mul_one] at hmul
    exact hnpp ((isPrimePow_nat_iff k).mpr ⟨p, e, hp, he_pos, hmul.symm⟩)
  have hb_odd : Odd b := by
    rcases Nat.even_or_odd b with hev | hbo
    · exfalso
      obtain ⟨s, hs⟩ := hev
      obtain ⟨r, hr⟩ := hodd
      have h2k : 2 ∣ k := by rw [hmul, hs]; exact ⟨p ^ e * s, by ring⟩
      obtain ⟨t, ht⟩ := h2k
      omega
    · exact hbo
  have hb3 : 3 ≤ b := by
    obtain ⟨s, hs⟩ := hb_odd
    omega
  exact ⟨p ^ e, b, ha3, hb3, hcop, hmul⟩

-- ============================================================================
-- Section 7: Hypotheses H1, H2, H3 and Main Reduction Theorem
-- ============================================================================

/-- Residual prime orders `k ≡ 3 (mod 4)` (`47 ≤ k`), outside Paley I/II, Twin Prime Power, and
Goethals-Seidel 4-circulant constructions, with strong induction on smaller multiples of 4. -/
def H1 : Prop :=
  ∀ (k : ℕ) [NeZero k], 47 ≤ k → k.Prime → k % 4 = 3 →
    ¬ IsPrimePow (4 * k - 1) →
    ¬ IsPrimePow (2 * k - 1) →
    ¬ (∃ q : ℕ, Odd q ∧ IsPrimePow q ∧ IsPrimePow (q + 2) ∧ 4 * k = (q + 1) ^ 2) →
    ¬ (∃ a b c d : ZMod k → ℤ,
        (∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
              (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)) ∧
        ∀ t : ZMod k, t ≠ 0 →
          ∑ x : ZMod k, (a x * a (x + t) + b x * b (x + t) +
            c x * c (x + t) + d x * d (x + t)) = 0) →
    (∀ j : ℕ, j < k → ∃ M, Hadamard.IsHadamard' (n := 4 * j) M) →
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M

/-- Residual proper prime-power orders `k = p^(2m+1) ≡ 3 (mod 4)` (`47 ≤ k`), outside Paley I/II,
Twin Prime Power, and Goethals-Seidel 4-circulant constructions, with strong induction. -/
def H2 : Prop :=
  ∀ (k : ℕ) [NeZero k], 47 ≤ k → IsPrimePow k → ¬ k.Prime → k % 4 = 3 →
    ¬ IsPrimePow (4 * k - 1) →
    ¬ IsPrimePow (2 * k - 1) →
    ¬ (∃ q : ℕ, Odd q ∧ IsPrimePow q ∧ IsPrimePow (q + 2) ∧ 4 * k = (q + 1) ^ 2) →
    ¬ (∃ a b c d : ZMod k → ℤ,
        (∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
              (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)) ∧
        ∀ t : ZMod k, t ≠ 0 →
          ∑ x : ZMod k, (a x * a (x + t) + b x * b (x + t) +
            c x * c (x + t) + d x * d (x + t)) = 0) →
    (∀ j : ℕ, j < k → ∃ M, Hadamard.IsHadamard' (n := 4 * j) M) →
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M

/-- Residual coprime-composite odd orders `k = a * b` (`47 ≤ k`, `¬ IsPrimePow k`, `3 ≤ a, 3 ≤ b`,
`Nat.Coprime a b`), outside Paley I/II, Twin Prime Power, and Goethals-Seidel 4-circulant
constructions, with strong induction. -/
def H3 : Prop :=
  ∀ (k : ℕ) [NeZero k], 47 ≤ k → Odd k → ¬ IsPrimePow k →
    (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ Nat.Coprime a b ∧ k = a * b) →
    ¬ IsPrimePow (4 * k - 1) →
    ¬ IsPrimePow (2 * k - 1) →
    ¬ (∃ q : ℕ, Odd q ∧ IsPrimePow q ∧ IsPrimePow (q + 2) ∧ 4 * k = (q + 1) ^ 2) →
    ¬ (∃ a b c d : ZMod k → ℤ,
        (∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
              (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)) ∧
        ∀ t : ZMod k, t ≠ 0 →
          ∑ x : ZMod k, (a x * a (x + t) + b x * b (x + t) +
            c x * c (x + t) + d x * d (x + t)) = 0) →
    (∀ j : ℕ, j < k → ∃ M, Hadamard.IsHadamard' (n := 4 * j) M) →
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M

theorem main : H1 → H2 → H3 → type_of% @Hadamard.HadamardConjecture := by
  intro h1 h2 h3 k
  suffices hall : ∀ m : ℕ, HadOrder (4 * m) from exists_isHadamard_of_hadOrder (hall k)
  intro m
  induction m using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using hadOrder_zero
      · have hmul := hadOrder_mul hadOrder_two (ih j (by omega))
        rwa [show 2 * (4 * j) = 4 * (2 * j) by ring] at hmul
    · set m := 2 * j + 1 with hm_def
      have hodd : Odd m := ⟨j, rfl⟩
      have hm_pos : 1 ≤ m := by omega
      let _ : NeZero m := ⟨by omega⟩
      by_cases hP1 : IsPrimePow (4 * m - 1)
      · have h := hadOrder_paleyI_primePow (4 * m - 1) hP1 (by omega)
        rwa [show 4 * m - 1 + 1 = 4 * m by omega] at h
      · by_cases hP2 : IsPrimePow (2 * m - 1)
        · have h := hadOrder_paleyII_primePow (2 * m - 1) hP2 (by omega)
          rwa [show 2 * (2 * m - 1 + 1) = 4 * m by omega] at h
        · by_cases hMiy : IsPrimePow m ∧ m % 4 = 1
          · have hsub := ih ((m - 1) / 4) (by omega)
            rw [show 4 * ((m - 1) / 4) = m - 1 by omega] at hsub
            exact hadOrder_miyamoto_primePow m hMiy.1 hMiy.2 hsub
          · by_cases hTwin : ∃ q : ℕ, Odd q ∧ IsPrimePow q ∧ IsPrimePow (q + 2) ∧ 4 * m = (q + 1) ^ 2
            · obtain ⟨q, hqo, hq1, hq2, hqeq⟩ := hTwin
              rw [hqeq]
              exact hadOrder_twin_primePow q hqo hq1 hq2
            · by_cases hGS : ∃ a b c d : ZMod m → ℤ,
                  (∀ x, (a x = 1 ∨ a x = -1) ∧ (b x = 1 ∨ b x = -1) ∧
                        (c x = 1 ∨ c x = -1) ∧ (d x = 1 ∨ d x = -1)) ∧
                  ∀ t : ZMod m, t ≠ 0 →
                    ∑ x : ZMod m, (a x * a (x + t) + b x * b (x + t) +
                      c x * c (x + t) + d x * d (x + t)) = 0
              · obtain ⟨a, b, c, d, hpm, hcorr⟩ := hGS
                exact hadOrder_goethals_seidel a b c d hpm hcorr
              · by_cases hlt : m < 47
                · rcases odd_lt_47_cases hodd hlt with h | h | h | hm23 | hm39 | hm43
                  · exact absurd h hP1
                  · exact absurd h hP2
                  · exact absurd h hMiy
                  · obtain ⟨a, b, c, d, hpm, hcorr⟩ := exists_gs_23
                    rw [hm23]; exact hadOrder_goethals_seidel a b c d hpm hcorr
                  · obtain ⟨a, b, c, d, hpm, hcorr⟩ := exists_gs_39
                    rw [hm39]; exact hadOrder_goethals_seidel a b c d hpm hcorr
                  · obtain ⟨a, b, c, d, hpm, hcorr⟩ := exists_gs_43
                    rw [hm43]; exact hadOrder_goethals_seidel a b c d hpm hcorr
                · have hge47 : 47 ≤ m := by omega
                  have hih' : ∀ i : ℕ, i < m → ∃ M, Hadamard.IsHadamard' (n := 4 * i) M :=
                    fun i hi => hadPrime_of_hadOrder (ih i hi)
                  by_cases hpp : IsPrimePow m
                  · have hm4 : m % 4 = 3 := by
                      have : m % 4 = 1 ∨ m % 4 = 3 := by omega
                      rcases this with hm1 | hm3
                      · exact absurd ⟨hpp, hm1⟩ hMiy
                      · exact hm3
                    by_cases hpr : m.Prime
                    · exact hadOrder_of_hadPrime (h1 m hge47 hpr hm4 hP1 hP2 hTwin hGS hih')
                    · exact hadOrder_of_hadPrime (h2 m hge47 hpp hpr hm4 hP1 hP2 hTwin hGS hih')
                  · have hfac := coprime_factor_of_odd_not_isPrimePow (by omega) hodd hpp
                    exact hadOrder_of_hadPrime (h3 m hge47 hodd hpp hfac hP1 hP2 hTwin hGS hih')

end OMA.R_Hadamard_HadamardConjecture_R4
