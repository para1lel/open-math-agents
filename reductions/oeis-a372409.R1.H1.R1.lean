import OMAReductions.R_oeis_a372409_R1

-- Reduction oeis-a372409.R1.H1.R1 of step oeis-a372409.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a372409_R1_H1_R1

open OMA.S_oeis_a372409

/-- Complementary principal minors, with a right inverse over the integers. -/
private theorem complementary {r s : ℕ} (M W : Matrix (Fin (r+s)) (Fin (r+s)) ℤ)
    (hw : M * W = 1) :
    (M.submatrix (Fin.castAdd s) (Fin.castAdd s)).det =
      M.det * (W.submatrix (Fin.natAdd r) (Fin.natAdd r)).det := by
  let e : Fin r ⊕ Fin s ≃ Fin (r+s) := finSumFinEquiv
  let A := M.submatrix e e
  let B := W.submatrix e e
  have hab : A * B = 1 := by
    change M.submatrix e e * W.submatrix e e = _
    rw [Matrix.submatrix_mul_equiv, hw, Matrix.submatrix_one_equiv]
  let T := Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) B.toBlocks₁₂ 0 B.toBlocks₂₂
  have ht : A * T = Matrix.fromBlocks A.toBlocks₁₁ 0 A.toBlocks₂₁ (1 : Matrix (Fin s) (Fin s) ℤ) := by
    ext i j
    cases j with
    | inl j =>
      have eqcol (k) : T k (Sum.inl j) = (1 : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℤ) k (Sum.inl j) := by
        cases k <;> simp [T,Matrix.one_apply]
      rw [Matrix.mul_apply]
      simp_rw [eqcol]
      change (A * (1 : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℤ)) i (Sum.inl j) = _
      rw [Matrix.mul_one]
      cases i <;> rfl
    | inr j =>
      have eqcol (k) : T k (Sum.inr j) = B k (Sum.inr j) := by cases k <;> rfl
      rw [Matrix.mul_apply]
      simp_rw [eqcol]
      change (A * B) i (Sum.inr j) = _
      rw [hab]
      cases i <;> simp [Matrix.one_apply]
  have hd := congrArg Matrix.det ht
  rw [Matrix.det_mul,show T.det = B.toBlocks₂₂.det by simp [T,Matrix.det_fromBlocks_zero₂₁],
    Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one] at hd
  change (M.submatrix e e).det * _ = _ at hd
  rw [Matrix.det_submatrix_equiv_self] at hd
  exact hd.symm

private theorem class_pos {p : ℕ} (hp : p % 4 = 3) : 0 < h p := by
  apply Finset.card_pos.mpr
  let k := p / 4
  have he : p = 4*k+3 := by dsimp [k]; omega
  refine ⟨(1,1,(k : ℤ)+1),?_⟩
  rw [he]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, one_pow, abs_one]
  push_cast
  have hk : (0:ℤ) ≤ k := Int.natCast_nonneg _
  constructor <;> repeat' apply And.intro <;> first | omega | simp <;> omega

/-- The full first-row-replaced determinant (Wang and Wu, Theorem 1.1). -/
def H1 : Prop := ∀ r : ℕ, let n := r+2; let p := 2*n+1; p.Prime →
  (Matrix.of fun i j : Fin (r+3) => if i.val = 0 then (1 : ℤ) else jacobiSym ((i:ℤ)-(j:ℤ)) p).det =
    if p%4=1 then (-1:ℤ)^((p-1)/4) else (-1:ℤ)^((h p-1)/2)

/-- A class-number-free two-by-two corner of the inverse of the full matrix. -/
def H2 : Prop := ∀ r : ℕ, let n := r+2; let p := 2*n+1; p.Prime →
  let M := Matrix.of fun i j : Fin (r+3) => if i.val = 0 then (1 : ℤ) else jacobiSym ((i:ℤ)-(j:ℤ)) p
  (M⁻¹.submatrix (Fin.natAdd (r+1)) (Fin.natAdd (r+1)) : Matrix (Fin 2) (Fin 2) ℤ).det = -(((p-2)/3 : ℕ):ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a372409_R1.H1 := by
  intro hs hc n hn hp
  obtain ⟨r,rfl⟩ : ∃ r, n = r+2 := ⟨n-2,by omega⟩
  let p := 2*(r+2)+1
  let M := Matrix.of fun i j : Fin (r+3) => if i.val=0 then (1:ℤ) else jacobiSym ((i:ℤ)-(j:ℤ)) p
  have hs' : M.det = if p%4=1 then (-1:ℤ)^((p-1)/4) else (-1:ℤ)^((h p-1)/2) := hs r hp
  have hu : IsUnit M.det := by rw [hs']; split <;> exact (isUnit_one.neg).pow _
  have he := complementary (r:=r+1) (s:=2) M M⁻¹ (Matrix.mul_nonsing_inv M hu)
  change a (r+2) = M.det * _ at he
  rw [hc r hp, hs'] at he
  change a (r+2) = (((p-2)/3:ℕ):ℤ) * (if p%4=1 then (-1:ℤ)^((p+3)/4) else (-1:ℤ)^((h p+1)/2))
  change a (r+2) = (if p%4=1 then (-1:ℤ)^((p-1)/4) else (-1:ℤ)^((h p-1)/2)) * -(((p-2)/3:ℕ):ℤ) at he
  rw [he]
  by_cases h1 : p%4=1
  · simp only [if_pos h1]
    rw [show (p+3)/4 = (p-1)/4+1 by omega,pow_succ]
    ring
  · have h3 : p%4=3 := by dsimp [p] at *; omega
    have hpos := class_pos h3
    simp only [if_neg h1]
    rw [show (h p+1)/2 = (h p-1)/2+1 by omega,pow_succ]
    ring

end OMA.R_oeis_a372409_R1_H1_R1
