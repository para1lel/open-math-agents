import OMAReductions.R_oeis_a281292_R1

-- Step oeis-a281292.R1.H1: hypothesis H1 of reduction oeis-a281292.R1
-- Credit: @para1lel
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 500 → ∃ x y : ℤ, (n : ℤ) = |x| + |y| ∧ InA281292 (x ^ 2 + y ^ 2).toNat

namespace NormCheck

open OMA.S_oeis_a281292

-- Entry n - 1 supplies the smaller coordinate. All its properties are checked below.
private def roots : List ℕ :=
  [0, 1, 1, 1, 1, 1, 1, 3, 2, 1, 1, 1, 3, 5, 1, 1, 1, 5, 2, 1, 1, 5, 3, 5, 1,
    1, 1, 3, 2, 1, 5, 7, 4, 5, 2, 1, 1, 3, 2, 1, 1, 11, 3, 5, 4, 1, 2, 5, 2, 1,
    5, 1, 4, 5, 1, 3, 1, 13, 2, 1, 3, 1, 5, 5, 3, 1, 1, 5, 2, 1, 6, 1, 3, 5, 1,
    13, 5, 5, 4, 1, 5, 7, 4, 17, 1, 1, 2, 3, 2, 7, 1, 5, 4, 17, 1, 1, 2, 3, 2, 7,
    3, 1, 3, 7, 2, 3, 5, 13, 7, 13, 1, 5, 3, 5, 3, 3, 1, 5, 2, 17, 1, 1, 4, 7, 1,
    5, 1, 3, 4, 3, 1, 1, 4, 7, 1, 3, 2, 29, 2, 1, 5, 1, 3, 17, 3, 1, 1, 19, 2, 11,
    1, 15, 5, 5, 4, 23, 1, 5, 5, 1, 1, 7, 3, 5, 2, 1, 10, 5, 2, 1, 1, 1, 3, 5, 6,
    1, 1, 9, 2, 11, 1, 1, 4, 5, 1, 11, 5, 3, 10, 3, 3, 5, 3, 7, 2, 1, 10, 5, 7, 1,
    8, 1, 3, 5, 1, 1, 1, 3, 2, 1, 1, 11, 8, 15, 3, 5, 2, 3, 2, 1, 3, 1, 3, 5, 1,
    11, 7, 5, 7, 7, 1, 1, 4, 17, 2, 5, 1, 3, 9, 13, 1, 5, 13, 5, 2, 1, 2, 5, 4, 3,
    1, 5, 4, 5, 2, 3, 1, 13, 9, 3, 1, 1, 8, 7, 1, 3, 2, 3, 2, 11, 1, 1, 5, 9, 8,
    1, 2, 5, 2, 1, 1, 5, 8, 5, 1, 15, 5, 13, 2, 1, 8, 7, 4, 19, 2, 3, 10, 3, 4, 1,
    1, 25, 4, 7, 2, 11, 1, 9, 2, 1, 3, 5, 5, 7, 1, 1, 5, 23, 2, 7, 5, 1, 3, 5, 6,
    1, 1, 3, 9, 1, 8, 7, 5, 5, 3, 1, 6, 5, 4, 7, 1, 17, 5, 7, 16, 1, 5, 13, 2, 1,
    1, 5, 3, 5, 4, 5, 16, 15, 2, 11, 3, 5, 5, 5, 4, 5, 10, 3, 4, 3, 3, 1, 4, 7, 2,
    1, 2, 13, 5, 1, 13, 11, 3, 7, 1, 11, 1, 9, 5, 7, 5, 1, 4, 15, 4, 23, 1, 3, 4, 1,
    1, 17, 3, 5, 2, 1, 1, 23, 2, 1, 8, 5, 3, 5, 3, 1, 5, 3, 10, 11, 1, 7, 5, 5, 2,
    1, 2, 5, 2, 9, 1, 11, 4, 5, 11, 1, 1, 13, 12, 9, 1, 1, 4, 17, 1, 1, 5, 3, 2, 1,
    3, 1, 14, 7, 2, 23, 2, 25, 4, 1, 6, 1, 5, 9, 1, 5, 1, 5, 9, 3, 1, 1, 4, 25, 1,
    3, 2, 29, 2, 19, 5, 5, 5, 19, 2, 5, 7, 3, 2, 3, 1, 11, 3, 15, 8, 11, 1, 19, 12, 13]

-- Above the circle decrease the second coordinate. On or below it advance
-- the first coordinate, requiring any hit to have the chosen first coordinate.
private def scan (d x : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, i, j =>
    if j < i then true
    else if d < i*i+j*j then scan d x fuel i (j-1)
    else (i == x || i*i+j*j != d) && scan d x fuel (i+1) j

private lemma unique {d x a b fuel i j : ℕ} (h : scan d x fuel i j)
    (lo : i ≤ a) (hi : b ≤ j) (hab : a ≤ b) (he : a*a+b*b = d) : a = x := by
  induction fuel generalizing i j with
  | zero => simp [scan] at h
  | succ fuel ih =>
    rw [scan] at h
    split at h
    · omega
    split at h
    · apply ih h lo
      have hb : b < j := by
        by_contra! hbj
        have hsq := Nat.mul_self_le_mul_self lo
        have hsq' := Nat.mul_self_le_mul_self hbj
        omega
      omega
    · rw [Bool.and_eq_true] at h
      obtain ⟨ok, next⟩ := h
      rcases lo.eq_or_lt with rfl | hlt
      · have sq := Nat.mul_self_le_mul_self hi
        have hit : i*i+j*j = d := by omega
        simpa [hit] using ok
      · exact ih next hlt hi

private def test (n x : ℕ) : Bool :=
  let y := n - x
  let d := x*x + y*y
  x ≤ y && 0 < d && ((List.range (n+1)).all fun a => a < 2 || d % (a*a) != 0) &&
    scan d x (2*n+2) 0 n

private lemma valid {n x : ℕ} (h : test n x) (hn : 0 < n) :
    ∃ x y : ℤ, (n : ℤ) = |x| + |y| ∧ InA281292 (x^2 + y^2).toNat := by
  let y := n - x
  let d := x*x + y*y
  have h' : x ≤ y ∧ 0 < d ∧
      (∀ a ∈ List.range (n+1), (decide (a < 2) || d % (a*a) != 0) = true) ∧
      scan d x (2*n+2) 0 n := by
    simpa only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] using h
  obtain ⟨hxy, hd, rows, checked⟩ := h'
  have sum : x + y = n := by unfold y at *; omega
  have size : d ≤ n*n := by rw [← sum]; dsimp [d]; nlinarith
  have bound {a : ℕ} (ha : a*a ≤ d) : a ∈ List.range (n+1) := by
    rw [List.mem_range]; nlinarith
  have sq : Squarefree d := by
    intro a dvd
    have ha := Nat.le_of_dvd hd dvd
    have ok := rows a (bound ha)
    have pos : a ≠ 0 := by rintro rfl; simp_all
    have m := Nat.mod_eq_zero_of_dvd dvd
    simp [m] at ok
    rw [Nat.isUnit_iff]
    omega
  refine ⟨x, y, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity : 0 ≤ (x : ℤ)), abs_of_nonneg (by positivity : 0 ≤ (y : ℤ))]
    exact_mod_cast sum.symm
  have cast : ((x : ℤ)^2 + (y : ℤ)^2).toNat = d := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, ← Int.natCast_add, Int.toNat_natCast]
    simp [d, pow_two]
  rw [cast]
  refine ⟨sq, (x,y), ⟨hxy, by simp [d, pow_two]⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨hab, he⟩
  change a ≤ b at hab
  change a^2+b^2 = d at he
  simp only [pow_two] at he
  have hb : b ≤ n := by nlinarith
  have hax := unique checked (Nat.zero_le _) hb hab he
  have hby : b = y := by
    apply Nat.mul_self_inj.mp
    rw [hax] at he
    unfold d at he
    omega
  exact Prod.ext hax hby

private def block (start : ℕ) := (List.range 25).all fun i =>
  test (start + i + 1) (roots.getD (start + i) 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private lemma checked : ∀ i : Fin 20, block (25 * i.val) := by
  intro i
  fin_cases i <;> decide +kernel

end NormCheck

open NormCheck

theorem OMA.solution : OMA.R_oeis_a281292_R1.H1 := by
  intro n hn hmax
  have part := checked ⟨(n-1)/25, by omega⟩
  unfold block at part
  have h := List.all_eq_true.mp part ((n-1)%25) (List.mem_range.mpr (by omega))
  change test (25 * ((n-1)/25) + ((n-1)%25) + 1) _ = true at h
  rw [show 25 * ((n-1)/25) + ((n-1)%25) + 1 = n by omega] at h
  exact valid h hn
