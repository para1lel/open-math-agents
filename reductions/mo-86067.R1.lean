import OMAStatements.S_mo_86067

-- Reduction mo-86067.R1 of Bound on coefficients in Young tableuax
-- Credit: @para1lel
-- Proves unconditionally:
--   1. Exact column-stabilizer formulation of polytabloidCoefficient, values in {-1, 0, 1},
--      column-permutation sign equivariance, and column-sorting reduction.
--   2. Row-weighted rearrangement potential unitriangularity and uniqueness of standard
--      polytabloid expansions.
--   3. Full integral Specht straightening theorem (existence of integral standard expansion
--      via the Garnir sum-zero identity and column-weighted potential induction).
--   4. Complete unconditional |c S| <= 1 bound for all hook shapes (rowLen 1 <= 1, covering
--      all 1-row, 1-column, hook, and n <= 3 cases).
-- Splits remaining non-hook column-strict tableaux orthogonally into:
--   H1: two-row shapes (colLen 0 = 2, n >= 4)
--   H2: two-column shapes with at least 3 rows (rowLen 0 = 2, colLen 0 >= 3, n >= 5)
--   H3: interior shapes with at least 3 rows and 3 columns (n >= 6)

namespace OMA.R_mo_86067_R1

open scoped BigOperators
open OMA.S_mo_86067

/- ### Part 1: Column-preserving cell permutations and polytabloid algebra -/

/-- The subgroup of permutations of the cells of `shape` preserving each column index. -/
private def ColPerm (shape : YoungDiagram) : Subgroup (Equiv.Perm shape.cells) where
  carrier := {κ | ∀ x : shape.cells, (κ x).val.2 = x.val.2}
  mul_mem' := by
    intro a b ha hb x
    exact (ha (b x)).trans (hb x)
  one_mem' := by
    intro x
    rfl
  inv_mem' := by
    intro a ha x
    have h := ha (a⁻¹ x)
    simpa using h.symm

/-- A filling is column-strict when entries strictly increase down every column. -/
private def IsColStrict {shape : YoungDiagram} {n : ℕ} (T : Tableau shape n) : Prop :=
  ∀ a b : shape.cells, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b

/-- A filling is row-strict when entries strictly increase across every row. -/
private def IsRowStrict {shape : YoungDiagram} {n : ℕ} (T : Tableau shape n) : Prop :=
  ∀ a b : shape.cells, a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a < T b

private lemma isStandard_iff_row_col {shape : YoungDiagram} {n : ℕ} (T : Tableau shape n) :
    IsStandard T ↔ IsRowStrict T ∧ IsColStrict T :=
  Iff.rfl

/-- Cell-level rewriting of `polytabloidCoefficient`: sum over `ColPerm shape` of signed
indicators that each cell `y` lands in the row of `T y` in `U`. -/
private theorem polytabloidCoefficient_eq_sum_colPerm {shape : YoungDiagram} {n : ℕ}
    (T U : Tableau shape n) :
    polytabloidCoefficient T U =
      by
        classical
        exact ∑ κ : ColPerm shape,
          if (∀ y : shape.cells, (κ.val y).val.1 = (U.symm (T y)).val.1)
          then (Equiv.Perm.sign κ.val : ℤ) else 0 := by
  classical
  unfold polytabloidCoefficient
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm shape.cells :=
    (Equiv.permCongr T.symm).trans (Equiv.inv (Equiv.Perm shape.cells))
  have he_apply : ∀ (σ : Equiv.Perm (Fin n)) (y : shape.cells),
      e σ y = T.symm (σ.symm (T y)) := by
    intro σ y
    rfl
  have he_sign : ∀ σ : Equiv.Perm (Fin n), Equiv.Perm.sign (e σ) = Equiv.Perm.sign σ := by
    intro σ
    change Equiv.Perm.sign ((Equiv.permCongr T.symm σ)⁻¹) = Equiv.Perm.sign σ
    rw [map_inv, Equiv.Perm.sign_permCongr]
    exact Int.units_inv_eq_self _
  have he_col : ∀ σ : Equiv.Perm (Fin n),
      (∀ a : Fin n, (T.symm (σ a)).val.2 = (T.symm a).val.2) ↔ e σ ∈ ColPerm shape := by
    intro σ
    constructor
    · intro h y
      have h1 := h (σ.symm (T y))
      simp only [Equiv.apply_symm_apply] at h1
      simpa [he_apply] using h1.symm
    · intro h a
      have h1 := h (T.symm (σ a))
      rw [he_apply] at h1
      simpa using h1.symm
  have he_tab : ∀ σ : Equiv.Perm (Fin n),
      SameTabloid (T.trans σ) U ↔ ∀ y : shape.cells, (e σ y).val.1 = (U.symm (T y)).val.1 := by
    intro σ
    constructor
    · intro h y
      have h1 := h (T y)
      simpa [he_apply] using h1
    · intro h a
      have h1 := h (T.symm a)
      simpa [he_apply] using h1
  calc
    (∑ σ : Equiv.Perm (Fin n),
        if (∀ a : Fin n, (T.symm (σ a)).val.2 = (T.symm a).val.2) ∧ SameTabloid (T.trans σ) U
        then (Equiv.Perm.sign σ : ℤ) else 0)
      = ∑ σ : Equiv.Perm (Fin n),
          if e σ ∈ ColPerm shape ∧ ∀ y : shape.cells, (e σ y).val.1 = (U.symm (T y)).val.1
          then (Equiv.Perm.sign (e σ) : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            simp only [he_col σ, he_tab σ, he_sign σ]
    _ = ∑ κ : Equiv.Perm shape.cells,
          if κ ∈ ColPerm shape ∧ ∀ y : shape.cells, (κ y).val.1 = (U.symm (T y)).val.1
          then (Equiv.Perm.sign κ : ℤ) else 0 := by
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ κ : ColPerm shape,
          if ∀ y : shape.cells, (κ.val y).val.1 = (U.symm (T y)).val.1
          then (Equiv.Perm.sign κ.val : ℤ) else 0 := by
            symm
            rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ ColPerm shape))
              (fun κ => by simp)
              (fun κ => if ∀ y : shape.cells, (κ y).val.1 = (U.symm (T y)).val.1
                then (Equiv.Perm.sign κ : ℤ) else 0)]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun κ _ => ?_
            by_cases hκ : κ ∈ ColPerm shape
            · simp only [hκ, true_and, ↓reduceIte]
            · simp only [hκ, false_and, ↓reduceIte]

/-- Cell-level rewriting after precomposing `T` by any cell permutation `π`. -/
private lemma polytabloidCoefficient_precomp {shape : YoungDiagram} {n : ℕ}
    (T U : Tableau shape n) (π : Equiv.Perm shape.cells) :
    polytabloidCoefficient (π.symm.trans T) U =
      by
        classical
        exact ∑ κ : ColPerm shape,
          if (∀ y : shape.cells, ((κ.val * π) y).val.1 = (U.symm (T y)).val.1)
          then (Equiv.Perm.sign κ.val : ℤ) else 0 := by
  classical
  rw [polytabloidCoefficient_eq_sum_colPerm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hiff :
      (∀ x : shape.cells, (κ.val x).val.1 = (U.symm ((π.symm.trans T) x)).val.1) ↔
        ∀ y : shape.cells, ((κ.val * π) y).val.1 = (U.symm (T y)).val.1 := by
    constructor
    · intro h y
      have h1 := h (π y)
      simpa [Equiv.Perm.mul_apply] using h1
    · intro h x
      have h1 := h (π.symm x)
      simpa [Equiv.Perm.mul_apply] using h1
  simp only [hiff]

/-- At most one column permutation maps every cell of `T` into its row in `U`. -/
private lemma colPerm_unique_of_row_eq {shape : YoungDiagram} {n : ℕ}
    (T U : Tableau shape n) {κ₁ κ₂ : ColPerm shape}
    (h₁ : ∀ y : shape.cells, (κ₁.val y).val.1 = (U.symm (T y)).val.1)
    (h₂ : ∀ y : shape.cells, (κ₂.val y).val.1 = (U.symm (T y)).val.1) :
    κ₁ = κ₂ := by
  ext y
  · exact (h₁ y).trans (h₂ y).symm
  · exact (κ₁.prop y).trans (κ₂.prop y).symm

/-- Every polytabloid coefficient has absolute value at most `1`. -/
theorem polytabloidCoefficient_abs_le_one {shape : YoungDiagram} {n : ℕ}
    (T U : Tableau shape n) :
    |polytabloidCoefficient T U| ≤ 1 := by
  classical
  rw [polytabloidCoefficient_eq_sum_colPerm]
  by_cases hex : ∃ κ : ColPerm shape, ∀ y : shape.cells, (κ.val y).val.1 = (U.symm (T y)).val.1
  · obtain ⟨κ₀, hκ₀⟩ := hex
    rw [Finset.sum_eq_single κ₀]
    · rw [if_pos hκ₀]
      rcases Int.units_eq_one_or (Equiv.Perm.sign κ₀.val) with h | h <;> simp [h]
    · intro κ _ hne
      have hnot : ¬ ∀ y : shape.cells, (κ.val y).val.1 = (U.symm (T y)).val.1 := by
        intro hκ
        exact hne (colPerm_unique_of_row_eq T U hκ hκ₀)
      rw [if_neg hnot]
    · intro hmem
      exact absurd (Finset.mem_univ κ₀) hmem
  · push Not at hex
    have hzero :
        (∑ κ : ColPerm shape,
          if (∀ y : shape.cells, (κ.val y).val.1 = (U.symm (T y)).val.1)
          then (Equiv.Perm.sign κ.val : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun κ _ => ?_
      obtain ⟨y, hy⟩ := hex κ
      have hnot : ¬ ∀ y : shape.cells, (κ.val y).val.1 = (U.symm (T y)).val.1 := fun h => hy (h y)
      rw [if_neg hnot]
    rw [hzero]
    norm_num

/-- Diagonal coefficient: the tabloid of `T` appears in `e_T` with coefficient `1`. -/
theorem polytabloidCoefficient_self {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) :
    polytabloidCoefficient T T = 1 := by
  classical
  rw [polytabloidCoefficient_eq_sum_colPerm]
  rw [Finset.sum_eq_single (1 : ColPerm shape)]
  · simp
  · intro κ _ hne
    have hnot : ¬ ∀ y : shape.cells, (κ.val y).val.1 = (T.symm (T y)).val.1 := by
      intro hκ
      exact hne (colPerm_unique_of_row_eq T T hκ (fun y => by simp))
    rw [if_neg hnot]
  · intro hmem
    exact absurd (Finset.mem_univ (1 : ColPerm shape)) hmem

/-- Precomposing by a column permutation multiplies the polytabloid by its sign. -/
private theorem polytabloidCoefficient_colPerm {shape : YoungDiagram} {n : ℕ}
    (T U : Tableau shape n) (π : ColPerm shape) :
    polytabloidCoefficient (π.val.symm.trans T) U =
      (Equiv.Perm.sign π.val : ℤ) * polytabloidCoefficient T U := by
  classical
  rw [polytabloidCoefficient_precomp, polytabloidCoefficient_eq_sum_colPerm, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun κ => ?_
  change (if ∀ y : shape.cells, ((κ.val * π.val) y).val.1 = (U.symm (T y)).val.1
      then (Equiv.Perm.sign κ.val : ℤ) else 0) =
    (Equiv.Perm.sign π.val : ℤ) *
      (if ∀ y : shape.cells, ((κ * π).val y).val.1 = (U.symm (T y)).val.1
      then (Equiv.Perm.sign (κ * π).val : ℤ) else 0)
  have hsign : (Equiv.Perm.sign κ.val : ℤ) =
      (Equiv.Perm.sign π.val : ℤ) * (Equiv.Perm.sign (κ * π).val : ℤ) := by
    have h1 : Equiv.Perm.sign (κ * π).val = Equiv.Perm.sign κ.val * Equiv.Perm.sign π.val :=
      map_mul Equiv.Perm.sign κ.val π.val
    have h2 : (Equiv.Perm.sign π.val : ℤ) * (Equiv.Perm.sign π.val : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π.val) with h | h <;> simp [h]
    rw [h1, Units.val_mul]
    calc
      (Equiv.Perm.sign κ.val : ℤ)
        = (Equiv.Perm.sign κ.val : ℤ) * ((Equiv.Perm.sign π.val : ℤ) * (Equiv.Perm.sign π.val : ℤ)) := by
            rw [h2, mul_one]
      _ = (Equiv.Perm.sign π.val : ℤ) * ((Equiv.Perm.sign κ.val : ℤ) * (Equiv.Perm.sign π.val : ℤ)) := by
            ring
  by_cases h : ∀ y : shape.cells, ((κ * π).val y).val.1 = (U.symm (T y)).val.1
  · simp only [Subgroup.coe_mul] at h ⊢
    rw [if_pos h, if_pos h]
    simpa [Subgroup.coe_mul] using hsign
  · simp only [Subgroup.coe_mul] at h ⊢
    rw [if_neg h, if_neg h, mul_zero]

/-- A nonzero polytabloid coefficient gives a column permutation matching the rows of `U`. -/
private lemma exists_colPerm_of_polytabloidCoefficient_ne_zero {shape : YoungDiagram} {n : ℕ}
    {T U : Tableau shape n} (h : polytabloidCoefficient T U ≠ 0) :
    ∃ κ : ColPerm shape, ∀ y : shape.cells, (κ.val y).val.1 = (U.symm (T y)).val.1 := by
  classical
  rw [polytabloidCoefficient_eq_sum_colPerm] at h
  by_contra hno
  push Not at hno
  apply h
  refine Finset.sum_eq_zero fun κ _ => ?_
  obtain ⟨y, hy⟩ := hno κ
  have hnot : ¬ ∀ y : shape.cells, (κ.val y).val.1 = (U.symm (T y)).val.1 := fun hf => hy (hf y)
  rw [if_neg hnot]

/- ### Part 2: Row-weighted rearrangement potential, column sorting, and unitriangularity -/

/-- Row-weighted potential `Φ(T) = ∑ x, T(x) * row(x)`. Maximized uniquely within each
column-orbit by the column-strict representative. -/
private def rowPotential {shape : YoungDiagram} {n : ℕ} (T : Tableau shape n) : ℕ :=
  ∑ x : shape.cells, (T x : ℕ) * x.val.1

/-- `rowPotential` depends only on the row tabloid of `T`. -/
private lemma rowPotential_eq_sum_fin {shape : YoungDiagram} {n : ℕ} (T : Tableau shape n) :
    rowPotential T = ∑ a : Fin n, (a : ℕ) * (T.symm a).val.1 := by
  unfold rowPotential
  refine Fintype.sum_equiv T _ _ fun x => ?_
  simp

private lemma rowPotential_of_sameTabloid {shape : YoungDiagram} {n : ℕ}
    {T U : Tableau shape n} (h : SameTabloid T U) :
    rowPotential T = rowPotential U := by
  rw [rowPotential_eq_sum_fin, rowPotential_eq_sum_fin]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h a]

private lemma rowPotential_swap_gt {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) {a b : shape.cells}
    (hrow : a.val.1 < b.val.1) (hval : T b < T a) :
    rowPotential T < rowPotential ((Equiv.swap a b).symm.trans T) := by
  have hab : a ≠ b := fun h => by subst h; omega
  have hsymm : (Equiv.swap a b).symm = Equiv.swap a b := Equiv.symm_swap a b
  rw [hsymm]
  unfold rowPotential
  have hdecomp : ∀ f : shape.cells → ℕ,
      ∑ x : shape.cells, f x =
        f a + f b + ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
    intro f
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ a)]
    rw [← Finset.add_sum_erase _ f hb]
    ring
  rw [hdecomp (fun x => (T x : ℕ) * x.val.1),
      hdecomp (fun x => (((Equiv.swap a b).trans T) x : ℕ) * x.val.1)]
  have hrest :
      ∑ x ∈ (Finset.univ.erase a).erase b, (T x : ℕ) * x.val.1 =
        ∑ x ∈ (Finset.univ.erase a).erase b, (((Equiv.swap a b).trans T) x : ℕ) * x.val.1 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  rw [← hrest]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hlt : (T b : ℕ) < (T a : ℕ) := hval
  have hprod : (T a : ℕ) * a.val.1 + (T b : ℕ) * b.val.1 <
      (T b : ℕ) * a.val.1 + (T a : ℕ) * b.val.1 := by
    have hmul : 0 < ((T a : ℕ) - (T b : ℕ)) * (b.val.1 - a.val.1) :=
      Nat.mul_pos (Nat.sub_pos_of_lt hlt) (Nat.sub_pos_of_lt hrow)
    zify [Nat.le_of_lt hlt, Nat.le_of_lt hrow] at hmul ⊢
    linarith
  omega

/-- Every tableau can be column-sorted via a permutation in `ColPerm shape`. -/
private theorem exists_colStrict_perm {shape : YoungDiagram} {n : ℕ} (T : Tableau shape n) :
    ∃ κ : ColPerm shape, IsColStrict (κ.val.symm.trans T) := by
  classical
  have hne : (Finset.univ : Finset (ColPerm shape)).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨κ₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun κ : ColPerm shape => rowPotential (κ.val.symm.trans T)) hne
  refine ⟨κ₀, fun a b hcol hrow => ?_⟩
  by_contra hle
  push Not at hle
  have hab : a ≠ b := fun h => by subst h; omega
  have hval : (κ₀.val.symm.trans T) b < (κ₀.val.symm.trans T) a :=
    lt_of_le_of_ne hle (fun heq => hab ((κ₀.val.symm.trans T).injective heq).symm)
  let τ : ColPerm shape := ⟨Equiv.swap a b, fun x => by
    by_cases hxa : x = a
    · subst hxa; simp [hcol]
    · by_cases hxb : x = b
      · subst hxb; simp [hcol]
      · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]⟩
  have hgt := rowPotential_swap_gt (κ₀.val.symm.trans T) hrow hval
  have hle_max := hmax (τ * κ₀) (Finset.mem_univ _)
  have heq_tab : ((τ * κ₀).val.symm.trans T) = (τ.val.symm.trans (κ₀.val.symm.trans T)) := by
    ext x
    rfl
  rw [heq_tab] at hle_max
  exact absurd hle_max (not_le.mpr hgt)

/-- Two column-strict tableaux in the same column-orbit must coincide. -/
private lemma colPerm_eq_one_of_isColStrict {shape : YoungDiagram} {n : ℕ}
    {T : Tableau shape n} (hT : IsColStrict T) {κ : ColPerm shape}
    (hκT : IsColStrict (κ.val.symm.trans T)) : κ = 1 := by
  by_contra hne
  have hex : ∃ r : ℕ, ∃ x : shape.cells, x.val.1 = r ∧ κ.val x ≠ x := by
    have hnot : ¬ ∀ x : shape.cells, κ.val x = x := by
      intro hall
      exact hne (Subtype.ext (Equiv.ext hall))
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    exact ⟨x.val.1, x, rfl, hx⟩
  classical
  let r₀ := Nat.find hex
  obtain ⟨x, hxr, hkx⟩ := Nat.find_spec hex
  have hmin : ∀ y : shape.cells, y.val.1 < r₀ → κ.val y = y := by
    intro y hy
    by_contra hyne
    exact Nat.find_min hex hy ⟨y, rfl, hyne⟩
  have hkx_gt : x.val.1 < (κ.val x).val.1 := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hfix := hmin (κ.val x) (by omega)
      exact hkx (κ.val.injective hfix)
    · apply hkx
      apply Subtype.ext
      exact Prod.ext heq (κ.prop x)
  have hksx_ne : κ.val.symm x ≠ x := fun h => hkx (by simpa using congrArg κ.val h.symm)
  have hksx_gt : x.val.1 < (κ.val.symm x).val.1 := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hfix := hmin (κ.val.symm x) (by omega)
      simp at hfix
      exact hksx_ne hfix.symm
    · apply hksx_ne
      apply Subtype.ext
      exact Prod.ext heq ((κ⁻¹).prop x)
  have h1 : T x < T (κ.val.symm x) := hT x (κ.val.symm x) ((κ⁻¹).prop x).symm hksx_gt
  have h2 : (κ.val.symm.trans T) x < (κ.val.symm.trans T) (κ.val x) :=
    hκT x (κ.val x) (κ.prop x).symm hkx_gt
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h2
  exact lt_asymm h1 h2

/-- Rearrangement inequality on columns: for column-strict `T`, `rowPotential` is strictly
maximized over the column-orbit at `κ = 1`. -/
private lemma rowPotential_le_of_isColStrict {shape : YoungDiagram} {n : ℕ}
    {T : Tableau shape n} (hT : IsColStrict T) (κ : ColPerm shape) :
    rowPotential (κ.val.symm.trans T) ≤ rowPotential T := by
  classical
  have hne : (Finset.univ : Finset (ColPerm shape)).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨κ₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun μ : ColPerm shape => rowPotential (μ.val.symm.trans T)) hne
  have hcol0 : IsColStrict (κ₀.val.symm.trans T) := by
    intro a b hcol hrow
    by_contra hle
    push Not at hle
    have hab : a ≠ b := fun h => by subst h; omega
    have hval : (κ₀.val.symm.trans T) b < (κ₀.val.symm.trans T) a :=
      lt_of_le_of_ne hle (fun heq => hab ((κ₀.val.symm.trans T).injective heq).symm)
    let τ : ColPerm shape := ⟨Equiv.swap a b, fun x => by
      by_cases hxa : x = a
      · subst hxa; simp [hcol]
      · by_cases hxb : x = b
        · subst hxb; simp [hcol]
        · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]⟩
    have hgt := rowPotential_swap_gt (κ₀.val.symm.trans T) hrow hval
    have hle_max := hmax (τ * κ₀) (Finset.mem_univ _)
    have heq_tab : ((τ * κ₀).val.symm.trans T) = (τ.val.symm.trans (κ₀.val.symm.trans T)) := by
      ext x; rfl
    rw [heq_tab] at hle_max
    exact absurd hle_max (not_le.mpr hgt)
  have hκ₀ : κ₀ = 1 := colPerm_eq_one_of_isColStrict hT hcol0
  have hle := hmax κ (Finset.mem_univ κ)
  have h1eq : ((1 : ColPerm shape).val.symm.trans T) = T := by ext x; rfl
  rw [hκ₀, h1eq] at hle
  exact hle

private lemma rowPotential_eq_iff_colPerm_one {shape : YoungDiagram} {n : ℕ}
    {T : Tableau shape n} (hT : IsColStrict T) {κ : ColPerm shape}
    (heq : rowPotential (κ.val.symm.trans T) = rowPotential T) : κ = 1 := by
  have hcolκ : IsColStrict (κ.val.symm.trans T) := by
    intro a b hcol hrow
    by_contra hle
    push Not at hle
    have hab : a ≠ b := fun h => by subst h; omega
    have hval : (κ.val.symm.trans T) b < (κ.val.symm.trans T) a :=
      lt_of_le_of_ne hle (fun he => hab ((κ.val.symm.trans T).injective he).symm)
    let τ : ColPerm shape := ⟨Equiv.swap a b, fun x => by
      by_cases hxa : x = a
      · subst hxa; simp [hcol]
      · by_cases hxb : x = b
        · subst hxb; simp [hcol]
        · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]⟩
    have hgt := rowPotential_swap_gt (κ.val.symm.trans T) hrow hval
    have hleT := rowPotential_le_of_isColStrict hT (τ * κ)
    have heq_tab : ((τ * κ).val.symm.trans T) = (τ.val.symm.trans (κ.val.symm.trans T)) := by
      ext x; rfl
    rw [heq_tab] at hleT
    rw [heq] at hgt
    exact absurd hleT (not_le.mpr hgt)
  exact colPerm_eq_one_of_isColStrict hT hcolκ

/-- Unitriangularity of the standard polytabloid matrix with respect to `rowPotential`. -/
private theorem standard_unitriangular {shape : YoungDiagram} {n : ℕ}
    {S S' : StandardTableau shape n}
    (h : polytabloidCoefficient S.val S'.val ≠ 0) :
    rowPotential S'.val ≤ rowPotential S.val ∧
      (rowPotential S'.val = rowPotential S.val → S = S') := by
  obtain ⟨κ, hκ⟩ := exists_colPerm_of_polytabloidCoefficient_ne_zero h
  have hsame : SameTabloid (κ.val.symm.trans S.val) S'.val := by
    intro a
    have h1 := hκ (S.val.symm a)
    simpa using h1
  have hpot : rowPotential S'.val = rowPotential (κ.val.symm.trans S.val) :=
    (rowPotential_of_sameTabloid hsame).symm
  refine ⟨hpot ▸ rowPotential_le_of_isColStrict S.prop.2 κ, fun heq => ?_⟩
  have hκ1 : κ = 1 := rowPotential_eq_iff_colPerm_one S.prop.2 (hpot.symm.trans heq)
  rw [hκ1] at hsame
  have hrow_eq : ∀ a : Fin n, (S.val.symm a).val.1 = (S'.val.symm a).val.1 := by
    intro a
    simpa using hsame a
  -- Two standard tableaux with identical row assignments coincide (entries in each row
  -- are uniquely determined in strictly increasing order).
  have hrow_same : ∀ x : shape.cells, (S'.val.symm (S.val x)).val.1 = x.val.1 := by
    intro x
    exact (hrow_eq (S.val x)).symm.trans (by simp)
  -- Show S.val x = S'.val x for all x by contradiction on minimal column index.
  have hcell_eq : ∀ x : shape.cells, S.val x = S'.val x := by
    by_contra hne
    push Not at hne
    have hex : ∃ c : ℕ, ∃ x : shape.cells, x.val.2 = c ∧ S.val x ≠ S'.val x := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x.val.2, x, rfl, hx⟩
    classical
    let c₀ := Nat.find hex
    obtain ⟨x, hxc, hxne⟩ := Nat.find_spec hex
    have hmin : ∀ y : shape.cells, y.val.2 < c₀ → S.val y = S'.val y := by
      intro y hy
      by_contra hyne
      exact Nat.find_min hex hy ⟨y, rfl, hyne⟩
    let y₁ := S'.val.symm (S.val x)
    have hy₁_row : y₁.val.1 = x.val.1 := hrow_same x
    have hy₁_ne : y₁ ≠ x := fun h => hxne (by simpa [y₁] using congrArg S'.val h)
    have hy₁_gt : x.val.2 < y₁.val.2 := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq2
      · have hfix := hmin y₁ (by omega)
        have : S.val y₁ = S.val x := by simp [y₁, hfix]
        exact hy₁_ne (S.val.injective this)
      · exact hy₁_ne (Subtype.ext (Prod.ext hy₁_row heq2))
    let y₂ := S.val.symm (S'.val x)
    have hy₂_row : y₂.val.1 = x.val.1 := by
      have h1 := hrow_eq (S'.val x)
      simpa [y₂] using h1
    have hy₂_ne : y₂ ≠ x := fun h => hxne (by simpa [y₂] using congrArg S.val h.symm)
    have hy₂_gt : x.val.2 < y₂.val.2 := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq2
      · have hfix := hmin y₂ (by omega)
        have : S'.val y₂ = S'.val x := by simp [y₂, ← hfix]
        exact hy₂_ne (S'.val.injective this)
      · exact hy₂_ne (Subtype.ext (Prod.ext hy₂_row heq2))
    have hlt1 : S'.val x < S'.val y₁ := S'.prop.1 x y₁ hy₁_row.symm hy₁_gt
    have hlt2 : S.val x < S.val y₂ := S.prop.1 x y₂ hy₂_row.symm hy₂_gt
    simp only [y₁, y₂, Equiv.apply_symm_apply] at hlt1 hlt2
    exact lt_asymm hlt1 hlt2
  exact Subtype.ext (Equiv.ext hcell_eq)

/-- Linear independence of standard polytabloids over `ℤ`: a standard expansion is uniquely
determined by its coefficients on standard tabloids. -/
theorem straightenedCoefficient_inj {shape : YoungDiagram} {n : ℕ}
    {c₁ c₂ : StandardTableau shape n → ℤ}
    (h : ∀ S : StandardTableau shape n,
      straightenedCoefficient c₁ S.val = straightenedCoefficient c₂ S.val) :
    c₁ = c₂ := by
  classical
  let : Fintype (StandardTableau shape n) := Fintype.ofFinite _
  -- Strong induction on the upper-bounded potential: prove c₁ S = c₂ S by descending on rowPotential S.
  let M := ∑ x : shape.cells, n * (x.val.1 + 1)
  have hbound : ∀ S : StandardTableau shape n, rowPotential S.val ≤ M := by
    intro S
    refine Finset.sum_le_sum fun x _ => ?_
    have hlt : (S.val x : ℕ) ≤ n := Nat.le_of_lt (S.val x).isLt
    exact Nat.mul_le_mul hlt (Nat.le_succ _)
  suffices hdesc : ∀ d : ℕ, ∀ S : StandardTableau shape n, M - rowPotential S.val = d → c₁ S = c₂ S by
    funext S
    exact hdesc (M - rowPotential S.val) S rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro S hd
    have hS := h S
    unfold straightenedCoefficient at hS
    have hsub :
        ∑ T : StandardTableau shape n, (c₁ T - c₂ T) * polytabloidCoefficient T.val S.val = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hS
    rw [Finset.sum_eq_single S] at hsub
    · rw [polytabloidCoefficient_self, mul_one] at hsub
      exact sub_eq_zero.mp hsub
    · intro T _ hTS
      by_cases hcoeff : polytabloidCoefficient T.val S.val = 0
      · simp [hcoeff]
      · obtain ⟨hle, heq⟩ := standard_unitriangular hcoeff
        have hlt : rowPotential S.val < rowPotential T.val :=
          lt_of_le_of_ne hle (fun he => hTS (heq he))
        have hMT := hbound T
        have hMS := hbound S
        have hdT : M - rowPotential T.val < d := by omega
        have hcT : c₁ T = c₂ T := ih (M - rowPotential T.val) hdT T rfl
        simp [hcT]
    · intro hmem
      exact absurd (Finset.mem_univ S) hmem

/- ### Part 3: Garnir sum-zero identity and unconditional integral Specht straightening -/

/-- The subgroup of cell permutations fixing every cell outside `X`. -/
private def SupportPerm {shape : YoungDiagram} (X : Finset shape.cells) :
    Subgroup (Equiv.Perm shape.cells) where
  carrier := {ω | ∀ y : shape.cells, y ∉ X → ω y = y}
  mul_mem' := by
    intro a b ha hb y hy
    simp [Equiv.Perm.mul_apply, hb y hy, ha y hy]
  one_mem' := by
    intro y _
    rfl
  inv_mem' := by
    intro a ha y hy
    have h := ha y hy
    exact a.injective (by simpa using h.symm)

private lemma supportPerm_mem_of_mem {shape : YoungDiagram} {X : Finset shape.cells}
    (ω : SupportPerm X) {y : shape.cells} (hy : y ∈ X) : ω.val y ∈ X := by
  by_contra hnot
  have h1 := ω.prop (ω.val y) hnot
  have h2 : ω.val y = y := ω.val.injective h1
  exact hnot (by rwa [h2])

/-- Core Garnir identity: if `X` has more cells than the maximum column length `m` of its
columns, then the signed sum of `e_{ω⁻¹ T}` over all `ω ∈ SupportPerm X` vanishes identically. -/
private theorem garnir_full_sum_eq_zero {shape : YoungDiagram} {n : ℕ}
    (T U : Tableau shape n) (X : Finset shape.cells) (m : ℕ)
    (hcard : m < X.card) (hcol : ∀ x ∈ X, shape.colLen x.val.2 ≤ m) :
    (by
      classical
      exact ∑ ω : SupportPerm X,
        (Equiv.Perm.sign ω.val : ℤ) * polytabloidCoefficient (ω.val.symm.trans T) U) = (0 : ℤ) := by
  classical
  have hexpand :
      (∑ ω : SupportPerm X,
        (Equiv.Perm.sign ω.val : ℤ) * polytabloidCoefficient (ω.val.symm.trans T) U) =
      ∑ κ : ColPerm shape, (Equiv.Perm.sign κ.val : ℤ) *
        ∑ ω : SupportPerm X,
          if (∀ y : shape.cells, ((κ.val * ω.val) y).val.1 = (U.symm (T y)).val.1)
          then (Equiv.Perm.sign ω.val : ℤ) else 0 := by
    calc
      ∑ ω : SupportPerm X,
          (Equiv.Perm.sign ω.val : ℤ) * polytabloidCoefficient (ω.val.symm.trans T) U
        = ∑ ω : SupportPerm X, ∑ κ : ColPerm shape,
            (Equiv.Perm.sign ω.val : ℤ) *
              (if (∀ y : shape.cells, ((κ.val * ω.val) y).val.1 = (U.symm (T y)).val.1)
              then (Equiv.Perm.sign κ.val : ℤ) else 0) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [polytabloidCoefficient_precomp, Finset.mul_sum]
      _ = ∑ κ : ColPerm shape, ∑ ω : SupportPerm X,
            (Equiv.Perm.sign κ.val : ℤ) *
              (if (∀ y : shape.cells, ((κ.val * ω.val) y).val.1 = (U.symm (T y)).val.1)
              then (Equiv.Perm.sign ω.val : ℤ) else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ω _ => ?_
              split_ifs <;> ring
      _ = _ := by
              refine Finset.sum_congr rfl fun κ _ => by rw [Finset.mul_sum]
  rw [hexpand]
  refine Finset.sum_eq_zero fun κ _ => ?_
  suffices hinner :
      (∑ ω : SupportPerm X,
        if (∀ y : shape.cells, ((κ.val * ω.val) y).val.1 = (U.symm (T y)).val.1)
        then (Equiv.Perm.sign ω.val : ℤ) else 0) = 0 by
    rw [hinner, mul_zero]
  by_cases hmaps : ∀ x ∈ X, (U.symm (T x)).val.1 ∈ Finset.range m
  · -- Pigeonhole: two distinct cells in X share the same target row in U.
    have hlt : (Finset.range m).card < X.card := by simpa using hcard
    obtain ⟨x₁, hx₁, x₂, hx₂, hne, hrow_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    let τ : SupportPerm X := ⟨Equiv.swap x₁ x₂, fun y hy =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hy (h ▸ hx₁)) (fun h => hy (h ▸ hx₂))⟩
    have hτ_row : ∀ y : shape.cells, (U.symm (T (τ.val y))).val.1 = (U.symm (T y)).val.1 := by
      intro y
      by_cases hy1 : y = x₁
      · subst hy1; simp [τ, hrow_eq.symm]
      · by_cases hy2 : y = x₂
        · subst hy2; simp [τ, hrow_eq]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
    have hsign_τ : (Equiv.Perm.sign τ.val : ℤ) = -1 := by
      simp [τ, Equiv.Perm.sign_swap hne]
    let S := ∑ ω : SupportPerm X,
      if (∀ y : shape.cells, ((κ.val * ω.val) y).val.1 = (U.symm (T y)).val.1)
      then (Equiv.Perm.sign ω.val : ℤ) else 0
    have hneg : S = -S := by
      calc
        S = ∑ ω : SupportPerm X,
              if (∀ y : shape.cells, ((κ.val * (ω * τ).val) y).val.1 = (U.symm (T y)).val.1)
              then (Equiv.Perm.sign (ω * τ).val : ℤ) else 0 :=
                (Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)).symm
        _ = ∑ ω : SupportPerm X,
              -(if (∀ y : shape.cells, ((κ.val * ω.val) y).val.1 = (U.symm (T y)).val.1)
              then (Equiv.Perm.sign ω.val : ℤ) else 0) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              have hiff :
                  (∀ y : shape.cells, ((κ.val * (ω * τ).val) y).val.1 = (U.symm (T y)).val.1) ↔
                    ∀ y : shape.cells, ((κ.val * ω.val) y).val.1 = (U.symm (T y)).val.1 := by
                constructor
                · intro h y
                  have h1 := h (τ.val y)
                  have hτ2 : τ.val (τ.val y) = y := Equiv.swap_apply_self x₁ x₂ y
                  simpa [Subgroup.coe_mul, Equiv.Perm.mul_apply, hτ2, hτ_row y] using h1
                · intro h y
                  have h1 := h (τ.val y)
                  simpa [Subgroup.coe_mul, Equiv.Perm.mul_apply, hτ_row y] using h1
              have hs : (Equiv.Perm.sign (ω * τ).val : ℤ) = -(Equiv.Perm.sign ω.val : ℤ) := by
                rw [Subgroup.coe_mul, map_mul, Units.val_mul, hsign_τ]
                ring
              by_cases hc : ∀ y : shape.cells, ((κ.val * ω.val) y).val.1 = (U.symm (T y)).val.1
              · rw [if_pos (hiff.mpr hc), if_pos hc, hs]
              · have hnc : ¬ ∀ y : shape.cells,
                    ((κ.val * (ω * τ).val) y).val.1 = (U.symm (T y)).val.1 := fun h => hc (hiff.mp h)
                rw [if_neg hnc, if_neg hc, neg_zero]
        _ = -S := by rw [Finset.sum_neg_distrib]
    omega
  · -- Some cell x ∈ X requires a target row >= m, impossible under ColPerm * SupportPerm X.
    push Not at hmaps
    obtain ⟨x, hx, hge⟩ := hmaps
    rw [Finset.mem_range, not_lt] at hge
    refine Finset.sum_eq_zero fun ω _ => ?_
    have hnot : ¬ ∀ y : shape.cells, ((κ.val * ω.val) y).val.1 = (U.symm (T y)).val.1 := by
      intro hall
      have h1 := hall x
      have hωx : ω.val x ∈ X := supportPerm_mem_of_mem ω hx
      have hcol_eq : (κ.val (ω.val x)).val.2 = (ω.val x).val.2 := κ.prop (ω.val x)
      have hmem : (κ.val (ω.val x)).val ∈ shape := (YoungDiagram.mem_cells _).mp (κ.val (ω.val x)).prop
      have hlt_col : (κ.val (ω.val x)).val.1 < shape.colLen (κ.val (ω.val x)).val.2 :=
        (YoungDiagram.mem_iff_lt_colLen).mp hmem
      have hle_m : shape.colLen (ω.val x).val.2 ≤ m := hcol (ω.val x) hωx
      rw [hcol_eq] at hlt_col
      simp only [Equiv.Perm.mul_apply] at h1
      omega
    rw [if_neg hnot]

/-- Factoring the Garnir sum by right cosets of `H = ColPerm shape ⊓ SupportPerm X` inside
`SupportPerm X`: given a list/finset `R ⊆ SupportPerm X` of right coset representatives, the
signed sum over `R` vanishes. -/
private theorem garnir_coset_sum_eq_zero {shape : YoungDiagram} {n : ℕ}
    (T U : Tableau shape n) (X : Finset shape.cells) (m : ℕ)
    (hcard : m < X.card) (hcol : ∀ x ∈ X, shape.colLen x.val.2 ≤ m)
    (R : Finset (SupportPerm X))
    (hR : ∀ ω : SupportPerm X, ∃! p : (ColPerm shape ⊓ SupportPerm X : Subgroup _) × R,
      (p.1.val : Equiv.Perm shape.cells) * p.2.val.val = ω.val) :
    (∑ π ∈ R, (Equiv.Perm.sign π.val : ℤ) * polytabloidCoefficient (π.val.symm.trans T) U) = 0 := by
  classical
  let H : Subgroup (Equiv.Perm shape.cells) := ColPerm shape ⊓ SupportPerm X
  have hfull := garnir_full_sum_eq_zero T U X m hcard hcol
  let φ : H × R → SupportPerm X := fun p =>
    ⟨p.1.val * p.2.val.val, (SupportPerm X).mul_mem p.1.prop.2 p.2.val.prop⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro p₁ p₂ h
      have hval : (p₁.1.val : Equiv.Perm shape.cells) * p₁.2.val.val =
          (p₂.1.val : Equiv.Perm shape.cells) * p₂.2.val.val := congrArg Subtype.val h
      obtain ⟨p, _, huniq⟩ := hR (φ p₂)
      have h1 : p₁ = p := huniq p₁ hval
      have h2 : p₂ = p := huniq p₂ rfl
      exact h1.trans h2.symm
    · intro ω
      obtain ⟨p, hp, _⟩ := hR ω
      exact ⟨p, Subtype.ext hp⟩
  have hsum_eq :
      (∑ ω : SupportPerm X,
        (Equiv.Perm.sign ω.val : ℤ) * polytabloidCoefficient (ω.val.symm.trans T) U) =
      ∑ p : H × R,
        (Equiv.Perm.sign (φ p).val : ℤ) * polytabloidCoefficient ((φ p).val.symm.trans T) U :=
    (Fintype.sum_equiv (Equiv.ofBijective φ hbij) _ _ (fun _ => rfl)).symm
  rw [hsum_eq] at hfull
  have hterm : ∀ p : H × R,
      (Equiv.Perm.sign (φ p).val : ℤ) * polytabloidCoefficient ((φ p).val.symm.trans T) U =
        (Equiv.Perm.sign p.2.val.val : ℤ) * polytabloidCoefficient (p.2.val.val.symm.trans T) U := by
    intro ⟨h, π⟩
    have hcomp : (φ (h, π)).val.symm.trans T =
        h.val.symm.trans (π.val.val.symm.trans T) := by
      refine Equiv.ext fun x => ?_
      change T ((h.val * π.val.val)⁻¹ x) = T (π.val.val⁻¹ (h.val⁻¹ x))
      rw [mul_inv_rev]
      rfl
    rw [hcomp]
    have hcp := polytabloidCoefficient_colPerm (π.val.val.symm.trans T) U ⟨h.val, h.prop.1⟩
    rw [hcp]
    change (Equiv.Perm.sign (h.val * π.val.val) : ℤ) *
        ((Equiv.Perm.sign h.val : ℤ) * polytabloidCoefficient (π.val.val.symm.trans T) U) = _
    rw [map_mul, Units.val_mul]
    have hsq : (Equiv.Perm.sign h.val : ℤ) * (Equiv.Perm.sign h.val : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign h.val) with hs | hs <;> simp [hs]
    calc
      (Equiv.Perm.sign h.val : ℤ) * (Equiv.Perm.sign π.val.val : ℤ) *
          ((Equiv.Perm.sign h.val : ℤ) * polytabloidCoefficient (π.val.val.symm.trans T) U)
        = ((Equiv.Perm.sign h.val : ℤ) * (Equiv.Perm.sign h.val : ℤ)) *
            ((Equiv.Perm.sign π.val.val : ℤ) * polytabloidCoefficient (π.val.val.symm.trans T) U) := by
              ring
      _ = _ := by rw [hsq, one_mul]
  have hprod :
      (∑ p : H × R,
        (Equiv.Perm.sign (φ p).val : ℤ) * polytabloidCoefficient ((φ p).val.symm.trans T) U) =
      (Fintype.card H : ℤ) *
        ∑ π ∈ R, (Equiv.Perm.sign π.val : ℤ) * polytabloidCoefficient (π.val.symm.trans T) U := by
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    exact Finset.sum_attach R (fun π =>
      (Equiv.Perm.sign π.val : ℤ) * polytabloidCoefficient (π.val.symm.trans T) U)
  rw [hprod] at hfull
  have hHpos : (Fintype.card H : ℤ) ≠ 0 := by
    have : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
    omega
  exact (mul_eq_zero.mp hfull).resolve_left hHpos

/-- Existence of a right coset transversal of `H = ColPerm shape ⊓ SupportPerm X` in
`SupportPerm X` containing `1`, such that every non-identity representative lies outside `ColPerm`. -/
private lemma exists_right_transversal {shape : YoungDiagram} (X : Finset shape.cells) :
    ∃ R : Finset (SupportPerm X),
      (1 : SupportPerm X) ∈ R ∧
      (∀ π ∈ R, π ≠ 1 → π.val ∉ ColPerm shape) ∧
      ∀ ω : SupportPerm X, ∃! p : (ColPerm shape ⊓ SupportPerm X : Subgroup _) × R,
        (p.1.val : Equiv.Perm shape.cells) * p.2.val.val = ω.val := by
  classical
  let H : Subgroup (Equiv.Perm shape.cells) := ColPerm shape ⊓ SupportPerm X
  let H' : Subgroup (SupportPerm X) := H.comap (SupportPerm X).subtype
  -- Quotient of SupportPerm X by right cosets H' * ω (i.e. ω₁ ~ ω₂ iff ω₁ * ω₂⁻¹ ∈ H').
  let r : SupportPerm X → SupportPerm X → Prop := fun a b => a * b⁻¹ ∈ H'
  have hr : Equivalence r := {
    refl := fun a => by simp [r]
    symm := fun {a b} hab => by
      have := H'.inv_mem hab
      simpa [r] using this
    trans := fun {a b c} hab hbc => by
      have := H'.mul_mem hab hbc
      simpa [r, mul_assoc] using this
  }
  let s : Setoid (SupportPerm X) := ⟨r, hr⟩
  -- Pick representative for each equivalence class, forcing the class of 1 to choose 1.
  let rep : Quotient s → SupportPerm X := fun q =>
    if q = Quotient.mk s 1 then 1 else Quotient.out q
  have hrep_mk : ∀ q : Quotient s, Quotient.mk s (rep q) = q := by
    intro q
    by_cases hq : q = Quotient.mk s 1
    · simp [rep, hq]
    · simp [rep, hq]
  have hrep_inj : Function.Injective rep := by
    intro q₁ q₂ h
    have := congrArg (Quotient.mk s) h
    rwa [hrep_mk, hrep_mk] at this
  let R : Finset (SupportPerm X) := Finset.univ.image rep
  refine ⟨R, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨Quotient.mk s 1, Finset.mem_univ _, by simp [rep]⟩
  · intro π hπ hne hcol
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hπ
    have hmemH' : rep q ∈ H' := ⟨hcol, (rep q).prop⟩
    have hrel : r (rep q) 1 := by simpa [r] using hmemH'
    have hq1 : q = Quotient.mk s 1 := by
      rw [← hrep_mk q]
      exact Quotient.sound hrel
    exact hne (by simp [rep, hq1])
  · intro ω
    let q := Quotient.mk s ω
    let π : R := ⟨rep q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
    have hrel : r ω π.val :=
      Quotient.exact (show Quotient.mk s ω = Quotient.mk s π.val from (hrep_mk q).symm)
    let h : H := ⟨(ω * π.val⁻¹).val, hrel⟩
    refine ⟨(h, π), ?_, ?_⟩
    · simp [h, mul_assoc]
    · rintro ⟨h₂, π₂⟩ h₂eq
      have hω_eq : (⟨h₂.val, h₂.prop.2⟩ : SupportPerm X) * π₂.val = ω := Subtype.ext h₂eq
      have hrel₂ : r ω π₂.val := by
        have : ω * π₂.val⁻¹ = ⟨h₂.val, h₂.prop.2⟩ := by
          rw [← hω_eq, mul_inv_cancel_right]
        show ω * π₂.val⁻¹ ∈ H'
        rw [this]
        exact h₂.prop
      have hmk₂ : Quotient.mk s π₂.val = q := (Quotient.sound hrel₂).symm
      obtain ⟨q₂, _, hq₂⟩ := Finset.mem_image.mp π₂.prop
      have hqeq : q₂ = q := by
        rw [← hrep_mk q₂, hq₂, hmk₂]
      have hπeq : π₂ = π := Subtype.ext (hq₂.symm.trans (congrArg rep hqeq))
      have hh_eq : h₂ = h := by
        apply Subtype.ext
        have hπval : π₂.val.val = π.val.val := congrArg (fun z : R => z.val.val) hπeq
        have h1 : h₂.val * π.val.val = ω.val := hπval ▸ h₂eq
        have h2 : h.val * π.val.val = ω.val := by simp [h, mul_assoc]
        exact mul_right_cancel (h1.trans h2.symm)
      exact Prod.ext hh_eq hπeq

/-- Column-weighted potential `W(T) = ∑ x, T(x) * col(x)`. Invariant under column permutations,
and strictly increased by every non-trivial Garnir shuffle across a row descent. -/
private def colPotential {shape : YoungDiagram} {n : ℕ} (T : Tableau shape n) : ℕ :=
  ∑ x : shape.cells, (T x : ℕ) * x.val.2

private lemma colPotential_colPerm {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) (κ : ColPerm shape) :
    colPotential (κ.val.symm.trans T) = colPotential T := by
  unfold colPotential
  refine Fintype.sum_equiv κ.val.symm _ _ fun x => ?_
  have hcol : (κ.val.symm x).val.2 = x.val.2 := (κ⁻¹).prop x
  simp [hcol]

private lemma col_lt_card {shape : YoungDiagram} {n : ℕ} (T : Tableau shape n) (x : shape.cells) :
    x.val.2 < n := by
  have hcard : shape.cells.card = n := by
    have := Fintype.card_congr T
    simpa [Fintype.card_coe] using this
  have hsub : ((Finset.range (x.val.2 + 1)).image (fun j => (0, j))) ⊆ shape.cells := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_range] at hj
    rw [YoungDiagram.mem_cells]
    exact shape.up_left_mem (Nat.zero_le x.val.1) (Nat.lt_succ_iff.mp hj)
      ((YoungDiagram.mem_cells _).mp x.prop)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range] at hle
  omega

private lemma colPotential_le {shape : YoungDiagram} {n : ℕ} (T : Tableau shape n) :
    colPotential T ≤ n ^ 3 := by
  unfold colPotential
  have hcard : shape.cells.card = n := by
    have := Fintype.card_congr T
    simpa [Fintype.card_coe] using this
  calc
    ∑ x : shape.cells, (T x : ℕ) * x.val.2
      ≤ ∑ _x : shape.cells, n * n := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact Nat.mul_le_mul (Nat.le_of_lt (T x).isLt) (Nat.le_of_lt (col_lt_card T x))
    _ = shape.cells.card * (n * n) := by simp
    _ = n ^ 3 := by rw [hcard]; ring

/-- Every non-trivial Garnir permutation across a row descent strictly increases `colPotential`. -/
private lemma colPotential_lt_of_garnir {shape : YoungDiagram} {n : ℕ}
    {T : Tableau shape n} (hcol : IsColStrict T)
    {r c : ℕ} (hrc : (r, c) ∈ shape.cells) (hrc1 : (r, c + 1) ∈ shape.cells)
    (hdesc : T ⟨(r, c + 1), hrc1⟩ < T ⟨(r, c), hrc⟩)
    {A B : Finset shape.cells}
    (hA : A = Finset.univ.filter (fun x : shape.cells => x.val.2 = c ∧ r ≤ x.val.1))
    (hB : B = Finset.univ.filter (fun x : shape.cells => x.val.2 = c + 1 ∧ x.val.1 ≤ r))
    {π : SupportPerm (A ∪ B)} (hπ : π.val ∉ ColPerm shape) :
    colPotential T < colPotential (π.val.symm.trans T) := by
  classical
  have hW_eq : colPotential (π.val.symm.trans T) =
      ∑ y : shape.cells, (T y : ℕ) * (π.val y).val.2 := by
    unfold colPotential
    exact Fintype.sum_equiv π.val.symm _ _ (fun x => by simp)
  rw [hW_eq]
  -- Compare on Z to handle signed differences cleanly.
  zify
  suffices hdiff :
      (0 : ℤ) < ∑ y : shape.cells, ((T y : ℕ) : ℤ) * (((π.val y).val.2 : ℤ) - (y.val.2 : ℤ)) by
    have hsum :
        (∑ y : shape.cells, ((T y : ℕ) : ℤ) * (((π.val y).val.2 : ℤ) - (y.val.2 : ℤ))) =
          (∑ y : shape.cells, ((T y : ℕ) : ℤ) * ((π.val y).val.2 : ℤ)) -
            (∑ y : shape.cells, ((T y : ℕ) : ℤ) * (y.val.2 : ℤ)) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    unfold colPotential
    push_cast
    linarith
  let Amove := A.filter (fun y => π.val y ∈ B)
  let Bmove := B.filter (fun y => π.val y ∈ A)
  have hmemA : ∀ z : shape.cells, z ∈ A ↔ z.val.2 = c ∧ r ≤ z.val.1 := fun z => by simp [hA]
  have hmemB : ∀ z : shape.cells, z ∈ B ↔ z.val.2 = c + 1 ∧ z.val.1 ≤ r := fun z => by simp [hB]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    rw [hmemA] at hyA
    rw [hmemB] at hyB
    omega
  have hcard_eq : Amove.card = Bmove.card := by
    -- Both equal A.card - (A.filter (fun y => π.val y ∈ A)).card
    let Astay := A.filter (fun y => π.val y ∈ A)
    have hA_split : A.card = Astay.card + Amove.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext y
        simp only [Finset.mem_union, Finset.mem_filter, Astay, Amove]
        constructor
        · intro hy
          have hmem : π.val y ∈ A ∪ B :=
            supportPerm_mem_of_mem π (Finset.mem_union_left B hy)
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact Or.inl ⟨hy, h1⟩
          · exact Or.inr ⟨hy, h2⟩
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
      · rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
    have hA_img : A.card = Astay.card + Bmove.card := by
      have hpre : A = (Astay ∪ Bmove).image π.val := by
        ext z
        simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter, Astay, Bmove]
        constructor
        · intro hz
          let y := π.val.symm z
          have hy : y ∈ A ∪ B := by
            have := supportPerm_mem_of_mem π⁻¹ (Finset.mem_union_left B hz)
            simpa [y] using this
          refine ⟨y, ?_, by simp [y]⟩
          rcases Finset.mem_union.mp hy with h1 | h2
          · exact Or.inl ⟨h1, by simpa [y] using hz⟩
          · exact Or.inr ⟨h2, by simpa [y] using hz⟩
        · rintro ⟨y, ⟨_, hz⟩ | ⟨_, hz⟩, rfl⟩ <;> exact hz
      rw [hpre, Finset.card_image_of_injective _ π.val.injective, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hy1).1 (Finset.mem_filter.mp hy2).1
    omega
  have hAmove_nonempty : Amove.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcardB : Bmove.card = 0 := by rw [← hcard_eq, hemp, Finset.card_empty]
    have hBemp : Bmove = ∅ := Finset.card_eq_zero.mp hcardB
    apply hπ
    intro y
    by_cases hy : y ∈ A ∪ B
    · rcases Finset.mem_union.mp hy with hyA | hyB
      · have hmem := supportPerm_mem_of_mem π (Finset.mem_union_left B hyA)
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact ((hmemA _).mp h1).1.trans ((hmemA _).mp hyA).1.symm
        · exfalso
          have : y ∈ Amove := Finset.mem_filter.mpr ⟨hyA, h2⟩
          rw [hemp] at this
          exact Finset.notMem_empty y this
      · have hmem := supportPerm_mem_of_mem π (Finset.mem_union_right A hyB)
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exfalso
          have : y ∈ Bmove := Finset.mem_filter.mpr ⟨hyB, h1⟩
          rw [hBemp] at this
          exact Finset.notMem_empty y this
        · exact ((hmemB _).mp h2).1.trans ((hmemB _).mp hyB).1.symm
    · rw [π.prop y hy]
  have hterm_val :
      (∑ y : shape.cells, ((T y : ℕ) : ℤ) * (((π.val y).val.2 : ℤ) - (y.val.2 : ℤ))) =
        (∑ y ∈ Amove, ((T y : ℕ) : ℤ)) - (∑ y ∈ Bmove, ((T y : ℕ) : ℤ)) := by
    have hdisj_mv : Disjoint Amove Bmove :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    have hzero_out : ∀ y : shape.cells, y ∉ Amove ∪ Bmove →
        ((T y : ℕ) : ℤ) * (((π.val y).val.2 : ℤ) - (y.val.2 : ℤ)) = 0 := by
      intro y hy
      by_cases hyAB : y ∈ A ∪ B
      · rcases Finset.mem_union.mp hyAB with hyA | hyB
        · have hmem := supportPerm_mem_of_mem π (Finset.mem_union_left B hyA)
          rcases Finset.mem_union.mp hmem with h1 | h2
          · simp [((hmemA _).mp h1).1, ((hmemA _).mp hyA).1]
          · exact absurd (Finset.mem_union_left Bmove (Finset.mem_filter.mpr ⟨hyA, h2⟩)) hy
        · have hmem := supportPerm_mem_of_mem π (Finset.mem_union_right A hyB)
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact absurd (Finset.mem_union_right Amove (Finset.mem_filter.mpr ⟨hyB, h1⟩)) hy
          · simp [((hmemB _).mp h2).1, ((hmemB _).mp hyB).1]
      · rw [π.prop y hyAB, sub_self, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Amove ∪ Bmove)) (fun y _ hy => hzero_out y hy)]
    rw [Finset.sum_union hdisj_mv]
    have hA_sum :
        ∑ y ∈ Amove, ((T y : ℕ) : ℤ) * (((π.val y).val.2 : ℤ) - (y.val.2 : ℤ)) =
          ∑ y ∈ Amove, ((T y : ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨hyA, hyB⟩ := Finset.mem_filter.mp hy
      rw [((hmemB _).mp hyB).1, ((hmemA _).mp hyA).1]
      push_cast
      ring
    have hB_sum :
        ∑ y ∈ Bmove, ((T y : ℕ) : ℤ) * (((π.val y).val.2 : ℤ) - (y.val.2 : ℤ)) =
          -(∑ y ∈ Bmove, ((T y : ℕ) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨hyB, hyA⟩ := Finset.mem_filter.mp hy
      rw [((hmemA _).mp hyA).1, ((hmemB _).mp hyB).1]
      push_cast
      ring
    rw [hA_sum, hB_sum, sub_eq_add_neg]
  rw [hterm_val]
  have hAlb : ∀ y ∈ Amove, ((T ⟨(r, c), hrc⟩ : ℕ) : ℤ) ≤ ((T y : ℕ) : ℤ) := by
    intro y hy
    have hyA := (hmemA y).mp (Finset.mem_filter.mp hy).1
    rcases lt_or_eq_of_le hyA.2 with hlt | heq
    · exact_mod_cast le_of_lt (hcol ⟨(r, c), hrc⟩ y hyA.1.symm hlt)
    · have hy_eq : y = ⟨(r, c), hrc⟩ := Subtype.ext (Prod.ext heq.symm hyA.1)
      rw [hy_eq]
  have hBub : ∀ y ∈ Bmove, ((T y : ℕ) : ℤ) ≤ ((T ⟨(r, c + 1), hrc1⟩ : ℕ) : ℤ) := by
    intro y hy
    have hyB := (hmemB y).mp (Finset.mem_filter.mp hy).1
    rcases lt_or_eq_of_le hyB.2 with hlt | heq
    · exact_mod_cast le_of_lt (hcol y ⟨(r, c + 1), hrc1⟩ hyB.1 hlt)
    · have hy_eq : y = ⟨(r, c + 1), hrc1⟩ := Subtype.ext (Prod.ext heq hyB.1)
      rw [hy_eq]
  have hsumA : (Amove.card : ℤ) * ((T ⟨(r, c), hrc⟩ : ℕ) : ℤ) ≤
      ∑ y ∈ Amove, ((T y : ℕ) : ℤ) := by
    calc
      (Amove.card : ℤ) * ((T ⟨(r, c), hrc⟩ : ℕ) : ℤ)
        = ∑ _y ∈ Amove, ((T ⟨(r, c), hrc⟩ : ℕ) : ℤ) := by simp
      _ ≤ ∑ y ∈ Amove, ((T y : ℕ) : ℤ) := Finset.sum_le_sum hAlb
  have hsumB : ∑ y ∈ Bmove, ((T y : ℕ) : ℤ) ≤
      (Bmove.card : ℤ) * ((T ⟨(r, c + 1), hrc1⟩ : ℕ) : ℤ) := by
    calc
      ∑ y ∈ Bmove, ((T y : ℕ) : ℤ)
        ≤ ∑ _y ∈ Bmove, ((T ⟨(r, c + 1), hrc1⟩ : ℕ) : ℤ) := Finset.sum_le_sum hBub
      _ = (Bmove.card : ℤ) * ((T ⟨(r, c + 1), hrc1⟩ : ℕ) : ℤ) := by simp
  have hpos_card : (0 : ℤ) < (Amove.card : ℤ) := by
    exact_mod_cast Finset.Nonempty.card_pos hAmove_nonempty
  have hdesc_z : ((T ⟨(r, c + 1), hrc1⟩ : ℕ) : ℤ) < ((T ⟨(r, c), hrc⟩ : ℕ) : ℤ) := by
    exact_mod_cast hdesc
  rw [← hcard_eq] at hsumB
  nlinarith

/-- Full unconditional integral Specht straightening theorem: every polytabloid is an integral
linear combination of standard polytabloids. -/
theorem exists_integral_straightening {shape : YoungDiagram} {n : ℕ} (T : Tableau shape n) :
    ∃ c : StandardTableau shape n → ℤ,
      ∀ U : Tableau shape n, polytabloidCoefficient T U = straightenedCoefficient c U := by
  classical
  let : Fintype (StandardTableau shape n) := Fintype.ofFinite _
  suffices h : ∀ d : ℕ, ∀ T : Tableau shape n, n ^ 3 - colPotential T = d →
      ∃ c : StandardTableau shape n → ℤ,
        ∀ U : Tableau shape n, polytabloidCoefficient T U = straightenedCoefficient c U by
    exact h (n ^ 3 - colPotential T) T rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro T hd
    obtain ⟨κ, hcol⟩ := exists_colStrict_perm T
    let Ts : Tableau shape n := κ.val.symm.trans T
    have hTs_eq : ∀ U : Tableau shape n,
        polytabloidCoefficient T U = (Equiv.Perm.sign κ.val : ℤ) * polytabloidCoefficient Ts U := by
      intro U
      have h1 := polytabloidCoefficient_colPerm T U κ
      have hsq : (Equiv.Perm.sign κ.val : ℤ) * (Equiv.Perm.sign κ.val : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign κ.val) with hs | hs <;> simp [hs]
      calc
        polytabloidCoefficient T U
          = ((Equiv.Perm.sign κ.val : ℤ) * (Equiv.Perm.sign κ.val : ℤ)) *
              polytabloidCoefficient T U := by rw [hsq, one_mul]
        _ = (Equiv.Perm.sign κ.val : ℤ) * polytabloidCoefficient Ts U := by
              rw [mul_assoc, ← h1]
    have hWTs : colPotential Ts = colPotential T := colPotential_colPerm T κ
    by_cases hrow : IsRowStrict Ts
    · -- Already standard: single term with coefficient sign(κ).
      let S₀ : StandardTableau shape n := ⟨Ts, ⟨hrow, hcol⟩⟩
      refine ⟨fun S => if S = S₀ then (Equiv.Perm.sign κ.val : ℤ) else 0, fun U => ?_⟩
      rw [hTs_eq U]
      unfold straightenedCoefficient
      rw [Finset.sum_eq_single S₀]
      · simp [S₀]
      · intro S _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ S₀) hmem
    · -- Not row-strict: find an adjacent horizontal descent (r, c) > (r, c + 1).
      have hadj : ∃ (r c : ℕ) (hrc : (r, c) ∈ shape.cells) (hrc1 : (r, c + 1) ∈ shape.cells),
          Ts ⟨(r, c + 1), hrc1⟩ < Ts ⟨(r, c), hrc⟩ := by
        unfold IsRowStrict at hrow
        push Not at hrow
        obtain ⟨a, b, hrow_eq, hcol_lt, hle⟩ := hrow
        have hex_k : ∃ k : ℕ, ∃ (h1 : (a.val.1, a.val.2 + k) ∈ shape.cells)
            (h2 : (a.val.1, a.val.2 + k + 1) ∈ shape.cells),
            Ts ⟨(a.val.1, a.val.2 + k + 1), h2⟩ < Ts ⟨(a.val.1, a.val.2 + k), h1⟩ := by
          by_contra hno
          push Not at hno
          have hinc : ∀ k : ℕ, a.val.2 + k ≤ b.val.2 →
              ∀ hk : (a.val.1, a.val.2 + k) ∈ shape.cells,
                Ts a ≤ Ts ⟨(a.val.1, a.val.2 + k), hk⟩ := by
            intro k
            induction k with
            | zero =>
              intro _ hk
              have ha_eq : (⟨(a.val.1, a.val.2 + 0), hk⟩ : shape.cells) = a :=
                Subtype.ext (Prod.ext rfl (Nat.add_zero _))
              rw [ha_eq]
            | succ k ihk =>
              intro hle_b hk1
              have hk : (a.val.1, a.val.2 + k) ∈ shape.cells := by
                rw [YoungDiagram.mem_cells]
                exact shape.up_left_mem le_rfl (by omega) ((YoungDiagram.mem_cells _).mp hk1)
              have hstep : Ts ⟨(a.val.1, a.val.2 + k), hk⟩ ≤
                  Ts ⟨(a.val.1, a.val.2 + k + 1), hk1⟩ := hno k hk hk1
              exact (ihk (by omega) hk).trans hstep
          have hb_mem : (a.val.1, a.val.2 + (b.val.2 - a.val.2)) ∈ shape.cells := by
            have heq : (a.val.1, a.val.2 + (b.val.2 - a.val.2)) = b.val :=
              Prod.ext hrow_eq (Nat.add_sub_of_le (Nat.le_of_lt hcol_lt))
            rw [heq]; exact b.prop
          have hle2 := hinc (b.val.2 - a.val.2) (by omega) hb_mem
          have hb_eq : (⟨(a.val.1, a.val.2 + (b.val.2 - a.val.2)), hb_mem⟩ : shape.cells) = b :=
            Subtype.ext (Prod.ext hrow_eq (Nat.add_sub_of_le (Nat.le_of_lt hcol_lt)))
          rw [hb_eq] at hle2
          have hne_ab : a ≠ b := fun h => by subst h; omega
          exact hne_ab (Ts.injective (le_antisymm hle2 hle))
        obtain ⟨k, h1, h2, hlt⟩ := hex_k
        exact ⟨a.val.1, a.val.2 + k, h1, h2, hlt⟩
      obtain ⟨r, c, hrc, hrc1, hdesc⟩ := hadj
      let A : Finset shape.cells :=
        Finset.univ.filter (fun x : shape.cells => x.val.2 = c ∧ r ≤ x.val.1)
      let B : Finset shape.cells :=
        Finset.univ.filter (fun x : shape.cells => x.val.2 = c + 1 ∧ x.val.1 ≤ r)
      let X : Finset shape.cells := A ∪ B
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, B, Finset.mem_filter] at hxA hxB
        omega
      have hA_card : A.card = shape.colLen c - r := by
        have hbij : A = (Finset.Ico r (shape.colLen c)).attach.image
            (fun i => ⟨(i.val, c), (YoungDiagram.mem_cells _).mpr
              (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_Ico.mp i.prop).2)⟩) := by
          ext x
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
          constructor
          · rintro ⟨hxc, hxr⟩
            have hlt : x.val.1 < shape.colLen c := by
              rw [← hxc]
              exact YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp x.prop)
            exact ⟨x.val.1, ⟨hxr, hlt⟩, Subtype.ext (Prod.ext rfl hxc.symm)⟩
          · rintro ⟨i, ⟨hi1, _⟩, rfl⟩
            exact ⟨rfl, hi1⟩
        rw [hbij, Finset.card_image_of_injective _ (fun i j h => Subtype.ext (by
          have := congrArg (fun z : shape.cells => z.val.1) h; simpa using this))]
        simp
      have hB_card : B.card = r + 1 := by
        have hbij : B = (Finset.range (r + 1)).attach.image
            (fun i => ⟨(i.val, c + 1), (YoungDiagram.mem_cells _).mpr
              (shape.up_left_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.prop)) le_rfl
                ((YoungDiagram.mem_cells _).mp hrc1))⟩) := by
          ext x
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · rintro ⟨hxc, hxr⟩
            exact ⟨x.val.1, Nat.lt_succ_of_le hxr, Subtype.ext (Prod.ext rfl hxc.symm)⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨rfl, Nat.lt_succ_iff.mp hi⟩
        rw [hbij, Finset.card_image_of_injective _ (fun i j h => Subtype.ext (by
          have := congrArg (fun z : shape.cells => z.val.1) h; simpa using this))]
        simp
      have hr_lt : r < shape.colLen c :=
        YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hrc)
      have hX_card : shape.colLen c < X.card := by
        rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
        omega
      have hX_col : ∀ x ∈ X, shape.colLen x.val.2 ≤ shape.colLen c := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxA | hxB
        · simp only [A, Finset.mem_filter] at hxA
          rw [hxA.2.1]
        · simp only [B, Finset.mem_filter] at hxB
          rw [hxB.2.1]
          exact shape.colLen_anti c (c + 1) (Nat.le_succ c)
      obtain ⟨R, h1R, hR_noncol, hR_uniq⟩ := exists_right_transversal X
      -- Apply induction hypothesis to every π ∈ R.erase 1.
      have hih : ∀ π ∈ R.erase 1, ∃ cπ : StandardTableau shape n → ℤ,
          ∀ U : Tableau shape n,
            polytabloidCoefficient (π.val.symm.trans Ts) U = straightenedCoefficient cπ U := by
        intro π hπ
        have hπR : π ∈ R := (Finset.mem_erase.mp hπ).2
        have hπ1 : π ≠ 1 := (Finset.mem_erase.mp hπ).1
        have hnotcol : π.val ∉ ColPerm shape := hR_noncol π hπR hπ1
        have hWgt : colPotential Ts < colPotential (π.val.symm.trans Ts) :=
          colPotential_lt_of_garnir hcol hrc hrc1 hdesc rfl rfl hnotcol
        have hWle : colPotential (π.val.symm.trans Ts) ≤ n ^ 3 :=
          colPotential_le (π.val.symm.trans Ts)
        have hd_lt : n ^ 3 - colPotential (π.val.symm.trans Ts) < d := by omega
        exact ih (n ^ 3 - colPotential (π.val.symm.trans Ts)) hd_lt (π.val.symm.trans Ts) rfl
      choose cπ hcπ using hih
      let c_comb : StandardTableau shape n → ℤ := fun S =>
        -(Equiv.Perm.sign κ.val : ℤ) *
          ∑ π ∈ (R.erase 1).attach, (Equiv.Perm.sign π.val.val : ℤ) * cπ π.val π.prop S
      refine ⟨c_comb, fun U => ?_⟩
      have hgarnir := garnir_coset_sum_eq_zero Ts U X (shape.colLen c) hX_card hX_col R hR_uniq
      rw [← Finset.add_sum_erase _ _ h1R] at hgarnir
      have h1term :
          (Equiv.Perm.sign (1 : SupportPerm X).val : ℤ) *
              polytabloidCoefficient ((1 : SupportPerm X).val.symm.trans Ts) U =
            polytabloidCoefficient Ts U := by
        have h1eq : ((1 : SupportPerm X).val.symm.trans Ts) = Ts := by ext x; rfl
        rw [h1eq]
        simp
      rw [h1term] at hgarnir
      have hTs_sum :
          polytabloidCoefficient Ts U =
            -(∑ π ∈ R.erase 1,
              (Equiv.Perm.sign π.val : ℤ) * polytabloidCoefficient (π.val.symm.trans Ts) U) :=
        eq_neg_of_add_eq_zero_left hgarnir
      rw [hTs_eq U, hTs_sum]
      unfold straightenedCoefficient
      simp only [c_comb]
      calc
        (Equiv.Perm.sign κ.val : ℤ) *
            -(∑ π ∈ R.erase 1,
              (Equiv.Perm.sign π.val : ℤ) * polytabloidCoefficient (π.val.symm.trans Ts) U)
          = -(Equiv.Perm.sign κ.val : ℤ) *
              ∑ π ∈ (R.erase 1).attach,
                (Equiv.Perm.sign π.val.val : ℤ) *
                  ∑ S : StandardTableau shape n,
                    cπ π.val π.prop S * polytabloidCoefficient S.val U := by
              rw [mul_neg, neg_mul]
              congr 2
              rw [← Finset.sum_attach (R.erase 1) (fun π =>
                (Equiv.Perm.sign π.val : ℤ) * polytabloidCoefficient (π.val.symm.trans Ts) U)]
              refine Finset.sum_congr rfl fun π _ => ?_
              rw [hcπ π.val π.prop U]
              rfl
        _ = ∑ S : StandardTableau shape n,
              (-(Equiv.Perm.sign κ.val : ℤ) *
                ∑ π ∈ (R.erase 1).attach,
                  (Equiv.Perm.sign π.val.val : ℤ) * cπ π.val π.prop S) *
                polytabloidCoefficient S.val U := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun π _ => by ring

/-- The unique canonical integral straightening coefficient function `c_T : StandardTableau → ℤ`. -/
private noncomputable def straightenCoeff {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) : StandardTableau shape n → ℤ :=
  Classical.choose (exists_integral_straightening T)

private theorem straightenCoeff_spec {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) (U : Tableau shape n) :
    polytabloidCoefficient T U = straightenedCoefficient (straightenCoeff T) U :=
  Classical.choose_spec (exists_integral_straightening T) U

private theorem straightenCoeff_unique {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) {c : StandardTableau shape n → ℤ}
    (hc : ∀ U : Tableau shape n, polytabloidCoefficient T U = straightenedCoefficient c U) :
    c = straightenCoeff T :=
  straightenedCoefficient_inj fun S => (hc S.val).symm.trans (straightenCoeff_spec T S.val)

private theorem straightenCoeff_colPerm {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) (κ : ColPerm shape) (S : StandardTableau shape n) :
    straightenCoeff (κ.val.symm.trans T) S =
      (Equiv.Perm.sign κ.val : ℤ) * straightenCoeff T S := by
  have heq :
      (fun S' => (Equiv.Perm.sign κ.val : ℤ) * straightenCoeff T S') =
        straightenCoeff (κ.val.symm.trans T) := by
    apply straightenCoeff_unique
    intro U
    rw [polytabloidCoefficient_colPerm T U κ, straightenCoeff_spec T U]
    unfold straightenedCoefficient
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => by ring
  exact (congrFun heq S).symm

private theorem abs_straightenCoeff_colPerm {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) (κ : ColPerm shape) (S : StandardTableau shape n) :
    |straightenCoeff (κ.val.symm.trans T) S| = |straightenCoeff T S| := by
  rw [straightenCoeff_colPerm, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign κ.val) with h | h <;> simp [h]

private theorem straightenCoeff_of_standard {shape : YoungDiagram} {n : ℕ}
    (S₀ S : StandardTableau shape n) :
    straightenCoeff S₀.val S = if S = S₀ then 1 else 0 := by
  classical
  let : Fintype (StandardTableau shape n) := Fintype.ofFinite _
  have heq : (fun S' => if S' = S₀ then (1 : ℤ) else 0) = straightenCoeff S₀.val := by
    apply straightenCoeff_unique
    intro U
    unfold straightenedCoefficient
    rw [Finset.sum_eq_single S₀]
    · simp
    · intro S' _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ S₀) hmem
  exact (congrFun heq S).symm

/- ### Part 4: Unconditional `|straightenCoeff T S| ≤ 1` for all hook shapes -/

/-- On a hook shape `(1, 1) ∉ shape.cells`, every cell lies in row `0` or column `0`. -/
private lemma hook_row_or_col_zero {shape : YoungDiagram} (hhook : (1, 1) ∉ shape.cells)
    (x : shape.cells) : x.val.1 = 0 ∨ x.val.2 = 0 := by
  by_contra h
  push Not at h
  exact hhook ((YoungDiagram.mem_cells _).mpr
    (shape.up_left_mem (Nat.one_le_iff_ne_zero.mpr h.1) (Nat.one_le_iff_ne_zero.mpr h.2)
      ((YoungDiagram.mem_cells _).mp x.prop)))

/-- On a hook shape, every column permutation fixes every cell outside column `0`. -/
private lemma hook_colPerm_fix_pos_col {shape : YoungDiagram} (hhook : (1, 1) ∉ shape.cells)
    (κ : ColPerm shape) {x : shape.cells} (hx : x.val.2 ≠ 0) : κ.val x = x := by
  apply Subtype.ext
  have h2 : (κ.val x).val.2 = x.val.2 := κ.prop x
  have h1x : x.val.1 = 0 := (hook_row_or_col_zero hhook x).resolve_right hx
  have h1κ : (κ.val x).val.1 = 0 :=
    (hook_row_or_col_zero hhook (κ.val x)).resolve_right (h2.symm ▸ hx)
  exact Prod.ext (h1κ.trans h1x.symm) h2

/-- Permutations of a hook shape that fix column `0` (permuting only the tail of row `0`)
preserve every polytabloid identically. -/
private lemma hook_polytabloid_rowTailPerm {shape : YoungDiagram} {n : ℕ}
    (hhook : (1, 1) ∉ shape.cells) (T U : Tableau shape n)
    (ρ : Equiv.Perm shape.cells) (hρ : ∀ x : shape.cells, x.val.2 = 0 → ρ x = x) :
    polytabloidCoefficient (ρ.symm.trans T) U = polytabloidCoefficient T U := by
  classical
  rw [polytabloidCoefficient_precomp, polytabloidCoefficient_eq_sum_colPerm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hrow_eq : ∀ y : shape.cells, ((κ.val * ρ) y).val.1 = (κ.val y).val.1 := by
    intro y
    by_cases hy : y.val.2 = 0
    · simp [Equiv.Perm.mul_apply, hρ y hy]
    · have hρy_ne : (ρ y).val.2 ≠ 0 := by
        intro h0
        have := hρ (ρ y) h0
        have heq : ρ y = y := ρ.injective this
        exact hy (heq ▸ h0)
      have h1 : κ.val (ρ y) = ρ y := hook_colPerm_fix_pos_col hhook κ hρy_ne
      have h2 : κ.val y = y := hook_colPerm_fix_pos_col hhook κ hy
      have hr1 : (ρ y).val.1 = 0 := (hook_row_or_col_zero hhook (ρ y)).resolve_right hρy_ne
      have hr2 : y.val.1 = 0 := (hook_row_or_col_zero hhook y).resolve_right hy
      simp [Equiv.Perm.mul_apply, h1, h2, hr1, hr2]
  simp only [hrow_eq]

/-- On a hook shape, we can sort the row-0 tail `{(0, j) | j ≥ 1}` without changing `e_T`. -/
private lemma hook_exists_rowTail_sorted {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) :
    ∃ ρ : Equiv.Perm shape.cells,
      (∀ x : shape.cells, x.val.2 = 0 → ρ x = x) ∧
      ∀ a b : shape.cells, 1 ≤ a.val.2 → a.val.2 < b.val.2 →
        (ρ.symm.trans T) a < (ρ.symm.trans T) b := by
  classical
  let G : Finset (Equiv.Perm shape.cells) :=
    Finset.univ.filter (fun ρ => ∀ x : shape.cells, x.val.2 = 0 → ρ x = x)
  have h1G : (1 : Equiv.Perm shape.cells) ∈ G := by simp [G]
  obtain ⟨ρ₀, hρ₀G, hmax⟩ := Finset.exists_max_image G
    (fun ρ => colPotential (ρ.symm.trans T)) ⟨1, h1G⟩
  have hρ₀ : ∀ x : shape.cells, x.val.2 = 0 → ρ₀ x = x := (Finset.mem_filter.mp hρ₀G).2
  refine ⟨ρ₀, hρ₀, fun a b ha1 hab_lt => ?_⟩
  by_contra hle
  push Not at hle
  have hab : a ≠ b := fun h => by subst h; omega
  have hval : (ρ₀.symm.trans T) b < (ρ₀.symm.trans T) a :=
    lt_of_le_of_ne hle (fun he => hab ((ρ₀.symm.trans T).injective he).symm)
  let τ : Equiv.Perm shape.cells := Equiv.swap a b
  have hτ_fix : ∀ x : shape.cells, x.val.2 = 0 → τ x = x := by
    intro x hx0
    exact Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega) (fun h => by subst h; omega)
  have hprodG : τ * ρ₀ ∈ G := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun x hx0 => by simp [Equiv.Perm.mul_apply, hρ₀ x hx0, hτ_fix x hx0]⟩
  have hle_max := hmax (τ * ρ₀) hprodG
  have heq_tab : (τ * ρ₀).symm.trans T = τ.symm.trans (ρ₀.symm.trans T) := by
    ext x; rfl
  rw [heq_tab] at hle_max
  -- Swapping a and b strictly increases colPotential.
  have hgt : colPotential (ρ₀.symm.trans T) < colPotential (τ.symm.trans (ρ₀.symm.trans T)) := by
    have hsymm : τ.symm = τ := Equiv.symm_swap a b
    rw [hsymm]
    unfold colPotential
    have hdecomp : ∀ f : shape.cells → ℕ,
        ∑ x : shape.cells, f x = f a + f b + ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
      intro f
      have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ a), ← Finset.add_sum_erase _ f hb]
      ring
    rw [hdecomp (fun x => ((ρ₀.symm.trans T) x : ℕ) * x.val.2),
        hdecomp (fun x => ((τ.trans (ρ₀.symm.trans T)) x : ℕ) * x.val.2)]
    have hrest :
        ∑ x ∈ (Finset.univ.erase a).erase b, ((ρ₀.symm.trans T) x : ℕ) * x.val.2 =
          ∑ x ∈ (Finset.univ.erase a).erase b, ((τ.trans (ρ₀.symm.trans T)) x : ℕ) * x.val.2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    rw [← hrest]
    have hta : (τ.trans (ρ₀.symm.trans T)) a = (ρ₀.symm.trans T) b := by simp [τ]
    have htb : (τ.trans (ρ₀.symm.trans T)) b = (ρ₀.symm.trans T) a := by simp [τ]
    rw [hta, htb]
    have hlt : ((ρ₀.symm.trans T) b : ℕ) < ((ρ₀.symm.trans T) a : ℕ) := hval
    have hprod : ((ρ₀.symm.trans T) a : ℕ) * a.val.2 + ((ρ₀.symm.trans T) b : ℕ) * b.val.2 <
        ((ρ₀.symm.trans T) b : ℕ) * a.val.2 + ((ρ₀.symm.trans T) a : ℕ) * b.val.2 := by
      have hmul : 0 < (((ρ₀.symm.trans T) a : ℕ) - ((ρ₀.symm.trans T) b : ℕ)) *
          (b.val.2 - a.val.2) :=
        Nat.mul_pos (Nat.sub_pos_of_lt hlt) (Nat.sub_pos_of_lt hab_lt)
      zify [Nat.le_of_lt hlt, Nat.le_of_lt hab_lt] at hmul ⊢
      linarith
    omega
  exact absurd hle_max (not_le.mpr hgt)

/-- On a hook shape, if a column-strict and row-tail-sorted tableau places `0` in column `0`,
then it is automatically standard. -/
private lemma hook_isStandard_of_zero_in_col0 {shape : YoungDiagram} {n : ℕ} (hn : 0 < n)
    (hhook : (1, 1) ∉ shape.cells) {T : Tableau shape n}
    (hcol : IsColStrict T)
    (htail : ∀ a b : shape.cells, 1 ≤ a.val.2 → a.val.2 < b.val.2 → T a < T b)
    (hzero : (T.symm ⟨0, hn⟩).val.2 = 0) :
    IsStandard T := by
  refine ⟨fun a b hrow hlt => ?_, hcol⟩
  have hrow0 : a.val.1 = 0 := by
    have hb_pos : b.val.2 ≠ 0 := by omega
    have hb0 : b.val.1 = 0 := (hook_row_or_col_zero hhook b).resolve_right hb_pos
    exact hrow.trans hb0
  by_cases ha0 : a.val.2 = 0
  · -- a = (0, 0); since 0 is in column 0 and T is column-strict, T (0, 0) = 0 < T b.
    have ha_zero : T a = ⟨0, hn⟩ := by
      let z := T.symm ⟨0, hn⟩
      have hz_eq : z = a := by
        apply Subtype.ext
        apply Prod.ext
        · by_contra hne
          have hpos : a.val.1 < z.val.1 := by omega
          have hlt0 : T a < T z := hcol a z (ha0.trans hzero.symm) hpos
          simp only [z, Equiv.apply_symm_apply] at hlt0
          exact Nat.not_lt_zero (T a : ℕ) hlt0
        · exact hzero.trans ha0.symm
      rw [← hz_eq]
      simp [z]
    rw [ha_zero]
    have hab : a ≠ b := fun h => by subst h; omega
    have hne0 : T b ≠ ⟨0, hn⟩ := fun h => hab (T.injective (ha_zero.trans h.symm))
    show (0 : ℕ) < (T b : ℕ)
    exact Nat.pos_of_ne_zero (fun h0 => hne0 (Fin.ext h0))
  · exact htail a b (Nat.one_le_iff_ne_zero.mpr ha0) hlt

/-- Complete unconditional discharge of all hook shapes (`(1, 1) ∉ shape.cells`): every
straightening coefficient lies in `{-1, 0, 1}`. -/
private theorem straightenCoeff_hook_abs_le_one {shape : YoungDiagram} {n : ℕ} (hn : 0 < n)
    (hhook : (1, 1) ∉ shape.cells) (T : Tableau shape n) (S : StandardTableau shape n) :
    |straightenCoeff T S| ≤ 1 := by
  classical
  let : Fintype (StandardTableau shape n) := Fintype.ofFinite _
  -- Step 1: column-sort T to T₁, then row-tail-sort T₁ to T₂.
  obtain ⟨κ, hcol1⟩ := exists_colStrict_perm T
  let T₁ := κ.val.symm.trans T
  obtain ⟨ρ, hρ_fix, htail2⟩ := hook_exists_rowTail_sorted T₁
  let T₂ := ρ.symm.trans T₁
  have hcol2 : IsColStrict T₂ := by
    intro a b hcab hlt
    have ha0 : a.val.2 = 0 := by
      by_contra hne
      have ha1 := (hook_row_or_col_zero hhook a).resolve_right hne
      have hb1 := (hook_row_or_col_zero hhook b).resolve_right (hcab ▸ hne)
      omega
    have hb0 : b.val.2 = 0 := hcab.symm.trans ha0
    have hρa : ρ.symm a = a := ρ.injective (by simp [hρ_fix a ha0])
    have hρb : ρ.symm b = b := ρ.injective (by simp [hρ_fix b hb0])
    change T₁ (ρ.symm a) < T₁ (ρ.symm b)
    rw [hρa, hρb]
    exact hcol1 a b hcab hlt
  have habs_eq : |straightenCoeff T S| = |straightenCoeff T₂ S| := by
    have h1 : |straightenCoeff T₁ S| = |straightenCoeff T S| := abs_straightenCoeff_colPerm T κ S
    have h2 : straightenCoeff T₂ = straightenCoeff T₁ := by
      apply straightenCoeff_unique
      intro U
      rw [← hook_polytabloid_rowTailPerm hhook T₁ U ρ hρ_fix]
      exact straightenCoeff_spec T₂ U
    rw [← h1, h2]
  rw [habs_eq]
  -- Case split on whether label 0 is in column 0 of T₂.
  by_cases hzero : (T₂.symm ⟨0, hn⟩).val.2 = 0
  · -- Case A: T₂ is already standard!
    have hstd : IsStandard T₂ := hook_isStandard_of_zero_in_col0 hn hhook hcol2 htail2 hzero
    rw [straightenCoeff_of_standard ⟨T₂, hstd⟩ S]
    split_ifs <;> norm_num
  · -- Case B: label 0 is in row 0, col ≥ 1, so by row-tail sorting it must be at (0, 1).
    let z := T₂.symm ⟨0, hn⟩
    have hz_row : z.val.1 = 0 := (hook_row_or_col_zero hhook z).resolve_right hzero
    have h01 : (0, 1) ∈ shape.cells := by
      rw [YoungDiagram.mem_cells]
      exact shape.up_left_mem (Nat.zero_le _) (Nat.one_le_iff_ne_zero.mpr hzero)
        ((YoungDiagram.mem_cells _).mp z.prop)
    have hz_eq : z = ⟨(0, 1), h01⟩ := by
      apply Subtype.ext
      apply Prod.ext hz_row
      by_contra hne1
      dsimp only at hne1
      have hz2 : z.val.2 ≠ 0 := hzero
      have hgt1 : 1 < z.val.2 := by omega
      have hlt0 : T₂ ⟨(0, 1), h01⟩ < T₂ z := htail2 ⟨(0, 1), h01⟩ z le_rfl hgt1
      simp only [z, Equiv.apply_symm_apply] at hlt0
      exact Nat.not_lt_zero _ hlt0
    -- Apply a single Garnir relation on X = col0 ∪ {(0, 1)}.
    let b01 : shape.cells := ⟨(0, 1), h01⟩
    let A : Finset shape.cells := Finset.univ.filter (fun x : shape.cells => x.val.2 = 0)
    let X : Finset shape.cells := insert b01 A
    have hb01_notA : b01 ∉ A := by simp [A, b01]
    have hA_card : A.card = shape.colLen 0 := by
      have hbij : A = (Finset.range (shape.colLen 0)).attach.image
          (fun i => ⟨(i.val, 0), (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp i.prop))⟩) := by
        ext x
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hx0
          have hlt : x.val.1 < shape.colLen 0 := by
            rw [← hx0]
            exact YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp x.prop)
          exact ⟨x.val.1, hlt, Subtype.ext (Prod.ext rfl hx0.symm)⟩
        · rintro ⟨i, _, rfl⟩; rfl
      rw [hbij, Finset.card_image_of_injective _ (fun i j h => Subtype.ext (by
        have := congrArg (fun u : shape.cells => u.val.1) h; simpa using this))]
      simp
    have hX_card : shape.colLen 0 < X.card := by
      rw [Finset.card_insert_of_notMem hb01_notA, hA_card]
      omega
    have hX_col : ∀ x ∈ X, shape.colLen x.val.2 ≤ shape.colLen 0 := by
      intro x _
      exact shape.colLen_anti 0 x.val.2 (Nat.zero_le _)
    -- Explicit right coset transversal R = {1} ∪ {swap a b01 | a ∈ A}.
    let swapA : shape.cells → SupportPerm X := fun a =>
      if ha : a ∈ A then
        ⟨Equiv.swap a b01, fun y hy =>
          Equiv.swap_apply_of_ne_of_ne
            (fun h => hy (h ▸ Finset.mem_insert_of_mem ha))
            (fun h => hy (h ▸ Finset.mem_insert_self b01 A))⟩
      else 1
    let R : Finset (SupportPerm X) := insert 1 (A.image swapA)
    have hswapA_ne1 : ∀ a ∈ A, swapA a ≠ 1 := by
      intro a ha heq
      have hne_ab : a ≠ b01 := fun h => hb01_notA (h ▸ ha)
      have hval := congrArg (fun (w : SupportPerm X) => w.val b01) heq
      simp [swapA, ha] at hval
      exact hne_ab hval
    have hswapA_inj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, swapA a₁ = swapA a₂ → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ heq
      have hval := congrArg (fun (w : SupportPerm X) => w.val b01) heq
      simpa [swapA, ha₁, ha₂] using hval
    have hR_uniq : ∀ ω : SupportPerm X,
        ∃! p : (ColPerm shape ⊓ SupportPerm X : Subgroup _) × R,
          (p.1.val : Equiv.Perm shape.cells) * p.2.val.val = ω.val := by
      intro ω
      -- The representative π is uniquely determined by ω⁻¹ b01 ∈ X = insert b01 A.
      let t := ω.val.symm b01
      have htX : t ∈ X := by
        have := supportPerm_mem_of_mem ω⁻¹ (Finset.mem_insert_self b01 A)
        simpa [t] using this
      let π : SupportPerm X := if t = b01 then 1 else swapA t
      have hπR : π ∈ R := by
        by_cases htb : t = b01
        · simp [π, R, htb]
        · have htA : t ∈ A := (Finset.mem_insert.mp htX).resolve_left htb
          simp only [π, htb, ↓reduceIte, R]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, htA, rfl⟩)
      have hπ_inv : π.val.symm b01 = t := by
        by_cases htb : t = b01
        · simp [π, htb]; rfl
        · have htA : t ∈ A := (Finset.mem_insert.mp htX).resolve_left htb
          simp [π, htb, swapA, htA]
      let hval : Equiv.Perm shape.cells := ω.val * π.val⁻¹
      have hh_supp : hval ∈ SupportPerm X :=
        (SupportPerm X).mul_mem ω.prop ((SupportPerm X).inv_mem π.prop)
      have hh_fix : hval b01 = b01 := by
        simp [hval, Equiv.Perm.mul_apply, hπ_inv, t]
      have hh_col : hval ∈ ColPerm shape := by
        intro x
        by_cases hxA : x ∈ A
        · have hmem : hval x ∈ X := supportPerm_mem_of_mem ⟨hval, hh_supp⟩ (Finset.mem_insert_of_mem hxA)
          have hneb : hval x ≠ b01 := fun he => hb01_notA ((hval.injective (he.trans hh_fix.symm)) ▸ hxA)
          have hmemA : hval x ∈ A := (Finset.mem_insert.mp hmem).resolve_left hneb
          simp only [A, Finset.mem_filter] at hxA hmemA
          exact hmemA.2.trans hxA.2.symm
        · by_cases hxb : x = b01
          · rw [hxb, hh_fix]
          · have hxnotX : x ∉ X := by simp [X, hxb, hxA]
            rw [hh_supp x hxnotX]
      refine ⟨(⟨hval, ⟨hh_col, hh_supp⟩⟩, ⟨π, hπR⟩), ?_, ?_⟩
      · simp [hval]
      · rintro ⟨h₂, ⟨π₂, hπ₂R⟩⟩ h₂eq
        have hh₂_fix : h₂.val b01 = b01 :=
          hook_colPerm_fix_pos_col hhook ⟨h₂.val, h₂.prop.1⟩ (by simp [b01])
        have hπ₂_inv : π₂.val.symm b01 = t := by
          have h1 : (h₂.val * π₂.val).symm b01 = t := by
            rw [h₂eq]
          have h2 : (h₂.val * π₂.val).symm b01 = π₂.val.symm (h₂.val.symm b01) := rfl
          have hh₂s : h₂.val.symm b01 = b01 := h₂.val.injective (by simp [hh₂_fix])
          rw [h2, hh₂s] at h1
          exact h1
        have hπ_eq : π₂ = π := by
          rcases Finset.mem_insert.mp hπ₂R with rfl | himg
          · have htb : t = b01 := by
              change b01 = t at hπ₂_inv
              exact hπ₂_inv.symm
            simp [π, htb]
          · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp himg
            have hta : a = t := by simpa [swapA, haA] using hπ₂_inv
            have htb : t ≠ b01 := fun h => hb01_notA (by rw [← h, ← hta]; exact haA)
            simp [π, htb, hta]
        have hh_eq : h₂ = ⟨hval, ⟨hh_col, hh_supp⟩⟩ := by
          apply Subtype.ext
          have hπval : π₂.val = π.val := congrArg Subtype.val hπ_eq
          have h₂eq' : h₂.val * π.val = ω.val := hπval ▸ h₂eq
          exact mul_right_cancel (h₂eq'.trans (by simp [hval]))
        exact Prod.ext hh_eq (Subtype.ext hπ_eq)
    -- For each a ∈ A, swapping a with b01 puts 0 into column 0, then col-sorting + row-tail-sorting
    -- gives a standard tableau S_a whose column-0 set uniquely identifies a!
    have hterm_std : ∀ a ∈ A, ∃ (Sa : StandardTableau shape n) (ε : ℤ),
        |ε| = 1 ∧
        (∀ x : shape.cells, x ∈ A ↔ T₂.symm (Sa.val x) ∈ insert b01 (A.erase a)) ∧
        (∀ U : Tableau shape n,
          polytabloidCoefficient ((swapA a).val.symm.trans T₂) U =
            ε * polytabloidCoefficient Sa.val U) := by
      intro a haA
      let Ta := (swapA a).val.symm.trans T₂
      obtain ⟨κa, hcola⟩ := exists_colStrict_perm Ta
      let Ta1 := κa.val.symm.trans Ta
      obtain ⟨ρa, hρa_fix, htaila⟩ := hook_exists_rowTail_sorted Ta1
      let Ta2 := ρa.symm.trans Ta1
      have hcol2a : IsColStrict Ta2 := by
        intro x y hcxy hlt
        have hx0 : x.val.2 = 0 := by
          by_contra hne
          have hx1 := (hook_row_or_col_zero hhook x).resolve_right hne
          have hy1 := (hook_row_or_col_zero hhook y).resolve_right (hcxy ▸ hne)
          omega
        have hy0 : y.val.2 = 0 := hcxy.symm.trans hx0
        have hρx : ρa.symm x = x := ρa.injective (by simp [hρa_fix x hx0])
        have hρy : ρa.symm y = y := ρa.injective (by simp [hρa_fix y hy0])
        change Ta1 (ρa.symm x) < Ta1 (ρa.symm y)
        rw [hρx, hρy]
        exact hcola x y hcxy hlt
      have hzero_a : (Ta2.symm ⟨0, hn⟩).val.2 = 0 := by
        have hTa_a : Ta a = ⟨0, hn⟩ := by
          change T₂ ((swapA a).val.symm a) = ⟨0, hn⟩
          simp only [swapA, haA, ↓reduceDIte, Equiv.symm_swap, Equiv.swap_apply_left]
          have hb_eq : b01 = z := hz_eq.symm
          rw [hb_eq]
          exact Equiv.apply_symm_apply T₂ ⟨0, hn⟩
        have h1 : Ta1 (κa.val a) = ⟨0, hn⟩ := by simp [Ta1, hTa_a]
        have hκa0 : (κa.val a).val.2 = 0 := by
          rw [κa.prop a]
          exact (Finset.mem_filter.mp haA).2
        have hρ_fix_ka : ρa.symm (κa.val a) = κa.val a :=
          ρa.injective (by simp [hρa_fix _ hκa0])
        have h2 : Ta2 (κa.val a) = ⟨0, hn⟩ := by simp [Ta2, hρ_fix_ka, h1]
        have h3 : Ta2.symm ⟨0, hn⟩ = κa.val a := Ta2.injective (by simp [h2])
        rw [h3]
        exact hκa0
      have hstda : IsStandard Ta2 := hook_isStandard_of_zero_in_col0 hn hhook hcol2a htaila hzero_a
      refine ⟨⟨Ta2, hstda⟩, (Equiv.Perm.sign κa.val : ℤ), ?_, ?_, ?_⟩
      · rcases Int.units_eq_one_or (Equiv.Perm.sign κa.val) with h | h <;> simp [h]
      · intro x
        have hmem_iff : x ∈ A ↔ x.val.2 = 0 := by simp [A]
        rw [hmem_iff]
        have hswap_symm : (swapA a).val.symm = Equiv.swap a b01 := by
          simp [swapA, haA]
        have hval_Ta2 : T₂.symm (Ta2 x) = Equiv.swap a b01 (κa.val.symm (ρa.symm x)) := by
          simp [Ta2, Ta1, Ta, hswap_symm]
        rw [hval_Ta2]
        constructor
        · intro hx0
          have hρx : ρa.symm x = x := ρa.injective (by simp [hρa_fix x hx0])
          rw [hρx]
          have hκx0 : (κa.val.symm x).val.2 = 0 := ((κa⁻¹).prop x).trans hx0
          have hκxA : κa.val.symm x ∈ A := by simp [A, hκx0]
          by_cases hxa : κa.val.symm x = a
          · rw [hxa, Equiv.swap_apply_left]; exact Finset.mem_insert_self _ _
          · have hxb : κa.val.symm x ≠ b01 := fun h => hb01_notA (h ▸ hκxA)
            rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxa, hκxA⟩)
        · intro hmem
          by_contra hx0
          have hρx_ne : (ρa.symm x).val.2 ≠ 0 := by
            intro h0
            have h1 := hρa_fix (ρa.symm x) h0
            simp at h1
            exact hx0 (h1 ▸ h0)
          have hκ_fix : κa.val.symm (ρa.symm x) = ρa.symm x :=
            hook_colPerm_fix_pos_col hhook κa⁻¹ hρx_ne
          rw [hκ_fix] at hmem
          have hne_a : ρa.symm x ≠ a := fun h => by
            have := (Finset.mem_filter.mp haA).2
            exact hρx_ne (h ▸ this)
          by_cases hxb : ρa.symm x = b01
          · rw [hxb, Equiv.swap_apply_right] at hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact hb01_notA (h1 ▸ haA)
            · exact (Finset.mem_erase.mp h2).1 rfl
          · rw [Equiv.swap_apply_of_ne_of_ne hne_a hxb] at hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact hxb h1
            · exact hρx_ne (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2
      · intro U
        have h1 := polytabloidCoefficient_colPerm Ta U κa
        have h2 := hook_polytabloid_rowTailPerm hhook Ta1 U ρa hρa_fix
        have hsq : (Equiv.Perm.sign κa.val : ℤ) * (Equiv.Perm.sign κa.val : ℤ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign κa.val) with hs | hs <;> simp [hs]
        calc
          polytabloidCoefficient Ta U
            = ((Equiv.Perm.sign κa.val : ℤ) * (Equiv.Perm.sign κa.val : ℤ)) *
                polytabloidCoefficient Ta U := by rw [hsq, one_mul]
          _ = (Equiv.Perm.sign κa.val : ℤ) * polytabloidCoefficient Ta1 U := by
                rw [mul_assoc, ← h1]
          _ = (Equiv.Perm.sign κa.val : ℤ) * polytabloidCoefficient Ta2 U := by rw [h2]
    choose Sa εa hεa hSa_col hSa_eq using hterm_std
    -- The standard tableaux Sa are pairwise distinct for distinct a ∈ A!
    have hSa_inj : ∀ a₁ (ha₁ : a₁ ∈ A), ∀ a₂ (ha₂ : a₂ ∈ A),
        Sa a₁ ha₁ = Sa a₂ ha₂ → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ heq
      by_contra hne
      have h1 : a₁ ∉ insert b01 (A.erase a₁) := by
        simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
          or_false]
        exact fun h => hb01_notA (h ▸ ha₁)
      have h2 : a₁ ∈ insert b01 (A.erase a₂) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, ha₁⟩)
      -- Pick x with T₂.symm ((Sa a₂ ha₂).val x) = a₁.
      let x := (Sa a₂ ha₂).val.symm (T₂ a₁)
      have hx2 : T₂.symm ((Sa a₂ ha₂).val x) = a₁ := by simp [x]
      have hxA : x ∈ A := (hSa_col a₂ ha₂ x).mpr (hx2 ▸ h2)
      have hx1 : T₂.symm ((Sa a₁ ha₁).val x) ∈ insert b01 (A.erase a₁) :=
        (hSa_col a₁ ha₁ x).mp hxA
      rw [heq, hx2] at hx1
      exact h1 hx1
    -- Combine via Garnir identity to get the exact standard expansion of T₂!
    let c₂ : StandardTableau shape n → ℤ := fun S' =>
      ∑ a ∈ A.attach, if S' = Sa a.val a.prop then εa a.val a.prop else 0
    have hc₂_eq : c₂ = straightenCoeff T₂ := by
      apply straightenCoeff_unique
      intro U
      have hgarnir := garnir_coset_sum_eq_zero T₂ U X (shape.colLen 0) hX_card hX_col R hR_uniq
      have h1not : (1 : SupportPerm X) ∉ A.image swapA := by
        intro hmem
        obtain ⟨a, haA, h1⟩ := Finset.mem_image.mp hmem
        exact hswapA_ne1 a haA h1
      rw [Finset.sum_insert h1not] at hgarnir
      have h1term :
          (Equiv.Perm.sign (1 : SupportPerm X).val : ℤ) *
              polytabloidCoefficient ((1 : SupportPerm X).val.symm.trans T₂) U =
            polytabloidCoefficient T₂ U := by
        have h1eq : ((1 : SupportPerm X).val.symm.trans T₂) = T₂ := by ext x; rfl
        rw [h1eq]; simp
      rw [h1term] at hgarnir
      have hT2_sum :
          polytabloidCoefficient T₂ U =
            -(∑ π ∈ A.image swapA,
              (Equiv.Perm.sign π.val : ℤ) * polytabloidCoefficient (π.val.symm.trans T₂) U) :=
        eq_neg_of_add_eq_zero_left hgarnir
      rw [hT2_sum, Finset.sum_image hswapA_inj, ← Finset.sum_neg_distrib, ← Finset.sum_attach A]
      unfold straightenedCoefficient
      calc
        ∑ a ∈ A.attach,
            -((Equiv.Perm.sign (swapA a.val).val : ℤ) *
              polytabloidCoefficient ((swapA a.val).val.symm.trans T₂) U)
          = ∑ a ∈ A.attach, εa a.val a.prop * polytabloidCoefficient (Sa a.val a.prop).val U := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have hne_ab : a.val ≠ b01 := fun h => hb01_notA (h ▸ a.prop)
              have hsign_sw : (Equiv.Perm.sign (swapA a.val).val : ℤ) = -1 := by
                simp [swapA, a.prop, Equiv.Perm.sign_swap hne_ab]
              rw [hsign_sw, hSa_eq a.val a.prop U]
              ring
        _ = ∑ S' : StandardTableau shape n, c₂ S' * polytabloidCoefficient S'.val U := by
              simp only [c₂, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single (Sa a.val a.prop)]
              · simp
              · intro S' _ hne; simp [hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [← congrFun hc₂_eq S]
    -- At most one a ∈ A has Sa a = S, so |c₂ S| ≤ 1!
    by_cases hex : ∃ a : {x // x ∈ A}, S = Sa a.val a.prop
    · obtain ⟨a₀, ha₀⟩ := hex
      have hval : c₂ S = εa a₀.val a₀.prop := by
        dsimp only [c₂]
        rw [Finset.sum_eq_single a₀]
        · simp [ha₀]
        · intro a _ hne
          have hneS : S ≠ Sa a.val a.prop := fun h =>
            hne (Subtype.ext (hSa_inj a.val a.prop a₀.val a₀.prop (h.symm.trans ha₀)))
          simp [hneS]
        · intro hmem; exact absurd (Finset.mem_attach A a₀) hmem
      rw [hval, hεa a₀.val a₀.prop]
    · push Not at hex
      have hval : c₂ S = 0 := by
        dsimp only [c₂]
        refine Finset.sum_eq_zero fun a _ => by simp [hex a]
      rw [hval]
      norm_num

/- ### Part 5: Orthogonal non-hook hypotheses and main reduction theorem -/

private lemma card_ge_four_of_mem_one_one {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) (h11 : (1, 1) ∈ shape.cells) : 4 ≤ n := by
  have hcard : shape.cells.card = n := by
    have := Fintype.card_congr T
    simpa [Fintype.card_coe] using this
  have hsub : ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℕ × ℕ)) ⊆ shape.cells := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [YoungDiagram.mem_cells]
    have h11' : (1, 1) ∈ shape := (YoungDiagram.mem_cells _).mp h11
    rcases hp with rfl | rfl | rfl | rfl
    · exact shape.up_left_mem (by omega) (by omega) h11'
    · exact shape.up_left_mem (by omega) (by omega) h11'
    · exact shape.up_left_mem (by omega) (by omega) h11'
    · exact h11'
  have hle := Finset.card_le_card hsub
  have hc4 : ({(0, 0), (0, 1), (1, 0), (1, 1)} : Finset (ℕ × ℕ)).card = 4 := by decide
  omega

private lemma card_ge_five_of_col3 {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) (h11 : (1, 1) ∈ shape.cells) (hcol3 : 3 ≤ shape.colLen 0) :
    5 ≤ n := by
  have hcard : shape.cells.card = n := by
    have := Fintype.card_congr T
    simpa [Fintype.card_coe] using this
  have h20 : (2, 0) ∈ shape := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have h11' : (1, 1) ∈ shape := (YoungDiagram.mem_cells _).mp h11
  have hsub : ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} : Finset (ℕ × ℕ)) ⊆ shape.cells := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [YoungDiagram.mem_cells]
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact shape.up_left_mem (by omega) (by omega) h11'
    · exact shape.up_left_mem (by omega) (by omega) h11'
    · exact shape.up_left_mem (by omega) (by omega) h11'
    · exact h11'
    · exact h20
  have hle := Finset.card_le_card hsub
  have hc5 : ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} : Finset (ℕ × ℕ)).card = 5 := by decide
  omega

private lemma card_ge_six_of_row3_col3 {shape : YoungDiagram} {n : ℕ}
    (T : Tableau shape n) (h11 : (1, 1) ∈ shape.cells)
    (hrow3 : 3 ≤ shape.rowLen 0) (hcol3 : 3 ≤ shape.colLen 0) :
    6 ≤ n := by
  have hcard : shape.cells.card = n := by
    have := Fintype.card_congr T
    simpa [Fintype.card_coe] using this
  have h20 : (2, 0) ∈ shape := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have h02 : (0, 2) ∈ shape := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have h11' : (1, 1) ∈ shape := (YoungDiagram.mem_cells _).mp h11
  have hsub :
      ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} : Finset (ℕ × ℕ)) ⊆ shape.cells := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [YoungDiagram.mem_cells]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact shape.up_left_mem (by omega) (by omega) h11'
    · exact shape.up_left_mem (by omega) (by omega) h11'
    · exact h02
    · exact shape.up_left_mem (by omega) (by omega) h11'
    · exact h11'
    · exact h20
  have hle := Finset.card_le_card hsub
  have hc6 :
      ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} : Finset (ℕ × ℕ)).card = 6 := by decide
  omega

/-- Two-row non-hook shapes (`colLen 0 = 2`, `4 ≤ n`, Temperley-Lieb / Catalan regime):
for any column-strict tableau `T`, the unique integral solution `c` to the triangular
standard-tabloid system satisfies `|c S| ≤ n ^ (C * n)`. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ n : ℕ, 4 ≤ n →
      ∀ (shape : YoungDiagram), shape.colLen 0 = 2 → (1, 1) ∈ shape.cells →
        ∀ (T : Tableau shape n),
          (∀ a b : shape.cells, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b) →
          ∀ (c : StandardTableau shape n → ℤ),
            (∀ S' : StandardTableau shape n,
              polytabloidCoefficient T S'.val = straightenedCoefficient c S'.val) →
            ∀ S : StandardTableau shape n, |c S| ≤ (n : ℤ) ^ (C * n)

/-- Two-column non-hook shapes with at least 3 rows (`rowLen 0 = 2`, `3 ≤ colLen 0`, `5 ≤ n`,
dual exterior-square regime): for any column-strict tableau `T`, the unique integral solution `c`
to the triangular standard-tabloid system satisfies `|c S| ≤ n ^ (C * n)`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ n : ℕ, 5 ≤ n →
      ∀ (shape : YoungDiagram), shape.rowLen 0 = 2 → 3 ≤ shape.colLen 0 → (1, 1) ∈ shape.cells →
        ∀ (T : Tableau shape n),
          (∀ a b : shape.cells, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b) →
          ∀ (c : StandardTableau shape n → ℤ),
            (∀ S' : StandardTableau shape n,
              polytabloidCoefficient T S'.val = straightenedCoefficient c S'.val) →
            ∀ S : StandardTableau shape n, |c S| ≤ (n : ℤ) ^ (C * n)

/-- General interior shapes (`3 ≤ rowLen 0`, `3 ≤ colLen 0`, `(1, 1) ∈ shape.cells`, `6 ≤ n`):
for any column-strict tableau `T`, the unique integral solution `c` to the triangular
standard-tabloid system satisfies `|c S| ≤ n ^ (C * n)`. -/
def H3 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ n : ℕ, 6 ≤ n →
      ∀ (shape : YoungDiagram),
        3 ≤ shape.rowLen 0 → 3 ≤ shape.colLen 0 → (1, 1) ∈ shape.cells →
        ∀ (T : Tableau shape n),
          (∀ a b : shape.cells, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b) →
          ∀ (c : StandardTableau shape n → ℤ),
            (∀ S' : StandardTableau shape n,
              polytabloidCoefficient T S'.val = straightenedCoefficient c S'.val) →
            ∀ S : StandardTableau shape n, |c S| ≤ (n : ℤ) ^ (C * n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_86067.main := by
  rintro ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩ ⟨C₃, hC₃, h3⟩
  let C := max (max C₁ C₂) C₃
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_trans (le_max_left C₁ C₂) (le_max_left _ C₃))
  refine ⟨C, hC_pos, fun n hn shape T => ?_⟩
  refine ⟨straightenCoeff T, straightenCoeff_spec T, fun S => ?_⟩
  have hpow_mono : ∀ {D : ℕ}, D ≤ C → (n : ℤ) ^ (D * n) ≤ (n : ℤ) ^ (C * n) := by
    intro D hDC
    exact pow_le_pow_right₀ (by omega) (Nat.mul_le_mul_right n hDC)
  by_cases h11 : (1, 1) ∈ shape.cells
  · -- Non-hook shape: column-sort T and dispatch to H1, H2, or H3.
    obtain ⟨κ, hcol⟩ := exists_colStrict_perm T
    rw [← abs_straightenCoeff_colPerm T κ S]
    let T' := κ.val.symm.trans T
    have hspec' : ∀ S' : StandardTableau shape n,
        polytabloidCoefficient T' S'.val = straightenedCoefficient (straightenCoeff T') S'.val :=
      fun S' => straightenCoeff_spec T' S'.val
    have h11' : (1, 1) ∈ shape := (YoungDiagram.mem_cells _).mp h11
    have hcol2 : 2 ≤ shape.colLen 0 := by
      have h10 : (1, 0) ∈ shape := shape.up_left_mem le_rfl (by omega) h11'
      have := YoungDiagram.mem_iff_lt_colLen.mp h10
      omega
    have hrow2 : 2 ≤ shape.rowLen 0 := by
      have h01 : (0, 1) ∈ shape := shape.up_left_mem (by omega) le_rfl h11'
      have := YoungDiagram.mem_iff_lt_rowLen.mp h01
      omega
    by_cases hc2 : shape.colLen 0 = 2
    · have hn4 : 4 ≤ n := card_ge_four_of_mem_one_one T h11
      exact (h1 n hn4 shape hc2 h11 T' hcol (straightenCoeff T') hspec' S).trans
        (hpow_mono (le_trans (le_max_left C₁ C₂) (le_max_left _ C₃)))
    · have hcol3 : 3 ≤ shape.colLen 0 := by omega
      by_cases hr2 : shape.rowLen 0 = 2
      · have hn5 : 5 ≤ n := card_ge_five_of_col3 T h11 hcol3
        exact (h2 n hn5 shape hr2 hcol3 h11 T' hcol (straightenCoeff T') hspec' S).trans
          (hpow_mono (le_trans (le_max_right C₁ C₂) (le_max_left _ C₃)))
      · have hrow3 : 3 ≤ shape.rowLen 0 := by omega
        have hn6 : 6 ≤ n := card_ge_six_of_row3_col3 T h11 hrow3 hcol3
        exact (h3 n hn6 shape hrow3 hcol3 h11 T' hcol (straightenCoeff T') hspec' S).trans
          (hpow_mono (le_max_right _ C₃))
  · -- Hook shape: unconditionally bounded by 1 ≤ n ^ (C * n).
    have hhook := straightenCoeff_hook_abs_le_one (by omega) h11 T S
    have h1le : (1 : ℤ) ≤ (n : ℤ) ^ (C * n) :=
      one_le_pow₀ (by omega : (1 : ℤ) ≤ (n : ℤ))
    exact hhook.trans h1le

end OMA.R_mo_86067_R1
