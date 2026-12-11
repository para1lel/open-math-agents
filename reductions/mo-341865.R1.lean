import OMAStatements.S_mo_341865

-- Reduction mo-341865.R1 of Diameter of finite rational matrix groups
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_341865_R1

open Filter OMA.S_mo_341865
open scoped Pointwise

/-- A uniform bound for word lengths when inverse generators are allowed. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ D : ℕ, (D : ℝ) ≤ Real.exp (ε * n * Real.log n) ∧
      ∀ S : Set (Matrix.GeneralLinearGroup (Fin n) ℚ),
        (Subgroup.closure S : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)).Finite →
        ∀ g ∈ Subgroup.closure S,
          ∃ j ≤ D, g ∈ (S ∪ S⁻¹) ^ j

/-- A uniform bound on the orders of finite-order rational matrices. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ E : ℕ, 1 ≤ E ∧ (E : ℝ) ≤ Real.exp (ε * n * Real.log n) ∧
      ∀ g : Matrix.GeneralLinearGroup (Fin n) ℚ, 0 < orderOf g → orderOf g ≤ E

lemma positiveLength {G : Type*} [Group G] {S : Set G} {E : ℕ}
    (hE : 1 ≤ E) (hS : (Subgroup.closure S : Set G).Finite)
    (hOrder : ∀ s : G, 0 < orderOf s → orderOf s ≤ E)
    {j : ℕ} {g : G} (hg : g ∈ (S ∪ S⁻¹) ^ j) :
    ∃ i ≤ j * E, g ∈ S ^ i := by
  have : Finite (Subgroup.closure S) := hS.to_subtype
  have hLetter : ∀ b ∈ S ∪ S⁻¹, ∃ k ≤ E, b ∈ S ^ k := by
    intro b hb
    rcases hb with hb | hb
    · exact ⟨1, hE, by simpa using hb⟩
    · have hinv : b⁻¹ ∈ S := hb
      let s : Subgroup.closure S := ⟨b⁻¹, Subgroup.subset_closure hinv⟩
      have hpos : 0 < orderOf b⁻¹ := by
        have hSame : orderOf b⁻¹ = orderOf s :=
          orderOf_injective (Subgroup.closure S).subtype Subtype.coe_injective s
        rw [hSame]
        exact (isOfFinOrder_of_finite s).orderOf_pos
      have hpow : b⁻¹ ^ (orderOf b⁻¹ - 1) = b := by
        have hMul : b⁻¹ ^ (orderOf b⁻¹ - 1) * b⁻¹ = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        simpa only [inv_inv] using (inv_eq_of_mul_eq_one_left hMul).symm
      refine ⟨orderOf b⁻¹ - 1, (Nat.sub_le _ _).trans (hOrder _ hpos), ?_⟩
      exact Eq.mp (congrArg (fun x : G => x ∈ S ^ (orderOf b⁻¹ - 1)) hpow)
        (Set.pow_mem_pow hinv)
  induction j generalizing g with
  | zero => exact ⟨0, by simp, by simpa using hg⟩
  | succ j ih =>
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨i, hi, ha'⟩ := ih ha
    obtain ⟨k, hk, hb'⟩ := hLetter b hb
    refine ⟨i + k, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hi hk
    · rw [pow_add]
      exact Set.mul_mem_mul ha' hb'

lemma directedDiameter_le_of_words {G : Type*} [Group G] {S : Set G} {K : ℕ}
    (hWords : ∀ g ∈ Subgroup.closure S, ∃ j ≤ K, g ∈ S ^ j) : directedDiameter S ≤ K := by
  have hSubset (j : ℕ) : S ^ j ⊆ (Subgroup.closure S : Set G) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      intro g hg
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
      exact (Subgroup.closure S).mul_mem (ih ha) (Subgroup.subset_closure hb)
  unfold directedDiameter
  apply csInf_le'
  change (⋃ i ∈ Set.Iic K, S ^ i) = (Subgroup.closure S : Set G)
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun i _ => hSubset i
  · intro g hg
    obtain ⟨j, hj, hgj⟩ := hWords g hg
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, hgj⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_341865.main := by
  intro hSymmetric hOrder
  left
  intro ε hε
  filter_upwards [hSymmetric (ε / 2) (by positivity), hOrder (ε / 2) (by positivity)] with n hD hE
  obtain ⟨D, hDreal, hWords⟩ := hD
  obtain ⟨E, hEpos, hEreal, hOrders⟩ := hE
  have hDiameter : rationalDiameter n ≤ D * E := by
    unfold rationalDiameter
    refine csSup_le ?_ ?_
    · refine ⟨directedDiameter (∅ : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)), ∅, ?_, rfl⟩
      simp
    · rintro k ⟨S, hS, rfl⟩
      apply directedDiameter_le_of_words
      intro g hg
      obtain ⟨j, hj, hgj⟩ := hWords S hS g hg
      obtain ⟨i, hi, hgi⟩ := positiveLength hEpos hS hOrders hgj
      exact ⟨i, hi.trans (Nat.mul_le_mul_right E hj), hgi⟩
  have hProduct : ((D * E : ℕ) : ℝ) ≤ Real.exp (ε * n * Real.log n) := by
    rw [Nat.cast_mul]
    calc
      (D : ℝ) * E ≤ Real.exp (ε / 2 * n * Real.log n) *
          Real.exp (ε / 2 * n * Real.log n) := by
        exact mul_le_mul hDreal hEreal (by positivity) (by positivity)
      _ = Real.exp (ε * n * Real.log n) := by rw [← Real.exp_add]; congr 1; ring
  exact (by exact_mod_cast hDiameter : (rationalDiameter n : ℝ) ≤ (D * E : ℕ)).trans hProduct

end OMA.R_mo_341865_R1
