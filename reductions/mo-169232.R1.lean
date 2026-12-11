import OMAStatements.S_mo_169232

namespace OMA.R_mo_169232_R1

open OMA.S_mo_169232

/-- A permutation of a finite partition into normalized residue classes that keeps
    the integer quotient coordinate on every class. -/
private def residueChart (g : Equiv.Perm ℤ) : Prop :=
  ∃ (d : ℕ) (e : Fin d × ℤ ≃ ℤ) (r m : Fin d → ℤ) (σ : Equiv.Perm (Fin d)),
    (∀ i, 0 ≤ r i ∧ r i < m i) ∧
    (∀ i k, e (i, k) = r i + k * m i) ∧
    (∀ i k, g (e (i, k)) = e (σ i, k))

/-- A tuple with infinite orbit at zero whose products admit finite residue charts.
    The chart may depend on the element. -/
def H1 : Prop :=
  ∃ (n : ℕ) (u : Fin n → Equiv.Perm ℤ),
    let W := Subgroup.closure (Set.range u)
    ((fun g : Equiv.Perm ℤ => g 0) '' (W : Set (Equiv.Perm ℤ))).Infinite ∧
      ∀ g ∈ W, residueChart g

/-- Finite residue chart permutations factor into class transpositions.
    A transposition of chart indices exchanges its two residue classes. -/
def H2 : Prop := ∀ g : Equiv.Perm ℤ, residueChart g → g ∈ CT

section

private theorem finiteOrderOfResidueChart {g : Equiv.Perm ℤ} (hg : residueChart g) :
    IsOfFinOrder g := by
  obtain ⟨d, e, r, m, σ, hr, he, hσ⟩ := hg
  have hp : ∀ (n : ℕ) (i : Fin d) (k : ℤ), (g ^ n) (e (i, k)) = e ((σ ^ n) i, k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro i k
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hσ]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf σ, orderOf_pos σ, ?_⟩
  ext x
  obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective x
  rw [hp, pow_orderOf_eq_one]
  rfl

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_169232.main := by
  intro h1 h2
  obtain ⟨n, u, hOrbit, hChart⟩ := h1
  refine ⟨Subgroup.closure (Set.range u), fun g hg => h2 g (hChart g hg), ?_,
    hOrbit.of_image (fun g : Equiv.Perm ℤ => g 0), ?_⟩
  · classical
    refine ⟨Finset.univ.image u, congrArg Subgroup.closure ?_⟩
    simp
  · exact fun g hg => finiteOrderOfResidueChart (hChart g hg)

end OMA.R_mo_169232_R1
