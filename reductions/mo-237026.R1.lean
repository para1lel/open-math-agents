import OMAStatements.S_mo_237026
import Mathlib

namespace OMA.R_mo_237026_R1

open OMA.S_mo_237026

private theorem lerfOfVirtualRetractions {G : Type} [Group G] [Group.ResiduallyFinite G]
    (hr : ∀ H : Subgroup G, H.FG → ∃ (K : Subgroup G) (_ : K.FiniteIndex) (hHK : H ≤ K)
      (r : K →* H), ∀ h : H, r (Subgroup.inclusion hHK h) = h) : IsLERF G := by
  intro H hH g hg
  obtain ⟨K, hK, hHK, r, hrK⟩ := hr H hH
  let : K.FiniteIndex := hK
  by_cases hgK : g ∈ K
  · let x : K := ⟨g, hgK⟩
    let i := Subgroup.inclusion hHK
    have hx : x ≠ i (r x) := by
      intro he
      have he' : g = (r x : G) := congrArg Subtype.val he
      exact hg (he' ▸ (r x).property)
    obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite _ _ hx
    let q := QuotientGroup.mk' N.toSubgroup
    let s := q.comp (i.comp r)
    let A := q.eqLocus s
    have hker : (q.prod s).ker ≤ A := by
      intro y hy
      have he := MonoidHom.mem_ker.mp hy
      change (q y, s y) = (1, 1) at he
      exact (congrArg Prod.fst he).trans (congrArg Prod.snd he).symm
    let : A.FiniteIndex := Subgroup.finiteIndex_of_le hker
    let L := A.map K.subtype
    have hrel : L.relIndex K = A.index := by
      change (L.comap K.subtype).index = A.index
      rw [Subgroup.comap_map_eq_self_of_injective K.subtype_injective]
    have hLK : L ≤ K := by
      rintro y ⟨z, _, rfl⟩
      exact z.property
    have hL : L.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, ← Subgroup.relIndex_mul_index hLK, hrel]
      exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := A))
        (Subgroup.FiniteIndex.index_ne_zero (H := K))
    refine ⟨L, hL, ?_, ?_⟩
    · intro h hh
      refine ⟨i ⟨h, hh⟩, ?_, rfl⟩
      change q (i ⟨h, hh⟩) = q (i (r (i ⟨h, hh⟩)))
      rw [hrK]
    · rintro ⟨y, hy, hyx⟩
      have hyx' : y = x := Subtype.ext hyx
      subst y
      exact hN hy
  · exact ⟨K, hK, hHK, hgK⟩

private theorem notVirtSolvableOfSimpleSubgroups {G : Type} [Group G]
    (hw : ∀ b : ℕ, ∃ (S : Type) (_ : Group S) (_ : Finite S),
      b < Nat.card S ∧ IsSimpleGroup S ∧ ¬ Group.IsSolvable S ∧
      ∃ f : S →* G, Function.Injective f) : ¬ VirtSolvable G := by
  rintro ⟨K, hK, hsolv⟩
  let : K.FiniteIndex := hK
  let : Group.IsSolvable K := hsolv
  let Q := G ⧸ K.normalCore
  let q : G →* Q := QuotientGroup.mk' K.normalCore
  let : Finite Q := inferInstance
  obtain ⟨S, grpS, finS, hlarge, hsimple, hnsolv, f, hf⟩ := hw (Nat.card Q)
  let : Group S := grpS
  let : Finite S := finS
  let : IsSimpleGroup S := hsimple
  let F := q.comp f
  have hbot : F.ker = ⊥ := by
    rcases (show F.ker.Normal from inferInstance).eq_bot_or_eq_top with h | h
    · exact h
    · have hmem : ∀ x : S, f x ∈ K := by
        intro x
        have hk : x ∈ F.ker := h.symm ▸ Subgroup.mem_top x
        have hx : (f x : Q) = 1 := MonoidHom.mem_ker.mp hk
        exact K.normalCore_le ((QuotientGroup.eq_one_iff _).mp hx)
      let d := f.codRestrict K hmem
      exact (hnsolv (Group.isSolvable_of_isSolvable_injective
        (f := d) (fun x y hxy => hf (congrArg Subtype.val hxy)))).elim
  exact (not_le_of_gt hlarge) (Nat.card_le_card_of_injective F (F.ker_eq_bot_iff.mp hbot))

/-- A candidate extension with virtual retractions and finite simple subgroups
of unbounded order. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Group.ResiduallyFinite G ∧
    (∀ H : Subgroup G, H.FG → ∃ (K : Subgroup G) (_ : K.FiniteIndex) (hHK : H ≤ K)
      (r : K →* H), ∀ h : H, r (Subgroup.inclusion hHK h) = h) ∧
    (∃ (N : Subgroup G) (_ : N.Normal), Folner N ∧ Folner (G ⧸ N)) ∧
    ∀ b : ℕ, ∃ (S : Type) (_ : Group S) (_ : Finite S),
      b < Nat.card S ∧ IsSimpleGroup S ∧ ¬ Group.IsSolvable S ∧
      ∃ f : S →* G, Function.Injective f

/-- Følner amenability is preserved by extensions. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
    Folner N → Folner (G ⧸ N) → Folner G

theorem main : H1 → H2 → type_of% @OMA.S_mo_237026.main := by
  intro h₁ h₂
  obtain ⟨G, grp, hfp, hrf, hr, ⟨N, hN, hfolN, hfolQ⟩, hsimple⟩ := h₁
  let : Group G := grp
  let : Group.ResiduallyFinite G := hrf
  let : N.Normal := hN
  exact ⟨G, grp, hfp, h₂ G N hfolN hfolQ,
    notVirtSolvableOfSimpleSubgroups hsimple, lerfOfVirtualRetractions hr⟩

end OMA.R_mo_237026_R1
