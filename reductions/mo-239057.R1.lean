import OMAStatements.S_mo_239057
import Mathlib

namespace OMA.R_mo_239057_R1

open OMA.S_mo_239057

/-- Residual finiteness separates a finite family in a single finite quotient. -/
private theorem separateFiniteFamily {G I : Type} [Group G] [Group.ResiduallyFinite G]
    [Finite I] (x : I → G) (hx : Function.Injective x) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : G →* Q),
      Function.Surjective f ∧ Function.Injective (fun i => f (x i)) := by
  classical
  let P := {p : I × I // p.1 ≠ p.2}
  have hsep : ∀ p : P, ∃ N : FiniteIndexNormalSubgroup G,
      (x p.val.1 : G ⧸ N.toSubgroup) ≠ x p.val.2 := by
    intro p
    exact Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite _ _
      (fun h => p.property (hx h))
  choose N hN using hsep
  let q : G →* (∀ p : P, G ⧸ (N p).toSubgroup) :=
    MonoidHom.pi fun p => QuotientGroup.mk' (N p).toSubgroup
  refine ⟨q.range, inferInstance, inferInstance, q.rangeRestrict,
    q.rangeRestrict_surjective, ?_⟩
  intro i j heq
  by_contra hne
  let p : P := ⟨(i, j), hne⟩
  exact hN p (congrArg (fun v : q.range => v.val p) heq)

/-- A finitely presented torsion group of type FP∞ has a common positive exponent. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], IsMulTorsion G → Group.IsFinitelyPresented G →
    TypeFPInfinity G → ∃ e : ℕ, 0 < e ∧ ∀ g : G, g ^ e = 1

/-- A finitely presented torsion group of type FP∞ is residually finite. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], IsMulTorsion G → Group.IsFinitelyPresented G →
    TypeFPInfinity G → Group.ResiduallyFinite G

/-- Zelmanov's restricted Burnside theorem, in its uniform order bound form. -/
def H3 : Prop :=
  ∀ (d e : ℕ), 0 < e → ∃ B : ℕ, ∀ (Q : Type) [Group Q] [Finite Q],
    (∀ q : Q, q ^ e = 1) →
    (∃ S : Finset Q, S.card ≤ d ∧ Subgroup.closure (S : Set Q) = ⊤) →
    Nat.card Q ≤ B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_239057.main := by
  classical
  intro h₁ h₂ h₃ G grp ht hp hfp
  let : Group.ResiduallyFinite G := h₂ G ht hp hfp
  obtain ⟨e, he, heG⟩ := h₁ G ht hp hfp
  obtain ⟨_, φ, hφ, _⟩ := hp.out
  have hfg := Group.fg_of_surjective hφ
  obtain ⟨S, hS⟩ := hfg.out
  obtain ⟨B, hB⟩ := h₃ S.card e he
  by_contra hfinite
  let : Infinite G := not_finite_iff_infinite.mp hfinite
  let x : Fin (B + 1) ↪ G := Fin.valEmbedding.trans (Infinite.natEmbedding G)
  obtain ⟨Q, grpQ, finQ, f, hf, hinj⟩ := separateFiniteFamily x x.injective
  let : Group Q := grpQ
  let : Finite Q := finQ
  have heQ (q : Q) : q ^ e = 1 := by
    obtain ⟨g, rfl⟩ := hf q
    rw [← map_pow, heG, map_one]
  have hgenQ : Subgroup.closure (S.image f : Set Q) = ⊤ := by
    rw [Finset.coe_image, ← f.map_closure, hS, Subgroup.map_top_of_surjective f hf]
  have hcard := hB Q heQ ⟨S.image f, Finset.card_image_le, hgenQ⟩
  have hbig := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin] at hbig
  omega

end OMA.R_mo_239057_R1
