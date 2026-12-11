import OMAStatements.S_opg_partitioning_edge_connectivity

/-!
# Reduce connectivity partitioning to edge-minimal multigraphs

A spanning edge set is `k`-edge-connected exactly when every nontrivial cut has at least `k`
retained edges. Minimize the retained edge set before looking for the partition. In a minimum
set each edge belongs to a cut of size exactly `k`, since deleting that edge must break some
cut bound. Any partition of this set extends to the full edge set by adding the unused edges to
one part. The two residual tasks distinguish a connected part from two parts each requiring
connectivity at least two.
-/

namespace OMA.R_opg_partitioning_edge_connectivity_R1

open OMA.S_opg_partitioning_edge_connectivity

private theorem crosses_iff {V E : Type} {ends : E → Sym2 V} {S : Set V} {e : E}
    {x y : V} (h : ends e = s(x, y)) :
    (∃ u ∈ S, ∃ v ∉ S, ends e = s(u, v)) ↔ (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S) := by
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    rcases Sym2.eq_iff.mp (h.symm.trans huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact ⟨x, hx, y, hy, h⟩
    · exact ⟨y, hy, x, hx, h.trans Sym2.eq_swap⟩

section CutBounds

variable {V E : Type} {ends : E → Sym2 V} {cut : Finset E → Set V → Finset E}
variable (mem_cut : ∀ {A : Finset E} {S : Set V} {e : E},
  e ∈ cut A S ↔ e ∈ A ∧ ∃ x ∈ S, ∃ y ∉ S, ends e = s(x, y))
include mem_cut

/-- Deletion connectivity is equivalent to a lower bound on every nontrivial edge cut. -/
theorem edgeConn_iff_cutLower {k : ℕ} {A : Finset E} :
    EdgeConn k ends (A : Set E) ↔
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (cut A S).card := by
  constructor
  · intro h S ⟨x, hx⟩ ⟨y, hy⟩
    by_contra! hsmall
    have hpath := h (cut A S) hsmall x y
    have hstay : ∀ z : V, Relation.ReflTransGen
        (fun u v => ∃ e ∈ (A : Set E), e ∉ cut A S ∧ ends e = s(u, v)) x z →
        z ∈ S := by
      intro z p
      induction p with
      | refl => exact hx
      | tail _ step ih =>
        obtain ⟨e, heA, heF, he⟩ := step
        by_contra hnot
        exact heF (mem_cut.mpr ⟨heA, (crosses_iff he).mpr (Or.inl ⟨ih, hnot⟩)⟩)
    exact hy (hstay y hpath)
  · intro h F hF x y
    classical
    let R : V → V → Prop := fun u v => ∃ e ∈ (A : Set E), e ∉ F ∧ ends e = s(u, v)
    change Relation.ReflTransGen R x y
    by_contra hy
    let S : Set V := {z | Relation.ReflTransGen R x z}
    have hsub : cut A S ⊆ F := by
      intro e he
      obtain ⟨heA, u, hu, v, hv, heuv⟩ := mem_cut.mp he
      by_contra heF
      exact hv (Relation.ReflTransGen.tail hu ⟨e, heA, heF, heuv⟩)
    have hbound := h S ⟨x, Relation.ReflTransGen.refl⟩ ⟨y, hy⟩
    exact (not_le_of_gt hF) (hbound.trans (Finset.card_le_card hsub))

/-- A smallest spanning edge set preserving the cut bound has a tight cut through every edge. -/
theorem exists_tight_support [Fintype E] {k : ℕ}
    (h : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (cut Finset.univ S).card) :
    ∃ A : Finset E,
      (∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (cut A S).card) ∧
      ∀ e ∈ A, ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ e ∈ cut A S ∧ (cut A S).card = k := by
  classical
  let lower := fun A : Finset E => ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (cut A S).card
  let feasible := (Finset.univ : Finset E).powerset.filter lower
  have hfeasible : feasible.Nonempty := ⟨Finset.univ, by simpa [feasible, lower] using h⟩
  obtain ⟨A, hA, hmin⟩ := feasible.exists_min_image Finset.card hfeasible
  have hcutA : lower A := (Finset.mem_filter.mp hA).2
  refine ⟨A, hcutA, ?_⟩
  intro e he
  have hbad : ¬ lower (A.erase e) := by
    intro hgood
    have hle := hmin (A.erase e) (by simpa [feasible] using hgood)
    exact (not_le_of_gt (Finset.card_erase_lt_of_mem he)) hle
  simp only [lower, not_forall, not_le] at hbad
  obtain ⟨S, hS, hSc, hsmall⟩ := hbad
  have herase : cut (A.erase e) S = (cut A S).erase e := by
    ext f
    simp only [mem_cut, Finset.mem_erase]
    tauto
  rw [herase] at hsmall
  have hecut : e ∈ cut A S := by
    by_contra hnot
    rw [Finset.erase_eq_of_notMem hnot] at hsmall
    exact (not_le_of_gt hsmall) (hcutA S hS hSc)
  have hcard := Finset.card_erase_add_one hecut
  exact ⟨S, hS, hSc, hecut, by have := hcutA S hS hSc; omega⟩

end CutBounds

private theorem edgeConn_mono {V E : Type} {k l : ℕ} {ends : E → Sym2 V} {A B : Set E}
    (h : EdgeConn l ends A) (hk : k ≤ l) (hAB : A ⊆ B) : EdgeConn k ends B := by
  intro F hF x y
  exact Relation.ReflTransGen.mono (fun _ _ ⟨e, heA, heF, he⟩ =>
    ⟨e, hAB heA, heF, he⟩) x y (h F (hF.trans_le hk) x y)

open Classical

/-- Partition the tight support when one part needs to be connected. -/
def H1 : Prop :=
  ∀ (b : ℕ), 1 ≤ b → ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (A : Finset E),
    let cut (B : Finset E) (S : Set V) :=
      B.filter fun e => ∃ x ∈ S, ∃ y ∉ S, ends e = s(x, y)
    let lower (k : ℕ) (B : Finset E) :=
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (cut B S).card
    (∀ e ∈ A, ¬ (ends e).IsDiag) → lower (1 + b + 2) A →
    (∀ e ∈ A, ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧
      e ∈ cut A S ∧ (cut A S).card = 1 + b + 2) →
    ∃ B : Finset E, B ⊆ A ∧ lower 1 B ∧ lower b (A \ B)

/-- Partition the tight support when both parts need connectivity at least two. -/
def H2 : Prop :=
  ∀ (a b : ℕ), 2 ≤ a → a ≤ b → ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (A : Finset E),
    let cut (B : Finset E) (S : Set V) :=
      B.filter fun e => ∃ x ∈ S, ∃ y ∉ S, ends e = s(x, y)
    let lower (k : ℕ) (B : Finset E) :=
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (cut B S).card
    (∀ e ∈ A, ¬ (ends e).IsDiag) → lower (a + b + 2) A →
    (∀ e ∈ A, ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧
      e ∈ cut A S ∧ (cut A S).card = a + b + 2) →
    ∃ B : Finset E, B ⊆ A ∧ lower a B ∧ lower b (A \ B)

/-- For ordered connectivity demands, pass from a tight support back to the full edge set. -/
theorem ordered (h1 : H1) (h2 : H2) (a b : ℕ) (hab : a ≤ b)
    (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (hconn : EdgeConn (a + b + 2) ends Set.univ) :
    ∃ A : Set E, EdgeConn a ends A ∧ EdgeConn b ends Aᶜ := by
  classical
  by_cases ha : a = 0
  · subst a
    exact ⟨∅, fun _ hF => (Nat.not_lt_zero _ hF).elim,
      edgeConn_mono hconn (by omega) (by simp)⟩
  let cut (B : Finset E) (S : Set V) := B.filter fun e => ∃ x ∈ S, ∃ y ∉ S, ends e = s(x, y)
  let lower (k : ℕ) (B : Finset E) := ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (cut B S).card
  have hmem {B : Finset E} {S : Set V} {e : E} :
      e ∈ cut B S ↔ e ∈ B ∧ ∃ x ∈ S, ∃ y ∉ S, ends e = s(x, y) := Finset.mem_filter
  have huniv : EdgeConn (a + b + 2) ends ((Finset.univ : Finset E) : Set E) := by
    simpa using hconn
  obtain ⟨A, hA, htight⟩ := exists_tight_support hmem ((edgeConn_iff_cutLower hmem).mp huniv)
  have hparts : ∃ B : Finset E, B ⊆ A ∧ lower a B ∧ lower b (A \ B) := by
    by_cases ha' : a = 1
    · subst a
      exact h1 b hab V E ends A (fun e _ => hloop e) hA htight
    · exact h2 a b (by omega) hab V E ends A (fun e _ => hloop e) hA htight
  obtain ⟨B, _, hB, hBcompl⟩ := hparts
  refine ⟨B, (edgeConn_iff_cutLower hmem).mpr hB,
    edgeConn_mono ((edgeConn_iff_cutLower hmem).mpr hBcompl) le_rfl ?_⟩
  intro e he
  exact (Finset.mem_sdiff.mp he).2

theorem main : H1 → H2 → type_of% @OMA.S_opg_partitioning_edge_connectivity.main := by
  intro h1 h2 a b V E _ _ ends hloop hconn
  by_cases hab : a ≤ b
  · exact ordered h1 h2 a b hab V E ends hloop hconn
  · have hswap : EdgeConn (b + a + 2) ends Set.univ := by
      simpa only [Nat.add_comm b a] using hconn
    obtain ⟨A, hA, hAc⟩ := ordered h1 h2 b a (by omega) V E ends hloop hswap
    exact ⟨Aᶜ, hAc, by simpa using hA⟩

end OMA.R_opg_partitioning_edge_connectivity_R1
