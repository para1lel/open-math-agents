import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2

/-
Proof of BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R2.H2:
Petersen-minus-spoke edge replacement for cubic bridgeless graphs (Mazzuoccolo 2011).

Given a finite cubic bridgeless graph G on V, construct H0 on
  GadVert V G := orig V | outer (e : G.edgeSet) (i : Fin 5) | inner (e : G.edgeSet) (i : Fin 5)
by orienting each edge e = {src e, dst e} and replacing e with the 10-vertex Petersen
graph minus the spoke {O_0, I_0}, attaching O_0 to src e and I_0 to dst e.
Then:
1. H0 is cubic (original vertices keep degree 3 via bijection on incident edges; every
   gadget vertex has 3 explicit distinct neighbors).
2. H0 is bridgeless (internal gadget edges have 4-step internal detours; attachment edges
   have detours obtained by lifting a G-walk avoiding e through other gadgets).
3. For any perfect matching Q of H0, handshaking parity on the 10-vertex gadget of e
   (via a fixed-point-free involution lemma on Finset) forces
     Q.Adj (orig (src e)) (outer e 0) <-> Q.Adj (orig (dst e)) (inner e 0).
4. Projecting e into project Q iff Q uses the attachment edge {orig (src e), outer e 0}
   yields a perfect matching of G satisfying all 10 Petersen vertex-incidence equations.
5. Transport H0 along Fintype.equivFin (GadVert V G) to SimpleGraph (Fin n).
-/

namespace OMA.BergeFulkersonPetersenGadget

open SimpleGraph BergeFulkersonConjecture Finset
open scoped Classical

section Construction

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma exists_endpoints (e : G.edgeSet) : ∃ p : V × V, e.val = s(p.1, p.2) := by
  rcases e with ⟨e, _⟩
  change ∃ p : V × V, e = s(p.1, p.2)
  induction e using Sym2.ind with
  | _ u v => exact ⟨(u, v), rfl⟩

private noncomputable def src (e : G.edgeSet) : V := (exists_endpoints G e).choose.1
private noncomputable def dst (e : G.edgeSet) : V := (exists_endpoints G e).choose.2

private lemma edge_eq (e : G.edgeSet) : e.val = s(src G e, dst G e) :=
  (exists_endpoints G e).choose_spec

private lemma adj_src_dst (e : G.edgeSet) : G.Adj (src G e) (dst G e) := by
  have h := e.property
  rw [edge_eq G e, SimpleGraph.mem_edgeSet] at h
  exact h

private lemma src_ne_dst (e : G.edgeSet) : src G e ≠ dst G e :=
  (adj_src_dst G e).ne

private lemma endpoints_of_edge_eq {e : G.edgeSet} {u v : V} (h : e.val = s(u, v)) :
    (src G e = u ∧ dst G e = v) ∨ (src G e = v ∧ dst G e = u) := by
  have heq : s(src G e, dst G e) = s(u, v) := (edge_eq G e).symm.trans h
  exact Sym2.eq_iff.mp heq

private inductive GadVert (V : Type) (G : SimpleGraph V) where
  | orig : V → GadVert V G
  | outer : G.edgeSet → Fin 5 → GadVert V G
  | inner : G.edgeSet → Fin 5 → GadVert V G

private noncomputable def gadVertEquiv :
    GadVert V G ≃ V ⊕ (G.edgeSet × Bool × Fin 5) where
  toFun
    | .orig v => Sum.inl v
    | .outer e i => Sum.inr (e, false, i)
    | .inner e i => Sum.inr (e, true, i)
  invFun
    | Sum.inl v => .orig v
    | Sum.inr (e, false, i) => .outer e i
    | Sum.inr (e, true, i) => .inner e i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with v | ⟨e, b, i⟩
    · rfl
    · cases b <;> rfl

private noncomputable instance : Fintype (GadVert V G) :=
  Fintype.ofEquiv _ (gadVertEquiv G).symm

private def gadAdj : GadVert V G → GadVert V G → Prop
  | .orig v, .outer e i => i = 0 ∧ src G e = v
  | .outer e i, .orig v => i = 0 ∧ src G e = v
  | .orig v, .inner e i => i = 0 ∧ dst G e = v
  | .inner e i, .orig v => i = 0 ∧ dst G e = v
  | .outer e i, .outer e' j => e = e' ∧ (j = i + 1 ∨ i = j + 1)
  | .inner e i, .inner e' j => e = e' ∧ (j = i + 2 ∨ i = j + 2)
  | .outer e i, .inner e' j => e = e' ∧ i = j ∧ i ≠ 0
  | .inner e i, .outer e' j => e = e' ∧ i = j ∧ i ≠ 0
  | .orig _, .orig _ => False

private lemma fin5_ne_add_one (i : Fin 5) : i ≠ i + 1 := by
  fin_cases i <;> decide

private lemma fin5_ne_add_two (i : Fin 5) : i ≠ i + 2 := by
  fin_cases i <;> decide

private lemma fin5_add_one_ne_sub_one (i : Fin 5) : i + 1 ≠ i - 1 := by
  fin_cases i <;> decide

private lemma fin5_add_two_ne_sub_two (i : Fin 5) : i + 2 ≠ i - 2 := by
  fin_cases i <;> decide

private lemma fin5_eq_add_one_iff (i j : Fin 5) : i = j + 1 ↔ j = i - 1 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma fin5_eq_add_two_iff (i j : Fin 5) : i = j + 2 ↔ j = i - 2 := by
  fin_cases i <;> fin_cases j <;> decide

private noncomputable def H0 : SimpleGraph (GadVert V G) where
  Adj := gadAdj G
  symm := by
    constructor
    intro x y h
    cases x <;> cases y <;> simp only [gadAdj] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro x h
    cases x with
    | orig v => exact h
    | outer e i =>
      rcases h.2 with h1 | h1
      · exact fin5_ne_add_one i h1
      · exact fin5_ne_add_one i h1
    | inner e i =>
      rcases h.2 with h1 | h1
      · exact fin5_ne_add_two i h1
      · exact fin5_ne_add_two i h1

/- Neighborhood characterizations for every vertex of H0 -/

private lemma adj_outer_zero_iff (e : G.edgeSet) (y : GadVert V G) :
    (H0 G).Adj (.outer e 0) y ↔
      y = .orig (src G e) ∨ y = .outer e 1 ∨ y = .outer e 4 := by
  cases y with
  | orig v =>
    simp only [H0, gadAdj, true_and, reduceCtorEq, or_false, GadVert.orig.injEq]
    exact eq_comm
  | outer e' j =>
    simp only [H0, gadAdj, reduceCtorEq, false_or, GadVert.outer.injEq]
    constructor
    · rintro ⟨rfl, h | h⟩
      · left; exact ⟨rfl, h⟩
      · right; refine ⟨rfl, ?_⟩; fin_cases j <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr (by decide)⟩
  | inner e' j =>
    simp [H0, gadAdj]

private lemma adj_outer_nonzero_iff (e : G.edgeSet) {i : Fin 5} (hi : i ≠ 0) (y : GadVert V G) :
    (H0 G).Adj (.outer e i) y ↔
      y = .inner e i ∨ y = .outer e (i + 1) ∨ y = .outer e (i - 1) := by
  cases y with
  | orig v =>
    simp [H0, gadAdj, hi]
  | outer e' j =>
    simp only [H0, gadAdj, reduceCtorEq, false_or, GadVert.outer.injEq]
    constructor
    · rintro ⟨rfl, h | h⟩
      · left; exact ⟨rfl, h⟩
      · right; exact ⟨rfl, (fin5_eq_add_one_iff i j).mp h⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr ((fin5_eq_add_one_iff i (i - 1)).mpr rfl)⟩
  | inner e' j =>
    simp only [H0, gadAdj, reduceCtorEq, or_false, GadVert.inner.injEq]
    constructor
    · rintro ⟨rfl, rfl, -⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, hi⟩

private lemma adj_inner_zero_iff (e : G.edgeSet) (y : GadVert V G) :
    (H0 G).Adj (.inner e 0) y ↔
      y = .orig (dst G e) ∨ y = .inner e 2 ∨ y = .inner e 3 := by
  cases y with
  | orig v =>
    simp only [H0, gadAdj, true_and, reduceCtorEq, or_false, GadVert.orig.injEq]
    exact eq_comm
  | outer e' j =>
    simp [H0, gadAdj]
  | inner e' j =>
    simp only [H0, gadAdj, reduceCtorEq, false_or, GadVert.inner.injEq]
    constructor
    · rintro ⟨rfl, h | h⟩
      · left; exact ⟨rfl, h⟩
      · right; refine ⟨rfl, ?_⟩; fin_cases j <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr (by decide)⟩

private lemma adj_inner_nonzero_iff (e : G.edgeSet) {i : Fin 5} (hi : i ≠ 0) (y : GadVert V G) :
    (H0 G).Adj (.inner e i) y ↔
      y = .outer e i ∨ y = .inner e (i + 2) ∨ y = .inner e (i - 2) := by
  cases y with
  | orig v =>
    simp [H0, gadAdj, hi]
  | outer e' j =>
    simp only [H0, gadAdj, reduceCtorEq, or_false, GadVert.outer.injEq]
    constructor
    · rintro ⟨rfl, rfl, -⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, hi⟩
  | inner e' j =>
    simp only [H0, gadAdj, reduceCtorEq, false_or, GadVert.inner.injEq]
    constructor
    · rintro ⟨rfl, h | h⟩
      · left; exact ⟨rfl, h⟩
      · right; exact ⟨rfl, (fin5_eq_add_two_iff i j).mp h⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr ((fin5_eq_add_two_iff i (i - 2)).mpr rfl)⟩

private lemma degree_eq_three_of_adj_three {α : Type*} [Fintype α] [DecidableEq α]
    (K : SimpleGraph α) [DecidableRel K.Adj] {x a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ y, K.Adj x y ↔ y = a ∨ y = b ∨ y = c) : K.degree x = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : K.neighborFinset x = ({a, b, c} : Finset α) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact h y
  rw [hset]
  simp [hab, hac, hbc]

private lemma isCubic_H0 (hc : IsCubic G) : IsCubic (H0 G) := by
  intro x
  cases x with
  | outer e i =>
    by_cases hi : i = 0
    · subst hi
      exact degree_eq_three_of_adj_three (H0 G)
        (by simp) (by simp) (by simp) (adj_outer_zero_iff G e)
    · exact degree_eq_three_of_adj_three (H0 G)
        (by simp) (by simp) (by intro h; exact fin5_add_one_ne_sub_one i (GadVert.outer.inj h).2)
        (adj_outer_nonzero_iff G e hi)
  | inner e i =>
    by_cases hi : i = 0
    · subst hi
      exact degree_eq_three_of_adj_three (H0 G)
        (by simp) (by simp) (by simp) (adj_inner_zero_iff G e)
    · exact degree_eq_three_of_adj_three (H0 G)
        (by simp) (by simp) (by intro h; exact fin5_add_two_ne_sub_two i (GadVert.inner.inj h).2)
        (adj_inner_nonzero_iff G e hi)
  | orig v =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hc v,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    let f : GadVert V G → V := fun y =>
      match y with
      | .outer e _ => dst G e
      | .inner e _ => src G e
      | .orig u => u
    let g : V → GadVert V G := fun w =>
      if h : G.Adj v w then
        let e : G.edgeSet := ⟨s(v, w), h⟩
        if src G e = v then .outer e 0 else .inner e 0
      else .orig v
    apply Finset.card_nbij' f g
    · intro y hy
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢
      cases y with
      | orig u => exact hy.elim
      | outer e i =>
        rcases hy with ⟨rfl, hsrc⟩
        dsimp only [f]
        rw [← hsrc]
        exact adj_src_dst G e
      | inner e i =>
        rcases hy with ⟨rfl, hdst⟩
        dsimp only [f]
        rw [← hdst]
        exact (adj_src_dst G e).symm
    · intro w hw
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
      dsimp only [g]
      rw [dif_pos hw]
      set e : G.edgeSet := ⟨s(v, w), hw⟩
      by_cases hs : src G e = v
      · rw [if_pos hs]
        exact ⟨rfl, hs⟩
      · rw [if_neg hs]
        have hdst : dst G e = v := by
          rcases endpoints_of_edge_eq G (e := e) rfl with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hs h1).elim
          · exact h2
        exact ⟨rfl, hdst⟩
    · intro y hy
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy
      cases y with
      | orig u => exact hy.elim
      | outer e i =>
        rcases hy with ⟨rfl, hsrc⟩
        have hadj : G.Adj v (dst G e) := hsrc ▸ adj_src_dst G e
        have heq : (⟨s(v, dst G e), hadj⟩ : G.edgeSet) = e :=
          Subtype.ext (show s(v, dst G e) = e.val by rw [← hsrc, ← edge_eq G e])
        dsimp only [f, g]
        rw [dif_pos hadj]
        simp only [heq, hsrc, if_true]
      | inner e i =>
        rcases hy with ⟨rfl, hdst⟩
        have hadj : G.Adj v (src G e) := hdst ▸ (adj_src_dst G e).symm
        have heq : (⟨s(v, src G e), hadj⟩ : G.edgeSet) = e :=
          Subtype.ext (show s(v, src G e) = e.val by rw [← hdst, Sym2.eq_swap, ← edge_eq G e])
        have hne : src G e ≠ v := hdst ▸ src_ne_dst G e
        dsimp only [f, g]
        rw [dif_pos hadj]
        simp only [heq, hne, if_false]
    · intro w hw
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
      dsimp only [f, g]
      rw [dif_pos hw]
      set e : G.edgeSet := ⟨s(v, w), hw⟩
      by_cases hs : src G e = v
      · rw [if_pos hs]
        rcases endpoints_of_edge_eq G (e := e) rfl with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exfalso; exact hw.ne (hs.symm.trans h1)
      · rw [if_neg hs]
        rcases endpoints_of_edge_eq G (e := e) rfl with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hs h1).elim
        · exact h1

/- Bridgelessness of H0 -/

private lemma del_adj {α : Type*} {K : SimpleGraph α} {s : Set (Sym2 α)} {x y : α}
    (h : K.Adj x y) (hne : s(x, y) ∉ s) : (K.deleteEdges s).Adj x y :=
  SimpleGraph.deleteEdges_adj.mpr ⟨h, hne⟩

private lemma sym2_ne_of_left_ne {α : Type*} {a b c d : α} (h1 : a ≠ c) (h2 : a ≠ d) :
    s(a, b) ≠ s(c, d) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact h1 rfl
  · exact h2 rfl

private lemma sym2_ne_of_right_ne {α : Type*} {a b c d : α} (h1 : b ≠ c) (h2 : b ≠ d) :
    s(a, b) ≠ s(c, d) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact h2 rfl
  · exact h1 rfl

private lemma outer_cycle_reachable (e : G.edgeSet) (i : Fin 5) :
    ((H0 G).deleteEdges {s(GadVert.outer e i, GadVert.outer e (i + 1))}).Reachable
      (.outer e i) (.outer e (i + 1)) := by
  have step (k : Fin 5) : (H0 G).Adj (.outer e k) (.outer e (k - 1)) :=
    ⟨rfl, Or.inr ((fin5_eq_add_one_iff k (k - 1)).mpr rfl)⟩
  have h1 : s(GadVert.outer e i, GadVert.outer e (i - 1)) ≠
      s(GadVert.outer e i, GadVert.outer e (i + 1)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · exact (fin5_add_one_ne_sub_one i) (GadVert.outer.inj h').2.symm
    · exact (fin5_ne_add_one i) (GadVert.outer.inj h').2
  have h2 : s(GadVert.outer e (i - 1), GadVert.outer e (i - 2)) ≠
      s(GadVert.outer e i, GadVert.outer e (i + 1)) := by
    apply sym2_ne_of_left_ne
    · intro h; have h' := (GadVert.outer.inj h).2; fin_cases i <;> revert h' <;> decide
    · intro h; have h' := (GadVert.outer.inj h).2; fin_cases i <;> revert h' <;> decide
  have h3 : s(GadVert.outer e (i - 2), GadVert.outer e (i - 3)) ≠
      s(GadVert.outer e i, GadVert.outer e (i + 1)) := by
    apply sym2_ne_of_left_ne
    · intro h; have h' := (GadVert.outer.inj h).2; fin_cases i <;> revert h' <;> decide
    · intro h; have h' := (GadVert.outer.inj h).2; fin_cases i <;> revert h' <;> decide
  have h4 : s(GadVert.outer e (i - 3), GadVert.outer e (i + 1)) ≠
      s(GadVert.outer e i, GadVert.outer e (i + 1)) := by
    apply sym2_ne_of_left_ne
    · intro h; have h' := (GadVert.outer.inj h).2; fin_cases i <;> revert h' <;> decide
    · intro h; have h' := (GadVert.outer.inj h).2; fin_cases i <;> revert h' <;> decide
  have hs2 : (H0 G).Adj (.outer e (i - 1)) (.outer e (i - 2)) := by
    have : (i - 1) - 1 = i - 2 := by fin_cases i <;> decide
    simpa only [this] using step (i - 1)
  have hs3 : (H0 G).Adj (.outer e (i - 2)) (.outer e (i - 3)) := by
    have : (i - 2) - 1 = i - 3 := by fin_cases i <;> decide
    simpa only [this] using step (i - 2)
  have hs4 : (H0 G).Adj (.outer e (i - 3)) (.outer e (i + 1)) := by
    have : (i - 3) - 1 = i + 1 := by fin_cases i <;> decide
    simpa only [this] using step (i - 3)
  exact ⟨Walk.cons (del_adj (step i) h1)
    (Walk.cons (del_adj hs2 h2)
      (Walk.cons (del_adj hs3 h3)
        (Walk.cons (del_adj hs4 h4) Walk.nil)))⟩

private lemma inner_star_reachable (e : G.edgeSet) (i : Fin 5) :
    ((H0 G).deleteEdges {s(GadVert.inner e i, GadVert.inner e (i + 2))}).Reachable
      (.inner e i) (.inner e (i + 2)) := by
  have step (k : Fin 5) : (H0 G).Adj (.inner e k) (.inner e (k - 2)) :=
    ⟨rfl, Or.inr ((fin5_eq_add_two_iff k (k - 2)).mpr rfl)⟩
  have h1 : s(GadVert.inner e i, GadVert.inner e (i - 2)) ≠
      s(GadVert.inner e i, GadVert.inner e (i + 2)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · exact (fin5_add_two_ne_sub_two i) (GadVert.inner.inj h').2.symm
    · exact (fin5_ne_add_two i) (GadVert.inner.inj h').2
  have h2 : s(GadVert.inner e (i - 2), GadVert.inner e (i - 4)) ≠
      s(GadVert.inner e i, GadVert.inner e (i + 2)) := by
    apply sym2_ne_of_left_ne
    · intro h; have h' := (GadVert.inner.inj h).2; fin_cases i <;> revert h' <;> decide
    · intro h; have h' := (GadVert.inner.inj h).2; fin_cases i <;> revert h' <;> decide
  have h3 : s(GadVert.inner e (i - 4), GadVert.inner e (i - 1)) ≠
      s(GadVert.inner e i, GadVert.inner e (i + 2)) := by
    apply sym2_ne_of_left_ne
    · intro h; have h' := (GadVert.inner.inj h).2; fin_cases i <;> revert h' <;> decide
    · intro h; have h' := (GadVert.inner.inj h).2; fin_cases i <;> revert h' <;> decide
  have h4 : s(GadVert.inner e (i - 1), GadVert.inner e (i + 2)) ≠
      s(GadVert.inner e i, GadVert.inner e (i + 2)) := by
    apply sym2_ne_of_left_ne
    · intro h; have h' := (GadVert.inner.inj h).2; fin_cases i <;> revert h' <;> decide
    · intro h; have h' := (GadVert.inner.inj h).2; fin_cases i <;> revert h' <;> decide
  have hs2 : (H0 G).Adj (.inner e (i - 2)) (.inner e (i - 4)) := by
    have : (i - 2) - 2 = i - 4 := by fin_cases i <;> decide
    simpa only [this] using step (i - 2)
  have hs3 : (H0 G).Adj (.inner e (i - 4)) (.inner e (i - 1)) := by
    have : (i - 4) - 2 = i - 1 := by fin_cases i <;> decide
    simpa only [this] using step (i - 4)
  have hs4 : (H0 G).Adj (.inner e (i - 1)) (.inner e (i + 2)) := by
    have : (i - 1) - 2 = i + 2 := by fin_cases i <;> decide
    simpa only [this] using step (i - 1)
  exact ⟨Walk.cons (del_adj (step i) h1)
    (Walk.cons (del_adj hs2 h2)
      (Walk.cons (del_adj hs3 h3)
        (Walk.cons (del_adj hs4 h4) Walk.nil)))⟩

private lemma spoke_reachable (e : G.edgeSet) {i : Fin 5} (hi : i ≠ 0) :
    ((H0 G).deleteEdges {s(GadVert.outer e i, GadVert.inner e i)}).Reachable
      (.outer e i) (.inner e i) := by
  fin_cases i
  · exact (hi rfl).elim
  · refine ⟨Walk.cons (del_adj (show (H0 G).Adj (.outer e 1) (.outer e 2) from ⟨rfl, Or.inl rfl⟩)
        (sym2_ne_of_right_ne (by simp) (by simp)))
      (Walk.cons (del_adj (show (H0 G).Adj (.outer e 2) (.inner e 2) from ⟨rfl, rfl, by decide⟩)
        (sym2_ne_of_left_ne (by simp) (by simp)))
        (Walk.cons (del_adj (show (H0 G).Adj (.inner e 2) (.inner e 4) from ⟨rfl, Or.inl rfl⟩)
          (sym2_ne_of_left_ne (by simp) (by simp)))
          (Walk.cons (del_adj (show (H0 G).Adj (.inner e 4) (.inner e 1) from ⟨rfl, Or.inl (by decide)⟩)
            (sym2_ne_of_left_ne (by simp) (by simp))) Walk.nil)))⟩
  · refine ⟨Walk.cons (del_adj (show (H0 G).Adj (.outer e 2) (.outer e 1) from ⟨rfl, Or.inr rfl⟩)
        (sym2_ne_of_right_ne (by simp) (by simp)))
      (Walk.cons (del_adj (show (H0 G).Adj (.outer e 1) (.inner e 1) from ⟨rfl, rfl, by decide⟩)
        (sym2_ne_of_left_ne (by simp) (by simp)))
        (Walk.cons (del_adj (show (H0 G).Adj (.inner e 1) (.inner e 4) from ⟨rfl, Or.inr (by decide)⟩)
          (sym2_ne_of_left_ne (by simp) (by simp)))
          (Walk.cons (del_adj (show (H0 G).Adj (.inner e 4) (.inner e 2) from ⟨rfl, Or.inr (by decide)⟩)
            (sym2_ne_of_left_ne (by simp) (by simp))) Walk.nil)))⟩
  · refine ⟨Walk.cons (del_adj (show (H0 G).Adj (.outer e 3) (.outer e 4) from ⟨rfl, Or.inl rfl⟩)
        (sym2_ne_of_right_ne (by simp) (by simp)))
      (Walk.cons (del_adj (show (H0 G).Adj (.outer e 4) (.inner e 4) from ⟨rfl, rfl, by decide⟩)
        (sym2_ne_of_left_ne (by simp) (by simp)))
        (Walk.cons (del_adj (show (H0 G).Adj (.inner e 4) (.inner e 1) from ⟨rfl, Or.inl (by decide)⟩)
          (sym2_ne_of_left_ne (by simp) (by simp)))
          (Walk.cons (del_adj (show (H0 G).Adj (.inner e 1) (.inner e 3) from ⟨rfl, Or.inl (by decide)⟩)
            (sym2_ne_of_left_ne (by simp) (by simp))) Walk.nil)))⟩
  · refine ⟨Walk.cons (del_adj (show (H0 G).Adj (.outer e 4) (.outer e 3) from ⟨rfl, Or.inr rfl⟩)
        (sym2_ne_of_right_ne (by simp) (by simp)))
      (Walk.cons (del_adj (show (H0 G).Adj (.outer e 3) (.inner e 3) from ⟨rfl, rfl, by decide⟩)
        (sym2_ne_of_left_ne (by simp) (by simp)))
        (Walk.cons (del_adj (show (H0 G).Adj (.inner e 3) (.inner e 1) from ⟨rfl, Or.inr (by decide)⟩)
          (sym2_ne_of_left_ne (by simp) (by simp)))
          (Walk.cons (del_adj (show (H0 G).Adj (.inner e 1) (.inner e 4) from ⟨rfl, Or.inr (by decide)⟩)
            (sym2_ne_of_left_ne (by simp) (by simp))) Walk.nil)))⟩

private lemma gadget_internal_reachable (e : G.edgeSet) {forbidden : Sym2 (GadVert V G)}
    (hf1 : s(GadVert.outer e 0, GadVert.outer e 1) ≠ forbidden)
    (hf2 : s(GadVert.outer e 1, GadVert.inner e 1) ≠ forbidden)
    (hf3 : s(GadVert.inner e 1, GadVert.inner e 3) ≠ forbidden)
    (hf4 : s(GadVert.inner e 3, GadVert.inner e 0) ≠ forbidden) :
    ((H0 G).deleteEdges {forbidden}).Reachable (.outer e 0) (.inner e 0) :=
  ⟨Walk.cons (del_adj (show (H0 G).Adj (.outer e 0) (.outer e 1) from ⟨rfl, Or.inl rfl⟩) hf1)
    (Walk.cons (del_adj (show (H0 G).Adj (.outer e 1) (.inner e 1) from ⟨rfl, rfl, by decide⟩) hf2)
      (Walk.cons (del_adj (show (H0 G).Adj (.inner e 1) (.inner e 3) from ⟨rfl, Or.inl rfl⟩) hf3)
        (Walk.cons (del_adj (show (H0 G).Adj (.inner e 3) (.inner e 0) from ⟨rfl, Or.inl (by decide)⟩) hf4)
          Walk.nil)))⟩

private lemma lift_step_avoiding {e e' : G.edgeSet} (hne : e' ≠ e)
    {forbidden : Sym2 (GadVert V G)}
    (hf : forbidden = s(.orig (src G e), .outer e 0) ∨
          forbidden = s(.orig (dst G e), .inner e 0)) :
    ((H0 G).deleteEdges {forbidden}).Reachable (.orig (src G e')) (.orig (dst G e')) := by
  have ne_forb : ∀ a b : GadVert V G,
      (∀ v, a ≠ .orig v) → (∀ i, a ≠ .outer e i) → (∀ i, a ≠ .inner e i) →
      s(a, b) ≠ forbidden := by
    intro a b h1 h2 h3
    rcases hf with rfl | rfl
    · exact sym2_ne_of_left_ne (h1 _) (h2 _)
    · exact sym2_ne_of_left_ne (h1 _) (h3 _)
  have hs1 : ((H0 G).deleteEdges {forbidden}).Adj (.orig (src G e')) (.outer e' 0) :=
    del_adj ⟨rfl, rfl⟩ (by
      rw [Sym2.eq_swap]
      exact ne_forb _ _ (by simp) (by simp [hne]) (by simp))
  have hs2 : ((H0 G).deleteEdges {forbidden}).Adj (.inner e' 0) (.orig (dst G e')) :=
    del_adj ⟨rfl, rfl⟩ (ne_forb _ _ (by simp) (by simp) (by simp [hne]))
  have hmid : ((H0 G).deleteEdges {forbidden}).Reachable (.outer e' 0) (.inner e' 0) :=
    gadget_internal_reachable G e'
      (ne_forb _ _ (by simp) (by simp [hne]) (by simp))
      (ne_forb _ _ (by simp) (by simp [hne]) (by simp))
      (ne_forb _ _ (by simp) (by simp) (by simp [hne]))
      (ne_forb _ _ (by simp) (by simp) (by simp [hne]))
  exact (Reachable.trans (Adj.reachable hs1) hmid).trans (Adj.reachable hs2)

private lemma lift_walk_avoiding {e : G.edgeSet} {forbidden : Sym2 (GadVert V G)}
    (hf : forbidden = s(.orig (src G e), .outer e 0) ∨
          forbidden = s(.orig (dst G e), .inner e 0))
    {u v : V} (p : (G.deleteEdges {e.val}).Walk u v) :
    ((H0 G).deleteEdges {forbidden}).Reachable (.orig u) (.orig v) := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    obtain ⟨hG, hneVal⟩ := SimpleGraph.deleteEdges_adj.mp hab
    let e' : G.edgeSet := ⟨s(a, b), hG⟩
    have hne : e' ≠ e := fun h => hneVal (congrArg Subtype.val h)
    have hstep : ((H0 G).deleteEdges {forbidden}).Reachable (.orig a) (.orig b) := by
      rcases endpoints_of_edge_eq G (e := e') rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
        exact lift_step_avoiding G hne hf
      · rw [← h1, ← h2]
        exact (lift_step_avoiding G hne hf).symm
    exact hstep.trans ih

private lemma isBridgeless_H0 (hbr : G.IsBridgeless) : (H0 G).IsBridgeless := by
  intro ed hed
  refine Sym2.ind (fun x y hxy => ?_) ed hed
  rw [SimpleGraph.isBridge_iff, not_not]
  rw [SimpleGraph.mem_edgeSet] at hxy
  cases x with
  | orig v =>
    cases y with
    | orig u => exact hxy.elim
    | outer e i =>
      rcases hxy with ⟨rfl, rfl⟩
      have hnb : ¬ G.IsBridge e.val := hbr e.val e.property
      rw [edge_eq G e, SimpleGraph.isBridge_iff, not_not] at hnb
      rw [← edge_eq G e] at hnb
      obtain ⟨p⟩ := hnb
      have hp := lift_walk_avoiding G (e := e) (Or.inl rfl) p
      have hdst : ((H0 G).deleteEdges {s(GadVert.orig (src G e), GadVert.outer e 0)}).Adj
          (.orig (dst G e)) (.inner e 0) :=
        del_adj ⟨rfl, rfl⟩ (sym2_ne_of_right_ne (by simp) (by simp))
      have hmid := (gadget_internal_reachable G e (forbidden := s(.orig (src G e), .outer e 0))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_right_ne (by simp) (by simp))).symm
      exact (hp.trans (Adj.reachable hdst)).trans hmid
    | inner e i =>
      rcases hxy with ⟨rfl, rfl⟩
      have hnb : ¬ G.IsBridge e.val := hbr e.val e.property
      rw [edge_eq G e, SimpleGraph.isBridge_iff, not_not] at hnb
      rw [← edge_eq G e] at hnb
      obtain ⟨p⟩ := hnb
      have hp := (lift_walk_avoiding G (e := e) (Or.inr rfl) p).symm
      have hsrc : ((H0 G).deleteEdges {s(GadVert.orig (dst G e), GadVert.inner e 0)}).Adj
          (.orig (src G e)) (.outer e 0) :=
        del_adj ⟨rfl, rfl⟩ (sym2_ne_of_right_ne (by simp) (by simp))
      have hmid := gadget_internal_reachable G e (forbidden := s(.orig (dst G e), .inner e 0))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_left_ne (by simp) (by simp))
      exact (hp.trans (Adj.reachable hsrc)).trans hmid
  | outer e i =>
    cases y with
    | orig v =>
      rcases hxy with ⟨rfl, rfl⟩
      rw [Sym2.eq_swap]
      have hnb : ¬ G.IsBridge e.val := hbr e.val e.property
      rw [edge_eq G e, SimpleGraph.isBridge_iff, not_not] at hnb
      rw [← edge_eq G e] at hnb
      obtain ⟨p⟩ := hnb
      have hp := lift_walk_avoiding G (e := e) (Or.inl rfl) p
      have hdst : ((H0 G).deleteEdges {s(GadVert.orig (src G e), GadVert.outer e 0)}).Adj
          (.orig (dst G e)) (.inner e 0) :=
        del_adj ⟨rfl, rfl⟩ (sym2_ne_of_right_ne (by simp) (by simp))
      have hmid := (gadget_internal_reachable G e (forbidden := s(.orig (src G e), .outer e 0))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_right_ne (by simp) (by simp))).symm
      exact ((hp.trans (Adj.reachable hdst)).trans hmid).symm
    | outer e' j =>
      rcases hxy with ⟨rfl, rfl | rfl⟩
      · exact outer_cycle_reachable G e i
      · rw [Sym2.eq_swap]
        exact (outer_cycle_reachable G e j).symm
    | inner e' j =>
      rcases hxy with ⟨rfl, rfl, hi⟩
      exact spoke_reachable G e hi
  | inner e i =>
    cases y with
    | orig v =>
      rcases hxy with ⟨rfl, rfl⟩
      rw [Sym2.eq_swap]
      have hnb : ¬ G.IsBridge e.val := hbr e.val e.property
      rw [edge_eq G e, SimpleGraph.isBridge_iff, not_not] at hnb
      rw [← edge_eq G e] at hnb
      obtain ⟨p⟩ := hnb
      have hp := (lift_walk_avoiding G (e := e) (Or.inr rfl) p).symm
      have hsrc : ((H0 G).deleteEdges {s(GadVert.orig (dst G e), GadVert.inner e 0)}).Adj
          (.orig (src G e)) (.outer e 0) :=
        del_adj ⟨rfl, rfl⟩ (sym2_ne_of_right_ne (by simp) (by simp))
      have hmid := gadget_internal_reachable G e (forbidden := s(.orig (dst G e), .inner e 0))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_right_ne (by simp) (by simp))
        (sym2_ne_of_left_ne (by simp) (by simp))
      exact ((hp.trans (Adj.reachable hsrc)).trans hmid).symm
    | outer e' j =>
      rcases hxy with ⟨rfl, rfl, hi⟩
      rw [Sym2.eq_swap]
      exact (spoke_reachable G e hi).symm
    | inner e' j =>
      rcases hxy with ⟨rfl, rfl | rfl⟩
      · exact inner_star_reachable G e i
      · rw [Sym2.eq_swap]
        exact (inner_star_reachable G e j).symm

/- Parity lemma for perfect matchings across a 10-vertex Petersen gadget -/

private lemma even_card_of_invol_no_fixed {α : Type*} [DecidableEq α]
    (m : α → α) (hm : Function.Involutive m) (hfix : ∀ x, m x ≠ x)
    (A : Finset α) (hclosed : ∀ x ∈ A, m x ∈ A) : Even A.card := by
  induction h : A.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hne : A.Nonempty
    · obtain ⟨x, hx⟩ := hne
      let A' := (A.erase x).erase (m x)
      have hmx : m x ∈ A.erase x := Finset.mem_erase.mpr ⟨hfix x, hclosed x hx⟩
      have hcard' : A'.card + 2 = A.card := by
        have h1 : A'.card + 1 = (A.erase x).card := Finset.card_erase_add_one hmx
        have h2 : (A.erase x).card + 1 = A.card := Finset.card_erase_add_one hx
        omega
      have hclosed' : ∀ y ∈ A', m y ∈ A' := by
        intro y hy
        have hy1 : y ≠ m x := (Finset.mem_erase.mp hy).1
        have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hyA : y ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
        refine Finset.mem_erase.mpr ⟨fun hmy => hy2 (by rw [← hm y, hmy, hm]),
          Finset.mem_erase.mpr ⟨fun hmy => hy1 (by rw [← hm y, hmy]), hclosed y hyA⟩⟩
      obtain ⟨k, hk⟩ := ih A'.card (by omega) A' hclosed' rfl
      exact ⟨k + 1, by omega⟩
    · subst h
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨0, by simp⟩

private lemma attach_src_iff_attach_dst {Q : (H0 G).Subgraph} (hQ : Q.IsPerfectMatching)
    (e : G.edgeSet) :
    Q.Adj (.orig (src G e)) (.outer e 0) ↔ Q.Adj (.orig (dst G e)) (.inner e 0) := by
  have huniq : ∀ x : GadVert V G, ∃! y, Q.Adj x y :=
    SimpleGraph.Subgraph.isPerfectMatching_iff.mp hQ
  let m : GadVert V G → GadVert V G := fun x => (huniq x).choose
  have hm_adj : ∀ x, Q.Adj x (m x) := fun x => (huniq x).choose_spec.1
  have hm_eq : ∀ x y, Q.Adj x y ↔ y = m x := fun x y =>
    ⟨fun h => (huniq x).choose_spec.2 y h, fun h => h ▸ hm_adj x⟩
  have hm_invol : Function.Involutive m := fun x =>
    ((hm_eq (m x) x).mp (Q.symm.symm _ _ (hm_adj x))).symm
  have hm_nofix : ∀ x, m x ≠ x := fun x h => by
    have hq := hm_adj x
    rw [h] at hq
    exact Q.loopless.irrefl x hq
  let S : Finset (GadVert V G) :=
    (Finset.univ.image (GadVert.outer e)) ∪ (Finset.univ.image (GadVert.inner e))
  have hS_card : S.card = 10 := by
    have hdisj : Disjoint (Finset.univ.image (GadVert.outer e))
        (Finset.univ.image (GadVert.inner e)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
      exact absurd hj (by simp)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (GadVert.outer.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (GadVert.inner.inj h).2)]
    simp
  have hmem_S_outer (i : Fin 5) : GadVert.outer e i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hmem_S_inner (i : Fin 5) : GadVert.inner e i ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let Sin := S.filter (fun x => m x ∈ S)
  let Sout := S.filter (fun x => m x ∉ S)
  have hsum : Sin.card + Sout.card = 10 := by
    rw [Finset.card_filter_add_card_filter_not, hS_card]
  have hSin_even : Even Sin.card := by
    apply even_card_of_invol_no_fixed m hm_invol hm_nofix Sin
    intro x hx
    obtain ⟨hxS, hmxS⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hmxS, by rw [hm_invol]; exact hxS⟩
  have hSout_even : Even Sout.card := by
    obtain ⟨k, hk⟩ := hSin_even
    exact ⟨5 - k, by omega⟩
  have hSout_sub : Sout ⊆ ({.outer e 0, .inner e 0} : Finset (GadVert V G)) := by
    intro x hx
    obtain ⟨hxS, hmxNot⟩ := Finset.mem_filter.mp hx
    have hadj : (H0 G).Adj x (m x) := Q.adj_sub (hm_adj x)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_union.mp hxS with hx1 | hx2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      by_cases hi : i = 0
      · exact Or.inl (by rw [hi])
      · exfalso
        apply hmxNot
        rcases (adj_outer_nonzero_iff G e hi (m (.outer e i))).mp hadj with h | h | h <;> rw [h]
        · exact hmem_S_inner i
        · exact hmem_S_outer (i + 1)
        · exact hmem_S_outer (i - 1)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx2
      by_cases hi : i = 0
      · exact Or.inr (by rw [hi])
      · exfalso
        apply hmxNot
        rcases (adj_inner_nonzero_iff G e hi (m (.inner e i))).mp hadj with h | h | h <;> rw [h]
        · exact hmem_S_outer i
        · exact hmem_S_inner (i + 2)
        · exact hmem_S_inner (i - 2)
  have hnotS_orig (v : V) : GadVert.orig v ∉ S := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact absurd hi (by simp)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact absurd hi (by simp)
  have hout0 : GadVert.outer e 0 ∈ Sout ↔ Q.Adj (.orig (src G e)) (.outer e 0) := by
    simp only [Sout, Finset.mem_filter, hmem_S_outer 0, true_and]
    constructor
    · intro hnot
      have hadj : (H0 G).Adj (.outer e 0) (m (.outer e 0)) := Q.adj_sub (hm_adj (.outer e 0))
      rcases (adj_outer_zero_iff G e (m (.outer e 0))).mp hadj with h | h | h
      · exact Q.symm.symm _ _ ((hm_eq _ _).mpr h.symm)
      · exact (hnot (h ▸ hmem_S_outer 1)).elim
      · exact (hnot (h ▸ hmem_S_outer 4)).elim
    · intro hq
      rw [← (hm_eq _ _).mp (Q.symm.symm _ _ hq)]
      exact hnotS_orig (src G e)
  have hinn0 : GadVert.inner e 0 ∈ Sout ↔ Q.Adj (.orig (dst G e)) (.inner e 0) := by
    simp only [Sout, Finset.mem_filter, hmem_S_inner 0, true_and]
    constructor
    · intro hnot
      have hadj : (H0 G).Adj (.inner e 0) (m (.inner e 0)) := Q.adj_sub (hm_adj (.inner e 0))
      rcases (adj_inner_zero_iff G e (m (.inner e 0))).mp hadj with h | h | h
      · exact Q.symm.symm _ _ ((hm_eq _ _).mpr h.symm)
      · exact (hnot (h ▸ hmem_S_inner 2)).elim
      · exact (hnot (h ▸ hmem_S_inner 3)).elim
    · intro hq
      rw [← (hm_eq _ _).mp (Q.symm.symm _ _ hq)]
      exact hnotS_orig (dst G e)
  rw [← hout0, ← hinn0]
  have hne : GadVert.outer e 0 ≠ GadVert.inner e 0 := by simp
  by_cases h1 : GadVert.outer e 0 ∈ Sout <;> by_cases h2 : GadVert.inner e 0 ∈ Sout
  · simp [h1, h2]
  · exfalso
    have hEq : Sout = {.outer e 0} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        rcases Finset.mem_insert.mp (hSout_sub hx) with rfl | hx'
        · rfl
        · rw [Finset.mem_singleton.mp hx'] at hx; exact (h2 hx).elim
      · rintro rfl; exact h1
    rw [hEq, Finset.card_singleton] at hSout_even
    obtain ⟨k, hk⟩ := hSout_even; omega
  · exfalso
    have hEq : Sout = {.inner e 0} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        rcases Finset.mem_insert.mp (hSout_sub hx) with rfl | hx'
        · exact (h1 hx).elim
        · exact Finset.mem_singleton.mp hx'
      · rintro rfl; exact h2
    rw [hEq, Finset.card_singleton] at hSout_even
    obtain ⟨k, hk⟩ := hSout_even; omega
  · simp [h1, h2]

/- Projection of a perfect matching of H0 to a perfect matching of G -/

private noncomputable def project0 (Q : (H0 G).Subgraph) : G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ h : G.Adj u v, Q.Adj (.orig (src G ⟨s(u, v), h⟩)) (.outer ⟨s(u, v), h⟩ 0)
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := by
    constructor
    rintro u v ⟨h, hq⟩
    refine ⟨h.symm, ?_⟩
    have heq : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    rwa [heq]

private lemma project0_isPerfectMatching {Q : (H0 G).Subgraph} (hQ : Q.IsPerfectMatching) :
    (project0 G Q).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  have huniq : ∀ x : GadVert V G, ∃! y, Q.Adj x y :=
    SimpleGraph.Subgraph.isPerfectMatching_iff.mp hQ
  intro v
  obtain ⟨y, hyQ, hyUniq⟩ := huniq (.orig v)
  have hyH : (H0 G).Adj (.orig v) y := Q.adj_sub hyQ
  cases y with
  | orig u => exact hyH.elim
  | outer e i =>
    rcases hyH with ⟨rfl, hsrc⟩
    refine ⟨dst G e, ?_, ?_⟩
    · have hadj : G.Adj v (dst G e) := hsrc ▸ adj_src_dst G e
      have heq : (⟨s(v, dst G e), hadj⟩ : G.edgeSet) = e :=
        Subtype.ext (show s(v, dst G e) = e.val by rw [← hsrc, ← edge_eq G e])
      exact ⟨hadj, by rwa [heq, hsrc]⟩
    · rintro w ⟨hw, hqw⟩
      set e' : G.edgeSet := ⟨s(v, w), hw⟩
      rcases endpoints_of_edge_eq G (e := e') rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hq' : Q.Adj (.orig v) (.outer e' 0) := by rwa [← h1]
        have he' : GadVert.outer e' 0 = GadVert.outer e 0 := hyUniq _ hq'
        have heEq : e' = e := (GadVert.outer.inj he').1
        rw [← h2, heEq]
      · have hq' : Q.Adj (.orig v) (.inner e' 0) := by
          rw [← h2]
          exact (attach_src_iff_attach_dst G hQ e').mp hqw
        exact absurd (hyUniq _ hq') (by simp)
  | inner e i =>
    rcases hyH with ⟨rfl, hdst⟩
    refine ⟨src G e, ?_, ?_⟩
    · have hadj : G.Adj v (src G e) := hdst ▸ (adj_src_dst G e).symm
      have heq : (⟨s(v, src G e), hadj⟩ : G.edgeSet) = e :=
        Subtype.ext (show s(v, src G e) = e.val by rw [← hdst, Sym2.eq_swap, ← edge_eq G e])
      refine ⟨hadj, ?_⟩
      rw [heq]
      exact (attach_src_iff_attach_dst G hQ e).mpr (by rwa [hdst])
    · rintro w ⟨hw, hqw⟩
      set e' : G.edgeSet := ⟨s(v, w), hw⟩
      rcases endpoints_of_edge_eq G (e := e') rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hq' : Q.Adj (.orig v) (.outer e' 0) := by rwa [← h1]
        exact absurd (hyUniq _ hq') (by simp)
      · have hq' : Q.Adj (.orig v) (.inner e' 0) := by
          rw [← h2]
          exact (attach_src_iff_attach_dst G hQ e').mp hqw
        have he' : GadVert.inner e' 0 = GadVert.inner e 0 := hyUniq _ hq'
        have heEq : e' = e := (GadVert.inner.inj he').1
        rw [← h1, heEq]

/- Local vertex-incidence sum = 1 lemma -/

private lemma perfectMatching_sum_three {α : Type*} {K : SimpleGraph α}
    {Q : K.Subgraph} (hQ : Q.IsPerfectMatching) {x a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ y, K.Adj x y ↔ y = a ∨ y = b ∨ y = c) :
    (if s(x, a) ∈ Q.edgeSet then 1 else 0) +
      (if s(x, b) ∈ Q.edgeSet then 1 else 0) +
      (if s(x, c) ∈ Q.edgeSet then 1 else 0) = 1 := by
  obtain ⟨y, hyQ, hyUniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hQ x
  have hmem (z : α) : s(x, z) ∈ Q.edgeSet ↔ z = y := by
    rw [SimpleGraph.Subgraph.mem_edgeSet]
    exact ⟨fun hz => hyUniq z hz, fun hz => hz ▸ hyQ⟩
  rcases (h y).mp (Q.adj_sub hyQ) with rfl | rfl | rfl
  · simp [hmem, hab.symm, hac.symm]
  · simp [hmem, hab, hbc.symm]
  · simp [hmem, hac, hbc]

/- Gadget edge families in H0 -/

private noncomputable def sp0 (e : G.edgeSet) (i : Fin 5) : (H0 G).edgeSet :=
  if hi : i = 0 then
    ⟨s(.orig (src G e), .outer e 0), by rw [SimpleGraph.mem_edgeSet]; exact ⟨rfl, rfl⟩⟩
  else
    ⟨s(.outer e i, .inner e i), by rw [SimpleGraph.mem_edgeSet]; exact ⟨rfl, rfl, hi⟩⟩

private noncomputable def out0 (e : G.edgeSet) (i : Fin 5) : (H0 G).edgeSet :=
  ⟨s(.outer e i, .outer e (i + 1)), by rw [SimpleGraph.mem_edgeSet]; exact ⟨rfl, Or.inl rfl⟩⟩

private noncomputable def inn0 (e : G.edgeSet) (i : Fin 5) : (H0 G).edgeSet :=
  ⟨s(.inner e i, .inner e (i + 2)), by rw [SimpleGraph.mem_edgeSet]; exact ⟨rfl, Or.inl rfl⟩⟩

private lemma gadget_rules_H0 (e : G.edgeSet) {Q : (H0 G).Subgraph} (hQ : Q.IsPerfectMatching) :
    (e.val ∈ (project0 G Q).edgeSet ↔ (sp0 G e 0).val ∈ Q.edgeSet) ∧
    ∀ i : Fin 5,
      ((if (sp0 G e i).val ∈ Q.edgeSet then 1 else 0) +
        (if (out0 G e i).val ∈ Q.edgeSet then 1 else 0) +
        (if (out0 G e (i - 1)).val ∈ Q.edgeSet then 1 else 0) = 1) ∧
      ((if (sp0 G e i).val ∈ Q.edgeSet then 1 else 0) +
        (if (inn0 G e i).val ∈ Q.edgeSet then 1 else 0) +
        (if (inn0 G e (i - 2)).val ∈ Q.edgeSet then 1 else 0) = 1) := by
  constructor
  · rw [edge_eq G e, SimpleGraph.Subgraph.mem_edgeSet]
    simp only [project0, sp0, ↓reduceDIte, SimpleGraph.Subgraph.mem_edgeSet]
    constructor
    · rintro ⟨hadj, hq⟩
      have heq : (⟨s(src G e, dst G e), hadj⟩ : G.edgeSet) = e := Subtype.ext (edge_eq G e).symm
      rwa [heq] at hq
    · intro hq
      have hadj : G.Adj (src G e) (dst G e) := adj_src_dst G e
      have heq : (⟨s(src G e, dst G e), hadj⟩ : G.edgeSet) = e := Subtype.ext (edge_eq G e).symm
      exact ⟨hadj, by rwa [heq]⟩
  · intro i
    constructor
    · by_cases hi : i = 0
      · subst hi
        have hsum := perfectMatching_sum_three hQ (x := GadVert.outer e 0)
          (a := GadVert.orig (src G e)) (b := GadVert.outer e 1) (c := GadVert.outer e 4)
          (by simp) (by simp) (by simp) (adj_outer_zero_iff G e)
        have hsp : (sp0 G e 0).val = s(.outer e 0, .orig (src G e)) := by
          simp [sp0, Sym2.eq_swap]
        have ho1 : (out0 G e 0).val = s(.outer e 0, .outer e 1) := by simp [out0]
        have ho2 : (out0 G e (0 - 1)).val = s(.outer e 0, .outer e 4) := by
          simp only [out0, show (0 : Fin 5) - 1 = 4 by decide,
            show (4 : Fin 5) + 1 = 0 by decide, Sym2.eq_swap]
        rw [hsp, ho1, ho2]
        exact hsum
      · have hsum := perfectMatching_sum_three hQ (x := GadVert.outer e i)
          (a := GadVert.inner e i) (b := GadVert.outer e (i + 1)) (c := GadVert.outer e (i - 1))
          (by simp) (by simp)
          (by intro h; exact fin5_add_one_ne_sub_one i (GadVert.outer.inj h).2)
          (adj_outer_nonzero_iff G e hi)
        have hsp : (sp0 G e i).val = s(.outer e i, .inner e i) := by simp [sp0, hi]
        have ho1 : (out0 G e i).val = s(.outer e i, .outer e (i + 1)) := by simp [out0]
        have ho2 : (out0 G e (i - 1)).val = s(.outer e i, .outer e (i - 1)) := by
          simp only [out0, sub_add_cancel, Sym2.eq_swap]
        rw [hsp, ho1, ho2]
        exact hsum
    · by_cases hi : i = 0
      · subst hi
        have hsum := perfectMatching_sum_three hQ (x := GadVert.inner e 0)
          (a := GadVert.orig (dst G e)) (b := GadVert.inner e 2) (c := GadVert.inner e 3)
          (by simp) (by simp) (by simp) (adj_inner_zero_iff G e)
        have hsp_iff : (sp0 G e 0).val ∈ Q.edgeSet ↔
            s(GadVert.inner e 0, GadVert.orig (dst G e)) ∈ Q.edgeSet := by
          simp only [sp0, ↓reduceDIte, SimpleGraph.Subgraph.mem_edgeSet]
          exact (attach_src_iff_attach_dst G hQ e).trans ⟨fun h => Q.symm.symm _ _ h, fun h => Q.symm.symm _ _ h⟩
        have hi1 : (inn0 G e 0).val = s(.inner e 0, .inner e 2) := by simp [inn0]
        have hi2 : (inn0 G e (0 - 2)).val = s(.inner e 0, .inner e 3) := by
          simp only [inn0, show (0 : Fin 5) - 2 = 3 by decide,
            show (3 : Fin 5) + 2 = 0 by decide, Sym2.eq_swap]
        rw [hi1, hi2]
        simp only [hsp_iff]
        exact hsum
      · have hsum := perfectMatching_sum_three hQ (x := GadVert.inner e i)
          (a := GadVert.outer e i) (b := GadVert.inner e (i + 2)) (c := GadVert.inner e (i - 2))
          (by simp) (by simp)
          (by intro h; exact fin5_add_two_ne_sub_two i (GadVert.inner.inj h).2)
          (adj_inner_nonzero_iff G e hi)
        have hsp : (sp0 G e i).val = s(.inner e i, .outer e i) := by
          simp [sp0, hi, Sym2.eq_swap]
        have hi1 : (inn0 G e i).val = s(.inner e i, .inner e (i + 2)) := by simp [inn0]
        have hi2 : (inn0 G e (i - 2)).val = s(.inner e i, .inner e (i - 2)) := by
          simp only [inn0, sub_add_cancel, Sym2.eq_swap]
        rw [hsp, hi1, hi2]
        exact hsum

/- Transport along a graph isomorphism -/

private lemma iso_isCubic {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {K : SimpleGraph α} {L : SimpleGraph β} [DecidableRel K.Adj] [DecidableRel L.Adj]
    (iso : K ≃g L) (hc : IsCubic L) : IsCubic K := by
  intro v
  rw [← hc (iso v)]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_nbij' iso iso.symm
  · intro w hw
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
    exact iso.map_rel_iff.mpr hw
  · intro w hw
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
    rw [← iso.map_rel_iff, iso.apply_symm_apply]
    exact hw
  · intro w _; exact iso.symm_apply_apply w
  · intro w _; exact iso.apply_symm_apply w

private lemma iso_isBridgeless {α β : Type} {K : SimpleGraph α} {L : SimpleGraph β}
    (iso : K ≃g L) (hbr : L.IsBridgeless) : K.IsBridgeless := by
  intro ed hed
  refine Sym2.ind (fun u v huv => ?_) ed hed
  rw [SimpleGraph.isBridge_iff, not_not]
  rw [SimpleGraph.mem_edgeSet] at huv
  have hL : L.Adj (iso u) (iso v) := iso.map_rel_iff.mpr huv
  have hnb : ¬ L.IsBridge s(iso u, iso v) := hbr s(iso u, iso v) hL
  rw [SimpleGraph.isBridge_iff, not_not] at hnb
  obtain ⟨p⟩ := hnb
  let f : L.deleteEdges {s(iso u, iso v)} →g K.deleteEdges {s(u, v)} :=
    { toFun := iso.symm
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab ⊢
        refine ⟨iso.symm.map_rel_iff.mpr hab.1, ?_⟩
        intro hEq
        apply hab.2
        simp only [Set.mem_singleton_iff] at hEq ⊢
        have := congrArg (Sym2.map iso) hEq
        simp only [Sym2.map_mk, iso.apply_symm_apply] at this
        exact this }
  have hp : (K.deleteEdges {s(u, v)}).Reachable (iso.symm (iso u)) (iso.symm (iso v)) :=
    ⟨p.map f⟩
  simpa only [iso.symm_apply_apply] using hp

private lemma iso_map_isPerfectMatching {α β : Type} {K : SimpleGraph α} {L : SimpleGraph β}
    (iso : K ≃g L) {Q : K.Subgraph} (hQ : Q.IsPerfectMatching) :
    (Q.map iso.toHom).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hQ ⊢
  intro x
  obtain ⟨y, hyQ, hyUniq⟩ := hQ (iso.symm x)
  refine ⟨iso y, ?_, ?_⟩
  · exact ⟨iso.symm x, y, hyQ, iso.apply_symm_apply x, rfl⟩
  · rintro z ⟨a, b, hab, ha, rfl⟩
    change iso a = x at ha
    have ha' : a = iso.symm x := by
      have := congrArg iso.symm ha
      simpa only [iso.symm_apply_apply] using this
    subst ha'
    exact congrArg iso (hyUniq b hab)

private lemma iso_mem_edgeSet_map {α β : Type} {K : SimpleGraph α} {L : SimpleGraph β}
    (iso : K ≃g L) (Q : K.Subgraph) (e : L.edgeSet) :
    Sym2.map iso.symm e.val ∈ Q.edgeSet ↔ e.val ∈ (Q.map iso.toHom).edgeSet := by
  rcases e with ⟨e, he⟩
  refine Sym2.ind (fun a b _ => ?_) e he
  simp only [Sym2.map_mk, SimpleGraph.Subgraph.mem_edgeSet]
  constructor
  · intro h
    exact ⟨iso.symm a, iso.symm b, h, iso.apply_symm_apply a, iso.apply_symm_apply b⟩
  · rintro ⟨x, y, hxy, hx, hy⟩
    change iso x = a at hx
    change iso y = b at hy
    rw [← hx, ← hy]
    simpa only [iso.symm_apply_apply] using hxy

end Construction

end OMA.BergeFulkersonPetersenGadget

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R2.H2 := by
  classical
  intro V _ _ G _ hcubic hbridge
  let n : ℕ := Fintype.card (OMA.BergeFulkersonPetersenGadget.GadVert V G)
  let eqv : OMA.BergeFulkersonPetersenGadget.GadVert V G ≃ Fin n :=
    Fintype.equivFin (OMA.BergeFulkersonPetersenGadget.GadVert V G)
  let H0 := OMA.BergeFulkersonPetersenGadget.H0 G
  let H : SimpleGraph (Fin n) := H0.comap eqv.symm
  let iso : H ≃g H0 :=
    { toEquiv := eqv.symm
      map_rel_iff' := Iff.rfl }
  have hH_cubic : BergeFulkersonConjecture.IsCubic H :=
    OMA.BergeFulkersonPetersenGadget.iso_isCubic iso
      (OMA.BergeFulkersonPetersenGadget.isCubic_H0 G hcubic)
  have hH_bridge : H.IsBridgeless :=
    OMA.BergeFulkersonPetersenGadget.iso_isBridgeless iso
      (OMA.BergeFulkersonPetersenGadget.isBridgeless_H0 G hbridge)
  let project : H.Subgraph → G.Subgraph :=
    fun Q => OMA.BergeFulkersonPetersenGadget.project0 G (Q.map iso.toHom)
  have hproj : ∀ Q, Q.IsPerfectMatching → (project Q).IsPerfectMatching := fun Q hQ =>
    OMA.BergeFulkersonPetersenGadget.project0_isPerfectMatching G
      (OMA.BergeFulkersonPetersenGadget.iso_map_isPerfectMatching iso hQ)
  let mapEdge : H0.edgeSet → H.edgeSet := fun a =>
    ⟨Sym2.map iso.symm a.val, by
      rcases a with ⟨a, ha⟩
      refine Sym2.ind (fun x y hxy => ?_) a ha
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      exact iso.symm.map_rel_iff.mpr hxy⟩
  refine ⟨n, H, hH_cubic, hH_bridge, project, hproj, ?_⟩
  intro e he
  let e' : G.edgeSet := ⟨e, he⟩
  refine ⟨fun i => mapEdge (OMA.BergeFulkersonPetersenGadget.sp0 G e' i),
          fun i => mapEdge (OMA.BergeFulkersonPetersenGadget.out0 G e' i),
          fun i => mapEdge (OMA.BergeFulkersonPetersenGadget.inn0 G e' i), ?_⟩
  intro Q hQ
  have hrules := OMA.BergeFulkersonPetersenGadget.gadget_rules_H0 G e'
    (OMA.BergeFulkersonPetersenGadget.iso_map_isPerfectMatching iso hQ)
  have hm (a : H0.edgeSet) : (mapEdge a).val ∈ Q.edgeSet ↔ a.val ∈ (Q.map iso.toHom).edgeSet :=
    OMA.BergeFulkersonPetersenGadget.iso_mem_edgeSet_map iso Q a
  simp only [hm]
  exact hrules
