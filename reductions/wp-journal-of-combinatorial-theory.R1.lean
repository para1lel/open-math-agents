import OMAStatements.S_wp_journal_of_combinatorial_theory

-- Credit: @para1lel

namespace OMA.R_wp_journal_of_combinatorial_theory_R1

open OMA.S_wp_journal_of_combinatorial_theory SimpleGraph

private def valid (C : List GraphCode) : Prop :=
  ∀ c ∈ C, (decodeGraph c).Connected

private def componentCover (C : List GraphCode) : Prop :=
  ∃ (I : Type) (V : I → Type) (G : ∀ i, SimpleGraph (V i)),
    Countable I ∧ (∀ i, Countable (V i) ∧ (G i).Connected ∧ isFree C (G i)) ∧
    ∀ (W : Type) (H : SimpleGraph W), Countable W → H.Connected → isFree C H →
      ∃ i, Nonempty (H ↪g G i)

private theorem free_of_injective_hom {C : List GraphCode} {V W : Type}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : H →g G)
    (he : Function.Injective e) (hG : isFree C G) : isFree C H := by
  intro c hc h
  obtain ⟨f, hf⟩ := h
  exact hG c hc ⟨e.comp f, he.comp hf⟩

private lemma component_eq_of_reachable {V : Type} {G : SimpleGraph V} {x y : V}
    (h : G.Reachable x y) : G.connectedComponentMk x = G.connectedComponentMk y :=
  ConnectedComponent.sound h

private lemma universal_cover {C : List GraphCode} (h : hasStrongUniversal C) : componentCover C := by
  obtain ⟨V, G, hV, hfree, hU⟩ := h
  letI := hV
  refine ⟨G.ConnectedComponent, fun c => c.supp, fun c => c.toSimpleGraph, ?_, ?_, ?_⟩
  · exact (show Function.Surjective G.connectedComponentMk from fun c => c.exists_rep).countable
  · intro c
    exact ⟨inferInstance, c.connected_toSimpleGraph,
      free_of_injective_hom c.toSimpleGraph_hom Subtype.val_injective hfree⟩
  · intro W H hW hconn hfreeW
    obtain ⟨e⟩ := hU W H hW hfreeW
    obtain ⟨w⟩ := hconn.nonempty
    let c := G.connectedComponentMk (e w)
    have he (x : W) : e x ∈ c.supp :=
      component_eq_of_reachable ((hconn x w).map e.toHom)
    refine ⟨c, ⟨{
      toFun := fun x => ⟨e x, he x⟩
      inj' := fun _ _ h => e.injective (congrArg Subtype.val h)
      map_rel_iff' := e.map_rel_iff }⟩⟩

private def disjointUnion {I : Type} {V : I → Type} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Sigma V) where
  Adj x y := ∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, hxy⟩
    change i = j at h
    subst j
    exact ⟨rfl, hxy.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ ⟨h, hx⟩
    exact hx.ne rfl⟩

private lemma union_adj_same {I : Type} {V : I → Type} (G : ∀ i, SimpleGraph (V i))
    {i : I} {x y : V i} : (disjointUnion G).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (G i).Adj x y :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

private lemma union_reachable_index {I : Type} {V : I → Type} {G : ∀ i, SimpleGraph (V i)}
    {x y : Sigma V} (h : (disjointUnion G).Reachable x y) : x.1 = y.1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons e _ ih => exact e.choose.trans ih

private lemma union_free {I : Type} {V : I → Type} {G : ∀ i, SimpleGraph (V i)}
    {C : List GraphCode} (hvalid : valid C) (hfree : ∀ i, isFree C (G i)) :
    isFree C (disjointUnion G) := by
  intro c hc h
  obtain ⟨f, hf⟩ := h
  have hconnected := hvalid c hc
  obtain ⟨a⟩ := hconnected.nonempty
  let i := (f a).1
  have hi (v : Fin c.1) : (f v).1 = i :=
    union_reachable_index ((hconnected v a).map f)
  let value (v : Fin c.1) : V i := hi v ▸ (f v).2
  have hvalue (v : Fin c.1) : f v = ⟨i, value v⟩ := Sigma.eq (hi v) rfl
  let g : decodeGraph c →g G i :=
    { toFun := value
      map_rel' := by
        intro x y hxy
        have h := f.map_adj hxy
        rw [hvalue x, hvalue y] at h
        exact (union_adj_same G).1 h }
  apply hfree i c hc
  refine ⟨g, fun x y hxy => hf ?_⟩
  change value x = value y at hxy
  rw [hvalue x, hvalue y, hxy]

private lemma cover_universal {C : List GraphCode} (hvalid : valid C) (h : componentCover C) :
    hasStrongUniversal C := by
  classical
  obtain ⟨I, V, G, hI, hG, hcover⟩ := h
  letI := hI
  letI (i : I) : Countable (V i) := (hG i).1
  let U := disjointUnion (fun p : I × ℕ => G p.1)
  refine ⟨_, U, inferInstance, union_free hvalid (fun p => (hG p.1).2.2), ?_⟩
  intro W H hW hfree
  letI := hW
  haveI : Countable H.ConnectedComponent :=
    (show Function.Surjective H.connectedComponentMk from fun c => c.exists_rep).countable
  obtain ⟨label, hlabel⟩ := Countable.exists_injective_nat H.ConnectedComponent
  have hcomp (c : H.ConnectedComponent) : ∃ i, Nonempty (c.toSimpleGraph ↪g G i) :=
    hcover c.supp c.toSimpleGraph inferInstance c.connected_toSimpleGraph
      (free_of_injective_hom c.toSimpleGraph_hom Subtype.val_injective hfree)
  choose index embeddings using hcomp
  let e (c : H.ConnectedComponent) : c.toSimpleGraph ↪g G (index c) := (embeddings c).some
  let lift (c : H.ConnectedComponent) (x : c.supp) : Σ p : I × ℕ, V p.1 :=
    ⟨(index c, label c), e c x⟩
  let f (x : W) := lift (H.connectedComponentMk x) ⟨x, rfl⟩
  have hf (c : H.ConnectedComponent) (x : c.supp) : f x.val = lift c x := by
    obtain ⟨x, hx⟩ := x
    change H.connectedComponentMk x = c at hx
    subst c
    rfl
  have hAdj (c : H.ConnectedComponent) (x y : c.supp) :
      U.Adj (lift c x) (lift c y) ↔ H.Adj x.val y.val :=
    (union_adj_same (fun p : I × ℕ => G p.1)).trans (e c).map_rel_iff
  refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro x y hxy
    have hc : H.connectedComponentMk y = H.connectedComponentMk x :=
      (hlabel (congrArg (fun z => z.1.2) hxy)).symm
    let a : (H.connectedComponentMk x).supp := ⟨x, rfl⟩
    let b : (H.connectedComponentMk x).supp := ⟨y, hc⟩
    change f a.val = f b.val at hxy
    rw [hf _ a, hf _ b] at hxy
    exact congrArg Subtype.val ((e _).injective (eq_of_heq (Sigma.mk.inj_iff.mp hxy).2))
  · intro x y
    change U.Adj (f x) (f y) ↔ H.Adj x y
    have transfer (hc : H.connectedComponentMk x = H.connectedComponentMk y) :
        U.Adj (f x) (f y) ↔ H.Adj x y := by
      let a : (H.connectedComponentMk x).supp := ⟨x, rfl⟩
      let b : (H.connectedComponentMk x).supp := ⟨y, hc.symm⟩
      change U.Adj (f a.val) (f b.val) ↔ H.Adj a.val b.val
      rw [hf _ a, hf _ b]
      exact hAdj _ a b
    exact ⟨fun h => (transfer (hlabel (congrArg Prod.snd h.choose))).1 h,
      fun h => (transfer (component_eq_of_reachable h.reachable)).2 h⟩

private lemma re_certificates {check : List GraphCode × ℕ → Bool} (h : Computable check) :
    REPred (fun C => ∃ n, check (C, n) = true) := by
  have hsearch : Partrec (fun C => Nat.rfind fun n => Part.some (check (C, n))) :=
    Partrec.rfind h.partrec
  apply hsearch.dom_re.of_eq
  intro C
  let p : ℕ →. Bool := fun n => Part.some (check (C, n))
  exact (Nat.rfind_dom (p := p)).trans (by
    change (∃ n, true ∈ Part.some (check (C, n)) ∧
      ∀ {m : ℕ}, m < n → True) ↔ _
    constructor
    · rintro ⟨n, hn, _⟩
      exact ⟨n, (Part.mem_some_iff.mp hn).symm⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, Part.mem_some_iff.mpr hn.symm, fun _ => trivial⟩)

/-- A computable certificate checker recognizes the finite connected inputs for which
there is a countable cofinal family of connected free graphs under induced embedding. -/
def H1 : Prop :=
  ∃ check : List GraphCode × ℕ → Bool, Computable check ∧
    ∀ C, (valid C ∧ componentCover C) ↔ ∃ n, check (C, n) = true

/-- A computable certificate checker recognizes inputs with a disconnected forbidden
graph or without a countable cofinal family of connected free graphs. -/
def H2 : Prop :=
  ∃ check : List GraphCode × ℕ → Bool, Computable check ∧
    ∀ C, (¬ valid C ∨ ¬ componentCover C) ↔ ∃ n, check (C, n) = true

theorem main : H1 → H2 → type_of% @OMA.S_wp_journal_of_combinatorial_theory.main := by
  classical
  intro h₁ h₂
  obtain ⟨yes, hy, hyes⟩ := h₁
  obtain ⟨no, hn, hno⟩ := h₂
  have hcriterion (C : List GraphCode) :
      (valid C ∧ componentCover C) ↔ (valid C ∧ hasStrongUniversal C) :=
    ⟨fun ⟨hv, hc⟩ => ⟨hv, cover_universal hv hc⟩, fun ⟨hv, hu⟩ => ⟨hv, universal_cover hu⟩⟩
  apply ComputablePred.computable_iff_re_compl_re'.2
  constructor
  · exact (re_certificates hy).of_eq fun C => (hyes C).symm.trans (hcriterion C)
  · apply (re_certificates hn).of_eq
    intro C
    change (∃ n, no (C, n) = true) ↔ ¬ (valid C ∧ hasStrongUniversal C)
    rw [← hno C, ← hcriterion C]
    tauto

end OMA.R_wp_journal_of_combinatorial_theory_R1
