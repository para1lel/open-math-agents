import OMAReductions.R_opg_chords_of_longest_cycles_R5

/-!
# Attachment sizes for a chordless longest cycle

On a chordless cycle, each rim vertex has just two rim neighbors. Its
third neighbor lies outside the rim, by 3-connectivity. An attachment
component that meets the rim in at most two vertices would be separated
from the rest by deleting those vertices. Thus each odd attachment root
meets the rim at least three times. The remaining cases distinguish
whether one odd root meets it exactly three times.
-/

namespace OMA.R_opg_chords_of_longest_cycles_R5_H2_R1

open Finset SimpleGraph
open OMA.S_opg_chords_of_longest_cycles (IsKConnected IsLongestCycle HasChord)

private def attachment {V : Type} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hh => h.2 hh.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private noncomputable def root {V : Type} (A : SimpleGraph V) (v : V) : V :=
  Quot.out (A.connectedComponentMk v)

private noncomputable def oddRoots {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Finset V) : Finset V := by
  classical
  let r := root (attachment G R)
  exact univ.filter fun x => Odd (R.filter (fun v => r v = x)).card

/-- The case with an odd attachment root incident to exactly three rim vertices. -/
def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      let R := c.support.toFinset
      let r := root (attachment G R)
      let O := oddRoots G R
      O.card = 2 →
      (∀ a b, c.toSubgraph.Adj a b → ¬ (r a ∈ O ∧ r b ∈ O ∧ r a ≠ r b)) →
      (∀ x ∈ O, 3 ≤ (R.filter fun v => r v = x).card) →
      (∃ x ∈ O, (R.filter fun v => r v = x).card = 3) → HasChord c

/-- Both odd attachment roots are incident to at least five rim vertices. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G 3 →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c →
      let R := c.support.toFinset
      let r := root (attachment G R)
      let O := oddRoots G R
      O.card = 2 →
      (∀ a b, c.toSubgraph.Adj a b → ¬ (r a ∈ O ∧ r b ∈ O ∧ r a ≠ r b)) →
      (∀ x ∈ O, 5 ≤ (R.filter fun v => r v = x).card) → HasChord c

section

private theorem two_rim_neighbors {V : Type} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (c : G.Walk v v) (hc : c.IsCycle) (no : ¬ HasChord c) :
    ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧
      ∀ w ∈ c.support, G.Adj v w → w ∈ ({a,b} : Finset V) := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ a _ h p =>
    have pnon := Walk.not_nil_of_isCycle_cons hc
    let b := p.penultimate
    let q := p.dropLast
    have hb : G.Adj b v := p.adj_penultimate pnon
    have ep : q.concat hb = p := Walk.concat_dropLast hb
    have hp : p.IsPath := Walk.IsPath.mk'
      (by simpa only [Walk.support_cons, List.tail_cons] using hc.support_nodup)
    have hq : v ∉ q.support := (Walk.concat_isPath_iff hb).mp (ep ▸ hp) |>.2
    refine ⟨a,b,h,hb.symm,?_⟩
    intro w hw hvw
    have he : s(v,w) ∈ (Walk.cons h p).edges := by
      by_contra he
      exact no ⟨v,w,hvw,Walk.start_mem_support _,hw,he⟩
    rw [Walk.edges_cons, List.mem_cons, ← ep, Walk.edges_concat, List.concat_eq_append, List.mem_append] at he
    simp only [mem_insert, mem_singleton]
    rcases he with he | he | he
    · have hv : w ∈ s(v,a) := he ▸ Sym2.mem_mk_right v w
      exact Or.inl ((Sym2.mem_iff.mp hv).resolve_left hvw.ne.symm)
    · exact (hq (q.fst_mem_support_of_mem_edges he)).elim
    · have hv : w ∈ s(b,v) := (List.mem_singleton.mp he) ▸ Sym2.mem_mk_right v w
      exact Or.inr ((Sym2.mem_iff.mp hv).resolve_right hvw.ne.symm)

private theorem outside_neighbor {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (conn : IsKConnected G 3) {u v : V} (c : G.Walk u u) (hc : c.IsCycle)
    (no : ¬ HasChord c) (hv : v ∈ c.support) : ∃ w ∉ c.support, G.Adj v w := by
  let d := c.rotate v hv
  have no' : ¬ HasChord d := by
    rintro ⟨x,y,hxy,hx,hy,he⟩
    exact no ⟨x,y,hxy,(c.mem_support_rotate_iff v hv).mp hx,(c.mem_support_rotate_iff v hv).mp hy,
      fun h => he ((c.rotate_edges v hv).perm.mem_iff.mpr h)⟩
  obtain ⟨a,b,ha,hb,hn⟩ := two_rim_neighbors d (hc.rotate hv) no'
  by_contra blocked
  push Not at blocked
  let S : Finset V := {a,b}
  let H := G.induce (↑S : Set V)ᶜ
  have hS : S.card < 3 := lt_of_le_of_lt card_le_two (by decide)
  have vS : v ∈ (↑S : Set V)ᶜ := by
    simp [S, ha.ne, hb.ne]
  have exists_w : ∃ w : V, w ∉ ({v,a,b} : Finset V) := by
    by_contra h
    push Not at h
    have hs : (univ : Finset V) ⊆ {v,a,b} := fun x _ => h x
    have hb := (card_le_card hs).trans card_le_three
    rw [card_univ] at hb
    exact (not_le_of_gt conn.1) hb
  obtain ⟨w, hw⟩ := exists_w
  have hw' : w ≠ v ∧ w ≠ a ∧ w ≠ b := by simpa using hw
  let x : ↥((↑S : Set V)ᶜ) := ⟨v,vS⟩
  let y : ↥((↑S : Set V)ᶜ) := ⟨w,by simp [S,hw'.2.1,hw'.2.2]⟩
  have isolated (t : ↥((↑S : Set V)ᶜ)) : ¬ H.Adj x t := by
    intro h
    have hadj : G.Adj v t.val := h
    have onrim : t.val ∈ c.support := by_contra (fun hn => blocked t.val hn hadj)
    have hm := hn t.val ((c.mem_support_rotate_iff v hv).mpr onrim) hadj
    exact t.property hm
  have stay (t : ↥((↑S : Set V)ᶜ)) (h : Relation.ReflTransGen H.Adj x t) : t = x := by
    induction h with
    | refl => rfl
    | tail _ hstep ih => exact (isolated _ (ih ▸ hstep)).elim
  exact hw'.1 (congrArg Subtype.val (stay y ((H.reachable_iff_reflTransGen x y).mp ((conn.2 S hS).preconnected x y))))

private theorem attachment_size {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (conn : IsKConnected G 3) (R : Finset V) (hr : 3 ≤ R.card)
    (off : ∀ a ∈ R, ∃ w ∉ R, G.Adj a w) (x : V)
    (touches : ∃ a ∈ R, root (attachment G R) a = x) :
    3 ≤ (R.filter fun a => root (attachment G R) a = x).card := by
  classical
  let A := attachment G R
  let S := R.filter fun a => root A a = x
  change 3 ≤ S.card
  by_contra! small
  obtain ⟨a, ha, hax⟩ := touches
  obtain ⟨w, hw, haw⟩ := off a ha
  have hon : root A w = x := by
    have hadj : A.Adj a w := ⟨haw, fun h => hw h.2⟩
    exact (congrArg Quot.out (ConnectedComponent.sound hadj.reachable)).symm.trans hax
  have wS : w ∈ (↑S : Set V)ᶜ := by
    intro h
    exact hw (mem_filter.mp h).1
  have other : ∃ b ∈ R, b ∉ S := by
    by_contra! h
    exact (not_lt_of_ge ((card_le_card h).trans' hr)) small
  obtain ⟨b, hb, hbS⟩ := other
  have hbx : root A b ≠ x := fun he => hbS (mem_filter.mpr ⟨hb,he⟩)
  let H := G.induce (↑S : Set V)ᶜ
  let p : ↥((↑S : Set V)ᶜ) := ⟨w,wS⟩
  let q : ↥((↑S : Set V)ᶜ) := ⟨b,hbS⟩
  have stay (v : ↥((↑S : Set V)ᶜ)) (h : Relation.ReflTransGen H.Adj p v) : root A v.val = x := by
    induction h with
    | refl => exact hon
    | @tail s t _ hst hs =>
      have hsR : s.val ∉ R := fun h => s.property (mem_filter.mpr ⟨h,hs⟩)
      have hadj : A.Adj s.val t.val := ⟨hst,fun h => hsR h.1⟩
      exact (congrArg Quot.out (Quot.sound hadj.reachable)).symm.trans hs
  exact hbx (stay q ((H.reachable_iff_reflTransGen p q).mp ((conn.2 S small).preconnected p q)))

theorem main : H1 → H2 → OMA.R_opg_chords_of_longest_cycles_R5.H2 := by
  intro three five V _ _ G conn u c hc
  classical
  let R := c.support.toFinset
  let r := root (attachment G R)
  let O := oddRoots G R
  change O.card = 2 → (∀ a b, c.toSubgraph.Adj a b → ¬ (r a ∈ O ∧ r b ∈ O ∧ r a ≠ r b)) → HasChord c
  intro count separated
  by_contra no
  have rimSize : 3 ≤ R.card := by
    refine hc.1.three_le_length.trans ?_
    calc
      c.length = c.support.dropLast.toFinset.card := by
        rw [List.toFinset_card_of_nodup hc.1.nodup_dropLast_support, List.length_dropLast, Walk.length_support]
        omega
      _ ≤ R.card := card_le_card (fun v hv => List.mem_toFinset.mpr (List.dropLast_subset _ (List.mem_toFinset.mp hv)))
  have off (a : V) (ha : a ∈ R) : ∃ w ∉ R, G.Adj a w := by
    obtain ⟨w,hw,haw⟩ := outside_neighbor conn c hc.1 no (List.mem_toFinset.mp ha)
    exact ⟨w, fun h => hw (List.mem_toFinset.mp h),haw⟩
  have hs (x : V) (hx : x ∈ O) : Odd (R.filter fun v => r v = x).card := (mem_filter.mp hx).2
  have minSize : ∀ x ∈ O, 3 ≤ (R.filter fun v => r v = x).card := by
    intro x hx
    have hpos := (hs x hx).pos
    obtain ⟨a,ha⟩ := card_pos.mp hpos
    exact attachment_size conn R rimSize off x ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  by_cases h : ∃ x ∈ O, (R.filter fun v => r v = x).card = 3
  · exact no (three V G conn u c hc count separated minSize h)
  · push Not at h
    have hf : ∀ x ∈ O, 5 ≤ (R.filter fun v => r v = x).card := by
      intro x hx
      have h3 := minSize x hx
      have hn := h x hx
      obtain ⟨k,hk⟩ := hs x hx
      omega
    exact no (five V G conn u c hc count separated hf)

end

end OMA.R_opg_chords_of_longest_cycles_R5_H2_R1
