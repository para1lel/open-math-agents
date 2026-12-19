import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2

-- Reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H2.R1 of step opg-grahams-conjecture-on-tree-reconstruction.R2.H2
-- Credit: @para1lel

/-!
# Fourth Graham Order, Line-Graph Degree Moments, and Reconstruction Through Four Internal Vertices

This reduction of `opg-grahams-conjecture-on-tree-reconstruction.R2.H2` advances Graham's tree
reconstruction conjecture one full structural level beyond `R2` (which resolved double stars,
i.e. trees with at most `2` internal vertices):

1. **Exact Fourth-Iterate Formula and Line-Graph Cubic Moment (`moment4`, `lineDeg_cube_sum`):**
   Writing `x u = deg u - 1` and `A u = ∑_{v ~ u} x v`, we prove unconditionally for every finite
   simple graph `G`:
   - `∑ e : G.edgeSet, (deg_{L(G)} e)^3 = ∑ u, (x u + 1) * x u^3 + 3 * ∑ u, x u^2 * A u`,
   - `4 * lineSeq ⟨V, G⟩ 4 = ∑ u, (2 * A u^2 + (10 * x u^2 - 10 * x u - 2) * A u + P(x u))`,
     where `P(x)` depends only on the vertex degree multiset.
   Hence matching `n_0..n_4`, vertex degrees, and `L(G)` degrees fixes `∑ x_u A_u`,
   `∑ x_u^2 A_u`, and `∑ A_u^2`.
2. **Internal Subtree Glue and Leaf Decomposition (`tree_iso_of_internal_iso`, `sum_A_sq_decomp`):**
   Any degree-preserving isomorphism between the internal subtrees `I G = {u | 2 ≤ deg u}` of two
   nontrivial finite trees extends to a full graph isomorphism `G ≃g J`. Moreover, `∑ A_v^2`
   decomposes cleanly over `I G` and leaf fibers.
3. **Unconditional Reconstruction of 3-Internal and Star-Internal Trees (`recon_card_three`,
   `star_internal_recon`):**
   Every pair of trees with matching `n_0..n_3` and vertex degree multiset whose internal vertices
   form a star (in particular, EVERY tree with `3` internal vertices, and EVERY diameter-`4` tree)
   is reconstructed unconditionally from `R2.H2` alone.
4. **Unconditional Reconstruction of All 4-Internal-Vertex Trees (`recon_card_four_of_lineDeg`):**
   Every tree with `4` internal vertices has internal subtree either `K_{1,3}` or `P_4`. Given
   matching `n_0..n_4`, vertex degree multiset, and `L(G)` degree multiset:
   - `2 * D_3 = (S^2 - Q) - 2 * D_1 - 2 * D_2` vanishes on `K_{1,3}` and equals `2 * a * d > 0`
     on `P_4 (a, b, c, d)`, separating stars from paths cleanly;
   - on `P_4 (a, b, c, d)`, the polynomial identity
     `6 * b * c * (a + d) = 3 * S * (2 * D_1) - 6 * E_3 - (S^3 - 3 * S * Q + 2 * P_3)`
     together with `e_4 = a * b * c * d` and `2 * D_2 = 2 * (a * c + b * d)` determines
     `(a, b, c, d)` uniquely up to reversal, yielding `G ≃g J`.

What remains splits cleanly and orthogonally into two hypotheses analogous to `R2`:
- `H1`: recover the line-graph degree multiset `deg_{L(G)}` for trees with `≥ 4` internal vertices
  and matching vertex degree multisets;
- `H2`: reconstruct trees with `≥ 5` internal vertices given both matching vertex degree multisets
  and matching line-graph degree multisets.
-/

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H2_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

/-! ### Section 1: Graph moment identities through `lineSeq 4` -/

section Moments

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem lineDeg {u v : V} (h : G.Adj u v) :
    (G.lineGraph.degree ⟨s(u, v), h⟩ : ℤ) =
      ((G.degree u : ℤ) - 1) + ((G.degree v : ℤ) - 1) := by
  let e : G.edgeSet := ⟨s(u, v), h⟩
  let T := G.lineGraph.neighborFinset e
  have ht : (T.image Subtype.val) = (G.incidenceFinset u ∪ G.incidenceFinset v).erase s(u, v) := by
    ext z
    rw [mem_image, mem_erase, mem_union, G.incidenceFinset_eq_filter, G.incidenceFinset_eq_filter,
      mem_filter, mem_filter, mem_edgeFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨ne, t, ht, htw⟩ :=
        lineGraph_adj_iff_exists.mp ((G.lineGraph.mem_neighborFinset e w).mp hw)
      refine ⟨fun eq => ne (Subtype.ext eq.symm), ?_⟩
      rcases Sym2.mem_iff.mp ht with rfl | rfl
      · exact Or.inl ⟨w.property, htw⟩
      · exact Or.inr ⟨w.property, htw⟩
    · rintro ⟨ne, ⟨he, hu⟩ | ⟨he, hv⟩⟩
      · exact ⟨⟨z, he⟩, (G.lineGraph.mem_neighborFinset _ _).mpr
          (lineGraph_adj_iff_exists.mpr ⟨fun t => ne (congrArg Subtype.val t.symm),
            u, Sym2.mem_iff.mpr (.inl rfl), hu⟩), rfl⟩
      · exact ⟨⟨z, he⟩, (G.lineGraph.mem_neighborFinset _ _).mpr
          (lineGraph_adj_iff_exists.mpr ⟨fun t => ne (congrArg Subtype.val t.symm),
            v, Sym2.mem_iff.mpr (.inr rfl), hv⟩), rfl⟩
  have hi : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
    ext z
    rw [mem_inter, mem_singleton, G.incidenceFinset_eq_filter, G.incidenceFinset_eq_filter,
      mem_filter, mem_filter, mem_edgeFinset]
    exact ⟨fun hh => (Sym2.mem_and_mem_iff h.ne).mp ⟨hh.1.2, hh.2.2⟩,
      by rintro rfl; exact ⟨⟨h, Sym2.mem_iff.mpr (.inl rfl)⟩, ⟨h, Sym2.mem_iff.mpr (.inr rfl)⟩⟩⟩
  have hc := card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
  rw [hi, card_singleton, G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree] at hc
  have hm : s(u, v) ∈ G.incidenceFinset u ∪ G.incidenceFinset v :=
    mem_union_left _ ((G.mem_incidenceFinset _ _).mpr ((G.mem_incidenceSet _ _).mpr h))
  have eq := congrArg Finset.card ht
  rw [card_image_of_injective _ Subtype.val_injective, card_erase_of_mem hm] at eq
  change (T.card : ℤ) = _
  have := card_pos.mpr ⟨_, hm⟩
  omega

private theorem edgeSum (g : G.edgeSet → ℤ) (f : V → V → ℤ)
    (h : ∀ u v (a : G.Adj u v), g ⟨s(u, v), a⟩ = f u v + f v u) :
    ∑ e, g e = ∑ u, ∑ v ∈ G.neighborFinset u, f u v := by
  let p := fun d : G.Dart => f d.fst d.snd
  let q := fun d : G.Dart => (⟨d.edge, d.edge_mem⟩ : G.edgeSet)
  trans ∑ d, p d
  · rw [← sum_fiberwise univ q p]
    apply sum_congr rfl
    rintro ⟨⟨u, v⟩, ha⟩ _
    let d : G.Dart := ⟨(u, v), ha⟩
    have hh : univ.filter (fun t => q t = q d) = {d, d.symm} := by
      simpa only [q, Subtype.mk.injEq] using d.edge_fiber
    change g ⟨s(u, v), ha⟩ = ∑ t ∈ univ.filter (fun t => q t = q d), p t
    rw [hh, sum_pair d.symm_ne.symm]
    exact h u v ha
  · rw [← sum_fiberwise univ (fun d : G.Dart => d.fst) p]
    apply sum_congr rfl
    intro u _
    rw [G.dart_fst_fiber, sum_image (G.dartOfNeighborSet_injective u).injOn,
      sum_subtype (G.neighborFinset u) (fun v => G.mem_neighborFinset u v)]
    rfl

omit [DecidableEq V] in
private theorem handshake :
    (∑ u, (G.degree u : ℤ)) = 2 * (Nat.card G.edgeSet : ℤ) := by
  rw [Nat.card_eq_fintype_card, card_edgeSet]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem two :
    2 * (Nat.card G.lineGraph.edgeSet : ℤ) =
      ∑ u, (G.degree u : ℤ) * (G.degree u - 1 : ℤ) := by
  rw [← handshake G.lineGraph]
  rw [edgeSum G _ (fun u _ => (G.degree u : ℤ) - 1) (fun _ _ h => lineDeg G h)]
  simp only [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]

private theorem moments :
    let x := fun v => (G.degree v : ℤ) - 1
    let A := fun u => ∑ v ∈ G.neighborFinset u, x v
    (∑ v, x v) = 2 * (lineSeq ⟨V, G⟩ 1 : ℤ) - lineSeq ⟨V, G⟩ 0 ∧
    (∑ v, x v ^ 2) = 2 * (lineSeq ⟨V, G⟩ 2 : ℤ) - (∑ v, x v) ∧
    (∑ v, (x v ^ 3 + x v * A v)) = 2 * (lineSeq ⟨V, G⟩ 3 : ℤ) + (∑ v, x v) := by
  intro x A
  refine ⟨?_, ?_, ?_⟩
  · change _ = 2 * (Nat.card G.edgeSet : ℤ) - Nat.card V
    simp only [x, sum_sub_distrib, handshake, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card]
  · change _ = 2 * (Nat.card G.lineGraph.edgeSet : ℤ) - _
    rw [two G, ← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    unfold x
    ring
  · change _ = 2 * (Nat.card G.lineGraph.lineGraph.edgeSet : ℤ) + _
    have ht (u v) (a : G.Adj u v) :
        (G.lineGraph.degree ⟨s(u, v), a⟩ : ℤ) * (G.lineGraph.degree ⟨s(u, v), a⟩ - 1 : ℤ) =
          x u * (x u + x v - 1) + x v * (x v + x u - 1) := by
      rw [lineDeg G a]; unfold x; ring
    rw [two G.lineGraph, edgeSum G _ (fun u v => x u * (x u + x v - 1)) ht, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib]
    simp only [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, A, x]
    ring

private theorem lineDeg_cube_sum :
    let x := fun v => (G.degree v : ℤ) - 1
    let A := fun u => ∑ v ∈ G.neighborFinset u, x v
    (∑ e : G.edgeSet, (G.lineGraph.degree e : ℤ) ^ 3) =
      ∑ u : V, ((x u + 1) * x u ^ 3 + 3 * x u ^ 2 * A u) := by
  intro x A
  have ht (u v) (a : G.Adj u v) :
      (G.lineGraph.degree ⟨s(u, v), a⟩ : ℤ) ^ 3 =
        (x u ^ 3 + 3 * x u ^ 2 * x v) + (x v ^ 3 + 3 * x v ^ 2 * x u) := by
    rw [lineDeg G a]; unfold x; ring
  rw [edgeSum G _ (fun u v => x u ^ 3 + 3 * x u ^ 2 * x v) ht]
  apply sum_congr rfl
  intro u _
  rw [sum_add_distrib, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, ← mul_sum]
  change (G.degree u : ℤ) * x u ^ 3 + 3 * x u ^ 2 * A u = _
  unfold x
  ring

private theorem lineNbr_side_sum {u v : V} (h : G.Adj u v) :
    let x := fun z => (G.degree z : ℤ) - 1
    let A := fun z => ∑ w ∈ G.neighborFinset z, x w
    let e : G.edgeSet := ⟨s(u, v), h⟩
    let T := (G.lineGraph.neighborFinset e).filter fun e' => u ∈ e'.1
    (∑ e' ∈ T, ((G.lineGraph.degree e' : ℤ) - 1)) = x u ^ 2 - x u + A u - x v := by
  intro x A e T
  have hbij :
      (∑ e' ∈ T, ((G.lineGraph.degree e' : ℤ) - 1)) =
        ∑ w ∈ (G.neighborFinset u).erase v, (x u + x w - 1) := by
    symm
    refine Finset.sum_bij
      (fun w (hw : w ∈ (G.neighborFinset u).erase v) =>
        (⟨s(u, w), (G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)⟩ : G.edgeSet))
      ?_ ?_ ?_ ?_
    · intro w hw
      have hwu : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
      have hwv : w ≠ v := ne_of_mem_erase hw
      rw [mem_filter, G.lineGraph.mem_neighborFinset]
      refine ⟨lineGraph_adj_iff_exists.mpr ⟨?_, u, Sym2.mem_iff.mpr (.inl rfl),
        Sym2.mem_iff.mpr (.inl rfl)⟩, Sym2.mem_iff.mpr (.inl rfl)⟩
      intro heq
      have hsym : s(u, v) = s(u, w) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hwv rfl
      · exact hwu.ne rfl
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : G.Adj u w₁ := (G.mem_neighborFinset u w₁).mp (mem_of_mem_erase hw₁)
      have hsym : s(u, w₁) = s(u, w₂) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, rfl⟩
      · exact h
      · exact (h1.ne rfl).elim
    · intro e' he'
      rw [mem_filter, G.lineGraph.mem_neighborFinset] at he'
      obtain ⟨hadj, hu⟩ := he'
      rcases e' with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · refine ⟨b, mem_erase.mpr ⟨?_, (G.mem_neighborFinset u b).mpr hz⟩, rfl⟩
          intro hbv
          subst hbv
          exact hadj.ne rfl
        · refine ⟨a, mem_erase.mpr ⟨?_, (G.mem_neighborFinset u a).mpr hz.symm⟩, ?_⟩
          · intro hav
            subst hav
            exact hadj.ne (Subtype.ext (Sym2.eq_swap))
          · exact Subtype.ext Sym2.eq_swap
    · intro w hw
      have hwu : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
      rw [lineDeg G hwu]
  rw [hbij]
  have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr h
  have hcard : (((G.neighborFinset u).erase v).card : ℤ) = x u := by
    rw [card_erase_of_mem hv_mem, card_neighborFinset_eq_degree]
    have hpos : 1 ≤ G.degree u := by
      have := card_pos.mpr ⟨v, hv_mem⟩
      rw [card_neighborFinset_eq_degree] at this
      exact this
    unfold x
    omega
  have hsum_w : (∑ w ∈ (G.neighborFinset u).erase v, x w) = A u - x v := by
    have := sum_erase_add (G.neighborFinset u) x hv_mem
    change (∑ w ∈ (G.neighborFinset u).erase v, x w) + x v = A u at this
    linarith
  calc (∑ w ∈ (G.neighborFinset u).erase v, (x u + x w - 1))
      = (∑ w ∈ (G.neighborFinset u).erase v, (x u - 1)) +
          ∑ w ∈ (G.neighborFinset u).erase v, x w := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
    _ = (((G.neighborFinset u).erase v).card : ℤ) * (x u - 1) + (A u - x v) := by
        rw [sum_const, nsmul_eq_mul, hsum_w]
    _ = x u * (x u - 1) + (A u - x v) := by rw [hcard]
    _ = x u ^ 2 - x u + A u - x v := by ring

private theorem lineNbr_sum {u v : V} (h : G.Adj u v) :
    let x := fun z => (G.degree z : ℤ) - 1
    let A := fun z => ∑ w ∈ G.neighborFinset z, x w
    let e : G.edgeSet := ⟨s(u, v), h⟩
    (∑ e' ∈ G.lineGraph.neighborFinset e, ((G.lineGraph.degree e' : ℤ) - 1)) =
      (x u ^ 2 - 2 * x u + A u) + (x v ^ 2 - 2 * x v + A v) := by
  intro x A e
  let T₁ := (G.lineGraph.neighborFinset e).filter fun e' => u ∈ e'.1
  let T₂ := (G.lineGraph.neighborFinset e).filter fun e' => v ∈ e'.1
  have hunion : G.lineGraph.neighborFinset e = T₁ ∪ T₂ := by
    ext e'
    rw [mem_union, mem_filter, mem_filter]
    constructor
    · intro he'
      obtain ⟨_, t, ht, hte'⟩ :=
        lineGraph_adj_iff_exists.mp ((G.lineGraph.mem_neighborFinset e e').mp he')
      rcases Sym2.mem_iff.mp ht with rfl | rfl
      · exact Or.inl ⟨he', hte'⟩
      · exact Or.inr ⟨he', hte'⟩
    · rintro (⟨he', _⟩ | ⟨he', _⟩) <;> exact he'
  have hdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro e' h1 h2
    rw [mem_filter, G.lineGraph.mem_neighborFinset] at h1 h2
    have hval : e'.1 = s(u, v) := (Sym2.mem_and_mem_iff h.ne).mp ⟨h1.2, h2.2⟩
    exact h1.1.ne (Subtype.ext hval.symm)
  have hside1 := lineNbr_side_sum G h
  have hside2 := lineNbr_side_sum G h.symm
  have he_swap : (⟨s(v, u), h.symm⟩ : G.edgeSet) = e := Subtype.ext Sym2.eq_swap
  rw [he_swap] at hside2
  rw [hunion, sum_union hdisj]
  change (∑ e' ∈ T₁, _) + (∑ e' ∈ T₂, _) = _
  rw [hside1, hside2]
  ring

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem lineSeq_succ (k : ℕ) :
    lineSeq ⟨G.edgeSet, G.lineGraph⟩ k = lineSeq ⟨V, G⟩ (k + 1) := by
  simp only [lineSeq, Function.iterate_succ_apply]
  rfl

private theorem moment4 :
    let x := fun v => (G.degree v : ℤ) - 1
    let A := fun u => ∑ v ∈ G.neighborFinset u, x v
    4 * (lineSeq ⟨V, G⟩ 4 : ℤ) =
      ∑ u : V, (2 * A u ^ 2 + (10 * x u ^ 2 - 10 * x u - 2) * A u +
        (x u + 1) * (2 * x u ^ 3 - 6 * x u ^ 2 + 4 * x u) +
        2 * (x u ^ 2 - 1) * (x u ^ 2 - 2 * x u)) := by
  intro x A
  obtain ⟨_, _, hL3⟩ := moments G.lineGraph
  rw [lineSeq_succ G 3] at hL3
  let y : G.edgeSet → ℤ := fun e => (G.lineGraph.degree e : ℤ) - 1
  let AL : G.edgeSet → ℤ := fun e => ∑ e' ∈ G.lineGraph.neighborFinset e, y e'
  have h4eq : 4 * (lineSeq ⟨V, G⟩ 4 : ℤ) =
      2 * (∑ e : G.edgeSet, y e ^ 3) + 2 * (∑ e : G.edgeSet, y e * AL e) -
        2 * (∑ e : G.edgeSet, y e) := by
    have hL3' : (∑ e : G.edgeSet, (y e ^ 3 + y e * AL e)) =
        2 * (lineSeq ⟨V, G⟩ 4 : ℤ) + (∑ e : G.edgeSet, y e) := hL3
    rw [sum_add_distrib] at hL3'
    linarith
  have hsum_y : 2 * (∑ e : G.edgeSet, y e) = ∑ u : V, (x u + 1) * (2 * x u - 1) := by
    rw [mul_sum]
    have ht (u v) (a : G.Adj u v) :
        2 * y ⟨s(u, v), a⟩ = (2 * x u - 1) + (2 * x v - 1) := by
      simp only [y, lineDeg G a]; ring
    rw [edgeSum G _ (fun u _ => 2 * x u - 1) ht]
    apply sum_congr rfl
    intro u _
    rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    change (G.degree u : ℤ) * (2 * x u - 1) = _
    unfold x; ring
  have hsum_y3 : 2 * (∑ e : G.edgeSet, y e ^ 3) =
      ∑ u : V, ((x u + 1) * (2 * x u ^ 3 - 6 * x u ^ 2 + 6 * x u - 1) +
        6 * (x u ^ 2 - x u) * A u) := by
    rw [mul_sum]
    have ht (u v) (a : G.Adj u v) :
        2 * y ⟨s(u, v), a⟩ ^ 3 =
          (2 * x u ^ 3 - 6 * x u ^ 2 + 6 * x u - 1 + 6 * (x u ^ 2 - x u) * x v) +
          (2 * x v ^ 3 - 6 * x v ^ 2 + 6 * x v - 1 + 6 * (x v ^ 2 - x v) * x u) := by
      simp only [y, lineDeg G a]; ring
    rw [edgeSum G _ (fun u v =>
      2 * x u ^ 3 - 6 * x u ^ 2 + 6 * x u - 1 + 6 * (x u ^ 2 - x u) * x v) ht]
    apply sum_congr rfl
    intro u _
    rw [sum_add_distrib, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, ← mul_sum]
    change (G.degree u : ℤ) * _ + 6 * (x u ^ 2 - x u) * A u = _
    unfold x; ring
  have hsum_yA : 2 * (∑ e : G.edgeSet, y e * AL e) =
      ∑ u : V, (2 * (x u ^ 2 - 1 + A u) * (x u ^ 2 - 2 * x u + A u)) := by
    rw [mul_sum]
    have ht (u v) (a : G.Adj u v) :
        2 * (y ⟨s(u, v), a⟩ * AL ⟨s(u, v), a⟩) =
          (2 * (x u + x v - 1) * (x u ^ 2 - 2 * x u + A u)) +
          (2 * (x v + x u - 1) * (x v ^ 2 - 2 * x v + A v)) := by
      simp only [y, AL, lineDeg G a, lineNbr_sum G a]; ring
    rw [edgeSum G _ (fun u v => 2 * (x u + x v - 1) * (x u ^ 2 - 2 * x u + A u)) ht]
    apply sum_congr rfl
    intro u _
    rw [← sum_mul]
    have hs : (∑ v ∈ G.neighborFinset u, 2 * (x u + x v - 1)) = 2 * (x u ^ 2 - 1 + A u) := by
      calc (∑ v ∈ G.neighborFinset u, 2 * (x u + x v - 1))
          = (∑ v ∈ G.neighborFinset u, 2 * (x u - 1)) + ∑ v ∈ G.neighborFinset u, 2 * x v := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun _ _ => by ring
        _ = (G.degree u : ℤ) * (2 * (x u - 1)) + 2 * A u := by
            rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, ← mul_sum]
        _ = 2 * (x u ^ 2 - 1 + A u) := by unfold x; ring
    rw [hs]
  rw [h4eq, hsum_y3, hsum_yA, hsum_y, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  ring

private theorem sum_A_eq_deg :
    let x := fun v => (G.degree v : ℤ) - 1
    let A := fun u => ∑ v ∈ G.neighborFinset u, x v
    (∑ u : V, A u) = ∑ u : V, (x u + 1) * x u := by
  intro x A
  have h1 := edgeSum G (fun e =>
    match e with
    | ⟨z, _⟩ => Sym2.lift ⟨fun u v => x u + x v, fun u v => add_comm (x u) (x v)⟩ z)
    (fun _ v => x v) (fun _ _ _ => add_comm _ _)
  have h2 := edgeSum G (fun e =>
    match e with
    | ⟨z, _⟩ => Sym2.lift ⟨fun u v => x u + x v, fun u v => add_comm (x u) (x v)⟩ z)
    (fun u _ => x u) (fun _ _ _ => rfl)
  have heq : (∑ u : V, A u) = ∑ u : V, ∑ _v ∈ G.neighborFinset u, x u := h1.symm.trans h2
  rw [heq]
  apply sum_congr rfl
  intro u _
  rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  unfold x; ring

end Moments

section Invariants

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]

omit [DecidableEq V] [DecidableEq W] in
private theorem deg_poly_sum_eq (f : V ≃ W) (hf : ∀ u, G.degree u = J.degree (f u))
    (P : ℤ → ℤ) :
    (∑ u : V, P ((G.degree u : ℤ) - 1)) = ∑ w : W, P ((J.degree w : ℤ) - 1) := by
  refine Fintype.sum_equiv f _ _ (fun u => ?_)
  rw [hf u]

private theorem invariant_D1_eq (heq : ∀ k, lineSeq ⟨V, G⟩ k = lineSeq ⟨W, J⟩ k)
    (f : V ≃ W) (hf : ∀ u, G.degree u = J.degree (f u)) :
    (∑ u : V, ((G.degree u : ℤ) - 1) * ∑ v ∈ G.neighborFinset u, ((G.degree v : ℤ) - 1)) =
      ∑ w : W, ((J.degree w : ℤ) - 1) * ∑ z ∈ J.neighborFinset w, ((J.degree z : ℤ) - 1) := by
  obtain ⟨hS1, _, hR1⟩ := moments G
  obtain ⟨hS2, _, hR2⟩ := moments J
  have hS : (∑ u : V, ((G.degree u : ℤ) - 1)) = ∑ w : W, ((J.degree w : ℤ) - 1) :=
    deg_poly_sum_eq G J f hf id
  have hP3 : (∑ u : V, ((G.degree u : ℤ) - 1) ^ 3) = ∑ w : W, ((J.degree w : ℤ) - 1) ^ 3 :=
    deg_poly_sum_eq G J f hf (fun t => t ^ 3)
  rw [sum_add_distrib] at hR1 hR2
  have h3 : (lineSeq ⟨V, G⟩ 3 : ℤ) = lineSeq ⟨W, J⟩ 3 := by exact_mod_cast heq 3
  linarith

private theorem invariant_E3_D2_eq (heq : ∀ k, lineSeq ⟨V, G⟩ k = lineSeq ⟨W, J⟩ k)
    (f : V ≃ W) (hf : ∀ u, G.degree u = J.degree (f u))
    (g : G.edgeSet ≃ J.edgeSet) (hg : ∀ e, G.lineGraph.degree e = J.lineGraph.degree (g e)) :
    (∑ u : V, ((G.degree u : ℤ) - 1) ^ 2 * ∑ v ∈ G.neighborFinset u, ((G.degree v : ℤ) - 1)) =
      (∑ w : W, ((J.degree w : ℤ) - 1) ^ 2 * ∑ z ∈ J.neighborFinset w, ((J.degree z : ℤ) - 1)) ∧
    (∑ u : V, (∑ v ∈ G.neighborFinset u, ((G.degree v : ℤ) - 1)) ^ 2) =
      (∑ w : W, (∑ z ∈ J.neighborFinset w, ((J.degree z : ℤ) - 1)) ^ 2) := by
  let xG : V → ℤ := fun u => (G.degree u : ℤ) - 1
  let xJ : W → ℤ := fun w => (J.degree w : ℤ) - 1
  let AG : V → ℤ := fun u => ∑ v ∈ G.neighborFinset u, xG v
  let AJ : W → ℤ := fun w => ∑ z ∈ J.neighborFinset w, xJ z
  have hcube : (∑ e : G.edgeSet, (G.lineGraph.degree e : ℤ) ^ 3) =
      ∑ e : J.edgeSet, (J.lineGraph.degree e : ℤ) ^ 3 :=
    Fintype.sum_equiv g _ _ (fun e => by rw [hg e])
  have hcG := lineDeg_cube_sum G
  have hcJ := lineDeg_cube_sum J
  change _ = ∑ u : V, ((xG u + 1) * xG u ^ 3 + 3 * xG u ^ 2 * AG u) at hcG
  change _ = ∑ w : W, ((xJ w + 1) * xJ w ^ 3 + 3 * xJ w ^ 2 * AJ w) at hcJ
  rw [sum_add_distrib] at hcG hcJ
  have hdeg4 : (∑ u : V, (xG u + 1) * xG u ^ 3) = ∑ w : W, (xJ w + 1) * xJ w ^ 3 :=
    deg_poly_sum_eq G J f hf (fun t => (t + 1) * t ^ 3)
  have hE3 : (∑ u : V, xG u ^ 2 * AG u) = ∑ w : W, xJ w ^ 2 * AJ w := by
    have h1 : (∑ u : V, 3 * xG u ^ 2 * AG u) = 3 * ∑ u : V, xG u ^ 2 * AG u := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have h2 : (∑ w : W, 3 * xJ w ^ 2 * AJ w) = 3 * ∑ w : W, xJ w ^ 2 * AJ w := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    linarith
  have hD1 : (∑ u : V, xG u * AG u) = ∑ w : W, xJ w * AJ w :=
    invariant_D1_eq G J heq f hf
  have hA1 : (∑ u : V, AG u) = ∑ w : W, AJ w := by
    rw [sum_A_eq_deg G, sum_A_eq_deg J]
    exact deg_poly_sum_eq G J f hf (fun t => (t + 1) * t)
  have hM4G := moment4 G
  have hM4J := moment4 J
  have hn4 : 4 * (lineSeq ⟨V, G⟩ 4 : ℤ) = 4 * (lineSeq ⟨W, J⟩ 4 : ℤ) := by
    exact_mod_cast congrArg (4 * ·) (heq 4)
  have hpoly : (∑ u : V, ((xG u + 1) * (2 * xG u ^ 3 - 6 * xG u ^ 2 + 4 * xG u) +
      2 * (xG u ^ 2 - 1) * (xG u ^ 2 - 2 * xG u))) =
      ∑ w : W, ((xJ w + 1) * (2 * xJ w ^ 3 - 6 * xJ w ^ 2 + 4 * xJ w) +
      2 * (xJ w ^ 2 - 1) * (xJ w ^ 2 - 2 * xJ w)) :=
    deg_poly_sum_eq G J f hf (fun t =>
      (t + 1) * (2 * t ^ 3 - 6 * t ^ 2 + 4 * t) + 2 * (t ^ 2 - 1) * (t ^ 2 - 2 * t))
  have hsplitG :
      (∑ u : V, (2 * AG u ^ 2 + (10 * xG u ^ 2 - 10 * xG u - 2) * AG u +
        (xG u + 1) * (2 * xG u ^ 3 - 6 * xG u ^ 2 + 4 * xG u) +
        2 * (xG u ^ 2 - 1) * (xG u ^ 2 - 2 * xG u))) =
      2 * (∑ u : V, AG u ^ 2) + 10 * (∑ u : V, xG u ^ 2 * AG u) -
        10 * (∑ u : V, xG u * AG u) - 2 * (∑ u : V, AG u) +
        ∑ u : V, ((xG u + 1) * (2 * xG u ^ 3 - 6 * xG u ^ 2 + 4 * xG u) +
          2 * (xG u ^ 2 - 1) * (xG u ^ 2 - 2 * xG u)) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hsplitJ :
      (∑ w : W, (2 * AJ w ^ 2 + (10 * xJ w ^ 2 - 10 * xJ w - 2) * AJ w +
        (xJ w + 1) * (2 * xJ w ^ 3 - 6 * xJ w ^ 2 + 4 * xJ w) +
        2 * (xJ w ^ 2 - 1) * (xJ w ^ 2 - 2 * xJ w))) =
      2 * (∑ w : W, AJ w ^ 2) + 10 * (∑ w : W, xJ w ^ 2 * AJ w) -
        10 * (∑ w : W, xJ w * AJ w) - 2 * (∑ w : W, AJ w) +
        ∑ w : W, ((xJ w + 1) * (2 * xJ w ^ 3 - 6 * xJ w ^ 2 + 4 * xJ w) +
          2 * (xJ w ^ 2 - 1) * (xJ w ^ 2 - 2 * xJ w)) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hA2 : (∑ u : V, AG u ^ 2) = ∑ w : W, AJ w ^ 2 := by
    change 4 * (lineSeq ⟨V, G⟩ 4 : ℤ) = _ at hM4G
    change 4 * (lineSeq ⟨W, J⟩ 4 : ℤ) = _ at hM4J
    linarith
  exact ⟨hE3, hA2⟩

end Invariants

/-! ### Section 2: Internal subtree theory, tree glue, and leaf decomposition -/

section TreeTheory

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem card_filter_add_not {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h)]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

omit [DecidableEq V] in
private theorem deg_pos_of_connected [Nontrivial V] (hc : G.Connected) (v : V) :
    0 < G.degree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hc.preconnected v w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ u _ hadj _ => exact (G.degree_pos_iff_exists_adj v).mpr ⟨u, hadj⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem no_triangle (ht : G.IsTree) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj a c := by
  intro hac
  have hp1 : (Walk.cons hab (Walk.cons hbc Walk.nil)).IsPath := by
    rw [Walk.isPath_def]
    simp [hab.ne, hbc.ne, hac.ne]
  have hp2 : (Walk.cons hac Walk.nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hac.ne])
  have heq : (⟨Walk.cons hab (Walk.cons hbc Walk.nil), hp1⟩ : G.Path a c) =
      ⟨Walk.cons hac Walk.nil, hp2⟩ :=
    (ht.isAcyclic.subsingleton_path a c).elim _ _
  have hlen := congrArg (fun p : G.Path a c => p.1.length) heq
  simp at hlen

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem no_four_cycle (ht : G.IsTree) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : a ≠ c) (hbd : b ≠ d) : ¬ G.Adj a d := by
  intro had
  have hp1 : (Walk.cons hab (Walk.cons hbc (Walk.cons hcd Walk.nil))).IsPath := by
    rw [Walk.isPath_def]
    simp [hab.ne, hbc.ne, hcd.ne, hac, hbd, had.ne]
  have hp2 : (Walk.cons had Walk.nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [had.ne])
  have heq : (⟨Walk.cons hab (Walk.cons hbc (Walk.cons hcd Walk.nil)), hp1⟩ : G.Path a d) =
      ⟨Walk.cons had Walk.nil, hp2⟩ :=
    (ht.isAcyclic.subsingleton_path a d).elim _ _
  have hlen := congrArg (fun p : G.Path a d => p.1.length) heq
  simp at hlen

private theorem internal_path_subset :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath →
      2 ≤ G.degree u → 2 ≤ G.degree v →
      ∀ w ∈ p.support, 2 ≤ G.degree w
  | u, _, Walk.nil, _, hu, _, w, hw => by
    simp only [Walk.support_nil, List.mem_singleton] at hw
    rwa [hw]
  | u, v, Walk.cons h Walk.nil, _, hu, hv, w, hw => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hu
    · exact hv
  | u, v, @Walk.cons _ _ _ u₁ _ h₁ (@Walk.cons _ _ _ u₂ _ h₂ q), hp, hu, hv, w, hw => by
    have hnodup : (u :: u₁ :: q.support).Nodup := by
      simpa [Walk.isPath_def, Walk.support_cons] using hp
    have hu_ne : u ≠ u₂ := by
      intro heq
      have hmem : u ∈ (Walk.cons h₂ q).support := by
        rw [heq]; exact List.mem_cons_of_mem u₁ (Walk.start_mem_support q)
      have hnd1 : (u :: (Walk.cons h₂ q).support).Nodup := by
        simpa [Walk.isPath_def, Walk.support_cons] using hp
      exact (List.nodup_cons.mp hnd1).1 hmem
    have hq_path : (Walk.cons h₂ q).IsPath := by
      rw [Walk.isPath_def]
      exact (List.nodup_cons.mp hnodup).2
    have hmid_deg : 2 ≤ G.degree u₁ := by
      have hpair : ({u, u₂} : Finset V) ⊆ G.neighborFinset u₁ := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (G.mem_neighborFinset u₁ z).mpr h₁.symm
        · exact (G.mem_neighborFinset u₁ z).mpr h₂
      have hcard := card_le_card hpair
      rw [card_pair hu_ne, card_neighborFinset_eq_degree] at hcard
      exact hcard
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact hu
    · exact internal_path_subset (Walk.cons h₂ q) hq_path hmid_deg hv w hw'

private theorem gap_pos_imp_three_internal [Nontrivial V] (ht : G.IsTree)
    (hgap :
      let n := lineSeq ⟨V, G⟩
      let S := 2 * (n 1 : ℤ) - n 0
      let Q := 2 * (n 2 : ℤ) - S
      let R := 2 * (n 3 : ℤ) + S
      0 < S ^ 3 - 3 * S * Q + 2 * R - 2 * S ^ 2 + 2 * Q) :
    3 ≤ (univ.filter fun u : V => 2 ≤ G.degree u).card := by
  let I := univ.filter fun u : V => 2 ≤ G.degree u
  change 3 ≤ I.card
  by_contra hlt
  have hle : I.card ≤ 2 := by omega
  have hdeg1 : ∀ z, z ∉ I → G.degree z = 1 := by
    intro z hz
    have hpos := deg_pos_of_connected G ht.connected z
    have hnot : ¬ 2 ≤ G.degree z := by simpa [I] using hz
    omega
  have hpair : ∃ u v : V, G.Adj u v ∧ ∀ z, z ≠ u → z ≠ v → G.degree z = 1 := by
    by_cases h0 : I.card = 0
    · have hempty : I = ∅ := card_eq_zero.mp h0
      obtain ⟨u⟩ := ht.connected.nonempty
      obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).mp (deg_pos_of_connected G ht.connected u)
      exact ⟨u, v, huv, fun z _ _ => hdeg1 z (by simp [hempty])⟩
    · by_cases h1 : I.card = 1
      · obtain ⟨u, huI⟩ := card_eq_one.mp h1
        obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).mp (deg_pos_of_connected G ht.connected u)
        refine ⟨u, v, huv, fun z hzu _ => hdeg1 z ?_⟩
        rw [huI, mem_singleton]
        exact hzu
      · have h2 : I.card = 2 := by omega
        obtain ⟨u, v, huv_ne, hIeq⟩ := card_eq_two.mp h2
        have huI : 2 ≤ G.degree u := by
          have : u ∈ I := by rw [hIeq]; simp
          exact (mem_filter.mp this).2
        have hvI : 2 ≤ G.degree v := by
          have : v ∈ I := by rw [hIeq]; simp
          exact (mem_filter.mp this).2
        obtain ⟨p, hp⟩ := ht.connected.exists_isPath u v
        have hsub : ∀ w ∈ p.support, w = u ∨ w = v := by
          intro w hw
          have hwI : w ∈ I := mem_filter.mpr ⟨mem_univ w, internal_path_subset G p hp huI hvI w hw⟩
          rw [hIeq, mem_insert, mem_singleton] at hwI
          exact hwI
        cases p with
        | nil => exact (huv_ne rfl).elim
        | @cons _ w _ hadj q =>
          cases q with
          | nil =>
            refine ⟨u, v, hadj, fun z hzu hzv => hdeg1 z ?_⟩
            rw [hIeq, mem_insert, mem_singleton]
            tauto
          | @cons _ w₂ _ h₂ q' =>
            have hnodup : (u :: w :: q'.support).Nodup := by
              simpa [Walk.isPath_def, Walk.support_cons] using hp
            have hwu : w ≠ u := fun h =>
              (List.nodup_cons.mp hnodup).1 (by simp [h])
            have hwv : w ≠ v := fun h =>
              (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (h ▸ Walk.end_mem_support q')
            rcases hsub w (by simp [Walk.support_cons]) with h | h
            · exact (hwu h).elim
            · exact (hwv h).elim
  have hzero := (OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2.sharp G ht.connected).2.mpr hpair
  linarith

omit [DecidableEq V] in
private theorem leaf_unique_internal_neighbor [Nontrivial V] (ht : G.IsTree)
    (hne : (univ.filter fun u : V => 2 ≤ G.degree u).Nonempty)
    {w : V} (hw : ¬ 2 ≤ G.degree w) :
    G.degree w = 1 ∧ ∃! u : V, G.Adj w u ∧ 2 ≤ G.degree u := by
  have hpos := deg_pos_of_connected G ht.connected w
  have hd1 : G.degree w = 1 := by omega
  obtain ⟨u, hu_adj, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hd1
  have hu2 : 2 ≤ G.degree u := by
    by_contra hu_lt
    have hud1 : G.degree u = 1 := by
      have := deg_pos_of_connected G ht.connected u
      omega
    obtain ⟨z, hzI⟩ := hne
    have hz2 : 2 ≤ G.degree z := (mem_filter.mp hzI).2
    have hzw : z ≠ w := fun h => hw (h ▸ hz2)
    have hzu : z ≠ u := fun h => hu_lt (h ▸ hz2)
    obtain ⟨p, hp⟩ := ht.connected.exists_isPath w z
    cases p with
    | nil => exact hzw rfl
    | @cons _ a _ hwa q =>
      have hau : a = u := hu_uniq a hwa
      subst hau
      cases q with
      | nil => exact hzu rfl
      | @cons _ b _ hub q' =>
        have hbw : b = w :=
          (degree_eq_one_iff_existsUnique_adj.mp hud1).unique hub hwa.symm
        subst b
        have hnodup := hp.support_nodup
        simp only [Walk.support_cons] at hnodup
        exact (List.nodup_cons.mp hnodup).1 (by simp)
  exact ⟨hd1, ⟨u, ⟨hu_adj, hu2⟩, fun v ⟨hv, _⟩ => hu_uniq v hv⟩⟩

private theorem sum_A_sq_decomp [Nontrivial V] (ht : G.IsTree)
    (hne : (univ.filter fun u : V => 2 ≤ G.degree u).Nonempty) :
    let I := univ.filter fun u : V => 2 ≤ G.degree u
    let x := fun v : V => (G.degree v : ℤ) - 1
    let A := fun u : V => ∑ v ∈ G.neighborFinset u, x v
    (∑ v : V, A v ^ 2) =
      (∑ u ∈ I, A u ^ 2) +
      ∑ u ∈ I, ((x u + 1 - ((G.neighborFinset u).filter fun v => v ∈ I).card : ℤ) * x u ^ 2) := by
  intro I x A
  have hsplit : (∑ v : V, A v ^ 2) = (∑ u ∈ I, A u ^ 2) + ∑ w ∈ Iᶜ, A w ^ 2 := by
    rw [← sum_union disjoint_compl_right, union_compl]
  rw [hsplit]
  congr 1
  let par : V → V := fun w =>
    if hw : w ∈ I then w
    else Classical.choose (leaf_unique_internal_neighbor G ht hne (by simpa [I] using hw)).2
  have hpar_spec : ∀ w ∈ Iᶜ, G.Adj w (par w) ∧ par w ∈ I ∧ ∀ z, G.Adj w z → z = par w := by
    intro w hw
    have hnot : w ∉ I := mem_compl.mp hw
    have hspec := Classical.choose_spec
      (leaf_unique_internal_neighbor G ht hne (by simpa [I] using hnot)).2
    have hpw : par w = Classical.choose
        (leaf_unique_internal_neighbor G ht hne (by simpa [I] using hnot)).2 := dif_neg hnot
    rw [hpw]
    have hdeg1 := (leaf_unique_internal_neighbor G ht hne (by simpa [I] using hnot)).1
    refine ⟨hspec.1.1, mem_filter.mpr ⟨mem_univ _, hspec.1.2⟩, fun z hz => ?_⟩
    exact (degree_eq_one_iff_existsUnique_adj.mp hdeg1).unique hz hspec.1.1
  have hpar_maps : ∀ w ∈ Iᶜ, par w ∈ I := fun w hw => (hpar_spec w hw).2.1
  rw [← sum_fiberwise_of_maps_to hpar_maps]
  apply sum_congr rfl
  intro u hu
  have hfiber : (Iᶜ.filter fun w => par w = u) = (G.neighborFinset u).filter fun w => w ∉ I := by
    ext w
    simp only [mem_filter, mem_compl, G.mem_neighborFinset]
    constructor
    · rintro ⟨hw, rfl⟩
      exact ⟨(hpar_spec w (mem_compl.mpr hw)).1.symm, hw⟩
    · rintro ⟨huw, hw⟩
      exact ⟨hw, ((hpar_spec w (mem_compl.mpr hw)).2.2 u huw.symm).symm⟩
  have hval : ∀ w ∈ Iᶜ.filter (fun w => par w = u), A w ^ 2 = x u ^ 2 := by
    intro w hw
    rw [mem_filter] at hw
    obtain ⟨hwc, hpu⟩ := hw
    have hs := hpar_spec w hwc
    have hnbr : G.neighborFinset w = {u} := by
      ext z
      rw [G.mem_neighborFinset, mem_singleton]
      exact ⟨fun hz => (hs.2.2 z hz).trans hpu, fun hz => hz ▸ hpu ▸ hs.1⟩
    simp only [A, hnbr, sum_singleton]
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, hfiber]
  congr 1
  have hpart := card_filter_add_not (G.neighborFinset u) (fun v => v ∈ I)
  rw [card_neighborFinset_eq_degree] at hpart
  have hcard : (((G.neighborFinset u).filter fun w => w ∉ I).card : ℤ) =
      (G.degree u : ℤ) - (((G.neighborFinset u).filter fun v => v ∈ I).card : ℤ) := by
    omega
  rw [hcard]
  unfold x; ring

end TreeTheory

section TreeGlue

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]

omit [DecidableEq V] [DecidableEq W] in
private theorem tree_iso_of_internal_iso [Nontrivial V] [Nontrivial W]
    (hG : G.IsTree) (hJ : J.IsTree)
    (hneG : (univ.filter fun u : V => 2 ≤ G.degree u).Nonempty)
    (hneJ : (univ.filter fun w : W => 2 ≤ J.degree w).Nonempty)
    (φ : {u : V // 2 ≤ G.degree u} ≃ {w : W // 2 ≤ J.degree w})
    (hdeg : ∀ u, G.degree u.1 = J.degree (φ u).1)
    (hadj : ∀ u v, G.Adj u.1 v.1 ↔ J.Adj (φ u).1 (φ v).1) :
    Nonempty (G ≃g J) := by
  let IG := {u : V // 2 ≤ G.degree u}
  let IJ := {w : W // 2 ≤ J.degree w}
  let parG : ∀ (v : V), ¬ 2 ≤ G.degree v → IG := fun v hv =>
    ⟨Classical.choose (leaf_unique_internal_neighbor G hG hneG hv).2,
      (Classical.choose_spec (leaf_unique_internal_neighbor G hG hneG hv).2).1.2⟩
  have hparG_adj : ∀ v (hv : ¬ 2 ≤ G.degree v), G.Adj v (parG v hv).1 := fun v hv =>
    (Classical.choose_spec (leaf_unique_internal_neighbor G hG hneG hv).2).1.1
  have hparG_uniq : ∀ v (hv : ¬ 2 ≤ G.degree v) z, G.Adj v z → z = (parG v hv).1 := fun v hv z hz =>
    (degree_eq_one_iff_existsUnique_adj.mp
      (leaf_unique_internal_neighbor G hG hneG hv).1).unique hz (hparG_adj v hv)
  let parJ : ∀ (w : W), ¬ 2 ≤ J.degree w → IJ := fun w hw =>
    ⟨Classical.choose (leaf_unique_internal_neighbor J hJ hneJ hw).2,
      (Classical.choose_spec (leaf_unique_internal_neighbor J hJ hneJ hw).2).1.2⟩
  have hparJ_adj : ∀ w (hw : ¬ 2 ≤ J.degree w), J.Adj w (parJ w hw).1 := fun w hw =>
    (Classical.choose_spec (leaf_unique_internal_neighbor J hJ hneJ hw).2).1.1
  have hparJ_uniq : ∀ w (hw : ¬ 2 ≤ J.degree w) z, J.Adj w z → z = (parJ w hw).1 := fun w hw z hz =>
    (degree_eq_one_iff_existsUnique_adj.mp
      (leaf_unique_internal_neighbor J hJ hneJ hw).1).unique hz (hparJ_adj w hw)
  let LG : IG → Finset V := fun u => (G.neighborFinset u.1).filter fun v => ¬ 2 ≤ G.degree v
  let LJ : IJ → Finset W := fun w => (J.neighborFinset w.1).filter fun z => ¬ 2 ≤ J.degree z
  have hcardL : ∀ u : IG, Fintype.card {v : V // v ∈ LG u} = Fintype.card {z : W // z ∈ LJ (φ u)} := by
    intro u
    rw [Fintype.card_coe, Fintype.card_coe]
    have hint : ((G.neighborFinset u.1).filter fun v => 2 ≤ G.degree v).card =
        ((J.neighborFinset (φ u).1).filter fun z => 2 ≤ J.degree z).card := by
      refine Finset.card_bij
        (fun v (hv : v ∈ (G.neighborFinset u.1).filter fun v => 2 ≤ G.degree v) =>
          (φ ⟨v, (mem_filter.mp hv).2⟩).1)
        ?_ ?_ ?_
      · intro v hv
        rw [mem_filter, G.mem_neighborFinset] at hv
        rw [mem_filter, J.mem_neighborFinset]
        exact ⟨(hadj u ⟨v, hv.2⟩).mp hv.1, (φ ⟨v, hv.2⟩).2⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        have hsub : φ ⟨v₁, (mem_filter.mp hv₁).2⟩ = φ ⟨v₂, (mem_filter.mp hv₂).2⟩ := Subtype.ext heq
        exact congrArg Subtype.val (φ.injective hsub)
      · intro z hz
        rw [mem_filter, J.mem_neighborFinset] at hz
        let v := φ.symm ⟨z, hz.2⟩
        refine ⟨v.1, ?_, ?_⟩
        · rw [mem_filter, G.mem_neighborFinset]
          refine ⟨(hadj u v).mpr ?_, v.2⟩
          simpa [v] using hz.1
        · simp [v]
    have hGsum := card_filter_add_not (G.neighborFinset u.1) (fun v => 2 ≤ G.degree v)
    have hJsum := card_filter_add_not (J.neighborFinset (φ u).1) (fun z => 2 ≤ J.degree z)
    rw [card_neighborFinset_eq_degree] at hGsum hJsum
    have hdu := hdeg u
    dsimp only [LG, LJ]
    omega
  let ψ : ∀ u : IG, {v : V // v ∈ LG u} ≃ {z : W // z ∈ LJ (φ u)} :=
    fun u => Fintype.equivOfCardEq (hcardL u)
  let eV : V ≃ IG ⊕ (Σ u : IG, {v : V // v ∈ LG u}) :=
    { toFun := fun v =>
        if hv : 2 ≤ G.degree v then Sum.inl ⟨v, hv⟩
        else Sum.inr ⟨parG v hv, ⟨v, mem_filter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr (hparG_adj v hv).symm, hv⟩⟩⟩
      invFun := fun s =>
        match s with
        | Sum.inl u => u.1
        | Sum.inr ⟨_, v⟩ => v.1
      left_inv := fun v => by
        by_cases hv : 2 ≤ G.degree v <;> simp [hv]
      right_inv := fun s => by
        rcases s with u | ⟨u, ⟨v, hv⟩⟩
        · simp [u.2]
        · have hv' := mem_filter.mp hv
          have hvnot : ¬ 2 ≤ G.degree v := hv'.2
          have hu_eq : parG v hvnot = u :=
            Subtype.ext ((hparG_uniq v hvnot u.1 ((G.mem_neighborFinset u.1 v).mp hv'.1).symm).symm)
          simp only [dif_neg hvnot]
          congr 1
          exact Sigma.ext hu_eq (by
            cases hu_eq
            exact heq_of_eq (Subtype.ext rfl)) }
  let eW : W ≃ IJ ⊕ (Σ w : IJ, {z : W // z ∈ LJ w}) :=
    { toFun := fun w =>
        if hw : 2 ≤ J.degree w then Sum.inl ⟨w, hw⟩
        else Sum.inr ⟨parJ w hw, ⟨w, mem_filter.mpr
          ⟨(J.mem_neighborFinset _ _).mpr (hparJ_adj w hw).symm, hw⟩⟩⟩
      invFun := fun s =>
        match s with
        | Sum.inl u => u.1
        | Sum.inr ⟨_, z⟩ => z.1
      left_inv := fun w => by
        by_cases hw : 2 ≤ J.degree w <;> simp [hw]
      right_inv := fun s => by
        rcases s with u | ⟨u, ⟨z, hz⟩⟩
        · simp [u.2]
        · have hz' := mem_filter.mp hz
          have hznot : ¬ 2 ≤ J.degree z := hz'.2
          have hu_eq : parJ z hznot = u :=
            Subtype.ext ((hparJ_uniq z hznot u.1 ((J.mem_neighborFinset u.1 z).mp hz'.1).symm).symm)
          simp only [dif_neg hznot]
          congr 1
          exact Sigma.ext hu_eq (by
            cases hu_eq
            exact heq_of_eq (Subtype.ext rfl)) }
  let F : V ≃ W := eV.trans ((Equiv.sumCongr φ (Equiv.sigmaCongr φ ψ)).trans eW.symm)
  have hF_int : ∀ (u : IG), F u.1 = (φ u).1 := by
    intro u
    simp [F, eV, eW, u.2]
  have hF_leaf : ∀ (v : V) (hv : ¬ 2 ≤ G.degree v),
      ¬ 2 ≤ J.degree (F v) ∧ J.Adj (φ (parG v hv)).1 (F v) := by
    intro v hv
    have hmem : v ∈ LG (parG v hv) :=
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hparG_adj v hv).symm, hv⟩
    have hFv : F v = (ψ (parG v hv) ⟨v, hmem⟩).1 := by
      change (eW.symm (Equiv.sumCongr φ (Equiv.sigmaCongr φ ψ) (eV v))) = _
      simp only [eV, Equiv.coe_fn_mk, dif_neg hv, Equiv.sumCongr_apply, Sum.map_inr]
      rfl
    have hmemJ := (ψ (parG v hv) ⟨v, hmem⟩).2
    rw [mem_filter, J.mem_neighborFinset] at hmemJ
    rw [hFv]
    exact ⟨hmemJ.2, hmemJ.1⟩
  refine ⟨{ toEquiv := F, map_rel_iff' := ?_ }⟩
  intro a b
  by_cases ha : 2 ≤ G.degree a <;> by_cases hb : 2 ≤ G.degree b
  · rw [hF_int ⟨a, ha⟩, hF_int ⟨b, hb⟩]
    exact (hadj ⟨a, ha⟩ ⟨b, hb⟩).symm
  · rw [hF_int ⟨a, ha⟩]
    obtain ⟨hbJ, hFb_adj⟩ := hF_leaf b hb
    constructor
    · intro habJ
      have hpar_eq : φ ⟨a, ha⟩ = φ (parG b hb) := by
        have h1 := hparJ_uniq (F b) hbJ (φ ⟨a, ha⟩).1 habJ.symm
        have h2 := hparJ_uniq (F b) hbJ (φ (parG b hb)).1 hFb_adj.symm
        exact Subtype.ext (h1.trans h2.symm)
      have ha_eq : a = (parG b hb).1 := congrArg Subtype.val (φ.injective hpar_eq)
      rw [ha_eq]
      exact (hparG_adj b hb).symm
    · intro habG
      have ha_eq : (⟨a, ha⟩ : IG) = parG b hb :=
        Subtype.ext (hparG_uniq b hb a habG.symm)
      rw [ha_eq]
      exact hFb_adj
  · rw [hF_int ⟨b, hb⟩]
    obtain ⟨haJ, hFa_adj⟩ := hF_leaf a ha
    constructor
    · intro habJ
      have hpar_eq : φ ⟨b, hb⟩ = φ (parG a ha) := by
        have h1 := hparJ_uniq (F a) haJ (φ ⟨b, hb⟩).1 habJ
        have h2 := hparJ_uniq (F a) haJ (φ (parG a ha)).1 hFa_adj.symm
        exact Subtype.ext (h1.trans h2.symm)
      have hb_eq : b = (parG a ha).1 := congrArg Subtype.val (φ.injective hpar_eq)
      rw [hb_eq]
      exact hparG_adj a ha
    · intro habG
      have hb_eq : (⟨b, hb⟩ : IG) = parG a ha :=
        Subtype.ext (hparG_uniq a ha b habG)
      rw [hb_eq]
      exact hFa_adj.symm
  · obtain ⟨haJ, _⟩ := hF_leaf a ha
    obtain ⟨hbJ, _⟩ := hF_leaf b hb
    have hnoG : ¬ G.Adj a b := fun hab => hb (hparG_uniq a ha b hab ▸ (parG a ha).2)
    have hnoJ : ¬ J.Adj (F a) (F b) := fun hab => hbJ (hparJ_uniq (F a) haJ (F b) hab ▸ (parJ (F a) haJ).2)
    exact iff_of_false hnoJ hnoG

end TreeGlue

/-! ### Section 3: Star-internal (`≤ 3` internal & diameter-`4`) and `4`-internal reconstruction -/

section StarAndThree

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]

private theorem star_D1_eq [Nontrivial V] (ht : G.IsTree) {c : V}
    (hc : 2 ≤ G.degree c) (hstar : ∀ z, 2 ≤ G.degree z → z ≠ c → G.Adj c z) :
    let x := fun u : V => (G.degree u : ℤ) - 1
    let A := fun u : V => ∑ v ∈ G.neighborFinset u, x v
    let S := ∑ u : V, x u
    (∑ u : V, x u * A u) = 2 * x c * (S - x c) := by
  intro x A S
  have hzero : ∀ u, ¬ 2 ≤ G.degree u → x u = 0 := by
    intro u hu
    have hpos := deg_pos_of_connected G ht.connected u
    unfold x; omega
  have hno_edge : ∀ u v, 2 ≤ G.degree u → 2 ≤ G.degree v → u ≠ c → v ≠ c → ¬ G.Adj u v := by
    intro u v hu hv huc hvc huv
    exact no_triangle G ht (hstar u hu huc) huv (hstar v hv hvc)
  have hAc : A c = S - x c := by
    have hsub : (univ.filter fun u => 2 ≤ G.degree u).erase c ⊆ G.neighborFinset c := by
      intro u hu
      have hne := ne_of_mem_erase hu
      have hu2 := (mem_filter.mp (mem_of_mem_erase hu)).2
      exact (G.mem_neighborFinset c u).mpr (hstar u hu2 hne)
    have hAc1 : A c = ∑ u ∈ (univ.filter fun u => 2 ≤ G.degree u).erase c, x u := by
      symm
      refine sum_subset hsub (fun u hu hnot => ?_)
      by_cases hu2 : 2 ≤ G.degree u
      · have huc : u = c := by
          by_contra hne
          exact hnot (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ u, hu2⟩⟩)
        subst huc
        exact ((G.mem_neighborFinset u u).mp hu).ne rfl |>.elim
      · exact hzero u hu2
    have hS1 : S = ∑ u ∈ univ.filter (fun u => 2 ≤ G.degree u), x u := by
      symm
      refine sum_subset (subset_univ _) (fun u _ hnot => hzero u (by simpa using hnot))
    have hc_mem : c ∈ univ.filter (fun u => 2 ≤ G.degree u) := mem_filter.mpr ⟨mem_univ c, hc⟩
    have := sum_erase_add (univ.filter fun u => 2 ≤ G.degree u) x hc_mem
    linarith
  have hAu : ∀ u, 2 ≤ G.degree u → u ≠ c → A u = x c := by
    intro u hu huc
    have hcu : c ∈ G.neighborFinset u := (G.mem_neighborFinset u c).mpr (hstar u hu huc).symm
    refine sum_eq_single c (fun v hv hvc => ?_) (fun hn => (hn hcu).elim)
    by_cases hv2 : 2 ≤ G.degree v
    · exact (hno_edge u v hu hv2 huc hvc ((G.mem_neighborFinset u v).mp hv)).elim
    · exact hzero v hv2
  have hsum : (∑ u : V, x u * A u) =
      x c * A c + ∑ u ∈ (univ.filter fun u => 2 ≤ G.degree u).erase c, x u * A u := by
    have h1 : (∑ u : V, x u * A u) = ∑ u ∈ univ.filter (fun u => 2 ≤ G.degree u), x u * A u := by
      symm
      refine sum_subset (subset_univ _) (fun u _ hnot => ?_)
      rw [hzero u (by simpa using hnot), zero_mul]
    rw [h1, ← add_sum_erase _ _ (mem_filter.mpr ⟨mem_univ c, hc⟩)]
  rw [hsum, hAc]
  have hrest : (∑ u ∈ (univ.filter fun u => 2 ≤ G.degree u).erase c, x u * A u) =
      (S - x c) * x c := by
    have h1 : (∑ u ∈ (univ.filter fun u => 2 ≤ G.degree u).erase c, x u * A u) =
        ∑ u ∈ (univ.filter fun u => 2 ≤ G.degree u).erase c, x u * x c := by
      refine sum_congr rfl (fun u hu => ?_)
      rw [hAu u (mem_filter.mp (mem_of_mem_erase hu)).2 (ne_of_mem_erase hu)]
    rw [h1, ← sum_mul]
    have hS1 : S = ∑ u ∈ univ.filter (fun u => 2 ≤ G.degree u), x u := by
      symm
      refine sum_subset (subset_univ _) (fun u _ hnot => hzero u (by simpa using hnot))
    have := sum_erase_add (univ.filter fun u => 2 ≤ G.degree u) x (mem_filter.mpr ⟨mem_univ c, hc⟩)
    have hsub : (∑ u ∈ (univ.filter fun u => 2 ≤ G.degree u).erase c, x u) = S - x c := by linarith
    rw [hsub]
  rw [hrest]
  ring

private theorem star_internal_recon [Nontrivial V] [Nontrivial W]
    (hG : G.IsTree) (hJ : J.IsTree)
    (heq : ∀ k, lineSeq ⟨V, G⟩ k = lineSeq ⟨W, J⟩ k)
    (hcard3 : 3 ≤ (univ.filter fun u : V => 2 ≤ G.degree u).card)
    (f : V ≃ W) (hf : ∀ u, G.degree u = J.degree (f u))
    {c : V} (hc : 2 ≤ G.degree c) (hstarG : ∀ z, 2 ≤ G.degree z → z ≠ c → G.Adj c z)
    {c' : W} (hc' : 2 ≤ J.degree c') (hstarJ : ∀ z, 2 ≤ J.degree z → z ≠ c' → J.Adj c' z) :
    Nonempty (G ≃g J) := by
  let xG : V → ℤ := fun u => (G.degree u : ℤ) - 1
  let xJ : W → ℤ := fun w => (J.degree w : ℤ) - 1
  have hS : (∑ u : V, xG u) = ∑ w : W, xJ w := deg_poly_sum_eq G J f hf id
  have hD1 := invariant_D1_eq G J heq f hf
  rw [star_D1_eq G hG hc hstarG, star_D1_eq J hJ hc' hstarJ, ← hS] at hD1
  have hprod : (xG c - xJ c') * ((∑ u : V, xG u) - xG c - xJ c') = 0 := by linarith
  have hdeg_c : G.degree c = J.degree c' := by
    by_contra hne
    have hx_ne : xG c ≠ xJ c' := by unfold xG xJ; omega
    have hsum_eq : xG c + xJ c' = ∑ u : V, xG u := by
      have := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hx_ne)
      linarith
    let u₀ : V := f.symm c'
    have hu₀_deg : G.degree u₀ = J.degree c' := by
      have h1 := hf (f.symm c')
      rwa [f.apply_symm_apply] at h1
    have hu₀_ne : u₀ ≠ c := fun h => hne (h ▸ hu₀_deg)
    let I := univ.filter fun u : V => 2 ≤ G.degree u
    have hcard3' : 3 ≤ I.card := hcard3
    have hcI : c ∈ I := mem_filter.mpr ⟨mem_univ c, hc⟩
    have hu₀I : u₀ ∈ I := mem_filter.mpr ⟨mem_univ u₀, hu₀_deg.symm ▸ hc'⟩
    have hrem_pos : 0 < ((I.erase c).erase u₀).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hu₀_ne, hu₀I⟩), card_erase_of_mem hcI]
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hrem_pos
    have hzu₀ : z ≠ u₀ := ne_of_mem_erase hz
    have hzc : z ≠ c := ne_of_mem_erase (mem_of_mem_erase hz)
    have hzI : 2 ≤ G.degree z := (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hz))).2
    have hnonneg : ∀ v : V, 0 ≤ xG v := fun v => by
      have := deg_pos_of_connected G hG.connected v; unfold xG; omega
    have htriple : ({c, u₀, z} : Finset V) ⊆ univ := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg htriple (fun v _ _ => hnonneg v)
    rw [sum_insert (by simp [hu₀_ne.symm, hzc.symm]), sum_pair hzu₀.symm] at hle
    have hxu₀ : xG u₀ = xJ c' := by unfold xG xJ; omega
    have hxz : 1 ≤ xG z := by unfold xG; omega
    linarith
  -- Build degree-preserving bijection on internal vertices sending `c ↦ c'`
  let f' : V ≃ W := f.trans (Equiv.swap (f c) c')
  have hf'_c : f' c = c' := Equiv.swap_apply_left (f c) c'
  have hf'_deg : ∀ u, G.degree u = J.degree (f' u) := by
    intro u
    by_cases h1 : f u = f c
    · have hu : u = c := f.injective h1
      subst hu
      rw [hf'_c, hdeg_c]
    · by_cases h2 : f u = c'
      · have : f' u = f c := by simp [f', h2]
        rw [this, ← hf c, hdeg_c, ← h2, ← hf u]
      · have : f' u = f u := Equiv.swap_apply_of_ne_of_ne h1 h2
        rw [this, hf u]
  let φ : {u : V // 2 ≤ G.degree u} ≃ {w : W // 2 ≤ J.degree w} :=
    { toFun := fun u => ⟨f' u.1, (hf'_deg u.1) ▸ u.2⟩
      invFun := fun w => ⟨f'.symm w.1, by
        have h1 : G.degree (f'.symm w.1) = J.degree w.1 := by
          rw [hf'_deg, f'.apply_symm_apply]
        exact h1.symm ▸ w.2⟩
      left_inv := fun u => Subtype.ext (f'.symm_apply_apply u.1)
      right_inv := fun w => Subtype.ext (f'.apply_symm_apply w.1) }
  have hneG : (univ.filter fun u : V => 2 ≤ G.degree u).Nonempty := ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩⟩
  have hneJ : (univ.filter fun w : W => 2 ≤ J.degree w).Nonempty := ⟨c', mem_filter.mpr ⟨mem_univ c', hc'⟩⟩
  refine tree_iso_of_internal_iso G J hG hJ hneG hneJ φ (fun u => hf'_deg u.1) (fun u v => ?_)
  by_cases huc : u.1 = c
  · have hφu : (φ u).1 = c' := by simp [φ, huc, hf'_c]
    rw [huc, hφu]
    constructor
    · intro huv
      have hvc : v.1 ≠ c := huv.ne.symm
      have hφv : (φ v).1 ≠ c' := fun h => hvc (f'.injective (h.trans hf'_c.symm))
      exact hstarJ (φ v).1 (φ v).2 hφv
    · intro huv
      have hφv : (φ v).1 ≠ c' := huv.ne.symm
      have hvc : v.1 ≠ c := fun h => hφv (by simp [φ, h, hf'_c])
      exact hstarG v.1 v.2 hvc
  · by_cases hvc : v.1 = c
    · have hφv : (φ v).1 = c' := by simp [φ, hvc, hf'_c]
      rw [hvc, hφv]
      have hφu : (φ u).1 ≠ c' := fun h => huc (f'.injective (h.trans hf'_c.symm))
      exact ⟨fun _ => (hstarJ (φ u).1 (φ u).2 hφu).symm, fun _ => (hstarG u.1 u.2 huc).symm⟩
    · have hφu : (φ u).1 ≠ c' := fun h => huc (f'.injective (h.trans hf'_c.symm))
      have hφv : (φ v).1 ≠ c' := fun h => hvc (f'.injective (h.trans hf'_c.symm))
      have hnoG : ¬ G.Adj u.1 v.1 := fun huv =>
        no_triangle G hG (hstarG u.1 u.2 huc) huv (hstarG v.1 v.2 hvc)
      have hnoJ : ¬ J.Adj (φ u).1 (φ v).1 := fun huv =>
        no_triangle J hJ (hstarJ (φ u).1 (φ u).2 hφu) huv (hstarJ (φ v).1 (φ v).2 hφv)
      exact iff_of_false hnoG hnoJ

private theorem three_internal_is_star (ht : G.IsTree)
    (hcard : (univ.filter fun u : V => 2 ≤ G.degree u).card = 3) :
    ∃ c : V, 2 ≤ G.degree c ∧ ∀ z, 2 ≤ G.degree z → z ≠ c → G.Adj c z := by
  let I := univ.filter fun u : V => 2 ≤ G.degree u
  have hcard' : I.card = 3 := hcard
  obtain ⟨a, b, c, hab, hac, hbc, hIeq⟩ := card_eq_three.mp hcard'
  have haI : a ∈ I := by rw [hIeq]; simp
  have hbI : b ∈ I := by rw [hIeq]; simp
  have hcI : c ∈ I := by rw [hIeq]; simp
  have ha : 2 ≤ G.degree a := (mem_filter.mp haI).2
  have hb : 2 ≤ G.degree b := (mem_filter.mp hbI).2
  have hc : 2 ≤ G.degree c := (mem_filter.mp hcI).2
  have hmemI : ∀ z, 2 ≤ G.degree z → z = a ∨ z = b ∨ z = c := by
    intro z hz
    have : z ∈ I := mem_filter.mpr ⟨mem_univ z, hz⟩
    rw [hIeq] at this
    simpa using this
  have hpath_mem : ∀ {u v : V} (p : G.Walk u v), p.IsPath → 2 ≤ G.degree u → 2 ≤ G.degree v →
      ∀ w ∈ p.support, w = a ∨ w = b ∨ w = c :=
    fun p hp hu hv w hw => hmemI w (internal_path_subset G p hp hu hv w hw)
  obtain ⟨p, hp⟩ := ht.connected.exists_isPath a b
  cases p with
  | nil => exact (hab rfl).elim
  | @cons _ x _ hax q =>
    cases q with
    | nil =>
      -- `G.Adj a b`
      obtain ⟨r, hr⟩ := ht.connected.exists_isPath c a
      cases r with
      | nil => exact (hac rfl).elim
      | @cons _ y _ hcy s =>
        cases s with
        | nil =>
          -- `G.Adj c a` and `G.Adj a b` => center `a`
          refine ⟨a, ha, fun z hz hza => ?_⟩
          rcases hmemI z hz with rfl | rfl | rfl
          · exact (hza rfl).elim
          · exact hax
          · exact hcy.symm
        | @cons _ z _ hyz t =>
          cases t with
          | nil =>
            -- `c - y - a`, so `y = b`
            have hy_mem := hpath_mem (Walk.cons hcy (Walk.cons hyz Walk.nil)) hr hc ha y
              (by simp [Walk.support_cons])
            have hnodup : [c, y, a].Nodup := by simpa [Walk.isPath_def] using hr
            have hyc : y ≠ c := fun h => by simp [h] at hnodup
            have hya : y ≠ a := fun h => by simp [h] at hnodup
            have hyb : y = b := by tauto
            subst y
            refine ⟨b, hb, fun w hw hwb => ?_⟩
            rcases hmemI w hw with rfl | rfl | rfl
            · exact hax.symm
            · exact (hwb rfl).elim
            · exact hcy.symm
          | @cons _ w₁ _ hw₁ t' =>
            have hnodup := hr.support_nodup
            have hlen : (Walk.cons hcy (Walk.cons hyz (Walk.cons hw₁ t'))).support.length ≤ 3 := by
              have hsub : (Walk.cons hcy (Walk.cons hyz (Walk.cons hw₁ t'))).support.toFinset ⊆ I := by
                intro w hw
                rw [List.mem_toFinset] at hw
                exact mem_filter.mpr ⟨mem_univ w, internal_path_subset G _ hr hc ha w hw⟩
              have hc1 := card_le_card hsub
              rw [List.toFinset_card_of_nodup hnodup, hcard'] at hc1
              exact hc1
            simp [Walk.support_cons] at hlen
            omega
    | @cons _ y _ hxy r =>
      cases r with
      | nil =>
        -- `a - x - b`, so `x = c`
        have hx_mem := hpath_mem (Walk.cons hax (Walk.cons hxy Walk.nil)) hp ha hb x
          (by simp [Walk.support_cons])
        have hnodup : [a, x, b].Nodup := by simpa [Walk.isPath_def] using hp
        have hxa : x ≠ a := fun h => by simp [h] at hnodup
        have hxb : x ≠ b := fun h => by simp [h] at hnodup
        have hxc : x = c := by tauto
        subst x
        refine ⟨c, hc, fun w hw hwc => ?_⟩
        rcases hmemI w hw with rfl | rfl | rfl
        · exact hax.symm
        · exact hxy
        · exact (hwc rfl).elim
      | @cons _ w₁ _ hw₁ r' =>
        have hnodup := hp.support_nodup
        have hlen : (Walk.cons hax (Walk.cons hxy (Walk.cons hw₁ r'))).support.length ≤ 3 := by
          have hsub : (Walk.cons hax (Walk.cons hxy (Walk.cons hw₁ r'))).support.toFinset ⊆ I := by
            intro w hw
            rw [List.mem_toFinset] at hw
            exact mem_filter.mpr ⟨mem_univ w, internal_path_subset G _ hp ha hb w hw⟩
          have hc1 := card_le_card hsub
          rw [List.toFinset_card_of_nodup hnodup, hcard'] at hc1
          exact hc1
        simp [Walk.support_cons] at hlen
        omega

private theorem recon_card_three [Nontrivial V] [Nontrivial W]
    (hG : G.IsTree) (hJ : J.IsTree)
    (heq : ∀ k, lineSeq ⟨V, G⟩ k = lineSeq ⟨W, J⟩ k)
    (hcard : (univ.filter fun u : V => 2 ≤ G.degree u).card = 3)
    (f : V ≃ W) (hf : ∀ u, G.degree u = J.degree (f u)) :
    Nonempty (G ≃g J) := by
  have hcardJ : (univ.filter fun w : W => 2 ≤ J.degree w).card = 3 := by
    have heqc : (univ.filter fun u : V => 2 ≤ G.degree u).card =
        (univ.filter fun w : W => 2 ≤ J.degree w).card := by
      refine Finset.card_nbij f ?_ f.injective.injOn ?_
      · intro u hu
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
        exact (hf u) ▸ hu
      · intro w hw
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hw
        refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
        simp only [mem_coe, mem_filter, mem_univ, true_and]
        have h1 : G.degree (f.symm w) = J.degree w := by rw [hf, f.apply_symm_apply]
        exact h1.symm ▸ hw
    omega
  obtain ⟨c, hc, hstarG⟩ := three_internal_is_star G hG hcard
  obtain ⟨c', hc', hstarJ⟩ := three_internal_is_star J hJ hcardJ
  exact star_internal_recon G J hG hJ heq (by omega) f hf hc hstarG hc' hstarJ

end StarAndThree

section FourInternal

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem exists_internal_neighbor (ht : G.IsTree) {u v : V}
    (huv : u ≠ v) (hu : 2 ≤ G.degree u) (hv : 2 ≤ G.degree v) :
    ∃ w : V, 2 ≤ G.degree w ∧ G.Adj u w := by
  obtain ⟨p, hp⟩ := ht.connected.exists_isPath u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ huw _ =>
    exact ⟨w, internal_path_subset G _ hp hu hv w (by simp [Walk.support_cons]), huw⟩

private theorem four_internal_classify (ht : G.IsTree)
    (hcard : (univ.filter fun u : V => 2 ≤ G.degree u).card = 4) :
    (∃ c : V, 2 ≤ G.degree c ∧ ∀ z, 2 ≤ G.degree z → z ≠ c → G.Adj c z) ∨
    (∃ v₀ v₁ v₂ v₃ : V, [v₀, v₁, v₂, v₃].Nodup ∧
      (univ.filter fun u : V => 2 ≤ G.degree u) = {v₀, v₁, v₂, v₃} ∧
      G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃) := by
  let I := univ.filter fun u : V => 2 ≤ G.degree u
  by_cases hstar : ∃ c : V, 2 ≤ G.degree c ∧ ∀ z, 2 ≤ G.degree z → z ≠ c → G.Adj c z
  · exact Or.inl hstar
  · right
    have hcard' : I.card = 4 := hcard
    have hcard_pos : 0 < I.card := by omega
    obtain ⟨a, haI⟩ := card_pos.mp hcard_pos
    have hI_sub1 : (I.erase a).card = 3 := by rw [card_erase_of_mem haI, hcard']
    obtain ⟨b, c, d, hbc, hbd, hcd, hIer⟩ := card_eq_three.mp hI_sub1
    have hIeq : I = {a, b, c, d} := by
      rw [← insert_erase haI, hIer]
    have hb_er : b ∈ I.erase a := by rw [hIer]; simp
    have hc_er : c ∈ I.erase a := by rw [hIer]; simp
    have hd_er : d ∈ I.erase a := by rw [hIer]; simp
    have hab : a ≠ b := (mem_erase.mp hb_er).1.symm
    have hac : a ≠ c := (mem_erase.mp hc_er).1.symm
    have had : a ≠ d := (mem_erase.mp hd_er).1.symm
    have ha : 2 ≤ G.degree a := (mem_filter.mp haI).2
    have hb : 2 ≤ G.degree b := (mem_filter.mp (mem_of_mem_erase hb_er)).2
    have hc : 2 ≤ G.degree c := (mem_filter.mp (mem_of_mem_erase hc_er)).2
    have hd : 2 ≤ G.degree d := (mem_filter.mp (mem_of_mem_erase hd_er)).2
    have hmemI : ∀ z, 2 ≤ G.degree z → z = a ∨ z = b ∨ z = c ∨ z = d := by
      intro z hz
      have : z ∈ I := mem_filter.mpr ⟨mem_univ z, hz⟩
      rw [hIeq] at this
      simpa using this
    -- Helper: given a 3-vertex internal path `x - y - z` and 4th vertex `w`, get a `P_4` (since no star)
    have from_P3 : ∀ x y z w : V, [x, y, z, w].Nodup → I = {x, y, z, w} →
        2 ≤ G.degree x → 2 ≤ G.degree y → 2 ≤ G.degree z → 2 ≤ G.degree w →
        G.Adj x y → G.Adj y z →
        ∃ v₀ v₁ v₂ v₃ : V, [v₀, v₁, v₂, v₃].Nodup ∧ I = {v₀, v₁, v₂, v₃} ∧
          G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ := by
      intro x y z w hnd hEq hx hy hz hw hxy hyz
      have hwx : w ≠ x := by
        intro h; subst h; simp at hnd
      obtain ⟨t, ht2, hwt⟩ := exists_internal_neighbor G ht hwx hw hx
      have htI : t ∈ I := mem_filter.mpr ⟨mem_univ t, ht2⟩
      rw [hEq] at htI
      simp only [mem_insert, mem_singleton] at htI
      rcases htI with htx | hty | htz | htw
      · -- `w - x - y - z`
        subst t
        have hnd' : [w, x, y, z].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
          rcases hnd with ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, _⟩
          exact ⟨⟨Ne.symm h3, Ne.symm h5, Ne.symm h6⟩, ⟨h1, h2⟩, h4, ⟨not_false, List.nodup_nil⟩⟩
        have hEq' : I = {w, x, y, z} := by
          rw [hEq]; ext u; simp only [mem_insert, mem_singleton]
          exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h],
            fun h => by rcases h with h | h | h | h <;> simp [h]⟩
        exact ⟨w, x, y, z, hnd', hEq', hwt, hxy, hyz⟩
      · -- `w ~ y`, so `y` is adjacent to `x, z, w`: contradicts `¬ hstar`!
        subst t
        exfalso
        apply hstar
        refine ⟨y, hy, fun u hu huy => ?_⟩
        have huI : u ∈ I := mem_filter.mpr ⟨mem_univ u, hu⟩
        rw [hEq] at huI
        simp only [mem_insert, mem_singleton] at huI
        rcases huI with rfl | rfl | rfl | rfl
        · exact hxy.symm
        · exact (huy rfl).elim
        · exact hyz
        · exact hwt.symm
      · -- `x - y - z - w`
        subst t
        exact ⟨x, y, z, w, hnd, hEq, hxy, hyz, hwt.symm⟩
      · subst t; exact (hwt.ne rfl).elim
    -- Now take a simple path from `a` to `b` inside `I`
    obtain ⟨p, hp⟩ := ht.connected.exists_isPath a b
    have hlen_le : ∀ {u v : V} (q : G.Walk u v), q.IsPath → 2 ≤ G.degree u → 2 ≤ G.degree v →
        q.support.length ≤ 4 := by
      intro u v q hq hu hv
      have hsub : q.support.toFinset ⊆ I := by
        intro z hz
        rw [List.mem_toFinset] at hz
        exact mem_filter.mpr ⟨mem_univ z, internal_path_subset G q hq hu hv z hz⟩
      have hc1 := card_le_card hsub
      rw [List.toFinset_card_of_nodup hq.support_nodup, hcard] at hc1
      exact hc1
    cases p with
    | nil => exact (hab rfl).elim
    | @cons _ x _ hax q =>
      cases q with
      | nil =>
        -- `G.Adj a b`. Take path from `c` to `a`.
        obtain ⟨r, hr⟩ := ht.connected.exists_isPath c a
        cases r with
        | nil => exact (hac rfl).elim
        | @cons _ y _ hcy s =>
          cases s with
          | nil =>
            -- `c - a - b`
            exact from_P3 c a b d
              (by simp [hac.symm, hbc.symm, hcd, hab, had, hbd])
              (by rw [hIeq]; ext u; simp; tauto) hc ha hb hd hcy hax
          | @cons _ z _ hyz t =>
            cases t with
            | nil =>
              -- `c - y - a` with `y ∈ {b, d}`
              have hy2 := internal_path_subset G _ hr hc ha y (by simp [Walk.support_cons])
              have hnd : [c, y, a].Nodup := by simpa [Walk.isPath_def] using hr
              have hyc : y ≠ c := fun h => by simp [h] at hnd
              have hya : y ≠ a := fun h => by simp [h] at hnd
              rcases hmemI y hy2 with hy_eq | hy_eq | hy_eq | hy_eq
              · exact (hya hy_eq).elim
              · subst y
                exact from_P3 c b a d
                  (by simp [hbc.symm, hac.symm, hcd, hab.symm, hbd, had])
                  (by rw [hIeq]; ext u; simp; tauto) hc hb ha hd hcy hax.symm
              · exact (hyc hy_eq).elim
              · subst y
                -- `c - d - a - b` directly!
                exact ⟨c, d, a, b,
                  by simp [hcd, hac.symm, hbc.symm, had.symm, hbd.symm, hab],
                  by change I = _; rw [hIeq]; ext u; simp; tauto, hcy, hyz, hax⟩
            | @cons _ w _ hzw u =>
              cases u with
              | nil =>
                -- `c - y - z - a` is already a 4-vertex path!
                have hnd : [c, y, z, a].Nodup := by simpa [Walk.isPath_def] using hr
                have hsub : ({c, y, z, a} : Finset V) ⊆ I := by
                  intro m hm
                  have hm' : m ∈ (Walk.cons hcy (Walk.cons hyz (Walk.cons hzw Walk.nil))).support := by
                    simpa [Walk.support_cons] using hm
                  exact mem_filter.mpr ⟨mem_univ m, internal_path_subset G _ hr hc ha m hm'⟩
                have hc4 : ({c, y, z, a} : Finset V).card = 4 := by
                  have := List.toFinset_card_of_nodup hnd
                  simpa [List.toFinset_cons] using this
                have hEq : I = {c, y, z, a} := (eq_of_subset_of_card_le hsub (by omega)).symm
                exact ⟨c, y, z, a, hnd, hEq, hcy, hyz, hzw⟩
              | cons _ _ =>
                have := hlen_le _ hr hc ha
                simp [Walk.support_cons] at this
                omega
      | @cons _ y _ hxy r =>
        cases r with
        | nil =>
          -- `a - x - b` with `x ∈ {c, d}`
          have hx2 := internal_path_subset G _ hp ha hb x (by simp [Walk.support_cons])
          have hnd : [a, x, b].Nodup := by simpa [Walk.isPath_def] using hp
          have hxa : x ≠ a := fun h => by simp [h] at hnd
          have hxb : x ≠ b := fun h => by simp [h] at hnd
          rcases hmemI x hx2 with hx_eq | hx_eq | hx_eq | hx_eq
          · exact (hxa hx_eq).elim
          · exact (hxb hx_eq).elim
          · subst x
            exact from_P3 a c b d
              (by simp [hac, hab, had, hbc.symm, hcd, hbd])
              (by rw [hIeq]; ext u; simp; tauto) ha hc hb hd hax hxy
          · subst x
            exact from_P3 a d b c
              (by simp [had, hab, hac, hbd.symm, hcd.symm, hbc])
              (by rw [hIeq]; ext u; simp; tauto) ha hd hb hc hax hxy
        | @cons _ z _ hyz s =>
          cases s with
          | nil =>
            -- `a - x - y - b` is already a 4-vertex path!
            have hnd : [a, x, y, b].Nodup := by simpa [Walk.isPath_def] using hp
            have hsub : ({a, x, y, b} : Finset V) ⊆ I := by
              intro m hm
              have hm' : m ∈ (Walk.cons hax (Walk.cons hxy (Walk.cons hyz Walk.nil))).support := by
                simpa [Walk.support_cons] using hm
              exact mem_filter.mpr ⟨mem_univ m, internal_path_subset G _ hp ha hb m hm'⟩
            have hc4 : ({a, x, y, b} : Finset V).card = 4 := by
              have := List.toFinset_card_of_nodup hnd
              simpa [List.toFinset_cons] using this
            have hEq : I = {a, x, y, b} := (eq_of_subset_of_card_le hsub (by omega)).symm
            exact ⟨a, x, y, b, hnd, hEq, hax, hxy, hyz⟩
          | cons _ _ =>
            have := hlen_le _ hp ha hb
            simp [Walk.support_cons] at this
            omega

private theorem star4_invariants [Nontrivial V] (ht : G.IsTree)
    {c u₁ u₂ u₃ : V} (hnd : [c, u₁, u₂, u₃].Nodup)
    (hIeq : (univ.filter fun u : V => 2 ≤ G.degree u) = {c, u₁, u₂, u₃})
    (h1 : G.Adj c u₁) (h2 : G.Adj c u₂) (h3 : G.Adj c u₃) :
    let x := fun u : V => (G.degree u : ℤ) - 1
    let A := fun u : V => ∑ v ∈ G.neighborFinset u, x v
    let S := ∑ u : V, x u
    let Q := ∑ u : V, x u ^ 2
    let D2 := (∑ v : V, A v ^ 2) - ∑ u : V, (x u + 1) * x u ^ 2
    (S ^ 2 - Q) - (∑ u : V, x u * A u) - D2 = 0 := by
  intro x A S Q D2
  let I := univ.filter fun u : V => 2 ≤ G.degree u
  change I = {c, u₁, u₂, u₃} at hIeq
  have hzero : ∀ u, u ∉ I → x u = 0 := by
    intro u hu
    have hpos := deg_pos_of_connected G ht.connected u
    have hnot : ¬ 2 ≤ G.degree u := by simpa [I] using hu
    unfold x; omega
  have hne : I.Nonempty := ⟨c, by rw [hIeq]; simp⟩
  have hnd' : c ≠ u₁ ∧ c ≠ u₂ ∧ c ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    tauto
  obtain ⟨hc1, hc2, hc3, h12, h13, h23⟩ := hnd'
  have hno12 : ¬ G.Adj u₁ u₂ := fun h => no_triangle G ht h1 h h2
  have hno13 : ¬ G.Adj u₁ u₃ := fun h => no_triangle G ht h1 h h3
  have hno23 : ¬ G.Adj u₂ u₃ := fun h => no_triangle G ht h2 h h3
  have hIc : (G.neighborFinset c).filter (fun v => v ∈ I) = {u₁, u₂, u₃} := by
    ext v; rw [mem_filter, G.mem_neighborFinset, hIeq]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hcv, rfl | rfl | rfl | rfl⟩
      · exact (hcv.ne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨h1, Or.inr (Or.inl rfl)⟩
      · exact ⟨h2, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨h3, Or.inr (Or.inr (Or.inr rfl))⟩
  have hIu₁ : (G.neighborFinset u₁).filter (fun v => v ∈ I) = {c} := by
    ext v; rw [mem_filter, G.mem_neighborFinset, hIeq, mem_singleton]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, rfl | rfl | rfl | rfl⟩
      · rfl
      · exact (hv.ne rfl).elim
      · exact (hno12 hv).elim
      · exact (hno13 hv).elim
    · rintro rfl; exact ⟨h1.symm, Or.inl rfl⟩
  have hIu₂ : (G.neighborFinset u₂).filter (fun v => v ∈ I) = {c} := by
    ext v; rw [mem_filter, G.mem_neighborFinset, hIeq, mem_singleton]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, rfl | rfl | rfl | rfl⟩
      · rfl
      · exact (hno12 hv.symm).elim
      · exact (hv.ne rfl).elim
      · exact (hno23 hv).elim
    · rintro rfl; exact ⟨h2.symm, Or.inl rfl⟩
  have hIu₃ : (G.neighborFinset u₃).filter (fun v => v ∈ I) = {c} := by
    ext v; rw [mem_filter, G.mem_neighborFinset, hIeq, mem_singleton]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, rfl | rfl | rfl | rfl⟩
      · rfl
      · exact (hno13 hv.symm).elim
      · exact (hno23 hv.symm).elim
      · exact (hv.ne rfl).elim
    · rintro rfl; exact ⟨h3.symm, Or.inl rfl⟩
  have hA_eq (u : V) : A u = ∑ v ∈ (G.neighborFinset u).filter (fun v => v ∈ I), x v := by
    symm
    refine sum_subset (filter_subset _ _) (fun v hv hnot => hzero v (by simp_all))
  have hAc : A c = x u₁ + x u₂ + x u₃ := by
    rw [hA_eq, hIc, sum_insert (by simp [h12, h13]), sum_pair h23]; ring
  have hAu₁ : A u₁ = x c := by rw [hA_eq, hIu₁, sum_singleton]
  have hAu₂ : A u₂ = x c := by rw [hA_eq, hIu₂, sum_singleton]
  have hAu₃ : A u₃ = x c := by rw [hA_eq, hIu₃, sum_singleton]
  have hsum_I (f : V → ℤ) (hf0 : ∀ u, u ∉ I → f u = 0) :
      (∑ u : V, f u) = f c + f u₁ + f u₂ + f u₃ := by
    have h1 : (∑ u : V, f u) = ∑ u ∈ I, f u :=
      (sum_subset (subset_univ I) (fun u _ hu => hf0 u hu)).symm
    rw [h1, hIeq, sum_insert (by simp [hc1, hc2, hc3]), sum_insert (by simp [h12, h13]),
      sum_pair h23]
    ring
  have hS : S = x c + x u₁ + x u₂ + x u₃ := hsum_I x hzero
  have hQ : Q = x c ^ 2 + x u₁ ^ 2 + x u₂ ^ 2 + x u₃ ^ 2 :=
    hsum_I (fun u => x u ^ 2) (fun u hu => by rw [hzero u hu]; ring)
  have hD1 : (∑ u : V, x u * A u) = x c * A c + x u₁ * A u₁ + x u₂ * A u₂ + x u₃ * A u₃ :=
    hsum_I (fun u => x u * A u) (fun u hu => by rw [hzero u hu, zero_mul])
  have hdegQ : (∑ u : V, (x u + 1) * x u ^ 2) = ∑ u ∈ I, (x u + 1) * x u ^ 2 :=
    (sum_subset (subset_univ I) (fun u _ hu => by rw [hzero u hu]; ring)).symm
  have hA2 := sum_A_sq_decomp G ht hne
  have hD2_eq : D2 = ∑ u ∈ I, (A u ^ 2 - (((G.neighborFinset u).filter fun v => v ∈ I).card : ℤ) * x u ^ 2) := by
    dsimp only [D2]
    rw [hA2, hdegQ]
    change (∑ u ∈ I, A u ^ 2) + (∑ u ∈ I, _) - ∑ u ∈ I, _ = _
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hIc_c : ((G.neighborFinset c).filter fun v => v ∈ I).card = 3 := by
    rw [hIc, card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  have hIu₁_c : ((G.neighborFinset u₁).filter fun v => v ∈ I).card = 1 := by
    rw [hIu₁, card_singleton]
  have hIu₂_c : ((G.neighborFinset u₂).filter fun v => v ∈ I).card = 1 := by
    rw [hIu₂, card_singleton]
  have hIu₃_c : ((G.neighborFinset u₃).filter fun v => v ∈ I).card = 1 := by
    rw [hIu₃, card_singleton]
  have hsum_I4 (f : V → ℤ) : (∑ u ∈ I, f u) = f c + f u₁ + f u₂ + f u₃ := by
    rw [hIeq, sum_insert (by simp [hc1, hc2, hc3]), sum_insert (by simp [h12, h13]), sum_pair h23]
    ring
  rw [hD2_eq, hsum_I4, hIc_c, hIu₁_c, hIu₂_c, hIu₃_c, hS, hQ, hD1, hAc, hAu₁, hAu₂, hAu₃]
  push_cast
  ring

private theorem path4_invariants [Nontrivial V] (ht : G.IsTree)
    {v₀ v₁ v₂ v₃ : V} (hnd : [v₀, v₁, v₂, v₃].Nodup)
    (hIeq : (univ.filter fun u : V => 2 ≤ G.degree u) = {v₀, v₁, v₂, v₃})
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) :
    let x := fun u : V => (G.degree u : ℤ) - 1
    let A := fun u : V => ∑ v ∈ G.neighborFinset u, x v
    let S := ∑ u : V, x u
    let Q := ∑ u : V, x u ^ 2
    let P3 := ∑ u : V, x u ^ 3
    let D2 := (∑ v : V, A v ^ 2) - ∑ u : V, (x u + 1) * x u ^ 2
    (S ^ 2 - Q) - (∑ u : V, x u * A u) - D2 = 2 * x v₀ * x v₃ ∧
    D2 = 2 * (x v₀ * x v₂ + x v₁ * x v₃) ∧
    3 * S * (∑ u : V, x u * A u) - 6 * (∑ u : V, x u ^ 2 * A u) - (S ^ 3 - 3 * S * Q + 2 * P3) =
      6 * x v₁ * x v₂ * (x v₀ + x v₃) ∧
    (∏ u ∈ univ.filter (fun u : V => 2 ≤ G.degree u), x u) = x v₀ * x v₁ * x v₂ * x v₃ ∧
    S = x v₀ + x v₁ + x v₂ + x v₃ := by
  intro x A S Q P3 D2
  let I := univ.filter fun u : V => 2 ≤ G.degree u
  change I = {v₀, v₁, v₂, v₃} at hIeq
  have hzero : ∀ u, u ∉ I → x u = 0 := by
    intro u hu
    have hpos := deg_pos_of_connected G ht.connected u
    have hnot : ¬ 2 ≤ G.degree u := by simpa [I] using hu
    unfold x; omega
  have hne : I.Nonempty := ⟨v₀, by rw [hIeq]; simp⟩
  have hnd' : v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    tauto
  obtain ⟨h01n, h02n, h03n, h12n, h13n, h23n⟩ := hnd'
  have hno02 : ¬ G.Adj v₀ v₂ := fun h => no_triangle G ht h01 h12 h
  have hno13 : ¬ G.Adj v₁ v₃ := fun h => no_triangle G ht h12 h23 h
  have hno03 : ¬ G.Adj v₀ v₃ := fun h => no_four_cycle G ht h01 h12 h23 h02n h13n h
  have hI0 : (G.neighborFinset v₀).filter (fun v => v ∈ I) = {v₁} := by
    ext v; rw [mem_filter, G.mem_neighborFinset, hIeq, mem_singleton]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, rfl | rfl | rfl | rfl⟩
      · exact (hv.ne rfl).elim
      · rfl
      · exact (hno02 hv).elim
      · exact (hno03 hv).elim
    · rintro rfl; exact ⟨h01, Or.inr (Or.inl rfl)⟩
  have hI1 : (G.neighborFinset v₁).filter (fun v => v ∈ I) = {v₀, v₂} := by
    ext v; rw [mem_filter, G.mem_neighborFinset, hIeq]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact (hv.ne rfl).elim
      · exact Or.inr rfl
      · exact (hno13 hv).elim
    · rintro (rfl | rfl)
      · exact ⟨h01.symm, Or.inl rfl⟩
      · exact ⟨h12, Or.inr (Or.inr (Or.inl rfl))⟩
  have hI2 : (G.neighborFinset v₂).filter (fun v => v ∈ I) = {v₁, v₃} := by
    ext v; rw [mem_filter, G.mem_neighborFinset, hIeq]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, rfl | rfl | rfl | rfl⟩
      · exact (hno02 hv.symm).elim
      · exact Or.inl rfl
      · exact (hv.ne rfl).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h12.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨h23, Or.inr (Or.inr (Or.inr rfl))⟩
  have hI3 : (G.neighborFinset v₃).filter (fun v => v ∈ I) = {v₂} := by
    ext v; rw [mem_filter, G.mem_neighborFinset, hIeq, mem_singleton]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, rfl | rfl | rfl | rfl⟩
      · exact (hno03 hv.symm).elim
      · exact (hno13 hv.symm).elim
      · rfl
      · exact (hv.ne rfl).elim
    · rintro rfl; exact ⟨h23.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  have hA_eq (u : V) : A u = ∑ v ∈ (G.neighborFinset u).filter (fun v => v ∈ I), x v := by
    symm
    refine sum_subset (filter_subset _ _) (fun v hv hnot => hzero v (by simp_all))
  have hA0 : A v₀ = x v₁ := by rw [hA_eq, hI0, sum_singleton]
  have hA1 : A v₁ = x v₀ + x v₂ := by rw [hA_eq, hI1, sum_pair h02n]
  have hA2 : A v₂ = x v₁ + x v₃ := by rw [hA_eq, hI2, sum_pair h13n]
  have hA3 : A v₃ = x v₂ := by rw [hA_eq, hI3, sum_singleton]
  have hsum_I (f : V → ℤ) (hf0 : ∀ u, u ∉ I → f u = 0) :
      (∑ u : V, f u) = f v₀ + f v₁ + f v₂ + f v₃ := by
    have h1 : (∑ u : V, f u) = ∑ u ∈ I, f u :=
      (sum_subset (subset_univ I) (fun u _ hu => hf0 u hu)).symm
    rw [h1, hIeq, sum_insert (by simp [h01n, h02n, h03n]), sum_insert (by simp [h12n, h13n]),
      sum_pair h23n]
    ring
  have hS : S = x v₀ + x v₁ + x v₂ + x v₃ := hsum_I x hzero
  have hQ : Q = x v₀ ^ 2 + x v₁ ^ 2 + x v₂ ^ 2 + x v₃ ^ 2 :=
    hsum_I (fun u => x u ^ 2) (fun u hu => by rw [hzero u hu]; ring)
  have hP3 : P3 = x v₀ ^ 3 + x v₁ ^ 3 + x v₂ ^ 3 + x v₃ ^ 3 :=
    hsum_I (fun u => x u ^ 3) (fun u hu => by rw [hzero u hu]; ring)
  have hD1 : (∑ u : V, x u * A u) = x v₀ * A v₀ + x v₁ * A v₁ + x v₂ * A v₂ + x v₃ * A v₃ :=
    hsum_I (fun u => x u * A u) (fun u hu => by rw [hzero u hu, zero_mul])
  have hE3 : (∑ u : V, x u ^ 2 * A u) =
      x v₀ ^ 2 * A v₀ + x v₁ ^ 2 * A v₁ + x v₂ ^ 2 * A v₂ + x v₃ ^ 2 * A v₃ :=
    hsum_I (fun u => x u ^ 2 * A u) (fun u hu => by rw [hzero u hu]; ring)
  have hdegQ : (∑ u : V, (x u + 1) * x u ^ 2) = ∑ u ∈ I, (x u + 1) * x u ^ 2 :=
    (sum_subset (subset_univ I) (fun u _ hu => by rw [hzero u hu]; ring)).symm
  have hAsq := sum_A_sq_decomp G ht hne
  have hD2_val : D2 = 2 * (x v₀ * x v₂ + x v₁ * x v₃) := by
    have hD2_eq : D2 = ∑ u ∈ I, (A u ^ 2 - (((G.neighborFinset u).filter fun v => v ∈ I).card : ℤ) * x u ^ 2) := by
      dsimp only [D2]
      rw [hAsq, hdegQ]
      change (∑ u ∈ I, A u ^ 2) + (∑ u ∈ I, _) - ∑ u ∈ I, _ = _
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have hI0_c : ((G.neighborFinset v₀).filter fun v => v ∈ I).card = 1 := by rw [hI0, card_singleton]
    have hI1_c : ((G.neighborFinset v₁).filter fun v => v ∈ I).card = 2 := by rw [hI1, card_pair h02n]
    have hI2_c : ((G.neighborFinset v₂).filter fun v => v ∈ I).card = 2 := by rw [hI2, card_pair h13n]
    have hI3_c : ((G.neighborFinset v₃).filter fun v => v ∈ I).card = 1 := by rw [hI3, card_singleton]
    have hsum_I4 (f : V → ℤ) : (∑ u ∈ I, f u) = f v₀ + f v₁ + f v₂ + f v₃ := by
      rw [hIeq, sum_insert (by simp [h01n, h02n, h03n]), sum_insert (by simp [h12n, h13n]),
        sum_pair h23n]
      ring
    rw [hD2_eq, hsum_I4, hI0_c, hI1_c, hI2_c, hI3_c, hA0, hA1, hA2, hA3]
    push_cast
    ring
  have hprod : (∏ u ∈ I, x u) = x v₀ * x v₁ * x v₂ * x v₃ := by
    rw [hIeq, prod_insert (by simp [h01n, h02n, h03n]), prod_insert (by simp [h12n, h13n]),
      prod_pair h23n]
    ring
  refine ⟨?_, hD2_val, ?_, hprod, hS⟩
  · rw [hS, hQ, hD1, hD2_val, hA0, hA1, hA2, hA3]; ring
  · rw [hS, hQ, hP3, hD1, hE3, hA0, hA1, hA2, hA3]; ring

private theorem path4_iso {W : Type} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] [Nontrivial V] [Nontrivial W]
    (hG : G.IsTree) (hJ : J.IsTree)
    {v₀ v₁ v₂ v₃ : V} (hndV : [v₀, v₁, v₂, v₃].Nodup)
    (hIV : (univ.filter fun u : V => 2 ≤ G.degree u) = {v₀, v₁, v₂, v₃})
    (h01V : G.Adj v₀ v₁) (h12V : G.Adj v₁ v₂) (h23V : G.Adj v₂ v₃)
    {w₀ w₁ w₂ w₃ : W} (hndW : [w₀, w₁, w₂, w₃].Nodup)
    (hIW : (univ.filter fun u : W => 2 ≤ J.degree u) = {w₀, w₁, w₂, w₃})
    (h01W : J.Adj w₀ w₁) (h12W : J.Adj w₁ w₂) (h23W : J.Adj w₂ w₃)
    (hd0 : G.degree v₀ = J.degree w₀) (hd1 : G.degree v₁ = J.degree w₁)
    (hd2 : G.degree v₂ = J.degree w₂) (hd3 : G.degree v₃ = J.degree w₃) :
    Nonempty (G ≃g J) := by
  have hndV' : v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hndV; tauto
  have hndW' : w₀ ≠ w₁ ∧ w₀ ≠ w₂ ∧ w₀ ≠ w₃ ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hndW; tauto
  obtain ⟨hv01, hv02, hv03, hv12, hv13, hv23⟩ := hndV'
  obtain ⟨hw01, hw02, hw03, hw12, hw13, hw23⟩ := hndW'
  have hnoV02 : ¬ G.Adj v₀ v₂ := fun h => no_triangle G hG h01V h12V h
  have hnoV13 : ¬ G.Adj v₁ v₃ := fun h => no_triangle G hG h12V h23V h
  have hnoV03 : ¬ G.Adj v₀ v₃ := fun h => no_four_cycle G hG h01V h12V h23V hv02 hv13 h
  have hnoW02 : ¬ J.Adj w₀ w₂ := fun h => no_triangle J hJ h01W h12W h
  have hnoW13 : ¬ J.Adj w₁ w₃ := fun h => no_triangle J hJ h12W h23W h
  have hnoW03 : ¬ J.Adj w₀ w₃ := fun h => no_four_cycle J hJ h01W h12W h23W hw02 hw13 h
  have hv_mem : ∀ u : {u : V // 2 ≤ G.degree u}, u.1 = v₀ ∨ u.1 = v₁ ∨ u.1 = v₂ ∨ u.1 = v₃ := by
    intro u
    have : u.1 ∈ univ.filter (fun u : V => 2 ≤ G.degree u) := mem_filter.mpr ⟨mem_univ _, u.2⟩
    rw [hIV] at this; simpa using this
  have hw_mem : ∀ u : {u : W // 2 ≤ J.degree u}, u.1 = w₀ ∨ u.1 = w₁ ∨ u.1 = w₂ ∨ u.1 = w₃ := by
    intro u
    have : u.1 ∈ univ.filter (fun u : W => 2 ≤ J.degree u) := mem_filter.mpr ⟨mem_univ _, u.2⟩
    rw [hIW] at this; simpa using this
  have hv0 : 2 ≤ G.degree v₀ := (mem_filter.mp (by rw [hIV]; simp : v₀ ∈ univ.filter _)).2
  have hv1 : 2 ≤ G.degree v₁ := (mem_filter.mp (by rw [hIV]; simp : v₁ ∈ univ.filter _)).2
  have hv2 : 2 ≤ G.degree v₂ := (mem_filter.mp (by rw [hIV]; simp : v₂ ∈ univ.filter _)).2
  have hv3 : 2 ≤ G.degree v₃ := (mem_filter.mp (by rw [hIV]; simp : v₃ ∈ univ.filter _)).2
  have hw0 : 2 ≤ J.degree w₀ := (mem_filter.mp (by rw [hIW]; simp : w₀ ∈ univ.filter _)).2
  have hw1 : 2 ≤ J.degree w₁ := (mem_filter.mp (by rw [hIW]; simp : w₁ ∈ univ.filter _)).2
  have hw2 : 2 ≤ J.degree w₂ := (mem_filter.mp (by rw [hIW]; simp : w₂ ∈ univ.filter _)).2
  have hw3 : 2 ≤ J.degree w₃ := (mem_filter.mp (by rw [hIW]; simp : w₃ ∈ univ.filter _)).2
  let toW : {u : V // 2 ≤ G.degree u} → {w : W // 2 ≤ J.degree w} := fun u =>
    if u.1 = v₀ then ⟨w₀, hw0⟩
    else if u.1 = v₁ then ⟨w₁, hw1⟩
    else if u.1 = v₂ then ⟨w₂, hw2⟩
    else ⟨w₃, hw3⟩
  let toV : {w : W // 2 ≤ J.degree w} → {u : V // 2 ≤ G.degree u} := fun w =>
    if w.1 = w₀ then ⟨v₀, hv0⟩
    else if w.1 = w₁ then ⟨v₁, hv1⟩
    else if w.1 = w₂ then ⟨v₂, hv2⟩
    else ⟨v₃, hv3⟩
  let φ : {u : V // 2 ≤ G.degree u} ≃ {w : W // 2 ≤ J.degree w} :=
    { toFun := toW
      invFun := toV
      left_inv := fun u => by
        rcases hv_mem u with h | h | h | h <;>
          exact Subtype.ext (by simp [toW, toV, h, hv01.symm, hv02.symm, hv03.symm,
            hv12.symm, hv13.symm, hv23.symm, hw01.symm, hw02.symm, hw03.symm,
            hw12.symm, hw13.symm, hw23.symm])
      right_inv := fun w => by
        rcases hw_mem w with h | h | h | h <;>
          exact Subtype.ext (by simp [toW, toV, h, hv01.symm, hv02.symm, hv03.symm,
            hv12.symm, hv13.symm, hv23.symm, hw01.symm, hw02.symm, hw03.symm,
            hw12.symm, hw13.symm, hw23.symm]) }
  have hneG : (univ.filter fun u : V => 2 ≤ G.degree u).Nonempty := ⟨v₀, by rw [hIV]; simp⟩
  have hneJ : (univ.filter fun w : W => 2 ≤ J.degree w).Nonempty := ⟨w₀, by rw [hIW]; simp⟩
  refine tree_iso_of_internal_iso G J hG hJ hneG hneJ φ ?_ ?_
  · intro u
    rcases hv_mem u with h | h | h | h
    · have hφu : (φ u).1 = w₀ := by simp [φ, toW, h]
      rw [h, hφu, hd0]
    · have hφu : (φ u).1 = w₁ := by simp [φ, toW, h, hv01.symm]
      rw [h, hφu, hd1]
    · have hφu : (φ u).1 = w₂ := by simp [φ, toW, h, hv02.symm, hv12.symm]
      rw [h, hφu, hd2]
    · have hφu : (φ u).1 = w₃ := by simp [φ, toW, h, hv03.symm, hv13.symm, hv23.symm]
      rw [h, hφu, hd3]
  · have hnoV20 : ¬ G.Adj v₂ v₀ := fun h => hnoV02 h.symm
    have hnoV31 : ¬ G.Adj v₃ v₁ := fun h => hnoV13 h.symm
    have hnoV30 : ¬ G.Adj v₃ v₀ := fun h => hnoV03 h.symm
    have hnoW20 : ¬ J.Adj w₂ w₀ := fun h => hnoW02 h.symm
    have hnoW31 : ¬ J.Adj w₃ w₁ := fun h => hnoW13 h.symm
    have hnoW30 : ¬ J.Adj w₃ w₀ := fun h => hnoW03 h.symm
    intro u v
    rcases hv_mem u with hu | hu | hu | hu <;> rcases hv_mem v with hv | hv | hv | hv
    · have hφu : (φ u).1 = w₀ := by simp [φ, toW, hu]
      have hφv : (φ v).1 = w₀ := by simp [φ, toW, hv]
      rw [hu, hv, hφu, hφv]; exact iff_of_false (G.loopless.irrefl _) (J.loopless.irrefl _)
    · have hφu : (φ u).1 = w₀ := by simp [φ, toW, hu]
      have hφv : (φ v).1 = w₁ := by simp [φ, toW, hv, hv01.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_true h01V h01W
    · have hφu : (φ u).1 = w₀ := by simp [φ, toW, hu]
      have hφv : (φ v).1 = w₂ := by simp [φ, toW, hv, hv02.symm, hv12.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_false hnoV02 hnoW02
    · have hφu : (φ u).1 = w₀ := by simp [φ, toW, hu]
      have hφv : (φ v).1 = w₃ := by simp [φ, toW, hv, hv03.symm, hv13.symm, hv23.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_false hnoV03 hnoW03
    · have hφu : (φ u).1 = w₁ := by simp [φ, toW, hu, hv01.symm]
      have hφv : (φ v).1 = w₀ := by simp [φ, toW, hv]
      rw [hu, hv, hφu, hφv]; exact iff_of_true h01V.symm h01W.symm
    · have hφu : (φ u).1 = w₁ := by simp [φ, toW, hu, hv01.symm]
      have hφv : (φ v).1 = w₁ := by simp [φ, toW, hv, hv01.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_false (G.loopless.irrefl _) (J.loopless.irrefl _)
    · have hφu : (φ u).1 = w₁ := by simp [φ, toW, hu, hv01.symm]
      have hφv : (φ v).1 = w₂ := by simp [φ, toW, hv, hv02.symm, hv12.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_true h12V h12W
    · have hφu : (φ u).1 = w₁ := by simp [φ, toW, hu, hv01.symm]
      have hφv : (φ v).1 = w₃ := by simp [φ, toW, hv, hv03.symm, hv13.symm, hv23.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_false hnoV13 hnoW13
    · have hφu : (φ u).1 = w₂ := by simp [φ, toW, hu, hv02.symm, hv12.symm]
      have hφv : (φ v).1 = w₀ := by simp [φ, toW, hv]
      rw [hu, hv, hφu, hφv]; exact iff_of_false hnoV20 hnoW20
    · have hφu : (φ u).1 = w₂ := by simp [φ, toW, hu, hv02.symm, hv12.symm]
      have hφv : (φ v).1 = w₁ := by simp [φ, toW, hv, hv01.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_true h12V.symm h12W.symm
    · have hφu : (φ u).1 = w₂ := by simp [φ, toW, hu, hv02.symm, hv12.symm]
      have hφv : (φ v).1 = w₂ := by simp [φ, toW, hv, hv02.symm, hv12.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_false (G.loopless.irrefl _) (J.loopless.irrefl _)
    · have hφu : (φ u).1 = w₂ := by simp [φ, toW, hu, hv02.symm, hv12.symm]
      have hφv : (φ v).1 = w₃ := by simp [φ, toW, hv, hv03.symm, hv13.symm, hv23.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_true h23V h23W
    · have hφu : (φ u).1 = w₃ := by simp [φ, toW, hu, hv03.symm, hv13.symm, hv23.symm]
      have hφv : (φ v).1 = w₀ := by simp [φ, toW, hv]
      rw [hu, hv, hφu, hφv]; exact iff_of_false hnoV30 hnoW30
    · have hφu : (φ u).1 = w₃ := by simp [φ, toW, hu, hv03.symm, hv13.symm, hv23.symm]
      have hφv : (φ v).1 = w₁ := by simp [φ, toW, hv, hv01.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_false hnoV31 hnoW31
    · have hφu : (φ u).1 = w₃ := by simp [φ, toW, hu, hv03.symm, hv13.symm, hv23.symm]
      have hφv : (φ v).1 = w₂ := by simp [φ, toW, hv, hv02.symm, hv12.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_true h23V.symm h23W.symm
    · have hφu : (φ u).1 = w₃ := by simp [φ, toW, hu, hv03.symm, hv13.symm, hv23.symm]
      have hφv : (φ v).1 = w₃ := by simp [φ, toW, hv, hv03.symm, hv13.symm, hv23.symm]
      rw [hu, hv, hφu, hφv]; exact iff_of_false (G.loopless.irrefl _) (J.loopless.irrefl _)

omit [DecidableEq V] in
private theorem recon_card_four_of_lineDeg {W : Type} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] [Nontrivial V] [Nontrivial W]
    (hG : G.IsTree) (hJ : J.IsTree)
    (heq : ∀ k, lineSeq ⟨V, G⟩ k = lineSeq ⟨W, J⟩ k)
    (hcard : (univ.filter fun u : V => 2 ≤ G.degree u).card = 4)
    (f : V ≃ W) (hf : ∀ u, G.degree u = J.degree (f u))
    (g : G.edgeSet ≃ J.edgeSet) (hg : ∀ e, G.lineGraph.degree e = J.lineGraph.degree (g e)) :
    Nonempty (G ≃g J) := by
  let IG := univ.filter fun u : V => 2 ≤ G.degree u
  let IJ := univ.filter fun w : W => 2 ≤ J.degree w
  have hcardG : IG.card = 4 := hcard
  have hcardJ : IJ.card = 4 := by
    have heqc : IG.card = IJ.card := by
      refine Finset.card_nbij f ?_ f.injective.injOn ?_
      · intro u hu
        simp only [mem_coe, IG, IJ, mem_filter, mem_univ, true_and] at hu ⊢
        exact (hf u) ▸ hu
      · intro w hw
        simp only [mem_coe, IJ, mem_filter, mem_univ, true_and] at hw
        refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
        simp only [mem_coe, IG, mem_filter, mem_univ, true_and]
        have h1 : G.degree (f.symm w) = J.degree w := by rw [hf, f.apply_symm_apply]
        exact h1.symm ▸ hw
    omega
  let xG : V → ℤ := fun u => (G.degree u : ℤ) - 1
  let xJ : W → ℤ := fun w => (J.degree w : ℤ) - 1
  let AG : V → ℤ := fun u => ∑ v ∈ G.neighborFinset u, xG v
  let AJ : W → ℤ := fun w => ∑ z ∈ J.neighborFinset w, xJ z
  have hS : (∑ u : V, xG u) = ∑ w : W, xJ w := deg_poly_sum_eq G J f hf id
  have hQ : (∑ u : V, xG u ^ 2) = ∑ w : W, xJ w ^ 2 := deg_poly_sum_eq G J f hf (fun t => t ^ 2)
  have hP3 : (∑ u : V, xG u ^ 3) = ∑ w : W, xJ w ^ 3 := deg_poly_sum_eq G J f hf (fun t => t ^ 3)
  have hdegQ : (∑ u : V, (xG u + 1) * xG u ^ 2) = ∑ w : W, (xJ w + 1) * xJ w ^ 2 :=
    deg_poly_sum_eq G J f hf (fun t => (t + 1) * t ^ 2)
  have hD1 : (∑ u : V, xG u * AG u) = ∑ w : W, xJ w * AJ w := invariant_D1_eq G J heq f hf
  obtain ⟨hE3, hAsq⟩ := invariant_E3_D2_eq G J heq f hf g hg
  have hD2 : (∑ v : V, AG v ^ 2) - (∑ u : V, (xG u + 1) * xG u ^ 2) =
      (∑ z : W, AJ z ^ 2) - (∑ w : W, (xJ w + 1) * xJ w ^ 2) := by linarith only [hAsq, hdegQ]
  have hprodI : (∏ u ∈ IG, xG u) = ∏ w ∈ IJ, xJ w := by
    refine Finset.prod_bij (fun u _ => f u) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [IG, IJ, mem_filter, mem_univ, true_and] at hu ⊢
      exact (hf u) ▸ hu
    · intro u₁ _ u₂ _ h; exact f.injective h
    · intro w hw
      simp only [IJ, mem_filter, mem_univ, true_and] at hw
      refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
      simp only [IG, mem_filter, mem_univ, true_and]
      have h1 : G.degree (f.symm w) = J.degree w := by rw [hf, f.apply_symm_apply]
      exact h1.symm ▸ hw
    · intro u _; simp [xG, xJ, hf u]
  -- Helper: from star hypothesis on 4 internal vertices, deduce `2 * D3 = 0`
  have star_D3_zero_G : ∀ c, 2 ≤ G.degree c → (∀ z, 2 ≤ G.degree z → z ≠ c → G.Adj c z) →
      ((∑ u : V, xG u) ^ 2 - ∑ u : V, xG u ^ 2) - (∑ u : V, xG u * AG u) -
        ((∑ v : V, AG v ^ 2) - ∑ u : V, (xG u + 1) * xG u ^ 2) = 0 := by
    intro c hc hstar
    have hcI : c ∈ IG := mem_filter.mpr ⟨mem_univ c, hc⟩
    have her : (IG.erase c).card = 3 := by rw [card_erase_of_mem hcI, hcardG]
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, hIer⟩ := card_eq_three.mp her
    have hu1_er : u₁ ∈ IG.erase c := by rw [hIer]; simp
    have hu2_er : u₂ ∈ IG.erase c := by rw [hIer]; simp
    have hu3_er : u₃ ∈ IG.erase c := by rw [hIer]; simp
    have hc1 : c ≠ u₁ := (mem_erase.mp hu1_er).1.symm
    have hc2 : c ≠ u₂ := (mem_erase.mp hu2_er).1.symm
    have hc3 : c ≠ u₃ := (mem_erase.mp hu3_er).1.symm
    have hIeq : IG = {c, u₁, u₂, u₃} := by rw [← insert_erase hcI, hIer]
    have hu1 : 2 ≤ G.degree u₁ := (mem_filter.mp (mem_of_mem_erase hu1_er)).2
    have hu2 : 2 ≤ G.degree u₂ := (mem_filter.mp (mem_of_mem_erase hu2_er)).2
    have hu3 : 2 ≤ G.degree u₃ := (mem_filter.mp (mem_of_mem_erase hu3_er)).2
    exact star4_invariants G hG (by simp [hc1, hc2, hc3, h12, h13, h23]) hIeq
      (hstar u₁ hu1 hc1.symm) (hstar u₂ hu2 hc2.symm) (hstar u₃ hu3 hc3.symm)
  have star_D3_zero_J : ∀ c, 2 ≤ J.degree c → (∀ z, 2 ≤ J.degree z → z ≠ c → J.Adj c z) →
      ((∑ w : W, xJ w) ^ 2 - ∑ w : W, xJ w ^ 2) - (∑ w : W, xJ w * AJ w) -
        ((∑ z : W, AJ z ^ 2) - ∑ w : W, (xJ w + 1) * xJ w ^ 2) = 0 := by
    intro c hc hstar
    have hcI : c ∈ IJ := mem_filter.mpr ⟨mem_univ c, hc⟩
    have her : (IJ.erase c).card = 3 := by rw [card_erase_of_mem hcI, hcardJ]
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, hIer⟩ := card_eq_three.mp her
    have hu1_er : u₁ ∈ IJ.erase c := by rw [hIer]; simp
    have hu2_er : u₂ ∈ IJ.erase c := by rw [hIer]; simp
    have hu3_er : u₃ ∈ IJ.erase c := by rw [hIer]; simp
    have hc1 : c ≠ u₁ := (mem_erase.mp hu1_er).1.symm
    have hc2 : c ≠ u₂ := (mem_erase.mp hu2_er).1.symm
    have hc3 : c ≠ u₃ := (mem_erase.mp hu3_er).1.symm
    have hIeq : IJ = {c, u₁, u₂, u₃} := by rw [← insert_erase hcI, hIer]
    have hu1 : 2 ≤ J.degree u₁ := (mem_filter.mp (mem_of_mem_erase hu1_er)).2
    have hu2 : 2 ≤ J.degree u₂ := (mem_filter.mp (mem_of_mem_erase hu2_er)).2
    have hu3 : 2 ≤ J.degree u₃ := (mem_filter.mp (mem_of_mem_erase hu3_er)).2
    exact star4_invariants J hJ (by simp [hc1, hc2, hc3, h12, h13, h23]) hIeq
      (hstar u₁ hu1 hc1.symm) (hstar u₂ hu2 hc2.symm) (hstar u₃ hu3 hc3.symm)
  have hD3_eq :
      ((∑ u : V, xG u) ^ 2 - ∑ u : V, xG u ^ 2) - (∑ u : V, xG u * AG u) -
        ((∑ v : V, AG v ^ 2) - ∑ u : V, (xG u + 1) * xG u ^ 2) =
      ((∑ w : W, xJ w) ^ 2 - ∑ w : W, xJ w ^ 2) - (∑ w : W, xJ w * AJ w) -
        ((∑ z : W, AJ z ^ 2) - ∑ w : W, (xJ w + 1) * xJ w ^ 2) := by
    rw [hS, hQ, hD1, hD2]
  rcases four_internal_classify G hG hcard with ⟨c, hc, hstarG⟩ | ⟨v₀, v₁, v₂, v₃, hndV, hIV, h01V, h12V, h23V⟩ <;>
  rcases four_internal_classify J hJ hcardJ with ⟨c', hc', hstarJ⟩ | ⟨w₀, w₁, w₂, w₃, hndW, hIW, h01W, h12W, h23W⟩
  · exact star_internal_recon G J hG hJ heq (by omega) f hf hc hstarG hc' hstarJ
  · exfalso
    have h0 := star_D3_zero_G c hc hstarG
    obtain ⟨hD3W, _, _, _, _⟩ := path4_invariants J hJ hndW hIW h01W h12W h23W
    have hw0 : 1 ≤ xJ w₀ := by
      have : 2 ≤ J.degree w₀ := (mem_filter.mp (by rw [hIW]; simp : w₀ ∈ univ.filter _)).2
      unfold xJ; omega
    have hw3 : 1 ≤ xJ w₃ := by
      have : 2 ≤ J.degree w₃ := (mem_filter.mp (by rw [hIW]; simp : w₃ ∈ univ.filter _)).2
      unfold xJ; omega
    have hpos : 0 < 2 * xJ w₀ * xJ w₃ := by nlinarith only [hw0, hw3]
    linarith only [h0, hD3_eq, hD3W, hpos]
  · exfalso
    have h0 := star_D3_zero_J c' hc' hstarJ
    obtain ⟨hD3V, _, _, _, _⟩ := path4_invariants G hG hndV hIV h01V h12V h23V
    have hv0 : 1 ≤ xG v₀ := by
      have : 2 ≤ G.degree v₀ := (mem_filter.mp (by rw [hIV]; simp : v₀ ∈ univ.filter _)).2
      unfold xG; omega
    have hv3 : 1 ≤ xG v₃ := by
      have : 2 ≤ G.degree v₃ := (mem_filter.mp (by rw [hIV]; simp : v₃ ∈ univ.filter _)).2
      unfold xG; omega
    have hpos : 0 < 2 * xG v₀ * xG v₃ := by nlinarith only [hv0, hv3]
    linarith only [h0, hD3_eq, hD3V, hpos]
  · -- Both `G` and `J` are `P_4` on internal vertices!
    obtain ⟨hD3V, hD2V, hMidV, hPrV, hSV⟩ := path4_invariants G hG hndV hIV h01V h12V h23V
    obtain ⟨hD3W, hD2W, hMidW, hPrW, hSW⟩ := path4_invariants J hJ hndW hIW h01W h12W h23W
    set a := xG v₀; set b := xG v₁; set c := xG v₂; set d := xG v₃
    set a' := xJ w₀; set b' := xJ w₁; set c' := xJ w₂; set d' := xJ w₃
    have ha_pos : 1 ≤ a := by
      have : 2 ≤ G.degree v₀ := (mem_filter.mp (by rw [hIV]; simp : v₀ ∈ univ.filter _)).2
      dsimp only [a, xG]; omega
    have hb_pos : 1 ≤ b := by
      have : 2 ≤ G.degree v₁ := (mem_filter.mp (by rw [hIV]; simp : v₁ ∈ univ.filter _)).2
      dsimp only [b, xG]; omega
    have hc_pos : 1 ≤ c := by
      have : 2 ≤ G.degree v₂ := (mem_filter.mp (by rw [hIV]; simp : v₂ ∈ univ.filter _)).2
      dsimp only [c, xG]; omega
    have hd_pos : 1 ≤ d := by
      have : 2 ≤ G.degree v₃ := (mem_filter.mp (by rw [hIV]; simp : v₃ ∈ univ.filter _)).2
      dsimp only [d, xG]; omega
    have had : a * d = a' * d' := by
      have h1 : 2 * a * d = 2 * a' * d' := by
        rw [← hD3V, ← hD3W]; exact hD3_eq
      linarith only [h1]
    have habcd : a * b * c * d = a' * b' * c' * d' := by
      rw [← hPrV, ← hPrW]; exact hprodI
    have hbc : b * c = b' * c' := by
      have h1 : (a * d) * (b * c) = (a * d) * (b' * c') := by
        calc (a * d) * (b * c) = a * b * c * d := by ring
          _ = a' * b' * c' * d' := habcd
          _ = (a' * d') * (b' * c') := by ring
          _ = (a * d) * (b' * c') := by rw [had]
      have had_pos : 0 < a * d := by nlinarith only [ha_pos, hd_pos]
      exact mul_left_cancel₀ had_pos.ne' h1
    have hmid_eq : 6 * b * c * (a + d) = 6 * b' * c' * (a' + d') := by
      rw [← hMidV, ← hMidW, hS, hQ, hP3, hD1, hE3]
    have had_sum : a + d = a' + d' := by
      have h1 : (6 * (b * c)) * (a + d) = (6 * (b * c)) * (a' + d') := by
        calc (6 * (b * c)) * (a + d) = 6 * b * c * (a + d) := by ring
          _ = 6 * b' * c' * (a' + d') := hmid_eq
          _ = (6 * (b' * c')) * (a' + d') := by ring
          _ = (6 * (b * c)) * (a' + d') := by rw [hbc]
      have hbc_pos : 0 < 6 * (b * c) := by nlinarith only [hb_pos, hc_pos]
      exact mul_left_cancel₀ hbc_pos.ne' h1
    have hS_eq : a + b + c + d = a' + b' + c' + d' := by
      rw [← hSV, ← hSW]; exact hS
    have hbc_sum : b + c = b' + c' := by linarith only [hS_eq, had_sum]
    have hD2_eq : a * c + b * d = a' * c' + b' * d' := by
      have h1 : 2 * (a * c + b * d) = 2 * (a' * c' + b' * d') := by
        rw [← hD2V, ← hD2W]; exact hD2
      linarith only [h1]
    -- Helper to finish once `(a,b,c,d) = (a',b',c',d')` or reversed
    have finish_dir : a = a' → b = b' → c = c' → d = d' → Nonempty (G ≃g J) := by
      intro h0 h1 h2 h3
      exact path4_iso G J hG hJ hndV hIV h01V h12V h23V hndW hIW h01W h12W h23W
        (by dsimp [a, a', xG, xJ] at h0; omega)
        (by dsimp [b, b', xG, xJ] at h1; omega)
        (by dsimp [c, c', xG, xJ] at h2; omega)
        (by dsimp [d, d', xG, xJ] at h3; omega)
    have finish_rev : a = d' → b = c' → c = b' → d = a' → Nonempty (G ≃g J) := by
      intro h0 h1 h2 h3
      have hndWr : [w₃, w₂, w₁, w₀].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndW ⊢
        rcases hndW with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
        exact ⟨⟨Ne.symm h23, Ne.symm h13, Ne.symm h03⟩, ⟨Ne.symm h12, Ne.symm h02⟩,
          Ne.symm h01, ⟨not_false, List.nodup_nil⟩⟩
      have hIWr : (univ.filter fun u : W => 2 ≤ J.degree u) = {w₃, w₂, w₁, w₀} := by
        rw [hIW]; ext u; simp only [mem_insert, mem_singleton]
        exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h],
          fun h => by rcases h with h | h | h | h <;> simp [h]⟩
      exact path4_iso G J hG hJ hndV hIV h01V h12V h23V hndWr hIWr h23W.symm h12W.symm h01W.symm
        (by dsimp [a, d', xG, xJ] at h0; omega)
        (by dsimp [b, c', xG, xJ] at h1; omega)
        (by dsimp [c, b', xG, xJ] at h2; omega)
        (by dsimp [d, a', xG, xJ] at h3; omega)
    have hend_cases : (a = a' ∧ d = d') ∨ (a = d' ∧ d = a') := by
      have hfac : (a - a') * (a - d') = 0 := by
        calc (a - a') * (a - d') = a ^ 2 - (a' + d') * a + a' * d' := by ring
          _ = a ^ 2 - (a + d) * a + a * d := by rw [← had_sum, ← had]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl ⟨by linarith only [h], by linarith only [h, had_sum]⟩
      · exact Or.inr ⟨by linarith only [h], by linarith only [h, had_sum]⟩
    have hmid_cases : (b = b' ∧ c = c') ∨ (b = c' ∧ c = b') := by
      have hfac : (b - b') * (b - c') = 0 := by
        calc (b - b') * (b - c') = b ^ 2 - (b' + c') * b + b' * c' := by ring
          _ = b ^ 2 - (b + c) * b + b * c := by rw [← hbc_sum, ← hbc]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl ⟨by linarith only [h], by linarith only [h, hbc_sum]⟩
      · exact Or.inr ⟨by linarith only [h], by linarith only [h, hbc_sum]⟩
    rcases hend_cases with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩ <;> rcases hmid_cases with ⟨hb1, hc1⟩ | ⟨hb1, hc1⟩
    · exact finish_dir ha1 hb1 hc1 hd1
    · have hfac : (a - d) * (b - c) = 0 := by
        have hsub : a * c + b * d = a * b + c * d := by
          calc a * c + b * d = a' * c' + b' * d' := hD2_eq
            _ = a * b + c * d := by rw [← ha1, ← hd1, ← hb1, ← hc1]
        linarith only [hsub, show (a - d) * (b - c) = (a * b + c * d) - (a * c + b * d) by ring]
      rcases mul_eq_zero.mp hfac with had_eq | hbc_eq
      · exact finish_rev (by linarith only [ha1, hd1, had_eq]) hb1 hc1 (by linarith only [ha1, hd1, had_eq])
      · exact finish_dir ha1 (by linarith only [hb1, hc1, hbc_eq]) (by linarith only [hb1, hc1, hbc_eq]) hd1
    · have hfac : (a - d) * (b - c) = 0 := by
        have hsub : a * c + b * d = d * c + b * a := by
          calc a * c + b * d = a' * c' + b' * d' := hD2_eq
            _ = d * c + b * a := by rw [← ha1, ← hd1, ← hb1, ← hc1]
        linarith only [hsub, show (a - d) * (b - c) = (d * c + b * a) - (a * c + b * d) by ring]
      rcases mul_eq_zero.mp hfac with had_eq | hbc_eq
      · exact finish_dir (by linarith only [ha1, hd1, had_eq]) hb1 hc1 (by linarith only [ha1, hd1, had_eq])
      · exact finish_rev ha1 (by linarith only [hb1, hc1, hbc_eq]) (by linarith only [hb1, hc1, hbc_eq]) hd1
    · exact finish_rev ha1 hb1 hc1 hd1

end FourInternal

/-! ### Section 4: Main reduction hypotheses and theorem -/

/-- Recover the degree multiset of the line graph `L(G)` for trees with at least `4`
internal vertices and matching vertex degree multisets. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj],
    G.IsTree → J.IsTree →
    (∀ k, lineSeq ⟨V, G⟩ k = lineSeq ⟨W, J⟩ k) →
    4 ≤ (Finset.univ.filter fun u : V => 2 ≤ G.degree u).card →
    (∃ f : V ≃ W, ∀ u, G.degree u = J.degree (f u)) →
    ∃ g : G.edgeSet ≃ J.edgeSet, ∀ e, G.lineGraph.degree e = J.lineGraph.degree (g e)

/-- Distinguish non-isomorphic trees with at least `5` internal vertices sharing the same
iterated line-graph orders, vertex degree multiset, and line-graph degree multiset. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj],
    G.IsTree → J.IsTree →
    (∀ k, lineSeq ⟨V, G⟩ k = lineSeq ⟨W, J⟩ k) →
    5 ≤ (Finset.univ.filter fun u : V => 2 ≤ G.degree u).card →
    (∃ f : V ≃ W, ∀ u, G.degree u = J.degree (f u)) →
    (∃ g : G.edgeSet ≃ J.edgeSet, ∀ e, G.lineGraph.degree e = J.lineGraph.degree (g e)) →
    Nonempty (G ≃g J)

theorem main : H1 → H2 → OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2.H2 := by
  intro h1 h2 V W _ _ _ _ G J _ _ hG hJ heq n S Q R hgap hdeg
  obtain ⟨f, hf⟩ := hdeg
  have hge3 : 3 ≤ (Finset.univ.filter fun u : V => 2 ≤ G.degree u).card :=
    gap_pos_imp_three_internal G hG hgap
  by_cases h3 : (Finset.univ.filter fun u : V => 2 ≤ G.degree u).card = 3
  · exact recon_card_three G J hG hJ heq h3 f hf
  · have hge4 : 4 ≤ (Finset.univ.filter fun u : V => 2 ≤ G.degree u).card := by omega
    obtain ⟨g, hg⟩ := h1 V W G J hG hJ heq hge4 ⟨f, hf⟩
    by_cases h4 : (Finset.univ.filter fun u : V => 2 ≤ G.degree u).card = 4
    · exact recon_card_four_of_lineDeg G J hG hJ heq h4 f hf g hg
    · have hge5 : 5 ≤ (Finset.univ.filter fun u : V => 2 ≤ G.degree u).card := by omega
      exact h2 V W G J hG hJ heq hge5 ⟨f, hf⟩ ⟨g, hg⟩

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H2_R1
