import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2

/-!
# Path packing on the union of the three paths

The positive pairwise overlaps make the union of the three path subgraphs
connected. Restrict to that union and transfer any packing certificate
back to the ambient graph, removing all vertices and edges outside
the three paths. If any endpoint has a neighbor outside its own path,
one extra edge gives a certificate with three rows. In the remaining
problems all endpoints are blocked, and we distinguish whether the
three paths share any edge.
-/

namespace OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2_H2_R1

open SimpleGraph

/-- Packing in a path union with no shared edges. -/
def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a b c d e f : V)
    (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f),
    G.Connected →
    (⊤ : G.Subgraph) = (p.toSubgraph ⊔ q.toSubgraph) ⊔ r.toSubgraph →
    p.IsPath → q.IsPath → r.IsPath →
    6 ≤ (p.support.toFinset ∩ q.support.toFinset).card →
    6 ≤ (q.support.toFinset ∩ r.support.toFinset).card →
    6 ≤ (r.support.toFinset ∩ p.support.toFinset).card →
    (¬ ∃ v, v ∈ p.support ∧ v ∈ q.support ∧ v ∈ r.support) →
    (∀ z, G.Adj a z ∨ G.Adj b z → z ∈ p.support) →
    (∀ z, G.Adj c z ∨ G.Adj d z → z ∈ q.support) →
    (∀ z, G.Adj e z ∨ G.Adj f z → z ∈ r.support) →
    (p.edges ++ q.edges ++ r.edges).Nodup →
    ∃ (k : ℕ) (rows : List (List (Sym2 V))) (extra : List (Sym2 V)),
      extra ≠ [] ∧ rows.length = 3 * k ∧
      (∀ row ∈ rows, ∃ u v, ∃ s : G.Walk u v, s.IsPath ∧ s.edges = row) ∧
      ((List.replicate k (p.edges ++ q.edges ++ r.edges)).flatten ++ extra).Perm rows.flatten

/-- Packing in a path union with an edge shared by two paths. -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a b c d e f : V)
    (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f),
    G.Connected →
    (⊤ : G.Subgraph) = (p.toSubgraph ⊔ q.toSubgraph) ⊔ r.toSubgraph →
    p.IsPath → q.IsPath → r.IsPath →
    6 ≤ (p.support.toFinset ∩ q.support.toFinset).card →
    6 ≤ (q.support.toFinset ∩ r.support.toFinset).card →
    6 ≤ (r.support.toFinset ∩ p.support.toFinset).card →
    (¬ ∃ v, v ∈ p.support ∧ v ∈ q.support ∧ v ∈ r.support) →
    (∀ z, G.Adj a z ∨ G.Adj b z → z ∈ p.support) →
    (∀ z, G.Adj c z ∨ G.Adj d z → z ∈ q.support) →
    (∀ z, G.Adj e z ∨ G.Adj f z → z ∈ r.support) →
    ¬ (p.edges ++ q.edges ++ r.edges).Nodup →
    ∃ (k : ℕ) (rows : List (List (Sym2 V))) (extra : List (Sym2 V)),
      extra ≠ [] ∧ rows.length = 3 * k ∧
      (∀ row ∈ rows, ∃ u v, ∃ s : G.Walk u v, s.IsPath ∧ s.edges = row) ∧
      ((List.replicate k (p.edges ++ q.edges ++ r.edges)).flatten ++ extra).Perm rows.flatten

section

private theorem lift_path {V : Type} {G : SimpleGraph V} {K : G.Subgraph} {a b : V}
    (w : G.Walk a b) (h : w.toSubgraph ≤ K) :
    ∃ u v, ∃ w' : K.coe.Walk u v, ∃ hu : K.hom u = a, ∃ hv : K.hom v = b,
      (w'.map K.hom).copy hu hv = w := by
  refine ⟨_, _, w.mapToSubgraph.map (Subgraph.inclusion h), rfl, rfl, ?_⟩
  change ((w.mapToSubgraph.map (Subgraph.inclusion h)).map K.hom) = w
  rw [Walk.map_map]
  exact w.map_mapToSubgraph_hom

private theorem subgraph_copy {V : Type} {G : SimpleGraph V} {a b c d : V}
    (w : G.Walk a b) (ha : a = c) (hb : b = d) :
    (w.copy ha hb).toSubgraph = w.toSubgraph := by subst c; subst d; rfl

private theorem common_verts {V : Type} {G : SimpleGraph V} {a b c d : V}
    (p : G.Walk a b) (q : G.Walk c d)
    (h : by classical exact 6 ≤ (p.support.toFinset ∩ q.support.toFinset).card) :
    (p.toSubgraph ⊓ q.toSubgraph).verts.Nonempty := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < _ from lt_of_lt_of_le (by decide : 0 < 6) h)
  obtain ⟨hp, hq⟩ := Finset.mem_inter.mp hv
  exact ⟨v, (p.mem_verts_toSubgraph).mpr (List.mem_toFinset.mp hp),
    (q.mem_verts_toSubgraph).mpr (List.mem_toFinset.mp hq)⟩

private theorem overlap_map {U V : Type} [DecidableEq U] [DecidableEq V]
    (i : U → V) (hi : Function.Injective i) (p q : List U) :
    ((p.map i).toFinset ∩ (q.map i).toFinset).card = (p.toFinset ∩ q.toFinset).card := by
  have map_list (t : List U) : (t.map i).toFinset = t.toFinset.image i := by ext; simp
  rw [map_list, map_list, ← Finset.image_inter _ _ hi, Finset.card_image_of_injective _ hi]

private theorem path_union_top {V : Type} {G : SimpleGraph V} {K : G.Subgraph}
    {a b c d e f : K.verts} (p : K.coe.Walk a b) (q : K.coe.Walk c d) (r : K.coe.Walk e f)
    (h : ((p.map K.hom).toSubgraph ⊔ (q.map K.hom).toSubgraph) ⊔ (r.map K.hom).toSubgraph = K) :
    (⊤ : K.coe.Subgraph) = (p.toSubgraph ⊔ q.toSubgraph) ⊔ r.toSubgraph := by
  have hm : (((p.toSubgraph ⊔ q.toSubgraph) ⊔ r.toSubgraph).map K.hom) = K := by
    simpa only [Subgraph.map_sup, Walk.toSubgraph_map] using h
  have hmaps := hm.trans (Subgraph.map_hom_top K).symm
  have hi : Function.Injective K.hom := Subgraph.hom_injective
  apply Subgraph.ext
  · ext x
    have hx := Set.ext_iff.mp (congrArg Subgraph.verts hmaps) (K.hom x)
    simpa [Subgraph.map_verts, Set.mem_image, hi.eq_iff] using hx.symm
  · funext x y
    apply propext
    have hxy := congrFun (congrFun (congrArg Subgraph.Adj hmaps) (K.hom x)) (K.hom y)
    simpa [Subgraph.map_adj, Relation.Map, hi.eq_iff] using hxy.symm

private theorem extend_path {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (blocked : ¬ ∀ z, G.Adj a z ∨ G.Adj b z → z ∈ p.support) :
    ∃ u v, ∃ w : G.Walk u v, ∃ x : Sym2 V,
      w.IsPath ∧ (p.edges ++ [x]).Perm w.edges := by
  classical
  push Not at blocked
  obtain ⟨z, ha | hb, hz⟩ := blocked
  · refine ⟨z, b, p.cons ha.symm, s(z, a), ?_, ?_⟩
    · exact (Walk.cons_isPath_iff ..).mpr ⟨hp, hz⟩
    · rw [Walk.edges_cons]
      exact List.perm_append_comm
  · refine ⟨a, z, p.concat hb, s(b, z), hp.concat hz hb, ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append]

private theorem insert_extra {α : Type} (left middle right new : List α) (x : α)
    (h : (middle ++ [x]).Perm new) :
    (left ++ middle ++ right ++ [x]).Perm (left ++ new ++ right) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm : (right ++ [x]).Perm ([x] ++ right)).append_left middle).trans
      (by simpa only [List.append_assoc] using h.append_right right)).append_left left

private theorem three_rows {V : Type} {G : SimpleGraph V} {a b c d e f : V}
    (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath) :
    ∀ row ∈ [p.edges, q.edges, r.edges], ∃ u v, ∃ w : G.Walk u v, w.IsPath ∧ w.edges = row := by
  intro row h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨a, b, p, hp, rfl⟩
  · exact ⟨c, d, q, hq, rfl⟩
  · exact ⟨e, f, r, hr, rfl⟩

theorem main : H1 → H2 → OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2.H2 := by
  classical
  intro disjoint shared V _ G _ a b c d e f p q r hp hq hr overlaps no_common
  change (6 ≤ (p.support.toFinset ∩ q.support.toFinset).card ∧
    6 ≤ (q.support.toFinset ∩ r.support.toFinset).card ∧
    6 ≤ (r.support.toFinset ∩ p.support.toFinset).card) at overlaps
  change ¬ ∃ v, v ∈ p.support ∧ v ∈ q.support ∧ v ∈ r.support at no_common
  let K := (p.toSubgraph ⊔ q.toSubgraph) ⊔ r.toSubgraph
  obtain ⟨a', b', p', pa, pb, ph⟩ := lift_path p (show p.toSubgraph ≤ K from le_sup_left.trans le_sup_left)
  obtain ⟨c', d', q', qc, qd, qh⟩ := lift_path q (show q.toSubgraph ≤ K from le_sup_right.trans le_sup_left)
  obtain ⟨e', f', r', re, rf, rh⟩ := lift_path r (show r.toSubgraph ≤ K from le_sup_right)
  have ps : p'.support.map K.hom = p.support := by
    rw [← Walk.support_map, ← ph, Walk.support_copy]
  have qs : q'.support.map K.hom = q.support := by
    rw [← Walk.support_map, ← qh, Walk.support_copy]
  have rs : r'.support.map K.hom = r.support := by
    rw [← Walk.support_map, ← rh, Walk.support_copy]
  have ppath : p'.IsPath := Walk.IsPath.of_map (f := K.hom) (by simpa only [← ph, Walk.isPath_copy] using hp)
  have qpath : q'.IsPath := Walk.IsPath.of_map (f := K.hom) (by simpa only [← qh, Walk.isPath_copy] using hq)
  have rpath : r'.IsPath := Walk.IsPath.of_map (f := K.hom) (by simpa only [← rh, Walk.isPath_copy] using hr)
  have htop := path_union_top p' q' r' (by simp only [← ph, ← qh, ← rh, subgraph_copy, K])
  have pq_conn := Subgraph.connected_sup p.toSubgraph_connected.preconnected
    q.toSubgraph_connected.preconnected (common_verts p q overlaps.1)
  have k_conn : K.coe.Connected := Subgraph.connected_iff'.mp
    (Subgraph.connected_sup pq_conn.preconnected r.toSubgraph_connected.preconnected (by
      obtain ⟨v, hqv, hrv⟩ := common_verts q r overlaps.2.1
      exact ⟨v, Or.inr hqv, hrv⟩))
  let _ : DecidableEq K.verts := Classical.decEq _
  have o1 : 6 ≤ (p'.support.toFinset ∩ q'.support.toFinset).card := by
    rw [← overlap_map K.hom Subgraph.hom_injective p'.support q'.support, ps, qs]
    exact overlaps.1
  have o2 : 6 ≤ (q'.support.toFinset ∩ r'.support.toFinset).card := by
    rw [← overlap_map K.hom Subgraph.hom_injective q'.support r'.support, qs, rs]
    exact overlaps.2.1
  have o3 : 6 ≤ (r'.support.toFinset ∩ p'.support.toFinset).card := by
    rw [← overlap_map K.hom Subgraph.hom_injective r'.support p'.support, rs, ps]
    exact overlaps.2.2
  have no : ¬ ∃ v, v ∈ p'.support ∧ v ∈ q'.support ∧ v ∈ r'.support := by
    rintro ⟨v, vp, vq, vr⟩
    exact no_common ⟨K.hom v, ps ▸ List.mem_map_of_mem vp, qs ▸ List.mem_map_of_mem vq,
      rs ▸ List.mem_map_of_mem vr⟩
  have cert : ∃ (k : ℕ) (rows : List (List (Sym2 K.verts))) (extra : List (Sym2 K.verts)),
      extra ≠ [] ∧ rows.length = 3 * k ∧
      (∀ row ∈ rows, ∃ u v, ∃ s : K.coe.Walk u v, s.IsPath ∧ s.edges = row) ∧
      ((List.replicate k (p'.edges ++ q'.edges ++ r'.edges)).flatten ++ extra).Perm rows.flatten := by
    by_cases bp : ∀ z, K.coe.Adj a' z ∨ K.coe.Adj b' z → z ∈ p'.support
    swap
    · obtain ⟨_, _, w, x, hw, hx⟩ := extend_path p' ppath bp
      refine ⟨1, [w.edges, q'.edges, r'.edges], [x], by simp, by simp,
        three_rows w q' r' hw qpath rpath, ?_⟩
      simpa [List.append_assoc] using insert_extra [] p'.edges (q'.edges ++ r'.edges) w.edges x hx
    by_cases bq : ∀ z, K.coe.Adj c' z ∨ K.coe.Adj d' z → z ∈ q'.support
    swap
    · obtain ⟨_, _, w, x, hw, hx⟩ := extend_path q' qpath bq
      refine ⟨1, [p'.edges, w.edges, r'.edges], [x], by simp, by simp,
        three_rows p' w r' ppath hw rpath, ?_⟩
      simpa [List.append_assoc] using insert_extra p'.edges q'.edges r'.edges w.edges x hx
    by_cases br : ∀ z, K.coe.Adj e' z ∨ K.coe.Adj f' z → z ∈ r'.support
    swap
    · obtain ⟨_, _, w, x, hw, hx⟩ := extend_path r' rpath br
      refine ⟨1, [p'.edges, q'.edges, w.edges], [x], by simp, by simp,
        three_rows p' q' w ppath qpath hw, ?_⟩
      simpa [List.append_assoc] using insert_extra (p'.edges ++ q'.edges) r'.edges [] w.edges x hx
    by_cases hn : (p'.edges ++ q'.edges ++ r'.edges).Nodup
    · exact disjoint K.verts K.coe a' b' c' d' e' f' p' q' r' k_conn htop ppath qpath rpath o1 o2 o3 no bp bq br hn
    · exact shared K.verts K.coe a' b' c' d' e' f' p' q' r' k_conn htop ppath qpath rpath o1 o2 o3 no bp bq br hn
  obtain ⟨k, rows, extra, hne, hlen, hrows, hperm⟩ := cert
  let i : Sym2 K.verts → Sym2 V := Sym2.map K.hom
  have pe : p'.edges.map i = p.edges := by rw [← Walk.edges_map, ← ph, Walk.edges_copy]
  have qe : q'.edges.map i = q.edges := by rw [← Walk.edges_map, ← qh, Walk.edges_copy]
  have re' : r'.edges.map i = r.edges := by rw [← Walk.edges_map, ← rh, Walk.edges_copy]
  refine ⟨k, rows.map (List.map i), extra.map i, ?_, by simpa using hlen, ?_, ?_⟩
  · simpa using hne
  · intro row hrow
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨u, v, w, hw, rfl⟩ := hrows original ho
    exact ⟨u.val, v.val, w.map K.hom, hw.map Subtype.val_injective, Walk.edges_map ..⟩
  · simpa only [List.map_append, List.map_flatten, List.map_replicate, List.map_map,
      Function.comp_apply, pe, qe, re'] using hperm.map i

end

end OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2_H2_R1
