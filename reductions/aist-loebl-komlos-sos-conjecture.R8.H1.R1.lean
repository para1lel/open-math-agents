import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R8
import Mathlib.Combinatorics.SimpleGraph.Diam

-- Reduction aist-loebl-komlos-sos-conjecture.R8.H1.R1 of step aist-loebl-komlos-sos-conjecture.R8.H1
-- Credit: @para1lel

/-!
Diameter <= 5 Discharge, Connected-Component Reduction, Spanning-Tree Bipartition Discharge,
k-Core Emptiness, and Diameter Split for the Even-k Loebl-Komlos-Sos Conjecture

Proves unconditionally:
1. Full Piguet-Stein (2008) Diameter-<=5 Theorem (`embed_of_diam_le_five`, adapting the merged
   proof `proofs/aist-loebl-komlos-sos-conjecture.R1.H3.R1.H1.lean` by @longvvy): every nonempty
   graph `G` with `n <= 2 * |S(G)|` contains every tree `T` with `k` edges and `T.diam <= 5`,
   discharging all `k <= 5` and all diameter-<=5 trees and forcing `6 <= T.diam` and `6 <= k`.
2. Connected-Component Pigeonhole Reduction (`exists_connected_lks_component`): decomposes any
   sparse graph `G` into connected components and extracts a connected component `G_C` on `Fin m`
   with `k + 1 <= m` and `m <= 2 * |S(G_C)|`.
3. Complete Spanning-Tree Discharge (`embed_spanning_tree`): via 2-coloring (distance-parity
   bipartition) of `T` into the universal high-degree set `S(G_C)`, unconditionally solves
   `m = k + 1`, forcing `k + 2 <= m`.
4. Unconditional k-Core Emptiness / (k-1)-Degeneracy (`embed_of_minDegree_ge_k`): via leaf
   extraction (`exists_leaf_of_two_le_card`) and greedy leaf-peeling induction, embeds any `k`-edge
   tree into any nonempty induced subgraph of minimum degree `>= k`, proving every counterexample
   has no nonempty `k`-core.
5. Unconditional Non-Independence of `S` (`exists_edge_in_large`): double-counting `e(S, S^c)`
   produces an edge `{u, v}` with both endpoints in `S`.

Splits the remaining connected, (k-1)-degenerate, Even-k, diameter->=6 instances orthogonally into:
* `H1`: Connected dense regime (`6 <= k`, `Even k`, `k + 2 <= n <= 2 * k`, `6 <= T.diam`).
* `H2`: Connected sparse regime at the exact diameter-6 frontier (`6 <= k`, `Even k`, `2 * k < n`,
  `T.diam = 6`).
* `H3`: Connected sparse regime for large-diameter trees (`8 <= k`, `Even k`, `2 * k < n`,
  `7 <= T.diam`, where `Even k` and `7 <= T.diam <= k` unconditionally force `8 <= k`).
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R8_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/aist-loebl-komlos-sos-conjecture.R1.H3.R1.H1.lean (credit @longvvy)
namespace DiameterFive

open SimpleGraph Finset

section Host

variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def into (s : Finset (Fin n)) (x : Fin n) : ℕ := (s.filter (G.Adj x)).card

private lemma transpose (s t : Finset (Fin n)) :
    ∑ x ∈ s, into G t x = ∑ y ∈ t, into G s y := by
  simp only [into, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    by_cases h : G.Adj x y
    · simp [h, h.symm]
    · simp [h, mt Adj.symm h]

private lemma splitDegree (s : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] (x : Fin n) :
    into G (s.filter P) x + into G (s.filter fun y => ¬ P y) x = into G s x := by
  unfold into
  rw [filter_comm P, filter_comm (fun y => ¬ P y)]
  exact card_filter_add_card_filter_not ..

private lemma into_univ (x : Fin n) : into G univ x = G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  exact congrArg Finset.card (by ext; simp)

private lemma into_mono {s t : Finset (Fin n)} (h : s ⊆ t) (x : Fin n) :
    into G s x ≤ into G t x := card_le_card (filter_subset_filter _ h)

private lemma into_pos {s : Finset (Fin n)} {x : Fin n} (h : 0 < into G s x) :
    ∃ y ∈ s, G.Adj x y := by
  obtain ⟨y, hy⟩ := card_pos.mp h
  exact ⟨y, mem_filter.mp hy⟩

/- Either both ends are large, with a quarter and a half of k large
neighbors respectively, or the first end can also use small neighbors
that themselves have at least half of k large neighbors. -/
set_option maxHeartbeats 800000 in
private lemma hostEdge (hk : 0 < k) (hn : 0 < n) (L : Finset (Fin n))
    (hsize : n ≤ 2 * L.card) (hl : ∀ x, x ∈ L ↔ k ≤ G.degree x) :
    (∃ u ∈ L, ∃ v ∈ L, G.Adj u v ∧ k ≤ 4 * into G L u ∧ k ≤ 2 * into G L v) ∨
    (∃ (R : Finset (Fin n)), L ⊆ R ∧ (∀ x ∈ R, x ∉ L → k ≤ 2 * into G L x) ∧
      ∃ u ∈ L, ∃ v ∈ R, v ∉ L ∧ G.Adj u v ∧ k ≤ 2 * into G R u) := by
  classical
  by_contra h
  obtain ⟨h₁, h₂⟩ := not_or.mp h
  let S := univ.filter fun x : Fin n => x ∉ L
  let P := fun x => k ≤ 2 * into G L x
  let B := L.filter P
  let C := S.filter P
  let D := S.filter fun x => ¬ P x
  let R := L ∪ C
  have rprop : ∀ x ∈ R, x ∉ L → k ≤ 2 * into G L x := by
    intro x hx hx'
    exact (mem_filter.mp ((mem_union.mp hx).resolve_left hx')).2
  have split (x : Fin n) : into G L x + into G C x + into G D x = G.degree x := by
    rw [add_assoc, show into G C x + into G D x = into G S x from splitDegree G S P x]
    have e := splitDegree G univ (fun y => y ∈ L) x
    rw [show univ.filter (fun y => y ∈ L) = L by ext; simp, into_univ] at e
    exact e
  have plus (x : Fin n) : into G R x = into G L x + into G C x := by
    have hd : Disjoint L C := disjoint_left.mpr fun y hy hc =>
      (mem_filter.mp (mem_filter.mp hc).1).2 hy
    unfold into R
    rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..))]
  have bounds (x : Fin n) (hx : x ∈ L) :
      (0 < into G B x → 4 * into G L x < k) ∧
      (0 < into G C x → 2 * (into G L x + into G C x) < k) := by
    constructor
    · intro hp
      obtain ⟨y, hy, xy⟩ := into_pos G hp
      obtain ⟨yl, yp⟩ := mem_filter.mp hy
      exact lt_of_not_ge fun he => h₁ ⟨x, hx, y, yl, xy, he, yp⟩
    · intro hp
      obtain ⟨y, hy, xy⟩ := into_pos G hp
      rw [← plus]
      exact lt_of_not_ge fun he => h₂ ⟨R, subset_union_left, rprop, x, hx, y,
        mem_union_right _ hy, (mem_filter.mp (mem_filter.mp hy).1).2, xy, he⟩
  -- A vertex outside B sends strictly more than k plus its B-degree
  -- to the small class, counting edges to D twice and edges to C once.
  have localBound (x : Fin n) (hx : x ∈ L) :
      k + into G B x ≤ 2 * into G D x + into G C x + (if P x then into G L x else 0) ∧
      (¬ P x → k + into G B x < 2 * into G D x + into G C x) := by
    have hd := (hl x).mp hx
    have hs := split x
    obtain ⟨hb, hc⟩ := bounds x hx
    have hm : into G B x ≤ into G L x := into_mono G (filter_subset ..) x
    by_cases hp : P x
    · rw [if_pos hp]
      refine ⟨?_, fun hnp => False.elim (hnp hp)⟩
      unfold P at hp
      omega
    · rw [if_neg hp]
      unfold P at hp
      constructor <;> omega
  have witness : ∃ x ∈ L, ¬ P x := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < L.card by omega)
    by_cases hp : P x
    · have he : 0 < into G L x := by unfold P at hp; omega
      obtain ⟨y, hy, xy⟩ := into_pos G he
      refine ⟨y, hy, fun hyp => h₁ ⟨y, hy, x, hx, xy.symm, ?_, hp⟩⟩
      unfold P at hyp
      omega
    · exact ⟨x, hx, hp⟩
  have strict :
      ∑ x ∈ L, (k + into G B x) <
      ∑ x ∈ L, (2 * into G D x + into G C x + if P x then into G L x else 0) := by
    refine sum_lt_sum (fun x hx => (localBound x hx).1) ?_
    obtain ⟨x, hx, hp⟩ := witness
    exact ⟨x, hx, by rw [if_neg hp, add_zero]; exact (localBound x hx).2 hp⟩
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← sum_filter, transpose G L B, transpose G L D, transpose G L C] at strict
  change L.card * k + ∑ x ∈ B, into G L x <
    2 * (∑ x ∈ D, into G L x) + (∑ x ∈ C, into G L x) + ∑ x ∈ B, into G L x at strict
  have dBound : 2 * (∑ x ∈ D, into G L x) ≤ D.card * k := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => le_of_not_ge (show ¬ k ≤ 2 * into G L x from (mem_filter.mp hx).2)
  have cBound : (∑ x ∈ C, into G L x) ≤ C.card * k := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have low : ¬ k ≤ G.degree x := mt (hl x).mpr (mem_filter.mp (mem_filter.mp hx).1).2
    have := split x
    omega
  have cs : C.card + D.card = S.card := card_filter_add_card_filter_not ..
  have ls : L.card + S.card = n := by
    have he : (univ.filter (fun x => x ∈ L)).card + S.card = (univ : Finset (Fin n)).card :=
      card_filter_add_card_filter_not ..
    rw [show univ.filter (fun x => x ∈ L) = L by ext; simp, card_univ, Fintype.card_fin] at he
    exact he
  have total := Nat.mul_le_mul_right k (show C.card + D.card ≤ L.card by omega)
  rw [add_mul] at total
  omega

end Host

section Tree

variable {α : Type} {T : SimpleGraph α}

private lemma descend (ht : T.IsTree) {x a : α} (h : 0 < T.dist x a) :
    ∃ y, T.Adj x y ∧ T.dist x a = T.dist y a + 1 := by
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist x a
  cases p with
  | nil => simp at h
  | @cons _ y _ e q =>
    have le := dist_le q
    have tr := ht.connected.dist_triangle (u := x) (v := y) (w := a)
    rw [dist_eq_one_iff_adj.mpr e] at tr
    rw [Walk.length_cons] at hp
    exact ⟨y, e, by omega⟩

private lemma uniqueStep (ht : T.IsTree) {a x y z : α} (e : T.Adj x y) (f : T.Adj x z)
    (hy : T.dist x a = T.dist y a + 1) (hz : T.dist x a = T.dist z a + 1) : y = z := by
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist y a
  obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist z a
  have h₁ := (p.cons e).isPath_of_length_eq_dist (by rw [Walk.length_cons, hp, hy])
  have h₂ := (q.cons f).isPath_of_length_eq_dist (by rw [Walk.length_cons, hq, hz])
  have eq := (ht.existsUnique_path x a).unique h₁ h₂
  simpa only [Walk.snd_cons] using congrArg Walk.snd eq

private lemma step (ht : T.IsTree) (r : α) {x y : α} (h : T.Adj x y) :
    T.dist x r = T.dist y r + 1 ∨ T.dist y r = T.dist x r + 1 := by
  rw [dist_comm (u := x), dist_comm (u := y) (v := r)]
  exact ht.dist_eq_dist_add_one_of_adj r h

/-- Opposite sides of an edge. The path to y must move away from x at each step. -/
private lemma across (ht : T.IsTree) {a b x y : α} (ab : T.Adj a b)
    (hx : T.dist b x = T.dist a x + 1) (hy : T.dist a y = T.dist b y + 1) :
    T.dist y x = T.dist a x + T.dist a y := by
  by_cases h : T.dist b y = 0
  · have e := ht.connected.dist_eq_zero_iff.mp h
    subst y
    omega
  obtain ⟨c, bc, hc⟩ := descend ht (Nat.pos_of_ne_zero h)
  have cx : T.dist c x = T.dist b x + 1 := by
    refine (step ht x bc).resolve_left fun bad => ?_
    have eq := uniqueStep ht ab.symm bc hx bad
    subst c
    omega
  have ih := across ht bc cx hc
  omega
termination_by T.dist a y
decreasing_by omega

private lemma central [Fintype α] [Nontrivial α] (ht : T.IsTree) (hd : T.diam ≤ 5) :
    ∃ a b, T.Adj a b ∧ ∀ x, T.dist x a ≤ 2 ∨ T.dist x b ≤ 2 := by
  classical
  have bound (x y : α) : T.dist x y ≤ 5 :=
    (T.dist_le_diam (T.connected_iff_ediam_ne_top.mp ht.connected)).trans hd
  have ex : ∃ r : ℕ, ∃ a, ∀ x, T.dist a x ≤ r :=
    ⟨5, Classical.arbitrary α, fun _ => bound _ _⟩
  let r := Nat.find ex
  obtain ⟨a, ha⟩ := Nat.find_spec ex
  change ∀ x, T.dist a x ≤ r at ha
  have minimal (c : α) (d : ℕ) (h : ∀ x, T.dist c x ≤ d) : r ≤ d :=
    Nat.find_min' ex ⟨c, h⟩
  obtain ⟨z, hz⟩ := exists_ne a
  have rp : 0 < r := (ht.connected.pos_dist_of_ne hz.symm).trans_le (ha z)
  have far : ∃ y, T.dist a y = r := by
    by_contra! h
    have hh := minimal a (r - 1) fun x => by have := h x; have := ha x; omega
    omega
  obtain ⟨y, hy⟩ := far
  obtain ⟨b, ab, by'⟩ := descend ht (show 0 < T.dist a y by omega)
  have side (x : α) (hx : T.dist b x = T.dist a x + 1) : T.dist a x + r ≤ 5 := by
    have := across ht ab hx by'
    have := bound y x
    omega
  have small : r ≤ 3 := by
    by_contra! bad
    have hh := minimal b (r - 1) fun x => by
      have := ha x
      rcases step ht x ab with h | h
      · omega
      · have := side x h
        omega
    omega
  refine ⟨a, b, ab, fun x => ?_⟩
  rw [dist_comm (u := x), dist_comm (u := x) (v := b)]
  have := ha x
  rcases step ht x ab with h | h
  · omega
  · have := side x h
    omega

/- Orient every noncentral edge towards the central pair. Both distances
decrease along such an edge, so exchanging the two roots keeps the same map. -/
private structure Axis (T : SimpleGraph α) where
  a : α
  b : α
  p : α → α
  ab : T.Adj a b
  pa : p a = b
  pb : p b = a
  radius : ∀ x, T.dist x a ≤ 2 ∨ T.dist x b ≤ 2
  down : ∀ x, x ≠ a → x ≠ b →
    T.Adj x (p x) ∧ T.dist x a = T.dist (p x) a + 1 ∧ T.dist x b = T.dist (p x) b + 1

private lemma makeAxis (ht : T.IsTree) {a b : α} (ab : T.Adj a b)
    (rad : ∀ x, T.dist x a ≤ 2 ∨ T.dist x b ≤ 2) : Nonempty (Axis T) := by
  classical
  have toward {u v x : α} (uv : T.Adj u v) (xu : x ≠ u)
      (h : T.dist x v = T.dist x u + 1) :
      ∃ y, T.Adj x y ∧ T.dist x u = T.dist y u + 1 ∧ T.dist x v = T.dist y v + 1 := by
    obtain ⟨y, xy, hy⟩ := descend ht (ht.connected.pos_dist_of_ne xu)
    have := ht.dist_eq_dist_add_one_of_adj y uv
    have := step ht v xy
    exact ⟨y, xy, hy, by omega⟩
  have ex (x : α) : ∃ y, (x = a → y = b) ∧ (x = b → y = a) ∧
      (x ≠ a → x ≠ b → T.Adj x y ∧ T.dist x a = T.dist y a + 1 ∧
        T.dist x b = T.dist y b + 1) := by
    by_cases ha : x = a
    · subst x
      exact ⟨b, by simp [ab.ne]⟩
    by_cases hb : x = b
    · subst x
      exact ⟨a, by simp [ha]⟩
    rcases ht.dist_eq_dist_add_one_of_adj x ab with h | h
    · obtain ⟨y, e, h₁, h₂⟩ := toward ab.symm hb h
      exact ⟨y, by simp [ha, hb, e, h₁, h₂]⟩
    · obtain ⟨y, e, h₁, h₂⟩ := toward ab ha h
      exact ⟨y, by simp [ha, hb, e, h₁, h₂]⟩
  choose p hp using ex
  exact ⟨a, b, p, ab, (hp a).1 rfl, (hp b).2.1 rfl, rad, fun x => (hp x).2.2⟩

namespace Axis

variable (F : Axis T)

private def flip : Axis T where
  a := F.b
  b := F.a
  p := F.p
  ab := F.ab.symm
  pa := F.pb
  pb := F.pa
  radius x := (F.radius x).symm
  down x hx hy := ⟨(F.down x hy hx).1, (F.down x hy hx).2.symm⟩

private lemma edge (ht : T.IsTree) {x y : α} (xy : T.Adj x y) : F.p x = y ∨ F.p y = x := by
  have toward (z : α) (hz : z ≠ F.a) :
      T.Adj z (F.p z) ∧ T.dist z F.a = T.dist (F.p z) F.a + 1 := by
    by_cases hb : z = F.b
    · rw [hb, F.pb, dist_self, dist_eq_one_iff_adj.mpr F.ab.symm]
      exact ⟨F.ab.symm, rfl⟩
    exact ⟨(F.down z hz hb).1, (F.down z hz hb).2.1⟩
  rcases step ht F.a xy with h | h
  · obtain ⟨e, he⟩ := toward x (fun hx => by rw [hx, dist_self] at h; omega)
    exact .inl (uniqueStep ht e xy he h)
  · obtain ⟨e, he⟩ := toward y (fun hy => by rw [hy, dist_self] at h; omega)
    exact .inr (uniqueStep ht e xy.symm he h)

variable [Fintype α]

private noncomputable def layer (i : ℕ) : Finset α := univ.filter fun x => T.dist x F.a = i ∧ T.dist x F.b = i + 1

private lemma mem {i : ℕ} {x : α} : x ∈ F.layer i ↔ T.dist x F.a = i ∧ T.dist x F.b = i + 1 := by
  simp [layer]

private lemma outside {i : ℕ} {x : α} (hi : 0 < i) (hx : x ∈ F.layer i) : x ≠ F.a ∧ x ≠ F.b := by
  obtain ⟨ha, hb⟩ := F.mem.mp hx
  constructor
  · intro h
    rw [h, dist_self] at ha
    omega
  · intro h
    rw [h, dist_self] at hb
    omega

private lemma separate {i j : ℕ} {x : α} (hx : x ∈ F.layer i) (hy : x ∈ F.flip.layer j) : False := by
  obtain ⟨ha, hb⟩ := F.mem.mp hx
  obtain ⟨hc, hd⟩ := F.flip.mem.mp hy
  simp only [flip] at hc hd
  omega

private lemma different {x : α} (hx : x ∈ F.layer 1) (hy : x ∈ F.layer 2) : False :=
  absurd ((F.mem.mp hx).1.symm.trans (F.mem.mp hy).1) (by decide)

private lemma parent₁ (ht : T.IsTree) {x : α} (hx : x ∈ F.layer 1) : F.p x = F.a := by
  obtain ⟨ha, hb⟩ := F.outside (by decide) hx
  have h := (F.down x ha hb).2.1
  have := (F.mem.mp hx).1
  exact ht.connected.dist_eq_zero_iff.mp (by omega)

private lemma parent₂ {x : α} (hx : x ∈ F.layer 2) : F.p x ∈ F.layer 1 := by
  obtain ⟨ha, hb⟩ := F.outside (by decide) hx
  obtain ⟨_, h₁, h₂⟩ := F.down x ha hb
  obtain ⟨h₃, h₄⟩ := F.mem.mp hx
  exact F.mem.mpr ⟨by omega, by omega⟩

variable [DecidableEq α]

private noncomputable def hubs : Finset α := (F.layer 2).image F.p

private lemma inner : F.hubs ⊆ F.layer 1 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact F.parent₂ hy

private lemma hub_le : F.hubs.card ≤ (F.layer 2).card := card_image_le

omit [DecidableEq α] in
private lemma locate (ht : T.IsTree) (x : α) (ha : x ≠ F.a) (hb : x ≠ F.b) :
    x ∈ F.layer 1 ∨ x ∈ F.layer 2 ∨ x ∈ F.flip.layer 1 ∨ x ∈ F.flip.layer 2 := by
  have := ht.connected.pos_dist_of_ne ha
  have := ht.connected.pos_dist_of_ne hb
  have := ht.dist_eq_dist_add_one_of_adj x F.ab
  have := F.radius x
  simp only [mem, flip]
  omega

private lemma budget {k : ℕ} (hcard : Fintype.card α = k + 1) :
    (F.layer 1).card + (F.layer 2).card + ((F.flip.layer 1).card + (F.flip.layer 2).card) < k := by
  let side (E : Axis T) := E.layer 1 ∪ E.layer 2
  have size (E : Axis T) : (E.layer 1).card + (E.layer 2).card = (side E).card :=
    (card_union_of_disjoint (disjoint_left.mpr fun _ => E.different)).symm
  have sep : Disjoint (side F) (side F.flip) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with g | g <;>
      exact F.separate h g
  have out (E : Axis T) (x : α) (hx : x ∈ side E) : x ≠ E.a ∧ x ≠ E.b := by
    rcases mem_union.mp hx with h | h <;> exact E.outside (by decide) h
  have sub : side F ∪ side F.flip ⊆ univ \ {F.a, F.b} := by
    intro x hx
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and]
    rcases mem_union.mp hx with h | h
    · exact out F x h
    · exact (out F.flip x h).symm
  have le := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _), card_pair F.ab.ne, card_univ, hcard] at le
  rw [size, size, ← card_union_of_disjoint sep]
  have lower : 2 ≤ k + 1 := by
    have h := card_le_univ ({F.a, F.b} : Finset α)
    rwa [card_pair F.ab.ne, hcard] at h
  omega

end Axis

end Tree

section Placement

variable {α : Type} [DecidableEq α] {n k : ℕ} {G : SimpleGraph (Fin n)}
  [DecidableRel G.Adj] {p : α → α} {s : Finset α} {f : α → Fin n}

/-- The occupied domain is closed under taking parents. -/
private structure Placed (G : SimpleGraph (Fin n)) (p : α → α) (s : Finset α) (f : α → Fin n) : Prop where
  inj : Set.InjOn f ↑s
  closed : ∀ x ∈ s, p x ∈ s
  link : ∀ x ∈ s, G.Adj (f (p x)) (f x)

omit [DecidableEq α] in
/-- Count the occupied vertices in the allowed set. If the parent is
counted too, it cannot block a neighbor of itself. -/
private lemma room (R : Finset (Fin n)) (y : Fin n) (hy : y ∈ s.image f) (q : ℕ)
    (h : (s.image f ∩ R).card + q ≤ into G R y + if y ∈ R then 1 else 0) :
    q ≤ (R.filter (G.Adj y) \ s.image f).card := by
  rw [card_sdiff]
  unfold into at h
  have sub : s.image f ∩ R.filter (G.Adj y) ⊆ (s.image f ∩ R).erase y := by
    intro z hz
    obtain ⟨hz', hz''⟩ := mem_inter.mp hz
    obtain ⟨zr, yz⟩ := mem_filter.mp hz''
    exact mem_erase.mpr ⟨yz.ne.symm, mem_inter.mpr ⟨hz', zr⟩⟩
  have le := card_le_card sub
  by_cases hr : y ∈ R
  · rw [if_pos hr] at h
    have hm := mem_inter.mpr ⟨hy, hr⟩
    have := card_pos.mpr ⟨y, hm⟩
    rw [card_erase_of_mem hm] at le
    omega
  · rw [if_neg hr] at h
    have := card_le_card (erase_subset y (s.image f ∩ R))
    omega

/-- Give each new vertex a distinct unused neighbor of its parent. -/
private lemma Placed.extend (hf : Placed G p s f) (t : Finset α) (R : Finset (Fin n))
    (out : ∀ x ∈ t, x ∉ s) (par : ∀ x ∈ t, p x ∈ s)
    (space : ∀ x ∈ t, t.card ≤ (R.filter (G.Adj (f (p x))) \ s.image f).card) :
    ∃ g, Placed G p (s ∪ t) g ∧ (∀ x ∈ s, g x = f x) ∧ ∀ x ∈ t, g x ∈ R := by
  induction t using Finset.induction_on with
  | empty => exact ⟨f, by simpa, fun _ _ => rfl, by simp⟩
  | @insert x t hx ih =>
    have xt := mem_insert_self x t
    have xs := out x xt
    have xp := par x xt
    have sub : t ⊆ insert x t := subset_insert ..
    obtain ⟨g, hg, old, new⟩ := ih (fun z hz => out z (sub hz)) (fun z hz => par z (sub hz))
      (fun z hz => (card_le_card sub).trans (space z (sub hz)))
    have lt : (t.image g).card < (R.filter (G.Adj (f (p x))) \ s.image f).card := by
      have le := space x xt
      rw [card_insert_of_notMem hx] at le
      exact lt_of_le_of_lt card_image_le (by omega)
    obtain ⟨y, hy, fresh⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨yr, ys⟩ := mem_sdiff.mp hy
    obtain ⟨yr', adj⟩ := mem_filter.mp yr
    let j := fun z => if z = x then y else g z
    have jx : j x = y := if_pos rfl
    have other (z) (hz : z ∈ s ∪ t) : j z = g z := by
      refine if_neg fun e => ?_
      subst z
      exact (mem_union.mp hz).elim xs hx
    rw [union_insert]
    refine ⟨j, ⟨?_, ?_, ?_⟩, fun z hz => (other z (mem_union_left _ hz)).trans (old z hz), ?_⟩
    · rw [coe_insert, Set.injOn_insert (show x ∉ (↑(s ∪ t) : Set α) by simp [xs, hx])]
      constructor
      · intro z hz w hw eq
        apply hg.inj hz hw
        rwa [other z hz, other w hw] at eq
      · rintro ⟨z, hz, eq⟩
        rw [other z hz, jx] at eq
        rcases mem_union.mp hz with h | h
        · exact ys (mem_image.mpr ⟨z, h, (old z h).symm.trans eq⟩)
        · exact fresh (mem_image.mpr ⟨z, h, eq⟩)
    · intro z hz
      apply mem_insert_of_mem
      rcases mem_insert.mp hz with rfl | h
      · exact mem_union_left _ xp
      · exact hg.closed z h
    · intro z hz
      rcases mem_insert.mp hz with rfl | h
      · rw [jx, other _ (mem_union_left _ xp), old _ xp]
        exact adj
      · rw [other _ (hg.closed z h), other z h]
        exact hg.link z h
    · intro z hz
      rcases mem_insert.mp hz with rfl | h
      · rwa [jx]
      · rw [other z (mem_union_right _ h)]
        exact new z h

variable [Fintype α] {T : SimpleGraph α} {F : Axis T}

private lemma complete (ht : T.IsTree) (hc : Fintype.card α = k + 1)
    {L : Finset (Fin n)} (large : ∀ y ∈ L, k ≤ G.degree y)
    (hf : Placed G F.p s f) (ha : F.a ∈ s) (hb : F.b ∈ s)
    (left : ∀ x ∈ F.layer 1, x ∉ s → f F.a ∈ L)
    (right : ∀ x ∈ F.flip.layer 1, x ∉ s → f F.b ∈ L)
    (left₂ : ∀ x ∈ F.layer 2, x ∉ s → F.p x ∈ s ∧ f (F.p x) ∈ L)
    (right₂ : ∀ x ∈ F.flip.layer 2, x ∉ s → F.p x ∈ s ∧ f (F.p x) ∈ L) :
    Nonempty (T.Copy G) := by
  let t := univ \ s
  have ready (x) (hx : x ∈ t) : F.p x ∈ s ∧ f (F.p x) ∈ L := by
    have h := (mem_sdiff.mp hx).2
    rcases F.locate ht x (fun e => h (e.symm ▸ ha)) (fun e => h (e.symm ▸ hb)) with
      h₁ | h₂ | h₃ | h₄
    · rw [F.parent₁ ht h₁]
      exact ⟨ha, left x h₁ h⟩
    · exact left₂ x h₂ h
    · rw [show F.p x = F.b from F.flip.parent₁ ht h₃]
      exact ⟨hb, right x h₃ h⟩
    · exact right₂ x h₄ h
  have supply (x) (hx : x ∈ t) :
      t.card ≤ (univ.filter (G.Adj (f (F.p x))) \ s.image f).card := by
    obtain ⟨hp, hl⟩ := ready x hx
    apply room _ _ (mem_image_of_mem f hp)
    rw [inter_univ, into_univ, if_pos (mem_univ _)]
    have hh : t.card + s.card = k + 1 := by
      rw [show t = univ \ s from rfl, card_sdiff_add_card_eq_card (subset_univ s), card_univ, hc]
    have le : (s.image f).card ≤ s.card := card_image_le
    have := large _ hl
    omega
  obtain ⟨g, hg, _, _⟩ := hf.extend t univ (fun _ h => (mem_sdiff.mp h).2)
    (fun x h => (ready x h).1) supply
  rw [show s ∪ t = univ from union_sdiff_of_subset (subset_univ s)] at hg
  refine ⟨⟨⟨g, ?_⟩, fun x y h => hg.inj (mem_univ x) (mem_univ y) h⟩⟩
  intro x y xy
  rcases F.edge ht xy with h | h
  · simpa only [h] using (hg.link x (mem_univ x)).symm
  · simpa only [h] using hg.link y (mem_univ y)

end Placement

section Embeddings

variable {α : Type} [Fintype α] [DecidableEq α] {T : SimpleGraph α}
  {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {L R : Finset (Fin n)} {u v : Fin n}

namespace Axis

variable (F : Axis T)

private noncomputable def core : Finset α := {F.a, F.b} ∪ F.hubs

private lemma a_core : F.a ∈ F.core := by simp [core]

private lemma b_core : F.b ∈ F.core := by simp [core]

private lemma hub_core : F.hubs ⊆ F.core := subset_union_right

private lemma opposite {x : α} (hx : x ∈ F.flip.layer 1) : x ∉ F.core := by
  obtain ⟨hb, ha⟩ := F.flip.outside (by decide) hx
  intro h
  rcases mem_union.mp h with h | h
  · exact (mem_insert.mp h).elim ha fun e => hb (mem_singleton.mp e)
  · exact F.separate (F.inner h) hx

private lemma outer {x : α} (hx : x ∈ F.layer 2) : x ∉ F.core := by
  obtain ⟨ha, hb⟩ := F.outside (by decide) hx
  intro h
  rcases mem_union.mp h with h | h
  · exact (mem_insert.mp h).elim ha fun e => hb (mem_singleton.mp e)
  · exact F.different (F.inner h) hx

/-- Place the two roots and the hubs on the first side. -/
private lemma start (ht : T.IsTree) (uv : G.Adj u v) (hu : u ∈ R)
    (enough : F.hubs.card < into G R u) :
    ∃ f, Placed G F.p F.core f ∧ f F.a = u ∧ f F.b = v ∧ ∀ x ∈ F.hubs, f x ∈ R := by
  let s : Finset α := {F.a, F.b}
  let j := fun x => if x = F.a then u else v
  have ja : j F.a = u := if_pos rfl
  have jb : j F.b = v := if_neg F.ab.ne.symm
  have hj : Placed G F.p s j := by
    constructor
    · intro x hx y hy eq
      change x ∈ s at hx
      change y ∈ s at hy
      simp only [s, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · rw [ja, jb] at eq
        exact (uv.ne eq).elim
      · rw [jb, ja] at eq
        exact (uv.ne.symm eq).elim
      · rfl
    · intro x hx
      simp only [s, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [s, F.pa, F.pb]
    · intro x hx
      simp only [s, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [F.pa, ja, jb]
        exact uv.symm
      · rw [F.pb, ja, jb]
        exact uv
  have ha : F.a ∈ s := by simp [s]
  have hb : F.b ∈ s := by simp [s]
  have out (x) (hx : x ∈ F.hubs) : x ∉ s := by
    obtain ⟨h₁, h₂⟩ := F.outside (by decide) (F.inner hx)
    simp [s, h₁, h₂]
  have par (x) (hx : x ∈ F.hubs) : F.p x ∈ s := by rwa [F.parent₁ ht (F.inner hx)]
  have supply (x) (hx : x ∈ F.hubs) :
      F.hubs.card ≤ (R.filter (G.Adj (j (F.p x))) \ s.image j).card := by
    apply room _ _ (mem_image_of_mem j (par x hx))
    rw [F.parent₁ ht (F.inner hx), ja, if_pos hu]
    have le : (s.image j ∩ R).card ≤ 2 :=
      (card_le_card inter_subset_left).trans (card_image_le.trans (card_pair F.ab.ne).le)
    omega
  obtain ⟨f, hf, old, new⟩ := hj.extend F.hubs R out par supply
  exact ⟨f, hf, (old _ ha).trans ja, (old _ hb).trans jb, new⟩

/-- Large endpoints. Orient the smaller hub set towards u. -/
private lemma both (ht : T.IsTree) (hc : Fintype.card α = k + 1) (large : ∀ y ∈ L, k ≤ G.degree y)
    (uv : G.Adj u v) (hu : u ∈ L) (hv : v ∈ L)
    (one : F.hubs.card < into G L u)
    (two : F.hubs.card + F.flip.hubs.card < into G L v) : Nonempty (T.Copy G) := by
  obtain ⟨f, hf, fa, fb, fh⟩ := F.start ht uv hu one
  have par (x) (hx : x ∈ F.flip.hubs) : F.p x = F.b := F.flip.parent₁ ht (F.flip.inner hx)
  have supply (x) (hx : x ∈ F.flip.hubs) :
      F.flip.hubs.card ≤ (L.filter (G.Adj (f (F.p x))) \ F.core.image f).card := by
    rw [par x hx]
    apply room _ _ (mem_image_of_mem f F.b_core)
    rw [fb, if_pos hv]
    have sz : F.core.card ≤ 2 + F.hubs.card := by
      unfold core
      exact (card_union_le ..).trans (by rw [card_pair F.ab.ne])
    have le : (F.core.image f ∩ L).card ≤ 2 + F.hubs.card :=
      (card_le_card inter_subset_left).trans (card_image_le.trans sz)
    omega
  obtain ⟨g, hg, old, new⟩ := hf.extend F.flip.hubs L
    (fun _ h => F.opposite (F.flip.inner h))
    (fun x h => by rw [par x h]; exact F.b_core) supply
  refine complete (F := F) ht hc large hg (mem_union_left _ F.a_core)
    (mem_union_left _ F.b_core) ?_ ?_ ?_ ?_
  · intro x _ _
    rwa [old _ F.a_core, fa]
  · intro x _ _
    rwa [old _ F.b_core, fb]
  · intro x hx _
    have h : F.p x ∈ F.hubs := mem_image_of_mem F.p hx
    exact ⟨mem_union_left _ (F.hub_core h), by rw [old _ (F.hub_core h)]; exact fh _ h⟩
  · intro x hx _
    have h : F.p x ∈ F.flip.hubs := mem_image_of_mem F.p hx
    exact ⟨mem_union_right _ h, new _ h⟩

/- Mixed endpoints. Charge each first-side hub placed in L to one of
its children. The remaining children whose parents are outside L are
placed at once, together with the whole first layer on the other side. -/
set_option maxHeartbeats 600000 in
private lemma mixed (ht : T.IsTree) (hc : Fintype.card α = k + 1) (large : ∀ y ∈ L, k ≤ G.degree y)
    (uv : G.Adj u v) (hu : u ∈ L) (hv : v ∈ R) (small : v ∉ L)
    (sub : L ⊆ R) (rich : ∀ y ∈ R, y ∉ L → k ≤ 2 * into G L y)
    (many : k ≤ 2 * into G R u)
    (budget : 2 * ((F.layer 2).card + (F.flip.layer 1).card) < k) :
    Nonempty (T.Copy G) := by
  have := F.hub_le
  obtain ⟨f, hf, fa, fb, fh⟩ := F.start ht uv (sub hu) (by omega)
  let P := fun x => f (F.p x) ∈ L
  let W := (F.layer 2).filter P
  let Z := (F.layer 2).filter fun x => ¬ P x
  let t := F.flip.layer 1 ∪ Z
  have charge : (F.core.image f ∩ L).card ≤ 1 + W.card := by
    have inc : F.core.image f ∩ L ⊆ insert u (W.image (fun x => f (F.p x))) := by
      intro y hy
      obtain ⟨hy, yl⟩ := mem_inter.mp hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      rcases mem_union.mp hx with h | h
      · simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · exact mem_insert.mpr (.inl fa)
        · exact False.elim (small (fb ▸ yl))
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
        exact mem_insert_of_mem (mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, yl⟩, rfl⟩)
    have le := (card_le_card inc).trans (card_insert_le ..)
    have hle : (W.image (fun x => f (F.p x))).card ≤ W.card := card_image_le
    omega
  have out (x) (hx : x ∈ t) : x ∉ F.core := by
    rcases mem_union.mp hx with h | h
    · exact F.opposite h
    · exact F.outer (mem_filter.mp h).1
  have par (x) (hx : x ∈ t) : F.p x ∈ F.core ∧ f (F.p x) ∈ R ∧ f (F.p x) ∉ L := by
    rcases mem_union.mp hx with h | h
    · rw [show F.p x = F.b from F.flip.parent₁ ht h, fb]
      exact ⟨F.b_core, hv, small⟩
    · obtain ⟨hx', bad⟩ := mem_filter.mp h
      have hh : F.p x ∈ F.hubs := mem_image_of_mem F.p hx'
      exact ⟨F.hub_core hh, fh _ hh, bad⟩
  have supply (x) (hx : x ∈ t) :
      t.card ≤ (L.filter (G.Adj (f (F.p x))) \ F.core.image f).card := by
    obtain ⟨hp, hr, hl⟩ := par x hx
    apply room _ _ (mem_image_of_mem f hp)
    rw [if_neg hl]
    have hdeg := rich _ hr hl
    have split : W.card + Z.card = (F.layer 2).card := card_filter_add_card_filter_not ..
    have ts : t.card ≤ (F.flip.layer 1).card + Z.card := card_union_le ..
    omega
  obtain ⟨g, hg, old, new⟩ := hf.extend t L out (fun x h => (par x h).1) supply
  refine complete (F := F) ht hc large hg (mem_union_left _ F.a_core)
    (mem_union_left _ F.b_core) ?_ ?_ ?_ ?_
  · intro x _ _
    rwa [old _ F.a_core, fa]
  · intro x hx h
    exact False.elim (h (mem_union_right _ (mem_union_left _ hx)))
  · intro x hx h
    have hp := F.hub_core (show F.p x ∈ F.hubs from mem_image_of_mem F.p hx)
    refine ⟨mem_union_left _ hp, ?_⟩
    rw [old _ hp]
    by_contra bad
    have hz : x ∈ Z := mem_filter.mpr ⟨hx, bad⟩
    exact h (mem_union_right _ (mem_union_right _ hz))
  · intro x hx _
    have hp : F.p x ∈ t := mem_union_left _ (F.flip.parent₂ hx)
    exact ⟨mem_union_right _ hp, new _ hp⟩

include F in
private lemma embed (ht : T.IsTree) (hc : Fintype.card α = k + 1)
    (hk : 0 < k) (hn : 0 < n) (hsize : n ≤ 2 * L.card)
    (hl : ∀ x, x ∈ L ↔ k ≤ G.degree x) : Nonempty (T.Copy G) := by
  have large : ∀ y ∈ L, k ≤ G.degree y := fun y h => (hl y).mp h
  have budget := F.budget hc
  rcases hostEdge G hk hn L hsize hl with
    ⟨u, hu, v, hv, uv, h₁, h₂⟩ | ⟨R, sub, rich, u, hu, v, hv, small, uv, many⟩
  · have := card_le_card F.inner
    have := card_le_card F.flip.inner
    have := F.hub_le
    have := F.flip.hub_le
    by_cases low : F.hubs.card ≤ F.flip.hubs.card
    · exact F.both ht hc large uv hu hv (by omega) (by omega)
    · exact F.flip.both ht hc large uv hu hv (by omega)
        (show F.flip.hubs.card + F.hubs.card < into G L v by omega)
  · by_cases low : 2 * ((F.layer 2).card + (F.flip.layer 1).card) < k
    · exact F.mixed ht hc large uv hu hv small sub rich many low
    · exact F.flip.mixed ht hc large uv hu hv small sub rich many
        (show 2 * ((F.flip.layer 2).card + (F.layer 1).card) < k by omega)

end Axis

end Embeddings

end DiameterFive

section ReductionHelpers

open SimpleGraph Finset

private lemma embed_k_zero {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (T : SimpleGraph (Fin 1)) : Nonempty (T.Copy G) := by
  let v₀ : Fin n := ⟨0, by omega⟩
  refine ⟨{
    toHom := ⟨fun _ => v₀, fun {a b} hab => (T.ne_of_adj hab (Subsingleton.elim a b)).elim⟩
    injective' := fun a b _ => Subsingleton.elim a b
  }⟩

private lemma embed_of_diam_le_five {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) (hd : T.diam ≤ 5) :
    Nonempty (T.Copy G) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact embed_k_zero hn G T
  · have : Nontrivial (Fin (k + 1)) := ⟨0, ⟨1, by omega⟩, by
      intro e
      have := congrArg Fin.val e
      simp at this⟩
    obtain ⟨a, b, ab, rad⟩ := DiameterFive.central hT hd
    obtain ⟨F⟩ := DiameterFive.makeAxis hT ab rad
    exact F.embed hT (Fintype.card_fin _) hk (by omega) hS (by simp)

private lemma diam_le_edges {k : ℕ} (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    T.diam ≤ k := by
  have he : T.ediam ≤ (k : ℕ∞) := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    obtain ⟨p⟩ := hT.connected u v
    let q := p.toPath
    have hlen : q.1.support.length ≤ k + 1 := by
      simpa [Fintype.card_fin] using q.2.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support] at hlen
    exact le_trans (SimpleGraph.edist_le q.1) (Nat.cast_le.mpr (by omega))
  have htop : T.ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) he
  have hcoe : ((T.diam : ℕ) : ℕ∞) = T.ediam := ENat.natCast_toNat htop
  exact Nat.cast_le.mp (hcoe.trans_le he)

private lemma exists_edge_in_large {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    ∃ u v : Fin n, k ≤ G.degree u ∧ k ≤ G.degree v ∧ G.Adj u v := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v => k ≤ G.degree v
  let Sc : Finset (Fin n) := Finset.univ.filter fun v => ¬ (k ≤ G.degree v)
  have hS_card : n ≤ 2 * S.card := hS
  have hcard : S.card + Sc.card = n := by
    simpa [S, Sc] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun v : Fin n => k ≤ G.degree v)
  have hS_pos : 0 < S.card := by omega
  have hSc_le : Sc.card ≤ S.card := by omega
  by_contra hno
  push Not at hno
  have hS_indep : ∀ u ∈ S, DiameterFive.into G S u = 0 := by
    intro u hu
    rw [DiameterFive.into, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hno u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hsum_ge : k * S.card ≤ ∑ u ∈ S, DiameterFive.into G Sc u := by
    calc k * S.card = ∑ _u ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S, G.degree u :=
          Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
      _ = ∑ u ∈ S, DiameterFive.into G Sc u := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hsp := DiameterFive.splitDegree G Finset.univ (fun v => k ≤ G.degree v) u
          rw [DiameterFive.into_univ] at hsp
          have h0 : DiameterFive.into G S u = 0 := hS_indep u hu
          change DiameterFive.into G S u + DiameterFive.into G Sc u = G.degree u at hsp
          omega
  have hsum_le : ∑ v ∈ Sc, DiameterFive.into G S v ≤ (k - 1) * Sc.card := by
    calc ∑ v ∈ Sc, DiameterFive.into G S v
        ≤ ∑ v ∈ Sc, G.degree v := Finset.sum_le_sum fun v _ => by
            rw [← DiameterFive.into_univ]
            exact DiameterFive.into_mono G (Finset.subset_univ S) v
      _ ≤ ∑ _v ∈ Sc, (k - 1) := Finset.sum_le_sum fun v hv => by
            have hlt : ¬ (k ≤ G.degree v) := (Finset.mem_filter.mp hv).2
            omega
      _ = (k - 1) * Sc.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [DiameterFive.transpose G S Sc] at hsum_ge
  have hmul : (k - 1) * Sc.card ≤ (k - 1) * S.card := Nat.mul_le_mul_left (k - 1) hSc_le
  have hcontra : k * S.card ≤ (k - 1) * S.card := le_trans hsum_ge (le_trans hsum_le hmul)
  have h1 : k * S.card = (k - 1) * S.card + S.card := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.add_mul]
  omega

private lemma exists_connected_lks_component {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    ∃ (m : ℕ) (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj),
      k + 1 ≤ m ∧ m ≤ n ∧ G'.Connected ∧
      m ≤ 2 * (Finset.univ.filter fun v : Fin m => k ≤ G'.degree v).card ∧
      ∀ (T : SimpleGraph (Fin (k + 1))), Nonempty (T.Copy G') → Nonempty (T.Copy G) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v => k ≤ G.degree v
  have hS_card : n ≤ 2 * S.card := hS
  let V : G.ConnectedComponent → Finset (Fin n) := fun c =>
    Finset.univ.filter fun v => G.connectedComponentMk v = c
  have hsum_V : ∑ c : G.ConnectedComponent, (V c).card = n := by
    have h := Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset G.ConnectedComponent))
      (fun _ _ => Finset.mem_univ _)
    simpa [V, Fintype.card_fin] using h.symm
  have hsum_VS : ∑ c : G.ConnectedComponent, (V c ∩ S).card = S.card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
      (s := S) (t := (Finset.univ : Finset G.ConnectedComponent))
      (fun _ _ => Finset.mem_univ _)
    rw [h]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ext v
    simp [V, and_comm]
  have hne_cc : (Finset.univ : Finset G.ConnectedComponent).Nonempty :=
    ⟨G.connectedComponentMk ⟨0, by omega⟩, Finset.mem_univ _⟩
  have hex_c : ∃ c : G.ConnectedComponent, (V c).card ≤ 2 * (V c ∩ S).card := by
    by_contra hno
    push Not at hno
    have hlt : ∑ c : G.ConnectedComponent, 2 * (V c ∩ S).card <
        ∑ c : G.ConnectedComponent, (V c).card :=
      Finset.sum_lt_sum_of_nonempty hne_cc fun c _ => hno c
    rw [← Finset.mul_sum, hsum_VS, hsum_V] at hlt
    omega
  obtain ⟨c, hc_le⟩ := hex_c
  have hc_nonempty : (V c).Nonempty := by
    obtain ⟨v, hv⟩ := c.nonempty_supp
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  let m : ℕ := (V c).card
  let eqv : Fin m ≃ {v : Fin n // v ∈ V c} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (V c))).symm
  let emb : Fin m ↪ Fin n := eqv.toEmbedding.trans (Function.Embedding.subtype _)
  let G' : SimpleGraph (Fin m) := G.comap emb
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr hc_nonempty
  have hm_le_n : m ≤ n := by
    have := Finset.card_le_univ (V c)
    simpa [m, Fintype.card_fin] using this
  have hemb_mem : ∀ i : Fin m, emb i ∈ V c := fun i => (eqv i).2
  have hemb_cc : ∀ i : Fin m, G.connectedComponentMk (emb i) = c := fun i =>
    (Finset.mem_filter.mp (hemb_mem i)).2
  have hreach_lift : ∀ {u v : Fin n} (p : G.Walk u v) (hu : u ∈ V c) (hv : v ∈ V c),
      G'.Reachable (eqv.symm ⟨u, hu⟩) (eqv.symm ⟨v, hv⟩) := by
    intro u v p
    induction p with
    | nil =>
      intro hu hv
      exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy p ih =>
      intro hx hz
      have hy : y ∈ V c := by
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, (SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans hx.2⟩
      have hadj : G'.Adj (eqv.symm ⟨x, hx⟩) (eqv.symm ⟨y, hy⟩) := by
        change G.Adj (emb (eqv.symm ⟨x, hx⟩)) (emb (eqv.symm ⟨y, hy⟩))
        simpa [emb] using hxy
      exact (SimpleGraph.Adj.reachable hadj).trans (ih hy hz)
  have hG'_conn : G'.Connected := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun i j => ?_⟩
    have hreach : G.Reachable (emb i) (emb j) :=
      SimpleGraph.ConnectedComponent.exact ((hemb_cc i).trans (hemb_cc j).symm)
    obtain ⟨p⟩ := hreach
    have hlift := hreach_lift p (hemb_mem i) (hemb_mem j)
    have hi : eqv.symm ⟨emb i, hemb_mem i⟩ = i := by
      apply eqv.injective
      ext
      simp [emb]
    have hj : eqv.symm ⟨emb j, hemb_mem j⟩ = j := by
      apply eqv.injective
      ext
      simp [emb]
    rwa [hi, hj] at hlift
  have hdeg_eq : ∀ i : Fin m, G'.degree i = G.degree (emb i) := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj ⊢
      exact hj
    · intro j1 _ j2 _ h; exact emb.injective h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hw_mem : w ∈ V c := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (SimpleGraph.ConnectedComponent.eq.mpr hw.reachable).symm.trans (hemb_cc i)⟩
      refine ⟨eqv.symm ⟨w, hw_mem⟩, ?_, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        change G.Adj (emb i) (emb (eqv.symm ⟨w, hw_mem⟩))
        simpa [emb] using hw
      · simp [emb]
  have hS'_card : (Finset.univ.filter fun i : Fin m => k ≤ G'.degree i).card = (V c ∩ S).card := by
    refine Finset.card_bij (fun i _ => emb i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_inter]
      refine ⟨hemb_mem i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [← hdeg_eq i]
      exact hi.2
    · intro i1 _ i2 _ h; exact emb.injective h
    · intro w hw
      rw [Finset.mem_inter] at hw
      refine ⟨eqv.symm ⟨w, hw.1⟩, ?_, by simp [emb]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hdeg_eq]
      have hw_eq : emb (eqv.symm ⟨w, hw.1⟩) = w := by simp [emb]
      rw [hw_eq]
      exact (Finset.mem_filter.mp hw.2).2
  have hm_S' : m ≤ 2 * (Finset.univ.filter fun i : Fin m => k ≤ G'.degree i).card := by
    rw [hS'_card]; exact hc_le
  have hk1_le_m : k + 1 ≤ m := by
    have hS'_pos : 0 < (Finset.univ.filter fun i : Fin m => k ≤ G'.degree i).card := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hS'_pos
    have hdi₀ : k ≤ G'.degree i₀ := (Finset.mem_filter.mp hi₀).2
    have hlt : G'.degree i₀ < m := by
      simpa [Fintype.card_fin] using G'.degree_lt_card_verts i₀
    omega
  refine ⟨m, G', inferInstance, hk1_le_m, hm_le_n, hG'_conn, hm_S', fun T hcopy => ?_⟩
  obtain ⟨φ⟩ := hcopy
  refine ⟨{
    toHom := ⟨fun x => emb (φ x), fun {a b} hab => φ.toHom.map_rel hab⟩
    injective' := emb.injective.comp φ.injective
  }⟩

private lemma embed_spanning_tree {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj]
    (hS : k + 1 ≤ 2 * (Finset.univ.filter fun v : Fin (k + 1) => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun v => k ≤ G.degree v
  have hS_card : k + 1 ≤ 2 * S.card := hS
  let r : Fin (k + 1) := 0
  let A : Finset (Fin (k + 1)) := Finset.univ.filter fun u => Even (T.dist r u)
  let B : Finset (Fin (k + 1)) := Finset.univ.filter fun u => ¬ Even (T.dist r u)
  have hAB : A.card + B.card = k + 1 := by
    simpa [A, B, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun u : Fin (k + 1) => Even (T.dist r u))
  have hedge_cover : ∀ {u v : Fin (k + 1)}, T.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) := by
    intro u v huv
    have hst := DiameterFive.step hT r huv
    rw [SimpleGraph.dist_comm (u := u) (v := r), SimpleGraph.dist_comm (u := v) (v := r)] at hst
    rcases hst with h1 | h2
    · by_cases he : Even (T.dist r v)
      · right
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [h1, Nat.even_add_one]; exact not_not.mpr he
      · left
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
        rw [h1, Nat.even_add_one]; exact he
    · by_cases he : Even (T.dist r u)
      · left
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [h2, Nat.even_add_one]; exact not_not.mpr he
      · right
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
        rw [h2, Nat.even_add_one]; exact he
  have hex_P : ∃ P : Finset (Fin (k + 1)), P.card ≤ S.card ∧
      ∀ {u v : Fin (k + 1)}, T.Adj u v → u ∈ P ∨ v ∈ P := by
    by_cases hA : A.card ≤ B.card
    · refine ⟨A, by omega, fun huv => ?_⟩
      rcases hedge_cover huv with ⟨hu, _⟩ | ⟨hv, _⟩
      · exact Or.inl hu
      · exact Or.inr hv
    · refine ⟨B, by omega, fun huv => ?_⟩
      rcases hedge_cover huv with ⟨_, hv⟩ | ⟨_, hu⟩
      · exact Or.inr hv
      · exact Or.inl hu
  obtain ⟨P, hPS, hP_cover⟩ := hex_P
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hPS
  let e1 : {u : Fin (k + 1) // u ∈ P} ≃ {v : Fin (k + 1) // v ∈ S'} :=
    Fintype.equivOfCardEq (by simp [hS'_card])
  have hcompl_card : (Finset.univ \ P).card = (Finset.univ \ S').card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P)
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S')
    omega
  let e2 : {u : Fin (k + 1) // u ∈ Finset.univ \ P} ≃ {v : Fin (k + 1) // v ∈ Finset.univ \ S'} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcompl_card])
  let f : Fin (k + 1) → Fin (k + 1) := fun u =>
    if h : u ∈ P then (e1 ⟨u, h⟩).1 else (e2 ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
  have hf_mem : ∀ u ∈ P, f u ∈ S := by
    intro u hu
    dsimp only [f]
    rw [dif_pos hu]
    exact hS'_sub (e1 ⟨u, hu⟩).2
  have hf_inj : Function.Injective f := by
    intro u1 u2 h
    dsimp only [f] at h
    split_ifs at h with h1 h2 h2
    · have := e1.injective (Subtype.ext h)
      exact congrArg Subtype.val this
    · exfalso
      have hm1 : (e1 ⟨u1, h1⟩).1 ∈ S' := (e1 ⟨u1, h1⟩).2
      have hm2 : (e2 ⟨u2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩).1 ∉ S' :=
        (Finset.mem_sdiff.mp (e2 ⟨u2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩).2).2
      exact hm2 (h ▸ hm1)
    · exfalso
      have hm2 : (e1 ⟨u2, h2⟩).1 ∈ S' := (e1 ⟨u2, h2⟩).2
      have hm1 : (e2 ⟨u1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩).1 ∉ S' :=
        (Finset.mem_sdiff.mp (e2 ⟨u1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩).2).2
      exact hm1 (h.symm ▸ hm2)
    · have := e2.injective (Subtype.ext h)
      exact congrArg Subtype.val this
  have huniv_adj : ∀ {x y : Fin (k + 1)}, x ∈ S → x ≠ y → G.Adj x y := by
    intro x y hxS hxy
    have hdeg : k ≤ G.degree x := (Finset.mem_filter.mp hxS).2
    have hsub : G.neighborFinset x ⊆ Finset.univ.erase x := by
      intro z hz
      rw [Finset.mem_erase]
      exact ⟨(G.ne_of_adj ((G.mem_neighborFinset x z).mp hz)).symm, Finset.mem_univ _⟩
    have hcard_eq : (Finset.univ.erase x).card ≤ (G.neighborFinset x).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
      omega
    have heq : G.neighborFinset x = Finset.univ.erase x := Finset.eq_of_subset_of_card_le hsub hcard_eq
    have hy : y ∈ G.neighborFinset x := by
      rw [heq, Finset.mem_erase]
      exact ⟨hxy.symm, Finset.mem_univ _⟩
    exact (G.mem_neighborFinset x y).mp hy
  refine ⟨{
    toHom := ⟨f, fun {u v} huv => by
      have hne : f u ≠ f v := fun heq => T.ne_of_adj huv (hf_inj heq)
      rcases hP_cover huv with hu | hv
      · exact huniv_adj (hf_mem u hu) hne
      · exact (huniv_adj (hf_mem v hv) hne.symm).symm⟩
    injective' := hf_inj
  }⟩

private lemma exists_leaf_of_two_le_card {α : Type} [Fintype α] [DecidableEq α]
    (T : SimpleGraph α) (hT : T.IsTree) (hcard : 2 ≤ Fintype.card α) :
    ∃ ℓ p : α, ℓ ≠ p ∧ T.Adj ℓ p ∧ ∀ y : α, T.Adj ℓ y → y = p := by
  classical
  have hne : (Finset.univ : Finset α).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨r, _⟩ := hne
  obtain ⟨ℓ, -, hℓ_max⟩ := Finset.exists_max_image Finset.univ (fun x => T.dist r x) ⟨r, Finset.mem_univ r⟩
  have hℓ_pos : 0 < T.dist r ℓ := by
    have hnot_sub : ¬ Subsingleton α := fun h => by
      have := Fintype.card_le_one_iff_subsingleton.mpr h
      omega
    obtain ⟨x, hxne⟩ : ∃ x : α, x ≠ r := by
      by_contra hall
      push Not at hall
      exact hnot_sub ⟨fun a b => (hall a).trans (hall b).symm⟩
    have hx_pos : 0 < T.dist r x :=
      Nat.pos_of_ne_zero fun h0 => hxne ((SimpleGraph.Connected.dist_eq_zero_iff hT.connected).mp h0).symm
    exact lt_of_lt_of_le hx_pos (hℓ_max x (Finset.mem_univ x))
  have hℓr_pos : 0 < T.dist ℓ r := by rw [SimpleGraph.dist_comm]; exact hℓ_pos
  obtain ⟨p, hℓp, hp_dist⟩ := DiameterFive.descend hT hℓr_pos
  refine ⟨ℓ, p, T.ne_of_adj hℓp, hℓp, fun y hℓy => ?_⟩
  have hstep := DiameterFive.step hT r hℓy
  have hy_le : T.dist r y ≤ T.dist r ℓ := hℓ_max y (Finset.mem_univ y)
  have hy_dist : T.dist ℓ r = T.dist y r + 1 := by
    rw [SimpleGraph.dist_comm (u := ℓ) (v := r), SimpleGraph.dist_comm (u := y) (v := r)]
    rw [SimpleGraph.dist_comm (u := ℓ) (v := r), SimpleGraph.dist_comm (u := y) (v := r)] at hstep
    omega
  exact DiameterFive.uniqueStep hT hℓy hℓp hy_dist hp_dist

private lemma embed_tree_in_minDegree_subset {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hUne : U.Nonempty)
    (hmin : ∀ v ∈ U, k ≤ (G.neighborFinset v ∩ U).card) :
    ∀ (m : ℕ), m ≤ k →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (T : SimpleGraph α),
        T.IsTree → Fintype.card α = m + 1 →
        ∃ f : α → Fin n, Function.Injective f ∧ (∀ x, f x ∈ U) ∧
          ∀ x y, T.Adj x y → G.Adj (f x) (f y) := by
  intro m
  induction m with
  | zero =>
    intro _ α _ _ T _ hcard
    obtain ⟨v₀, hv₀⟩ := hUne
    have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨fun _ => v₀, fun a b _ => Subsingleton.elim a b, fun _ => hv₀,
      fun x y hxy => (T.ne_of_adj hxy (Subsingleton.elim x y)).elim⟩
  | succ m ih =>
    intro hm α _ _ T hT hcard
    classical
    obtain ⟨ℓ, p, hℓp_ne, hℓp, hℓ_uniq⟩ := exists_leaf_of_two_le_card T hT (by omega)
    let α' := {x : α // x ≠ ℓ}
    let T' : SimpleGraph α' := T.comap (Function.Embedding.subtype _)
    have hcard' : Fintype.card α' = m + 1 := by
      rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]
      omega
    have hT'_conn : T'.Connected := by
      have : Nonempty α' := ⟨⟨p, hℓp_ne.symm⟩⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨q, hq_path⟩ := (hT.connected a.1 b.1).exists_isPath
      have hno_ℓ : ℓ ∉ q.support := by
        intro hmem
        have hlift : ∀ {u v : α} (w : T.Walk u v), w.IsPath → u ≠ ℓ → v ≠ ℓ → ℓ ∉ w.support := by
          intro u v w
          induction w with
          | nil =>
            intro _ hu _ h
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h
            exact hu h.symm
          | @cons u v z huv w ihw =>
            intro hw hu hz hmem'
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem'
            rcases hmem' with rfl | hmem_tail
            · exact hu rfl
            · by_cases hvℓ : v = ℓ
              · subst hvℓ
                cases w with
                | nil => exact hz rfl
                | @cons _ w1 _ hℓw1 w2 =>
                  have hu_p : u = p := hℓ_uniq u huv.symm
                  have hw1_p : w1 = p := hℓ_uniq w1 hℓw1
                  have hnodup := hw.support_nodup
                  simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
                  exact hnodup.1 (Or.inr (by rw [hu_p, ← hw1_p]; exact SimpleGraph.Walk.start_mem_support w2))
              · exact ihw hw.of_cons hvℓ hz hmem_tail
        exact hlift q hq_path a.2 b.2 hmem
      have hwalk_lift : ∀ {u v : α} (w : T.Walk u v) (hu : u ≠ ℓ) (hv : v ≠ ℓ),
          ℓ ∉ w.support → T'.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v w
        induction w with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons u v z huv w ihw =>
          intro hu hz hnot
          have hv : v ≠ ℓ := fun heq => hnot (by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
            exact Or.inr (heq ▸ SimpleGraph.Walk.start_mem_support w))
          have hnot_tail : ℓ ∉ w.support := fun h => hnot (by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
            exact Or.inr h)
          have huv' : T'.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
          exact (SimpleGraph.Adj.reachable huv').trans (ihw hv hz hnot_tail)
      exact hwalk_lift q a.2 b.2 hno_ℓ
    have hT'_acyc : T'.IsAcyclic := by
      intro a c hc
      let cT : T.Walk a.1 a.1 := c.map (SimpleGraph.Hom.comap (Function.Embedding.subtype _) T)
      have hcT : cT.IsCycle := hc.map (Function.Embedding.subtype _).injective
      exact hT.isAcyclic cT hcT
    have hT'_tree : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
    obtain ⟨f', hf'_inj, hf'_U, hf'_adj⟩ := ih (by omega) α' T' hT'_tree hcard'
    let p' : α' := ⟨p, hℓp_ne.symm⟩
    let img : Finset (Fin n) := Finset.univ.image f'
    have himg_card : img.card = m + 1 := by
      rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcard']
    let nbrs : Finset (Fin n) := G.neighborFinset (f' p') ∩ U
    have hnbrs_card : k ≤ nbrs.card := hmin (f' p') (hf'_U p')
    have hp'_mem : f' p' ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ p')
    have hp'_not : f' p' ∉ nbrs := by
      intro h
      exact G.loopless.irrefl (f' p') ((G.mem_neighborFinset (f' p') (f' p')).mp (Finset.mem_inter.mp h).1)
    have hsub_inter : nbrs ∩ img ⊆ img.erase (f' p') := by
      intro z hz
      rw [Finset.mem_inter] at hz
      rw [Finset.mem_erase]
      exact ⟨fun h => hp'_not (h ▸ hz.1), hz.2⟩
    have hinter_le : (nbrs ∩ img).card ≤ m := by
      have h1 := Finset.card_le_card hsub_inter
      rw [Finset.card_erase_of_mem hp'_mem, himg_card] at h1
      omega
    have hdiff_pos : 0 < (nbrs \ img).card := by
      have hsp := Finset.card_sdiff_add_card_inter nbrs img
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
    rw [Finset.mem_sdiff] at hw
    have hw_U : w ∈ U := (Finset.mem_inter.mp hw.1).2
    have hw_adj : G.Adj (f' p') w := (G.mem_neighborFinset (f' p') w).mp (Finset.mem_inter.mp hw.1).1
    have hw_not_img : w ∉ img := hw.2
    let f : α → Fin n := fun x => if hx : x = ℓ then w else f' ⟨x, hx⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x y hxy
      dsimp only [f] at hxy
      split_ifs at hxy with hx hy hy
      · exact hx.trans hy.symm
      · exfalso; exact hw_not_img (hxy ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨y, hy⟩ : α')))
      · exfalso; exact hw_not_img (hxy.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨x, hx⟩ : α')))
      · exact congrArg Subtype.val (hf'_inj hxy)
    · intro x
      dsimp only [f]
      split_ifs with hx
      · exact hw_U
      · exact hf'_U ⟨x, hx⟩
    · intro x y hxy
      dsimp only [f]
      split_ifs with hx hy hy
      · exact (T.ne_of_adj hxy (hx.trans hy.symm)).elim
      · subst hx
        have hy_p : y = p := hℓ_uniq y hxy
        have hsub_eq : (⟨y, hy⟩ : α') = p' := Subtype.ext hy_p
        rw [hsub_eq]
        exact hw_adj.symm
      · subst hy
        have hx_p : x = p := hℓ_uniq x hxy.symm
        have hsub_eq : (⟨x, hx⟩ : α') = p' := Subtype.ext hx_p
        rw [hsub_eq]
        exact hw_adj
      · exact hf'_adj ⟨x, hx⟩ ⟨y, hy⟩ hxy

private lemma embed_of_k_core {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (U : Finset (Fin n)) (hUne : U.Nonempty)
    (hmin : ∀ v ∈ U, k ≤ (G.neighborFinset v ∩ U).card) :
    Nonempty (T.Copy G) := by
  obtain ⟨f, hf_inj, -, hf_adj⟩ :=
    embed_tree_in_minDegree_subset G U hUne hmin k le_rfl (Fin (k + 1)) T hT (Fintype.card_fin _)
  exact ⟨{ toHom := ⟨f, fun {a b} hab => hf_adj a b hab⟩, injective' := hf_inj }⟩

end ReductionHelpers

-- Hypotheses and Main Reduction Theorem

/-- Connected dense Even-k Loebl-Komlos-Sos conjecture (`6 ≤ k`, `Even k`, `k + 2 ≤ n ≤ 2 * k`,
`6 ≤ T.diam`) for `(k - 1)`-degenerate graphs with an edge inside the high-degree set `S`. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 6 ≤ k → Even k → k + 2 ≤ n → n ≤ 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, (G.neighborFinset v ∩ U).card < k) →
      (∃ u v : Fin n, k ≤ G.degree u ∧ k ≤ G.degree v ∧ G.Adj u v) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → 6 ≤ T.diam → Nonempty (T.Copy G)

/-- Connected sparse Even-k Loebl-Komlos-Sos conjecture at the exact diameter-6 frontier
(`6 ≤ k`, `Even k`, `2 * k < n`, `T.diam = 6`) for `(k - 1)`-degenerate graphs with an edge
inside `S`. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 6 ≤ k → Even k → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, (G.neighborFinset v ∩ U).card < k) →
      (∃ u v : Fin n, k ≤ G.degree u ∧ k ≤ G.degree v ∧ G.Adj u v) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.diam = 6 → Nonempty (T.Copy G)

/-- Connected sparse Even-k Loebl-Komlos-Sos conjecture for large-diameter trees (`8 ≤ k`,
`Even k`, `2 * k < n`, `7 ≤ T.diam`) in `(k - 1)`-degenerate graphs with an edge inside `S`. -/
def H3 : Prop :=
  ∀ (n k : ℕ), 8 ≤ k → Even k → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, (G.neighborFinset v ∩ U).card < k) →
      (∃ u v : Fin n, k ≤ G.degree u ∧ k ≤ G.degree v ∧ G.Adj u v) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → 7 ≤ T.diam → Nonempty (T.Copy G)

theorem main : H1 → H2 → H3 → OMA.R_aist_loebl_komlos_sos_conjecture_R8.H1 := by
  intro hDense hDiam6 hDiam7 n k hn heven G _ hS T hT
  by_cases hd5 : T.diam ≤ 5
  · exact embed_of_diam_le_five hn G hS T hT hd5
  · have hd6 : 6 ≤ T.diam := by omega
    have hk_le_diam : T.diam ≤ k := diam_le_edges T hT
    have hk6 : 6 ≤ k := by omega
    obtain ⟨m, G', decG', hk1_le_m, -, hG'_conn, hS', hlift⟩ :=
      exists_connected_lks_component hn G hS
    apply hlift
    by_cases hspan : m = k + 1
    · subst hspan
      exact embed_spanning_tree G' hS' T hT
    · have hk2_le_m : k + 2 ≤ m := by omega
      by_cases hcore : ∃ U : Finset (Fin m), U.Nonempty ∧
          ∀ v ∈ U, k ≤ (G'.neighborFinset v ∩ U).card
      · obtain ⟨U, hUne, hmin⟩ := hcore
        exact embed_of_k_core G' T hT U hUne hmin
      · have hnocore : ∀ U : Finset (Fin m), U.Nonempty →
            ∃ v ∈ U, (G'.neighborFinset v ∩ U).card < k := by
          intro U hUne
          by_contra hall
          push Not at hall
          exact hcore ⟨U, hUne, hall⟩
        have hedge : ∃ u v : Fin m, k ≤ G'.degree u ∧ k ≤ G'.degree v ∧ G'.Adj u v :=
          exists_edge_in_large (by omega) (by omega) G' hS'
        by_cases hdense : m ≤ 2 * k
        · exact hDense m k hk6 heven hk2_le_m hdense G' hG'_conn hS' hnocore hedge T hT hd6
        · have hsp' : 2 * k < m := by omega
          by_cases hd_eq6 : T.diam = 6
          · exact hDiam6 m k hk6 heven hsp' G' hG'_conn hS' hnocore hedge T hT hd_eq6
          · have hd7 : 7 ≤ T.diam := by omega
            have hk8 : 8 ≤ k := by
              obtain ⟨t, rfl⟩ := heven
              omega
            exact hDiam7 m k hk8 heven hsp' G' hG'_conn hS' hnocore hedge T hT hd7

end OMA.R_aist_loebl_komlos_sos_conjecture_R8_H1_R1
