import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R7
import Mathlib

/-!
# Reduction 1 of `aist-loebl-komlos-sos-conjecture.R7.H2` (Loebl-Komlos-Sos Conjecture for Proper Trees)

`OMA.R_aist_loebl_komlos_sos_conjecture_R7.H2` is the sole remaining unsolved step of
`aist-loebl-komlos-sos-conjecture.R7` (proper trees `k + 1 < n`).

We prove unconditionally:
1. **Full Piguet-Stein Diameter `<= 5` Theorem & Small-`k` Discharge**:
   Using the weighted host-edge theorem and central-axis embedding (`DiameterFive`, adapted from
   merged `proofs/aist-loebl-komlos-sos-conjecture.R1.H3.R1.H1.lean`) together with `T.diam <= k`
   for every tree `T` on `Fin (k + 1)`, we unconditionally discharge all `k <= 5` and all trees of
   diameter `<= 5`, forcing `6 <= k` and `6 <= T.diam`.
2. **Connected-Component Averaging Reduction & Spanning-Component Discharge**:
   Partitioning `Fin n` into connected components yields a nonempty connected component `C` with
   `C.card <= 2 * (C ∩ S).card` and preserved degrees; reindexing `C` gives a connected host graph
   `G'` on `m >= k + 1` vertices. Any spanning component `m = k + 1` is discharged unconditionally
   by `lks_spanning` (adapted from merged `proofs/aist-loebl-komlos-sos-conjecture.R7.H1.lean`),
   forcing `G.Connected` and `k + 2 <= n`.
3. **Greedy `k`-Core Elimination / `(k - 1)`-Degeneracy**:
   Via distance-from-root greedy tree embedding (`embed_of_subgraph_min_degree`), any nonempty
   vertex subset `U` of minimum induced degree `>= k` embeds every tree on `Fin (k + 1)`.
   Therefore any counterexample must be strictly `(k - 1)`-degenerate: every nonempty `U` contains
   a vertex of induced degree `< k`.
4. **Sharp Internal-Edge Lower Bound Inside `S`**:
   Handshaking between `S = {v | k <= deg(v)}` and `S^c` proves
   `S.card <= sum u in S, (S.filter (G.Adj u)).card` unconditionally for every `k >= 1` and
   `n <= 2 * S.card` (ruling out independent `S` across both dense and sparse regimes).

This reduces `OMA.R_aist_loebl_komlos_sos_conjecture_R7.H2` cleanly into the three orthogonal
density regimes of the connected, `(k - 1)`-degenerate, `6 <= k`, `6 <= T.diam` core:
- `H1`: strict dense interior (`k + 2 <= n < 2 * k`),
- `H2`: exact Loebl line (`n = 2 * k`, Zhao's regime),
- `H3`: sparse regime (`2 * k < n`, Komlos-Sos / Hladky-Komlos-Piguet-Simonovits-Stein-Szemeredi).
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R7_H2_R1

open SimpleGraph Finset

/-- Strict dense interior (`k + 2 <= n < 2 * k`) for connected, `(k - 1)`-degenerate graphs with
`6 <= k`, `6 <= T.diam`, and sharp internal degree sum in `S`. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 6 ≤ k → k + 2 ≤ n → n < 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∀ U : Finset (Fin n), U.Nonempty → ∃ u ∈ U, (U.filter (G.Adj u)).card < k) →
      (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card ≤
        ∑ u ∈ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v),
          ((Finset.univ.filter fun v : Fin n => k ≤ G.degree v).filter (G.Adj u)).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → 6 ≤ T.diam → Nonempty (T.Copy G)

/-- Exact Loebl line (`n = 2 * k`) for connected, `(k - 1)`-degenerate graphs with
`6 <= k`, `6 <= T.diam`, and sharp internal degree sum in `S`. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 6 ≤ k → n = 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∀ U : Finset (Fin n), U.Nonempty → ∃ u ∈ U, (U.filter (G.Adj u)).card < k) →
      (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card ≤
        ∑ u ∈ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v),
          ((Finset.univ.filter fun v : Fin n => k ≤ G.degree v).filter (G.Adj u)).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → 6 ≤ T.diam → Nonempty (T.Copy G)

/-- Sparse regime (`2 * k < n`) for connected, `(k - 1)`-degenerate graphs with
`6 <= k`, `6 <= T.diam`, and sharp internal degree sum in `S`. -/
def H3 : Prop :=
  ∀ (n k : ℕ), 6 ≤ k → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∀ U : Finset (Fin n), U.Nonempty → ∃ u ∈ U, (U.filter (G.Adj u)).card < k) →
      (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card ≤
        ∑ u ∈ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v),
          ((Finset.univ.filter fun v : Fin n => k ≤ G.degree v).filter (G.Adj u)).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → 6 ≤ T.diam → Nonempty (T.Copy G)

section

/-! ### Part 1: Piguet-Stein Diameter `<= 5` Embedding -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/aist-loebl-komlos-sos-conjecture.R1.H3.R1.H1.lean (via LTS Wiki)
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


private lemma lks_diam_le_five {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) (hd : T.diam ≤ 5) :
    Nonempty (T.Copy G) := by
  classical
  have : Nontrivial (Fin (k + 1)) := ⟨0, ⟨1, by omega⟩, by
    intro e
    have := congrArg Fin.val e
    simp at this⟩
  obtain ⟨a, b, ab, rad⟩ := central hT hd
  obtain ⟨F⟩ := makeAxis hT ab rad
  exact F.embed hT (Fintype.card_fin _) (by omega) (by omega) hS (by simp)

/-! ### Part 2: Spanning-Tree Embedding (`n = k + 1`) -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/aist-loebl-komlos-sos-conjecture.R7.H1.lean (via LTS Wiki)
private lemma lks_spanning {n k : ℕ} (hn : n = k + 1)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hS_card : k + 1 ≤ 2 * S.card := by
    rw [← hn]
    exact hS
  have huniv : ∀ v ∈ S, ∀ w : Fin n, w ≠ v → G.Adj v w := by
    intro v hv w hwv
    have hdv : k ≤ G.degree v := (Finset.mem_filter.mp hv).2
    change k ≤ (G.neighborFinset v).card at hdv
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm, Finset.mem_univ u⟩
    have heq : G.neighborFinset v = Finset.univ.erase v := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      omega
    have hw_mem : w ∈ G.neighborFinset v := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
    exact (G.mem_neighborFinset v w).mp hw_mem
  let col : T.Coloring (Fin 2) := hT.coloringTwo
  let A : Finset (Fin (k + 1)) := Finset.univ.filter fun x => col x = 0
  let B : Finset (Fin (k + 1)) := Finset.univ.filter fun x => col x = 1
  have hAB_sum : A.card + B.card = k + 1 := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h0 : col x = 0 := (Finset.mem_filter.mp hxA).2
      have h1 : col x = 1 := (Finset.mem_filter.mp hxB).2
      exact absurd (h0.symm.trans h1) (by decide)
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      have hx2 := (col x).isLt
      have : (col x).val = 0 ∨ (col x).val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hmin : ∃ P : Finset (Fin (k + 1)), P.card ≤ S.card ∧
      (∀ x y : Fin (k + 1), T.Adj x y → x ∈ P ∨ y ∈ P) := by
    by_cases hAB : A.card ≤ B.card
    · refine ⟨A, by omega, fun x y hxy => ?_⟩
      have hne : col x ≠ col y := col.valid hxy
      have hx2 := (col x).isLt
      have hy2 := (col y).isLt
      have hne_val : (col x).val ≠ (col y).val := fun h => hne (Fin.ext h)
      have hx_or : (col x).val = 0 ∨ (col y).val = 0 := by omega
      rcases hx_or with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Fin.ext h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Fin.ext h⟩)
    · refine ⟨B, by omega, fun x y hxy => ?_⟩
      have hne : col x ≠ col y := col.valid hxy
      have hx2 := (col x).isLt
      have hy2 := (col y).isLt
      have hne_val : (col x).val ≠ (col y).val := fun h => hne (Fin.ext h)
      have hx_or : (col x).val = 1 ∨ (col y).val = 1 := by omega
      rcases hx_or with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Fin.ext h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Fin.ext h⟩)
  rcases hmin with ⟨P, hPS, hP_cover⟩
  let eP : P ≃ Fin (Fintype.card ↥P) := Fintype.equivFin P
  let eS : Fin (Fintype.card ↥S) ≃ S := (Fintype.equivFin S).symm
  have hPS' : Fintype.card ↥P ≤ Fintype.card ↥S := by
    simpa only [Fintype.card_coe] using hPS
  let g : P → S := fun x => eS (Fin.castLE hPS' (eP x))
  have hg_inj : Function.Injective g := by
    intro a b hab
    have h1 := eS.injective hab
    have h2 : eP a = eP b := Fin.ext (by simpa using congrArg Fin.val h1)
    exact eP.injective h2
  let img : Finset (Fin n) := P.attach.image fun x => (g x).1
  have himg_sub : img ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact (g x).2
  have himg_card : img.card = P.card := by
    dsimp only [img]
    rw [Finset.card_image_of_injective _ (fun a b hab => hg_inj (Subtype.ext hab)),
      Finset.card_attach]
  have hcompl_card : Fintype.card (↥(Finset.univ \ P)) = Fintype.card (↥(Finset.univ \ img)) := by
    simp only [Fintype.card_coe]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, himg_card, hn]
  let hrem : ↥(Finset.univ \ P) ≃ ↥(Finset.univ \ img) := Fintype.equivOfCardEq hcompl_card
  let f : Fin (k + 1) → Fin n := fun x =>
    if hx : x ∈ P then (g ⟨x, hx⟩).1
    else (hrem ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · simp only [f, dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (hg_inj (Subtype.ext hxy))
    · exfalso
      simp only [f, dif_pos hx, dif_neg hy] at hxy
      have h1 : (g ⟨x, hx⟩).1 ∈ img :=
        Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
      have h2 := (Finset.mem_sdiff.mp
        (hrem ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
      exact h2 (by rw [← hxy]; exact h1)
    · exfalso
      simp only [f, dif_neg hx, dif_pos hy] at hxy
      have h1 : (g ⟨y, hy⟩).1 ∈ img :=
        Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
      have h2 := (Finset.mem_sdiff.mp
        (hrem ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
      exact h2 (by rw [hxy]; exact h1)
    · simp only [f, dif_neg hx, dif_neg hy] at hxy
      have h1 := hrem.injective (Subtype.ext hxy)
      exact congrArg Subtype.val h1
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro x y hxy
  have hne : f x ≠ f y := fun h => T.ne_of_adj hxy (hf_inj h)
  rcases hP_cover x y hxy with hxP | hyP
  · have hfxS : f x ∈ S := by
      simp only [f, dif_pos hxP]
      exact (g ⟨x, hxP⟩).2
    exact huniv (f x) hfxS (f y) hne.symm
  · have hfyS : f y ∈ S := by
      simp only [f, dif_pos hyP]
      exact (g ⟨y, hyP⟩).2
    exact (huniv (f y) hfyS (f x) hne).symm


/-! ### Part 3: Tree Diameter Bound, Greedy `k`-Core Elimination, Connected Component Reduction, and Internal Degree Bound -/

private lemma tree_diam_le_edges {k : ℕ} {T : SimpleGraph (Fin (k + 1))} (hT : T.IsTree) :
    T.diam ≤ k := by
  obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  have hlen : p.support.length ≤ Fintype.card (Fin (k + 1)) := hpath.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hlen
  omega

private lemma embed_of_subgraph_min_degree {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hU_ne : U.Nonempty)
    (hU_deg : ∀ u ∈ U, k ≤ (U.filter (G.Adj u)).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    Nonempty (T.Copy G) := by
  classical
  let r : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  have hex_par : ∀ x : Fin (k + 1), x ≠ r → ∃ y, T.Adj x y ∧ T.dist x r = T.dist y r + 1 := by
    intro x hxr
    exact descend hT (hT.connected.pos_dist_of_ne hxr)
  let par : Fin (k + 1) → Fin (k + 1) := fun x =>
    if h : x = r then r else Classical.choose (hex_par x h)
  have hpar_adj : ∀ {x : Fin (k + 1)}, x ≠ r → T.Adj x (par x) := by
    intro x hxr
    simp only [par, dif_neg hxr]
    exact (Classical.choose_spec (hex_par x hxr)).1
  have hpar_dist : ∀ {x : Fin (k + 1)}, x ≠ r → T.dist x r = T.dist (par x) r + 1 := by
    intro x hxr
    simp only [par, dif_neg hxr]
    exact (Classical.choose_spec (hex_par x hxr)).2
  have hedge_par : ∀ {x y : Fin (k + 1)}, T.Adj x y → par x = y ∨ par y = x := by
    intro x y hxy
    rcases step hT r hxy with h1 | h2
    · left
      have hxr : x ≠ r := by
        rintro rfl
        simp at h1
      exact uniqueStep hT (hpar_adj hxr) hxy (hpar_dist hxr) h1
    · right
      have hyr : y ≠ r := by
        rintro rfl
        simp at h2
      exact uniqueStep hT (hpar_adj hyr) hxy.symm (hpar_dist hyr) h2
  -- By induction on `m`, build a partial embedding on a `par`-closed set `A` of size `m + 1`.
  have hstep_ind : ∀ m : ℕ, m ≤ k →
      ∃ (A : Finset (Fin (k + 1))) (f : Fin (k + 1) → Fin n),
        A.card = m + 1 ∧ r ∈ A ∧
        (∀ x ∈ A, x ≠ r → par x ∈ A) ∧
        (∀ x ∈ A, f x ∈ U) ∧
        Set.InjOn f (A : Set (Fin (k + 1))) ∧
        (∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y)) := by
    intro m hm
    induction m with
    | zero =>
      rcases hU_ne with ⟨u₀, hu₀⟩
      refine ⟨{r}, fun _ => u₀, by simp, by simp, ?_, ?_, ?_, ?_⟩
      · intro x hx hxr
        simp at hx
        exact absurd hx hxr
      · intro x hx; simpa using hu₀
      · intro x hx y hy _; simp at hx hy; rw [hx, hy]
      · intro x hx y hy hxy
        simp at hx hy
        subst hx; subst hy
        exact False.elim (T.loopless.irrefl r hxy)
    | succ m ih =>
      rcases ih (by omega) with ⟨A, f, hA_card, hrA, hA_par, hA_U, hA_inj, hA_adj⟩
      have hrem_ne : (Finset.univ \ A).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨x, hx_rem, hx_min⟩ := Finset.exists_min_image (Finset.univ \ A) (fun z => T.dist z r) hrem_ne
      have hx_notA : x ∉ A := (Finset.mem_sdiff.mp hx_rem).2
      have hxr : x ≠ r := fun h => hx_notA (h ▸ hrA)
      have hpx_A : par x ∈ A := by
        by_contra hnot
        have hpx_rem : par x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        have hle := hx_min (par x) hpx_rem
        have hlt := hpar_dist hxr
        omega
      let y : Fin n := f (par x)
      have hyU : y ∈ U := hA_U (par x) hpx_A
      have hdeg_y : k ≤ (U.filter (G.Adj y)).card := hU_deg y hyU
      let used : Finset (Fin n) := (A.erase (par x)).image f
      have hused_card : used.card ≤ m := by
        calc used.card ≤ (A.erase (par x)).card := Finset.card_image_le
          _ = A.card - 1 := Finset.card_erase_of_mem hpx_A
          _ = m := by omega
      have hcand_ne : (U.filter (G.Adj y) \ used).Nonempty := by
        apply Finset.card_pos.mp
        have hle := Finset.card_sdiff_add_card_inter (U.filter (G.Adj y)) used
        have hinter : (U.filter (G.Adj y) ∩ used).card ≤ used.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      rcases hcand_ne with ⟨z, hz⟩
      have hz_filt : z ∈ U.filter (G.Adj y) := (Finset.mem_sdiff.mp hz).1
      have hz_not_used : z ∉ used := (Finset.mem_sdiff.mp hz).2
      have hzU : z ∈ U := (Finset.mem_filter.mp hz_filt).1
      have hyz : G.Adj y z := (Finset.mem_filter.mp hz_filt).2
      have hz_not_img : ∀ w ∈ A, f w ≠ z := by
        intro w hw hfw
        by_cases hwp : w = par x
        · subst hwp
          have hyy : G.Adj y y := by
            change G.Adj y (f (par x))
            rwa [hfw]
          exact G.loopless.irrefl y hyy
        · exact hz_not_used (Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwp, hw⟩, hfw⟩)
      let f' : Fin (k + 1) → Fin n := Function.update f x z
      refine ⟨insert x A, f', ?_, Finset.mem_insert_of_mem hrA, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hx_notA, hA_card]
      · intro w hw hwr
        rcases Finset.mem_insert.mp hw with hwx | hwA
        · rw [hwx]; exact Finset.mem_insert_of_mem hpx_A
        · exact Finset.mem_insert_of_mem (hA_par w hwA hwr)
      · intro w hw
        rcases Finset.mem_insert.mp hw with hwx | hwA
        · rw [hwx]; simp [f', hzU]
        · have hne : w ≠ x := fun h => hx_notA (h ▸ hwA)
          simp [f', hne, hA_U w hwA]
      · intro u hu v hv huv
        simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
        rcases hu with hux | huA <;> rcases hv with hvx | hvA
        · rw [hux, hvx]
        · have hne : v ≠ x := fun h => hx_notA (h ▸ hvA)
          rw [hux] at huv
          simp only [f', Function.update_self, Function.update_of_ne hne] at huv
          exact absurd huv.symm (hz_not_img v hvA)
        · have hne : u ≠ x := fun h => hx_notA (h ▸ huA)
          rw [hvx] at huv
          simp only [f', Function.update_self, Function.update_of_ne hne] at huv
          exact absurd huv (hz_not_img u huA)
        · have hne1 : u ≠ x := fun h => hx_notA (h ▸ huA)
          have hne2 : v ≠ x := fun h => hx_notA (h ▸ hvA)
          simp only [f', Function.update_of_ne hne1, Function.update_of_ne hne2] at huv
          exact hA_inj huA hvA huv
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with hux | huA <;> rcases Finset.mem_insert.mp hv with hvx | hvA
        · rw [hux, hvx] at huv
          exact False.elim (T.loopless.irrefl x huv)
        · have hne : v ≠ x := fun h => hx_notA (h ▸ hvA)
          rw [hux] at huv ⊢
          simp only [f', Function.update_self, Function.update_of_ne hne]
          rcases hedge_par huv with hpxv | hpvx
          · rw [← hpxv]; exact hyz.symm
          · exfalso
            have hvr : v ≠ r := by
              rintro rfl
              have : r = x := by simpa [par] using hpvx
              exact hxr this.symm
            have : x ∈ A := hpvx ▸ hA_par v hvA hvr
            exact hx_notA this
        · have hne : u ≠ x := fun h => hx_notA (h ▸ huA)
          rw [hvx] at huv ⊢
          simp only [f', Function.update_self, Function.update_of_ne hne]
          rcases hedge_par huv with hpux | hpxu
          · exfalso
            have hur : u ≠ r := by
              rintro rfl
              have : r = x := by simpa [par] using hpux
              exact hxr this.symm
            have : x ∈ A := hpux ▸ hA_par u huA hur
            exact hx_notA this
          · rw [← hpxu]; exact hyz
        · have hne1 : u ≠ x := fun h => hx_notA (h ▸ huA)
          have hne2 : v ≠ x := fun h => hx_notA (h ▸ hvA)
          simp only [f', Function.update_of_ne hne1, Function.update_of_ne hne2]
          exact hA_adj u huA v hvA huv
  rcases hstep_ind k le_rfl with ⟨A, f, hA_card, _, _, _, hA_inj, hA_adj⟩
  have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA_card)
  have hf_inj : Function.Injective f := fun u v huv =>
    hA_inj (by rw [hA_univ]; exact Finset.mem_univ u) (by rw [hA_univ]; exact Finset.mem_univ v) huv
  refine ⟨⟨⟨f, fun {u v} huv => hA_adj u (by rw [hA_univ]; exact Finset.mem_univ u)
    v (by rw [hA_univ]; exact Finset.mem_univ v) huv⟩, hf_inj⟩⟩

private lemma reduce_to_connected_component {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    ∃ (m : ℕ) (G' : SimpleGraph (Fin m)) (inst : DecidableRel G'.Adj),
      letI := inst
      k + 1 ≤ m ∧ m ≤ n ∧ G'.Connected ∧
      m ≤ 2 * (Finset.univ.filter fun v : Fin m => k ≤ G'.degree v).card ∧
      Nonempty (G'.Copy G) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  let V : G.ConnectedComponent → Finset (Fin n) :=
    fun c => Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c
  have hsum_V : ∑ c : G.ConnectedComponent, (V c).card = n := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset G.ConnectedComponent))
      (fun _ _ => Finset.mem_univ _)
    simpa [V] using hcard.symm
  have hsum_VS : ∑ c : G.ConnectedComponent, (V c ∩ S).card = S.card := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
      (s := S) (t := (Finset.univ : Finset G.ConnectedComponent))
      (fun _ _ => Finset.mem_univ _)
    have hcongr : ∀ c : G.ConnectedComponent,
        (S.filter fun v => G.connectedComponentMk v = c) = V c ∩ S := by
      intro c
      ext v
      simp [V, and_comm]
    simp_rw [hcongr] at hcard
    exact hcard.symm
  have hex_c : ∃ c : G.ConnectedComponent, (V c).card ≤ 2 * (V c ∩ S).card := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset G.ConnectedComponent).Nonempty :=
      ⟨G.connectedComponentMk ⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt : ∑ c : G.ConnectedComponent, 2 * (V c ∩ S).card <
        ∑ c : G.ConnectedComponent, (V c).card :=
      Finset.sum_lt_sum_of_nonempty hne fun c _ => hall c
    rw [← Finset.mul_sum, hsum_VS, hsum_V] at hlt
    change n ≤ 2 * S.card at hS
    omega
  rcases hex_c with ⟨c, hc_ineq⟩
  have hVc_ne : (V c).Nonempty := by
    refine Quot.inductionOn c fun v => ⟨v, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
  let m : ℕ := (V c).card
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr hVc_ne
  have hm_le_n : m ≤ n := by
    have := Finset.card_le_univ (V c)
    simpa [m] using this
  let e : Fin m ≃ {v : Fin n // v ∈ V c} :=
    (finCongr (Fintype.card_coe (V c)).symm).trans (Fintype.equivFin {v : Fin n // v ∈ V c}).symm
  let G' : SimpleGraph (Fin m) :=
    { Adj := fun i j => G.Adj (e i).1 (e j).1
      symm := ⟨fun _ _ h => SimpleGraph.Adj.symm h⟩
      loopless := ⟨fun i h => G.loopless.irrefl (e i).1 h⟩ }
  let inst : DecidableRel G'.Adj := fun i j => inferInstanceAs (Decidable (G.Adj (e i).1 (e j).1))
  let _ := inst
  have hG'_conn : G'.Connected := by
    refine SimpleGraph.Connected.mk (nonempty := ⟨⟨0, by omega⟩⟩) fun i j => ?_
    have hi : G.connectedComponentMk (e i).1 = c := (Finset.mem_filter.mp (e i).2).2
    have hj : G.connectedComponentMk (e j).1 = c := (Finset.mem_filter.mp (e j).2).2
    have hreach : G.Reachable (e i).1 (e j).1 :=
      SimpleGraph.ConnectedComponent.exact (hi.trans hj.symm)
    rcases hreach with ⟨p⟩
    have hlift : ∀ {u v : Fin n} (w : G.Walk u v) (hu : u ∈ V c) (hv : v ∈ V c),
        G'.Reachable (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
      intro u v w
      induction w with
      | nil => intro hu hv; exact SimpleGraph.Reachable.refl _
      | @cons u v z huv w ih =>
        intro hu hz
        have hv : v ∈ V c := by
          simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable huv.symm)).trans hu
        have hadj : G'.Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
          show G.Adj (e (e.symm ⟨u, hu⟩)).1 (e (e.symm ⟨v, hv⟩)).1
          simp [huv]
        exact hadj.reachable.trans (ih hv hz)
    have hres := hlift p (e i).2 (e j).2
    simpa using hres
  have hdeg_eq : ∀ i : Fin m, G'.degree i = G.degree (e i).1 := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact e.injective (Subtype.ext h)
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hwV : w ∈ V c := by
        have hi := (Finset.mem_filter.mp (e i).2).2
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hw.symm)).trans hi
      refine ⟨e.symm ⟨w, hwV⟩, ?_, by simp⟩
      rw [SimpleGraph.mem_neighborFinset]
      show G.Adj (e i).1 (e (e.symm ⟨w, hwV⟩)).1
      simpa using hw
  have hS'_card : (Finset.univ.filter fun i : Fin m => k ≤ G'.degree i).card = (V c ∩ S).card := by
    refine Finset.card_bij (fun i _ => (e i).1) ?_ ?_ ?_
    · intro i hi
      have hdi : k ≤ G'.degree i := (Finset.mem_filter.mp hi).2
      rw [hdeg_eq i] at hdi
      exact Finset.mem_inter.mpr ⟨(e i).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩⟩
    · intro i₁ _ i₂ _ h
      exact e.injective (Subtype.ext h)
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwV, hwS⟩
      have hdw : k ≤ G.degree w := (Finset.mem_filter.mp hwS).2
      refine ⟨e.symm ⟨w, hwV⟩, ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hdeg_eq, Equiv.apply_symm_apply]
      exact hdw
  have hS' : m ≤ 2 * (Finset.univ.filter fun i : Fin m => k ≤ G'.degree i).card := by
    rw [hS'_card]
    exact hc_ineq
  have hk_le_m : k + 1 ≤ m := by
    have hpos : 0 < (Finset.univ.filter fun i : Fin m => k ≤ G'.degree i).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
    have hdi : k ≤ G'.degree i := (Finset.mem_filter.mp hi).2
    have hlt : G'.degree i < m := by simpa [Fintype.card_fin] using G'.degree_lt_card_verts i
    omega
  have hcopy : Nonempty (G'.Copy G) :=
    ⟨⟨⟨fun i => (e i).1, fun h => h⟩, fun i j h => e.injective (Subtype.ext h)⟩⟩
  exact ⟨m, G', inst, hk_le_m, hm_le_n, hG'_conn, hS', hcopy⟩

private lemma internal_degree_sum_ge {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card ≤
      ∑ u ∈ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v),
        ((Finset.univ.filter fun v : Fin n => k ≤ G.degree v).filter (G.Adj u)).card := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  let R : Finset (Fin n) := Finset.univ.filter fun v : Fin n => ¬ k ≤ G.degree v
  have hLR : L.card + R.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun v : Fin n => k ≤ G.degree v)
    simpa [L, R] using h
  have hR_le_L : R.card ≤ L.card := by
    change n ≤ 2 * L.card at hS
    omega
  have hL_lb : L.card * k ≤ ∑ u ∈ L, G.degree u := by
    calc L.card * k = ∑ _u ∈ L, k := by simp
      _ ≤ ∑ u ∈ L, G.degree u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
  have hsplit_u : ∀ u : Fin n, into G L u + into G R u = G.degree u := by
    intro u
    have h := splitDegree G Finset.univ (fun v : Fin n => k ≤ G.degree v) u
    simpa [L, R, into_univ] using h
  have hsum_split : ∑ u ∈ L, G.degree u = (∑ u ∈ L, into G L u) + ∑ u ∈ L, into G R u := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (hsplit_u u).symm
  have hcross : ∑ u ∈ L, into G R u ≤ R.card * (k - 1) := by
    rw [transpose G L R]
    calc ∑ v ∈ R, into G L v ≤ ∑ v ∈ R, G.degree v := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [← into_univ G v]
          exact into_mono G (Finset.subset_univ L) v
      _ ≤ ∑ _v ∈ R, (k - 1) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hlt : ¬ k ≤ G.degree v := (Finset.mem_filter.mp hv).2
          omega
      _ = R.card * (k - 1) := by simp
  have hmul : R.card * (k - 1) ≤ L.card * (k - 1) := Nat.mul_le_mul_right (k - 1) hR_le_L
  have hsub : L.card * k = L.card * (k - 1) + L.card := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, mul_add, mul_one]
  change L.card ≤ ∑ u ∈ L, into G L u
  omega

end

theorem main : H1 → H2 → H3 → OMA.R_aist_loebl_komlos_sos_conjecture_R7.H2 := by
  classical
  intro hH1 hH2 hH3 n k hn hkn G _ hS T hT
  -- Step 1: Discharge `k = 0` trivially (`1 <= n`).
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨⟨⟨fun _ => ⟨0, by omega⟩, ?_⟩, ?_⟩⟩
    · intro x y hxy
      have hx : x = 0 := Fin.ext (by omega)
      have hy : y = 0 := Fin.ext (by omega)
      subst hx; subst hy
      exact False.elim (T.loopless.irrefl 0 hxy)
    · intro x y _
      exact Fin.ext (by omega)
  have hk1 : 1 ≤ k := by omega
  -- Step 2: Discharge all `T.diam <= 5` (including all `1 <= k <= 5`) via Piguet-Stein.
  by_cases hdiam : T.diam ≤ 5
  · exact lks_diam_le_five hk1 hn G hS T hT hdiam
  have hdiam6 : 6 ≤ T.diam := by omega
  have hk6 : 6 ≤ k := le_trans hdiam6 (tree_diam_le_edges hT)
  -- Step 3: Reduce to a connected component `G'` on `m >= k + 1` vertices.
  obtain ⟨m, G', inst', hkm, _, hG'_conn, hS', ⟨hcopy⟩⟩ := reduce_to_connected_component hn G hS
  let _ := inst'
  suffices hT' : Nonempty (T.Copy G') by
    rcases hT' with ⟨c⟩
    exact ⟨hcopy.comp c⟩
  -- Step 4: Discharge spanning component `m = k + 1`.
  by_cases hspan : m = k + 1
  · exact lks_spanning hspan G' hS' T hT
  have hm_ge : k + 2 ≤ m := by omega
  -- Step 5: Discharge any nonempty `k`-core subgraph via greedy tree embedding.
  by_cases hcore : ∀ U : Finset (Fin m), U.Nonempty → ∃ u ∈ U, (U.filter (G'.Adj u)).card < k
  · -- Step 6: Supply the sharp internal degree sum bound inside `S(G')` and split on `m` vs `2 * k`.
    have hint := internal_degree_sum_ge hk1 G' hS'
    rcases lt_trichotomy m (2 * k) with hlt | heq | hgt
    · exact hH1 m k hk6 hm_ge hlt G' hG'_conn hS' hcore hint T hT hdiam6
    · exact hH2 m k hk6 heq G' hG'_conn hS' hcore hint T hT hdiam6
    · exact hH3 m k hk6 hgt G' hG'_conn hS' hcore hint T hT hdiam6
  · push Not at hcore
    rcases hcore with ⟨U, hU_ne, hU_deg⟩
    exact embed_of_subgraph_min_degree G' U hU_ne hU_deg T hT

end OMA.R_aist_loebl_komlos_sos_conjecture_R7_H2_R1
