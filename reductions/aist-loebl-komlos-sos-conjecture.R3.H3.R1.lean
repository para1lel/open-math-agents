import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R3
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.Hall.Finite

-- Reduction aist-loebl-komlos-sos-conjecture.R3.H3.R1 of step aist-loebl-komlos-sos-conjecture.R3.H3
-- Credit: @para1lel

/-
Structural and extremal reduction of the diameter >= 6 core (R3.H3) of the
Loebl-Komlos-Sos conjecture (aist-loebl-komlos-sos-conjecture).

In main, we establish six unconditional theorems before splitting the reduced core:
1. Tree diameter bound (tree_diam_le_edges): T.diam <= k, so 6 <= T.diam forces 6 <= k.
2. Connected-component averaging (lks_reduce_connected, adapted from R1): reduces G
   to a connected component G' preserving the median degree condition.
3. Hall-loss elimination of n <= k + 3 (Cut.two_spare, Bazgan-Li-Wozniak 2000, adapted
   from R2.H2.R1): discharges all hosts with at most two spare vertices, forcing k + 4 <= n.
4. Full self-contained proof of the Erdos-Sos conjecture (erdos_sos_conjecture, via
   Riordan-Scott arXiv:2609.15893 Theorem 7 using binary tree edge-splits and swap /
   cut-flip involutions on permutations): forces sum_v deg(v) <= (k - 1) * n.
5. k-core elimination (lks_degenerate_or_copy, via greedy subtree embedding): forces G to
   be (k - 1)-degenerate (every nonempty U has a vertex with < k neighbors in U).
6. Internal high-degree edge bound (lks_internal_S_degree_bound, via (S, S^c) double
   counting from Erdos-Sos + median degree): forces n <= sum_{u in S} deg_S(u).

The remaining reduced instances split orthogonally into three standard regimes:
* H1: exact Loebl line (n = 2 * k);
* H2: strict dense interior (k + 4 <= n < 2 * k);
* H3: open sparse core (2 * k < n).
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R3_H3_R1

open Finset SimpleGraph

/-- Exact Loebl line (n = 2 * k) for the reduced connected, (k - 1)-degenerate,
Erdos-Sos-tight, internal-edge-bounded core with diameter >= 6. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 6 ≤ k → n = 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∑ v : Fin n, G.degree v) ≤ (k - 1) * n →
      (∀ U : Finset (Fin n), U.Nonempty →
        ∃ u ∈ U, (G.neighborFinset u ∩ U).card < k) →
      n ≤ ∑ u ∈ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v),
        (G.neighborFinset u ∩ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v)).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → 6 ≤ T.diam → Nonempty (T.Copy G)

/-- Strict dense interior (k + 4 <= n < 2 * k) for the reduced connected, (k - 1)-degenerate,
Erdos-Sos-tight, internal-edge-bounded core with diameter >= 6. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 6 ≤ k → k + 4 ≤ n → n < 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∑ v : Fin n, G.degree v) ≤ (k - 1) * n →
      (∀ U : Finset (Fin n), U.Nonempty →
        ∃ u ∈ U, (G.neighborFinset u ∩ U).card < k) →
      n ≤ ∑ u ∈ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v),
        (G.neighborFinset u ∩ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v)).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → 6 ≤ T.diam → Nonempty (T.Copy G)

/-- Open sparse core (2 * k < n) for the reduced connected, (k - 1)-degenerate,
Erdos-Sos-tight, internal-edge-bounded core with diameter >= 6. -/
def H3 : Prop :=
  ∀ (n k : ℕ), 6 ≤ k → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      (∑ v : Fin n, G.degree v) ≤ (k - 1) * n →
      (∀ U : Finset (Fin n), U.Nonempty →
        ∃ u ∈ U, (G.neighborFinset u ∩ U).card < k) →
      n ≤ ∑ u ∈ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v),
        (G.neighborFinset u ∩ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v)).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → 6 ≤ T.diam → Nonempty (T.Copy G)

section TreeDiam

/-- Any tree on k + 1 vertices has diameter at most k. -/
lemma tree_diam_le_edges {k : ℕ} (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    T.diam ≤ k := by
  have hediam : T.ediam ≤ (k : ℕ∞) := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path u v
    have hlen : p.support.length ≤ Fintype.card (Fin (k + 1)) := hp.support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_fin] at hlen
    have hple : p.length ≤ k := by omega
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hple)
  exact ENat.toNat_le_of_le_natCast hediam

end TreeDiam

section ConnectedReduction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/aist-loebl-komlos-sos-conjecture.R1.lean (via LTS Wiki)
lemma lks_reduce_connected {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj),
      G'.Connected ∧
      m ≤ 2 * (Finset.univ.filter fun v : Fin m => k ≤ G'.degree v).card ∧
      Nonempty (G'.Copy G) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hsum_univ :
      ∑ c : G.ConnectedComponent,
        (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card = n := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ G.connectedComponentMk
    simpa [Finset.card_univ, Fintype.card_fin] using h1
  have hsum_S :
      ∑ c : G.ConnectedComponent,
        (S.filter fun v : Fin n => G.connectedComponentMk v = c).card = S.card := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter S Finset.univ G.connectedComponentMk
    simpa using h1
  have hex_c : ∃ c : G.ConnectedComponent,
      (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card ≤
        2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c).card := by
    by_contra hno
    push Not at hno
    have hlt_sum :
        ∑ c : G.ConnectedComponent,
          2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c).card <
        ∑ c : G.ConnectedComponent,
          (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c).card := by
      have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0, hn⟩⟩
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hno c
    rw [← Finset.mul_sum, hsum_S, hsum_univ] at hlt_sum
    have hS_le : n ≤ 2 * S.card := by convert hS
    omega
  rcases hex_c with ⟨c₀, hc₀⟩
  let m : ℕ := Fintype.card c₀.supp
  let e : c₀.supp ≃ Fin m := Fintype.equivFin c₀.supp
  let G' : SimpleGraph (Fin m) := c₀.toSimpleGraph.comap e.symm
  have hm1 : 1 ≤ m := by
    obtain ⟨v₀, hv₀⟩ := c₀.nonempty_supp
    exact Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀⟩⟩
  let heIso : c₀.toSimpleGraph ≃g G' :=
    ⟨e, fun {u v} => by simp [G', Equiv.symm_apply_apply]⟩
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have hconn' : G'.Connected := by
    refine Connected.mk fun x y => ?_
    have hreach := c₀.connected_toSimpleGraph (e.symm x) (e.symm y)
    let hhom : c₀.toSimpleGraph →g G' :=
      ⟨e, fun {u v} h => by simpa [G', Equiv.symm_apply_apply] using h⟩
    have hmapped := hreach.map hhom
    dsimp only [hhom] at hmapped
    change G'.Reachable (e (e.symm x)) (e (e.symm y)) at hmapped
    rwa [e.apply_symm_apply, e.apply_symm_apply] at hmapped
  have hdeg_supp : ∀ v : c₀.supp, c₀.toSimpleGraph.degree v = G.degree v.1 := by
    intro v
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw ⊢
      exact hw
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwc : w ∈ c₀.supp := by
        rw [ConnectedComponent.mem_supp_iff]
        have hvc : G.connectedComponentMk v.1 = c₀ := (ConnectedComponent.mem_supp_iff _ _).mp v.2
        rw [← hvc]
        exact (ConnectedComponent.sound hw.reachable).symm
      refine ⟨⟨w, hwc⟩, ?_, rfl⟩
      rw [mem_neighborFinset]
      exact hw
  have hdeg' : ∀ u : Fin m, G'.degree u = G.degree (e.symm u).1 := by
    intro u
    have h1 : G'.degree u = c₀.toSimpleGraph.degree (e.symm u) := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw ⊢
        exact hw
      · intro a _ b _ hab
        exact e.symm.injective hab
      · intro w hw
        rw [mem_neighborFinset] at hw
        refine ⟨e w, ?_, e.symm_apply_apply w⟩
        rw [mem_neighborFinset]
        simpa [G', Equiv.symm_apply_apply] using hw
    rw [h1, hdeg_supp]
  have hm_card :
      m = (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    refine ⟨fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mp v.2⟩,
      fun v => ⟨v.1, (ConnectedComponent.mem_supp_iff _ _).mpr v.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hS'_card :
      (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card =
        (S.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := by
    refine Finset.card_bij (fun u _ => (e.symm u).1) ?_ ?_ ?_
    · intro u hu
      have hku : k ≤ G.degree (e.symm u).1 := by
        rw [← hdeg']
        exact (Finset.mem_filter.mp hu).2
      have hcu : G.connectedComponentMk (e.symm u).1 = c₀ :=
        (ConnectedComponent.mem_supp_iff _ _).mp (e.symm u).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku⟩, hcu⟩
    · intro a _ b _ hab
      exact e.symm.injective (Subtype.ext hab)
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvS, hvc⟩
      have hv_deg : k ≤ G.degree v := (Finset.mem_filter.mp hvS).2
      have hv_supp : v ∈ c₀.supp := (ConnectedComponent.mem_supp_iff _ _).mpr hvc
      refine ⟨e ⟨v, hv_supp⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hdeg', e.symm_apply_apply]
      exact hv_deg
  have hS' : m ≤ 2 * (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card := by
    calc
      m = (Finset.univ.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := hm_card
      _ ≤ 2 * (S.filter fun v : Fin n => G.connectedComponentMk v = c₀).card := hc₀
      _ = 2 * (Finset.univ.filter fun u : Fin m => k ≤ G'.degree u).card := by rw [hS'_card]
  have hcopy : Copy G' G :=
    (c₀.toSimpleGraph_hom.toCopy Subtype.val_injective).comp heIso.symm.toCopy
  exact ⟨m, hm1, G', inferInstance, hconn', hS', ⟨hcopy⟩⟩

end ConnectedReduction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/aist-loebl-komlos-sos-conjecture.R2.H2.R1.lean (via LTS Wiki)
namespace Cut
variable {W V : Type*}

/-- A total parent function, pointing to itself at the root. -/
theorem parents {T : SimpleGraph W} (ht : T.IsTree) (r : W) :
    ∃ p : W → W, p r = r ∧ ∀ x y, T.Adj x y → p x = y ∨ p y = x := by
  classical
  choose q hq hu using fun x => ht.existsUnique_path x r
  have down (x y : W) (e : T.Adj x y) (h : x ∉ (q y).support) :
      (q x).snd = y := by
    rw [← hu x _ ((hq y).cons (h := e) h)]
    exact Walk.snd_cons _ _
  refine ⟨fun x => (q x).snd, ?_, fun x y e => ?_⟩
  · change (q r).snd = r
    rw [← hu r _ Walk.IsPath.nil]
    rfl
  by_cases h : x ∈ (q y).support
  · have k := ht.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
      (hq y).reverse (hq x).reverse e.symm (by simpa using h)
    exact Or.inr (down y x e.symm (by simpa using k))
  exact Or.inl (down x y e h)

/-- The smallest total loss compatible with a Hall defect on a set of
size s is s times (b+1-s), which is at least b. -/
theorem loss_floor {b s : ℕ} (hs : 0 < s) (hb : s ≤ b) :
    b ≤ s * (b + 1 - s) := by
  have h : 1 * (b - s) ≤ s * (b - s) := Nat.mul_le_mul_right (b - s) hs
  rw [one_mul] at h
  rw [show b + 1 - s = (b - s) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

/-- The numerical criterion only uses list sizes, not disjointness. -/
theorem match_loss [DecidableEq V] (B : Finset W) (F : W → Finset V)
    (cost : W → ℕ) (avail : ∀ y ∈ B, B.card ≤ (F y).card + cost y)
    (small : ∑ y ∈ B, cost y < B.card) :
    ∃ g : ↥B → V, Function.Injective g ∧ ∀ y, g y ∈ F y.val := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun y : ↥B => F y.val)).mp
  intro S
  by_contra! h
  let J := S.image (fun y : ↥B => y.val)
  have sub : J ⊆ B := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  have eq : J.card = S.card := card_image_of_injective _ Subtype.val_injective
  have size := card_le_card sub
  have bad (y) (hy : y ∈ J) : B.card + 1 - J.card ≤ cost y := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have hl := card_le_card (subset_biUnion_of_mem (fun y : ↥B => F y.val) hz)
    have := avail z.val z.property
    omega
  have he : J.card * (B.card + 1 - J.card) ≤ ∑ y ∈ J, cost y := by
    rw [← sum_const_nat (s := J) (f := fun _ => B.card + 1 - J.card) (fun _ _ => rfl)]
    exact sum_le_sum bad
  exact small.not_ge (((loss_floor (by omega) size).trans he).trans (sum_le_sum_of_subset sub))

variable [Fintype W] [DecidableEq W] [DecidableEq V]

/-- Partial copy on a cover and an independent complement. -/
theorem glue {T : SimpleGraph W} {G : SimpleGraph V}
    (A : Finset W) (f : W → V) (inj : Set.InjOn f ↑A)
    (edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y))
    (cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A)
    (g : ↥(Aᶜ) → V) (gi : Function.Injective g)
    (free : ∀ y, g y ∉ A.image f)
    (compat : ∀ (y : ↥(Aᶜ)) (x : W), x ∈ A → T.Adj y.val x → G.Adj (g y) (f x)) :
    ∃ c : T.Copy G, ∀ x ∈ A, c x = f x := by
  let h (x : W) := if hx : x ∈ A then f x else g ⟨x, mem_compl.mpr hx⟩
  have old (x) (hx : x ∈ A) : h x = f x := dif_pos hx
  have new (x) (hx : x ∉ A) : h x = g ⟨x, mem_compl.mpr hx⟩ := dif_neg hx
  have sep (x y) (hx : x ∈ A) (hy : y ∉ A) : h x ≠ h y := by
    rw [old x hx, new y hy]
    exact fun e => free ⟨y, mem_compl.mpr hy⟩ (mem_image.mpr ⟨x, hx, e⟩)
  have hi : Function.Injective h := by
    intro x y e
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [old x hx, old y hy] at e
      exact inj hx hy e
    · exact (sep x y hx hy e).elim
    · exact (sep y x hy hx e.symm).elim
    · rw [new x hx, new y hy] at e
      exact congrArg Subtype.val (gi e)
  refine ⟨⟨⟨h, ?_⟩, hi⟩, old⟩
  intro x y e
  by_cases hx : x ∈ A
  · rw [old x hx]
    by_cases hy : y ∈ A
    · rw [old y hy]
      exact edge x hx y hy e
    rw [new y hy]
    exact (compat _ x hx e.symm).symm
  have hy := (cov x y e).resolve_left hx
  rw [new x hx, old y hy]
  exact compat _ y hy e

variable [Fintype V]

/-- A parent's neighbours occupy at most all other vertices in the image. -/
theorem outside_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Finset V) (x : V) (hx : x ∈ U) (b : ℕ)
    (deg : U.card + b ≤ G.degree x + 1) :
    b + (Uᶜ \ G.neighborFinset x).card ≤ Uᶜ.card := by
  have sub : G.neighborFinset x ⊆ (U.erase x) ∪ (Uᶜ ∩ G.neighborFinset x) := by
    intro y hy
    by_cases h : y ∈ U
    · exact mem_union_left _ (mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hy).ne.symm, h⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_compl.mpr h, hy⟩)
  have k := (card_le_card sub).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree, card_erase_of_mem hx] at k
  have m : 0 < U.card := card_pos.mpr ⟨_, hx⟩
  have z := card_sdiff_add_card_inter Uᶜ (G.neighborFinset x)
  omega

/-- A cut criterion with nonuniform losses. -/
theorem cover_extend {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : T.IsTree) (A : Finset W) (f : W → V) (r : W)
    (inj : Set.InjOn f ↑A)
    (edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y))
    (cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A)
    (space : Fintype.card W ≤ Fintype.card V)
    (deg : ∀ x ∈ A, Fintype.card W ≤ G.degree (f x) + 1)
    (budget : ∑ x ∈ A.erase r, ((A.image f)ᶜ \ G.neighborFinset (f x)).card < Aᶜ.card) :
    ∃ c : T.Copy G, ∀ x ∈ A, c x = f x := by
  classical
  obtain ⟨p, pr, adj⟩ := parents ht r
  let U := A.image f
  let B := Aᶜ
  let D (x : W) := Uᶜ \ G.neighborFinset (f x)
  let C (y : W) := (A.erase r).filter fun x => p x = y
  let cost (y : W) := ∑ x ∈ C y, (D x).card
  let P (y : W) := if p y ∈ A then D (p y) else ∅
  let F (y : W) := Uᶜ \ (P y ∪ (C y).biUnion D)
  have his : U.card = A.card := card_image_iff.mpr inj
  have htotal : U.card + B.card = Fintype.card W := by
    rw [his]
    exact card_add_card_compl A
  have hbase (y : W) : B.card + (P y).card ≤ Uᶜ.card := by
    unfold P
    split
    next hy =>
      exact outside_bound (G := G) U (f (p y)) (mem_image_of_mem f hy) B.card
        (htotal.le.trans (deg _ hy))
    next =>
      rw [card_empty]
      have := card_add_card_compl U
      omega
  have avail (y : W) (_ : y ∈ B) : B.card ≤ (F y).card + cost y := by
    have h : (P y ∪ (C y).biUnion D).card ≤ (P y).card + cost y :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have h' : Uᶜ ⊆ F y ∪ (P y ∪ (C y).biUnion D) := by
      intro z hz
      by_cases e : z ∈ P y ∪ (C y).biUnion D
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hz, e⟩)
    have := (card_le_card h').trans (card_union_le _ _)
    have := hbase y
    omega
  have small : ∑ y ∈ B, cost y < B.card := by
    have hu : ∑ y, cost y = ∑ x ∈ A.erase r, (D x).card :=
      sum_fiberwise _ p (fun x => (D x).card)
    exact lt_of_le_of_lt (sum_le_sum_of_subset (f := cost) (subset_univ B))
      (hu.trans_lt budget)
  obtain ⟨g, gi, ga⟩ := match_loss B F cost avail small
  refine glue A f inj edge cov g gi (fun y => mem_compl.mp (mem_sdiff.mp (ga y)).1) ?_
  intro y x hx e
  obtain ⟨hu, hnot⟩ := mem_sdiff.mp (ga y)
  by_contra h
  have hdx : g y ∈ D x := mem_sdiff.mpr ⟨hu, fun t => h ((G.mem_neighborFinset _ _).mp t).symm⟩
  apply hnot
  rw [mem_union]
  rcases adj y.val x e with hxy | hxy
  · left
    simpa [P, hxy, hx] using hdx
  right
  have ne : x ≠ r := by
    rintro rfl
    exact (mem_compl.mp y.property) ((pr.symm.trans hxy) ▸ hx)
  exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨ne, hx⟩, hxy⟩, hdx⟩

/-- A two-colour class with at most half the vertices. -/
theorem small_side {T : SimpleGraph W} (ht : T.IsTree) :
    ∃ A : Finset W, A.card ≤ Aᶜ.card ∧ ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A) := by
  classical
  let c := ht.coloringTwo
  let A := univ.filter fun x => c x = 0
  have part (x y : W) (h : T.Adj x y) : x ∈ A ↔ y ∉ A := by
    have e := c.valid h
    have ne : (c x).val ≠ (c y).val := fun u => e (Fin.ext u)
    simp only [A, mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega
  by_cases l : A.card ≤ Aᶜ.card
  · exact ⟨A, l, part⟩
  refine ⟨Aᶜ, by rw [compl_compl]; omega, fun x y h => ?_⟩
  simp only [mem_compl, part x y h]

/-- A certificate for every order using slack on the smaller colour class. -/
theorem side_of_slack {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (space : Fintype.card W ≤ Fintype.card V)
    (many : A.card ≤ (univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card)
    (slack : (A.card - 1) * (Fintype.card V - Fintype.card W) < Aᶜ.card) :
    Nonempty (T.Copy G) := by
  classical
  let H := univ.filter fun x => Fintype.card W ≤ G.degree x + 1
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := ↥A) (β := ↥H)
    (by simpa only [Fintype.card_coe] using many)
  obtain ⟨w⟩ := ht.connected.nonempty
  have : Nonempty V := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨w⟩) space)
  let f (x : W) := if hx : x ∈ A then (j ⟨x, hx⟩).val else Classical.choice this
  have inj : Set.InjOn f ↑A := by
    intro x hx y hy e
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [f, dif_pos hx, dif_pos hy] at e
    exact congrArg Subtype.val (j.injective (Subtype.ext e))
  have deg (x : W) (hx : x ∈ A) : Fintype.card W ≤ G.degree (f x) + 1 := by
    rw [show f x = (j ⟨x, hx⟩).val from dif_pos hx]
    exact (mem_filter.mp (j ⟨x, hx⟩).property).2
  have root : ∃ r : W, (A.erase r).card = A.card - 1 := by
    by_cases a : A.Nonempty
    · obtain ⟨r, hr⟩ := a
      exact ⟨r, card_erase_of_mem hr⟩
    exact ⟨w, by simp [not_nonempty_iff_eq_empty.mp a]⟩
  obtain ⟨r, hr⟩ := root
  have hcost (x : W) (hx : x ∈ A.erase r) :
      ((A.image f)ᶜ \ G.neighborFinset (f x)).card ≤ Fintype.card V - Fintype.card W := by
    have he := (mem_erase.mp hx).2
    have hcard := card_image_iff.mpr inj
    have ua := card_add_card_compl A
    have uv := card_add_card_compl (A.image f)
    have := outside_bound (G := G) (A.image f) (f x) (mem_image_of_mem f he)
      Aᶜ.card (by rw [hcard, ua]; exact deg x he)
    omega
  have sum := sum_le_card_nsmul (A.erase r)
    (fun x => ((A.image f)ᶜ \ G.neighborFinset (f x)).card) _ hcost
  rw [smul_eq_mul, hr] at sum
  have edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y) :=
    fun x hx y hy e => ((part x y e).mp hx hy).elim
  have cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A :=
    fun x y e => or_iff_not_imp_right.mpr ((part x y e).mpr)
  obtain ⟨c, _⟩ := cover_extend ht A f r inj edge cov space deg (sum.trans_lt slack)
  exact ⟨c⟩

/-- Exact LKS for all hosts with at most one spare position. -/
theorem near_spanning (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k + 2)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  have ex : (univ.filter fun v => k ≤ G.degree v).Nonempty := card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := ex
  have hkv := (mem_filter.mp hv).2
  have hx := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at hx
  obtain ⟨A, small, part⟩ := small_side ht
  have count := card_add_card_compl A
  rw [Fintype.card_fin] at count
  apply side_of_slack ht A part
  · simp only [Fintype.card_fin]
    omega
  · simp only [Fintype.card_fin, Nat.succ_le_succ_iff]
    omega
  · simp only [Fintype.card_fin]
    have h : n - (k + 1) ≤ 1 := by omega
    have h' := Nat.mul_le_mul_left (A.card - 1) h
    rw [Nat.mul_one] at h'
    omega

end Cut

namespace Cut
variable {W V : Type*}

/-- Excluding singleton and full-set obstructions doubles the loss threshold. -/
theorem match_profile [DecidableEq V] (B : Finset W) (F : W → Finset V)
    (cost : W → ℕ) (avail : ∀ y ∈ B, B.card ≤ (F y).card + cost y)
    (ban : ∀ J ⊆ B, 2 ≤ J.card → J.card < B.card →
      2 * (B.card - 1) ≤ J.card * (B.card + 1 - J.card) →
      J.card * (B.card + 1 - J.card) ≤ ∑ y ∈ B, cost y →
      (∀ y ∈ J, B.card + 1 - J.card ≤ cost y) → False)
    (ne : ∀ y ∈ B, (F y).Nonempty) (full : ∃ y ∈ B, B.card ≤ (F y).card) :
    ∃ g : ↥B → V, Function.Injective g ∧ ∀ y, g y ∈ F y.val := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun y : ↥B => F y.val)).mp
  intro S
  by_contra! h
  let J := S.image (fun y : ↥B => y.val)
  have sub : J ⊆ B := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  have eq : J.card = S.card := card_image_of_injective _ Subtype.val_injective
  have bad (y) (hy : y ∈ J) : (F y).card < J.card := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    rw [eq]
    exact (card_le_card (subset_biUnion_of_mem (fun y : ↥B => F y.val) hz)).trans_lt h
  have hJ : 2 ≤ J.card := by
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < J.card by omega)
    have := card_pos.mpr (ne y (sub hy))
    have := bad y hy
    omega
  have hB : J.card < B.card := by
    by_contra! hl
    obtain ⟨y, hy, he⟩ := full
    have e := eq_of_subset_of_card_le sub hl
    have := bad y (e.symm ▸ hy)
    have := card_le_card sub
    omega
  have lo : 2 * (B.card - 1) ≤ J.card * (B.card + 1 - J.card) := by
    have u := Nat.mul_le_mul_right (B.card - 1 - J.card) hJ
    rw [show B.card + 1 - J.card = B.card - 1 - J.card + 2 by omega, Nat.mul_add]
    omega
  have he : J.card * (B.card + 1 - J.card) ≤ ∑ y ∈ J, cost y := by
    rw [← sum_const_nat (s := J) (f := fun _ => B.card + 1 - J.card) (fun _ _ => rfl)]
    apply sum_le_sum
    intro y hy
    have := bad y hy
    have := avail y (sub hy)
    omega
  apply ban J sub hJ hB lo (he.trans (sum_le_sum_of_subset sub))
  intro y hy
  have := bad y hy
  have := avail y (sub hy)
  omega

variable [DecidableEq W] [DecidableEq V]

theorem saving_pair (A : Finset W) (D : W → Finset V) (d : ℕ)
    (many : 1 < A.card) (cap : ∀ x ∈ A, (D x).card ≤ d)
    (save : (A.biUnion D).card < A.card * d) :
    ∃ x ∈ A, ∃ z ∈ A, x ≠ z ∧ (D x ∪ D z).card < 2 * d := by
  classical
  by_contra! h
  have tight (x) (hx : x ∈ A) : (D x).card = d := by
    obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp many
    obtain ⟨z, hz, ne⟩ : ∃ z ∈ A, x ≠ z := by
      by_cases hx' : x = u
      · exact ⟨v, hv, hx' ▸ uv⟩
      exact ⟨u, hu, hx'⟩
    have := h x hx z hz ne
    have := card_union_le (D x) (D z)
    have := cap x hx
    have := cap z hz
    omega
  have pair : (↑A : Set W).PairwiseDisjoint D := by
    intro x hx y hy n
    have := h x hx y hy n
    have := card_union_add_card_inter (D x) (D y)
    have := cap x hx
    have := cap y hy
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  rw [card_biUnion pair, sum_const_nat tight] at save
  exact save.false

theorem saving_union (A : Finset W) (D : W → Finset V) (d : ℕ)
    (cap : ∀ x ∈ A, (D x).card ≤ d)
    {x z : W} (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z)
    (pair : (D x ∪ D z).card < 2 * d) : (A.biUnion D).card < A.card * d := by
  let B := (A.erase x).erase z
  have sz : B.card + 2 = A.card := by
    have h := card_erase_add_one hx
    have h' := card_erase_add_one (mem_erase.mpr ⟨ne.symm, hz⟩ : z ∈ A.erase x)
    unfold B
    omega
  have sub : A.biUnion D ⊆ (D x ∪ D z) ∪ B.biUnion D := by
    intro t ht
    obtain ⟨i, hi, hit⟩ := mem_biUnion.mp ht
    by_cases a : i = x
    · exact mem_union_left _ (mem_union_left _ (a ▸ hit))
    by_cases b : i = z
    · exact mem_union_left _ (mem_union_right _ (b ▸ hit))
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_erase.mpr ⟨b, mem_erase.mpr ⟨a, hi⟩⟩, hit⟩)
  have u := (card_le_card sub).trans (card_union_le _ _)
  have v := card_biUnion_le_card_mul B D d
    (fun i hi => cap i (mem_of_mem_erase (mem_of_mem_erase hi)))
  rw [← sz, Nat.add_mul]
  omega

end Cut

namespace Cut
variable {W V : Type*} [Fintype V]

/-- Some vertex sees the entire selected high side, by double counting. -/
theorem common_pivot {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : Finset V) (a k : ℕ) (pos : 0 < Fintype.card V)
    (med : Fintype.card V ≤ 2 * H.card) (hi : ∀ x ∈ H, k ≤ G.degree x)
    (room : 2 * a ≤ k + 1) :
    ∃ v : V, a ≤ (H.filter fun x => G.Adj x v).card := by
  by_contra! h
  have ha : 1 ≤ a := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
    have := h v
    omega
  have e : H.card * k ≤ (univ : Finset V).card * (a - 1) := by
    apply card_mul_le_card_mul G.Adj
    · intro x hx
      have he : bipartiteAbove G.Adj univ x = G.neighborFinset x := by
        ext y
        simp [mem_bipartiteAbove]
      rw [he, card_neighborFinset_eq_degree]
      exact hi x hx
    intro v _
    exact Nat.le_sub_one_of_lt (h v)
  rw [card_univ] at e
  have hp : 0 < H.card := by omega
  have f := e.trans (Nat.mul_le_mul_right _ med)
  rw [Nat.mul_comm 2, Nat.mul_assoc] at f
  have := Nat.le_of_mul_le_mul_left f hp
  omega

variable [DecidableEq W]

lemma swap_mem {A : Finset W} {u v t : W} (hu : u ∈ A) (hv : v ∈ A) (ht : t ∈ A) :
    Equiv.swap u v t ∈ A := by
  by_cases a : t = u
  · rw [a, Equiv.swap_apply_left]
    exact hv
  by_cases b : t = v
  · rw [b, Equiv.swap_apply_right]
    exact hu
  rwa [Equiv.swap_apply_of_ne_of_ne a b]

lemma swap_two {A : Finset W} {x z i j : W}
    (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z)
    (hi : i ∈ A) (hj : j ∈ A) (ij : i ≠ j) :
    ∃ σ : Equiv.Perm W, (∀ u ∈ A, σ u ∈ A) ∧ σ x = i ∧ σ z = j := by
  let τ := Equiv.swap x i
  have tx : τ x = i := Equiv.swap_apply_left _ _
  have ti : i ≠ τ z := tx ▸ (τ.injective.ne ne)
  refine ⟨τ.trans (Equiv.swap (τ z) j), fun u hu =>
    swap_mem (swap_mem hx hi hz) hj (swap_mem hx hi hu), ?_, ?_⟩
  · rw [Equiv.trans_apply, tx, Equiv.swap_apply_of_ne_of_ne ti ij]
  exact Equiv.swap_apply_left _ _

end Cut

namespace Cut
variable {W V : Type*} [DecidableEq W] [DecidableEq V]

theorem align {A C : Finset W} (sub : C ⊆ A) (hc : 1 < C.card)
    (f : W → V) (inj : Set.InjOn f ↑A) (D : V → Finset V) (d : ℕ)
    (cap : ∀ i ∈ A, (D (f i)).card ≤ d)
    (save : (A.biUnion fun i => D (f i)).card < A.card * d) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = A.image f ∧
      (C.biUnion fun x => D (g x)).card < C.card * d := by
  obtain ⟨i, hi, j, hj, ij, pair⟩ := saving_pair A _ d
    (hc.trans_le (card_le_card sub)) cap save
  obtain ⟨x, hx, z, hz, xz⟩ := one_lt_card.mp hc
  obtain ⟨σ, mem, si, sj⟩ := swap_two (sub hx) (sub hz) xz hi hj ij
  let g (u : W) := f (σ u)
  have gi : Set.InjOn g ↑A := fun u hu v hv e =>
    σ.injective (inj (mem u hu) (mem v hv) e)
  have eq : A.image g = A.image f := by
    apply eq_of_subset_of_card_le
    · intro v h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨σ u, mem u hu, rfl⟩
    rw [card_image_of_injOn gi, card_image_of_injOn inj]
  refine ⟨g, gi, eq, saving_union _ _ d (fun u hu => cap _ (mem u (sub hu))) hx hz xz ?_⟩
  simpa only [g, si, sj] using pair

variable [Fintype V] [Fintype W]

theorem finish_side {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj] (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (f : W → V) (inj : Set.InjOn f ↑A)
    (v : V) (common : ∀ x ∈ A, G.Adj (f x) v)
    (d : ℕ) (hs : Fintype.card V = Fintype.card W + d)
    (miss : ∀ x ∈ A, ((A.image f)ᶜ \ G.neighborFinset (f x)).card ≤ d)
    (leaf : ∃ y ∈ Aᶜ, T.degree y = 1)
    (ban : ∀ J ⊆ Aᶜ, 2 ≤ J.card → J.card < Aᶜ.card →
      J.card * (Aᶜ.card + 1 - J.card) < (∑ y ∈ Aᶜ, (T.degree y - 1)) * d → False)
    (save : 2 * (Aᶜ.card - 1) ≤ (∑ y ∈ Aᶜ, (T.degree y - 1)) * d →
      ∃ y ∈ Aᶜ, 1 < T.degree y ∧
        ((T.neighborFinset y).biUnion fun x => (A.image f)ᶜ \ G.neighborFinset (f x)).card
          < T.degree y * d) :
    Nonempty (T.Copy G) := by
  let B := Aᶜ
  let U := A.image f
  let D (x : W) := Uᶜ \ G.neighborFinset (f x)
  let M (y : W) := (T.neighborFinset y).biUnion D
  let F (y : W) := Uᶜ \ M y
  let cost (y : W) := (M y).card - d
  have outside : Uᶜ.card = B.card + d := by
    have := card_add_card_compl U
    have : U.card = A.card := card_image_of_injOn inj
    have : A.card + B.card = Fintype.card W := card_add_card_compl A
    omega
  have comp (y : W) (hy : y ∈ B) (x : W) (hx : x ∈ T.neighborFinset y) : x ∈ A :=
    (part x y ((T.mem_neighborFinset _ _).mp hx).symm).mpr (mem_compl.mp hy)
  have avail (y) (_ : y ∈ B) : B.card ≤ (F y).card + cost y := by
    have m : M y ⊆ Uᶜ := by
      intro u hu
      obtain ⟨x, _, e⟩ := mem_biUnion.mp hu
      exact (mem_sdiff.mp e).1
    have e : (F y).card + (M y).card = Uᶜ.card := card_sdiff_add_card_eq_card m
    unfold cost
    omega
  have cap (y) (hy : y ∈ B) : cost y ≤ (T.degree y - 1) * d := by
    have e := card_biUnion_le_card_mul (T.neighborFinset y) D d
      (fun x hx => miss x (comp y hy x hx))
    rw [card_neighborFinset_eq_degree] at e
    change (M y).card ≤ T.degree y * d at e
    unfold cost
    rw [Nat.sub_mul, one_mul]
    omega
  have small (h : 2 * (B.card - 1) ≤ (∑ y ∈ B, (T.degree y - 1)) * d) :
      ∑ y ∈ B, cost y < (∑ y ∈ B, (T.degree y - 1)) * d := by
    rw [sum_mul]
    refine sum_lt_sum cap ?_
    obtain ⟨y, hy, hd, e⟩ := save h
    refine ⟨y, hy, ?_⟩
    change (M y).card < T.degree y * d at e
    unfold cost
    rw [Nat.sub_mul, one_mul]
    have hk := Nat.mul_le_mul_right d (show 2 ≤ T.degree y from hd)
    omega
  have all : ∀ y ∈ B, (F y).Nonempty := by
    intro y hy
    refine ⟨v, mem_sdiff.mpr ⟨mem_compl.mpr ?_, ?_⟩⟩
    · intro h
      obtain ⟨x, hx, e⟩ := mem_image.mp h
      exact (common x hx).ne e
    intro h
    obtain ⟨x, hx, hv⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp hv).2 ((G.mem_neighborFinset _ _).mpr (common x (comp y hy x hx)))
  have full : ∃ y ∈ B, B.card ≤ (F y).card := by
    obtain ⟨y, hy, h⟩ := leaf
    have e := cap y hy
    rw [h] at e
    simp only [Nat.sub_self, zero_mul] at e
    exact ⟨y, hy, by have := avail y hy; omega⟩
  have rule (J : Finset W) (sub : J ⊆ B) (sj : 2 ≤ J.card) (lj : J.card < B.card)
      (lo : 2 * (B.card - 1) ≤ J.card * (B.card + 1 - J.card))
      (hi : J.card * (B.card + 1 - J.card) ≤ ∑ y ∈ B, cost y)
      (_ : ∀ y ∈ J, B.card + 1 - J.card ≤ cost y) : False := by
    have weak : (∑ y ∈ B, cost y) ≤ (∑ y ∈ B, (T.degree y - 1)) * d := by
      rw [sum_mul]
      exact sum_le_sum cap
    exact ban J sub sj lj (hi.trans_lt (small (lo.trans (hi.trans weak))))
  obtain ⟨g, gi, ok⟩ := match_profile B F cost avail rule all full
  have edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y) :=
    fun x hx y hy e => ((part x y e).mp hx hy).elim
  have cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A :=
    fun x y e => or_iff_not_imp_right.mpr ((part x y e).mpr)
  have compat (y : ↥B) (x : W) (_ : x ∈ A) (h : T.Adj y.val x) : G.Adj (g y) (f x) := by
    obtain ⟨hu, hnot⟩ := mem_sdiff.mp (ok y)
    by_contra hn
    apply hnot
    exact mem_biUnion.mpr ⟨x, (T.mem_neighborFinset _ _).mpr h,
      mem_sdiff.mpr ⟨hu, fun t => hn ((G.mem_neighborFinset _ _).mp t).symm⟩⟩
  obtain ⟨c, _⟩ := glue A f inj edge cov g gi (fun y => mem_compl.mp (mem_sdiff.mp (ok y)).1) compat
  exact ⟨c⟩

/-- Double the admissible product of side size minus one and spare positions. -/
theorem double_slack {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card)
    (space : Fintype.card W ≤ Fintype.card V)
    (med : Fintype.card V ≤ 2 * (univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card)
    (slack : (A.card - 1) * (Fintype.card V - Fintype.card W) ≤ 2 * (Aᶜ.card - 1)) :
    Nonempty (T.Copy G) := by
  classical
  let H := univ.filter fun x => Fintype.card W ≤ G.degree x + 1
  let d := Fintype.card V - Fintype.card W
  let B := Aᶜ
  change A.card ≤ B.card at small
  have order : A.card + B.card = Fintype.card W := card_add_card_compl A
  have hs : Fintype.card V = Fintype.card W + d := by unfold d; omega
  have pos := Fintype.card_pos_iff.mpr ht.connected.nonempty
  by_cases large : 1 < A.card
  swap
  · apply side_of_slack ht A part space (by omega)
    rw [show A.card - 1 = 0 by omega, zero_mul]
    change 0 < B.card
    omega
  have bt : 1 < B.card := large.trans_le small
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hi : ∀ x ∈ H, Fintype.card W - 1 ≤ G.degree x := by
    intro x hx
    have h : Fintype.card W ≤ G.degree x + 1 := (mem_filter.mp hx).2
    omega
  obtain ⟨v, hv⟩ := common_pivot H A.card _ (pos.trans_le space) med hi (by omega)
  let K := H.filter fun x => G.Adj x v
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := ↥A) (β := ↥K)
    (by simpa only [Fintype.card_coe] using hv)
  let f (x : W) := if hx : x ∈ A then (j ⟨x, hx⟩).val else v
  have inj : Set.InjOn f ↑A := by
    intro x hx y hy e
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [f, dif_pos hx, dif_pos hy] at e
    exact congrArg Subtype.val (j.injective (Subtype.ext e))
  let U := A.image f
  have haveK : U ⊆ K := by
    intro t ht'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht'
    rw [show f x = (j ⟨x, hx⟩).val from dif_pos hx]
    exact (j ⟨x, hx⟩).property
  have cU : U.card = A.card := card_image_of_injOn inj
  have cV : Uᶜ.card = B.card + d := by have := card_add_card_compl U; omega
  let D (u : V) := Uᶜ \ G.neighborFinset u
  have cap (u : V) (hu : u ∈ U) : (D u).card ≤ d := by
    have h : Fintype.card W ≤ G.degree u + 1 :=
      (mem_filter.mp (mem_filter.mp (haveK hu)).1).2
    have e := outside_bound (G := G) U u hu B.card (by omega)
    unfold D
    omega
  have common (u : V) (hu : u ∈ U) : G.Adj u v := (mem_filter.mp (haveK hu)).2
  have bi : T.IsBipartiteWith ↑B ↑A := by
    constructor
    · exact Set.disjoint_left.mpr (fun _ h1 h2 => mem_compl.mp h1 h2)
    intro x y e
    by_cases hx : x ∈ A
    · exact .inr ⟨hx, mem_compl.mpr ((part x y e).mp hx)⟩
    exact .inl ⟨mem_compl.mpr hx, (part y x e.symm).mpr hx⟩
  have sum : (∑ y ∈ B, T.degree y) + 1 = A.card + B.card := by
    rw [isBipartiteWith_sum_degrees_eq_card_edges bi, ht.card_edgeFinset, order]
  have one (y : W) (_ : y ∈ B) : 1 ≤ T.degree y := by
    obtain ⟨u, hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨u, (T.mem_neighborFinset _ _).mpr hu⟩
  have excess : (∑ y ∈ B, (T.degree y - 1)) = A.card - 1 := by
    rw [sum_tsub_distrib B one, sum_const_nat (m := 1) (fun _ _ => rfl), mul_one]
    omega
  have leaf : ∃ y ∈ B, T.degree y = 1 := by
    by_contra! bad
    have e : (∑ _y ∈ B, 2) ≤ ∑ y ∈ B, T.degree y :=
      sum_le_sum fun y hy => by have := one y hy; have := bad y hy; omega
    rw [sum_const_nat (m := 2) (fun _ _ => rfl)] at e
    omega
  have choose : ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      (2 * (B.card - 1) ≤ (A.card - 1) * d →
        ∃ y ∈ B, 1 < T.degree y ∧
          ((T.neighborFinset y).biUnion fun x => D (g x)).card < T.degree y * d) := by
    by_cases eq : 2 * (B.card - 1) ≤ (A.card - 1) * d
    swap
    · exact ⟨f, inj, rfl, fun h => (eq h).elim⟩
    obtain ⟨y, hy, deg⟩ : ∃ y ∈ B, 1 < T.degree y := by
      by_contra! bad
      have := sum_le_card_nsmul B (fun y => T.degree y) 1 bad
      rw [smul_eq_mul, mul_one] at this
      omega
    have sub : T.neighborFinset y ⊆ A := isBipartiteWith_neighborFinset_subset bi hy
    have sv : (A.biUnion fun x => D (f x)).card < A.card * d := by
      have hv' : v ∉ U := fun h => (common v h).ne rfl
      have sub' : (A.biUnion fun x => D (f x)) ⊆ Uᶜ.erase v := by
        intro t ht'
        obtain ⟨x, hx, h⟩ := mem_biUnion.mp ht'
        have a : G.Adj (f x) v := common _ (mem_image_of_mem f hx)
        exact mem_erase.mpr ⟨fun et => (mem_sdiff.mp h).2
          ((G.mem_neighborFinset _ _).mpr (et.symm ▸ a)), (mem_sdiff.mp h).1⟩
      have u := card_le_card sub'
      rw [card_erase_of_mem (mem_compl.mpr hv'), cV] at u
      rw [Nat.sub_mul, one_mul] at eq
      omega
    have big : 1 < (T.neighborFinset y).card := by rwa [card_neighborFinset_eq_degree]
    obtain ⟨g, gi, ge, gs⟩ := align sub big f inj D d
      (fun x hx => cap (f x) (mem_image_of_mem f hx)) sv
    rw [card_neighborFinset_eq_degree] at gs
    exact ⟨g, gi, ge, fun _ => ⟨y, hy, deg, gs⟩⟩
  obtain ⟨g, gi, ge, gs⟩ := choose
  have mem (x : W) (hx : x ∈ A) : g x ∈ U := ge ▸ mem_image_of_mem g hx
  apply finish_side A part g gi v (fun x hx => common _ (mem x hx)) d hs _ leaf
  · rw [excess]
    intro J _ hJ hj h
    have u := Nat.mul_le_mul_right (Aᶜ.card - 1 - J.card) hJ
    rw [show Aᶜ.card + 1 - J.card = Aᶜ.card - 1 - J.card + 2 by omega, Nat.mul_add] at h
    change (A.card - 1) * d ≤ 2 * (Aᶜ.card - 1) at slack
    omega
  · rw [excess, ge]
    exact gs
  · rw [ge]
    exact fun x hx => cap _ (mem x hx)

/-- Exact LKS for all hosts with at most two spare positions (n <= k + 3). -/
theorem two_spare (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k + 3)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  by_cases hn' : n ≤ k + 2
  · exact near_spanning n k hn hn' G med T ht
  obtain ⟨A, small, part⟩ := small_side ht
  apply double_slack ht A part small
  · simp only [Fintype.card_fin]
    omega
  · simpa only [Fintype.card_fin, Nat.succ_le_succ_iff] using med
  · simp only [Fintype.card_fin]
    rw [show n - (k + 1) = 2 by omega]
    omega

end Cut

section ErdosSosAndDegeneracy

/-- Splitting a connected subset U of an acyclic graph T across an internal edge (r, c)
produces two disjoint connected subtrees U1 (rooted at c) and U2 (rooted at r) whose sole
crossing edge in T is (c, r). -/
lemma acyclic_edge_split {W : Type*} [DecidableEq W]
    {T : SimpleGraph W} (hAcyc : T.IsAcyclic)
    {U : Finset W} {r c : W} (hr : r ∈ U) (hc : c ∈ U) (hrc : T.Adj r c)
    (hconn : ∀ x ∈ U, ∃ p : T.Walk x r, ∀ v ∈ p.support, v ∈ U) :
    ∃ U1 U2 : Finset W,
      U1 ⊆ U ∧ U2 ⊆ U ∧ Disjoint U1 U2 ∧ U1 ∪ U2 = U ∧
      c ∈ U1 ∧ r ∈ U2 ∧
      (∀ x ∈ U1, ∃ p : T.Walk x c, ∀ v ∈ p.support, v ∈ U1) ∧
      (∀ x ∈ U2, ∃ p : T.Walk x r, ∀ v ∈ p.support, v ∈ U2) ∧
      (∀ x ∈ U1, ∀ y ∈ U2, T.Adj x y → x = c ∧ y = r) := by
  classical
  let U1 : Finset W := U.filter fun x =>
    ∃ p : T.Walk x c, (∀ v ∈ p.support, v ∈ U) ∧ r ∉ p.support
  let U2 : Finset W := U \ U1
  have hU1_sub : U1 ⊆ U := filter_subset _ _
  have hU2_sub : U2 ⊆ U := sdiff_subset
  have hc1 : c ∈ U1 := by
    refine mem_filter.mpr ⟨hc, Walk.nil, ?_, ?_⟩
    · intro v hv
      simp only [Walk.support_nil, List.mem_singleton] at hv
      rwa [hv]
    · simp only [Walk.support_nil, List.mem_singleton]
      exact hrc.ne
  have hr1 : r ∉ U1 := by
    intro hr'
    rcases (mem_filter.mp hr').2 with ⟨p, _, hrp⟩
    exact hrp p.start_mem_support
  have hr2 : r ∈ U2 := mem_sdiff.mpr ⟨hr, hr1⟩
  have hdisj : Disjoint U1 U2 := disjoint_sdiff
  have hunion : U1 ∪ U2 = U := union_sdiff_of_subset hU1_sub
  have hconn1 : ∀ x ∈ U1, ∃ p : T.Walk x c, ∀ v ∈ p.support, v ∈ U1 := by
    intro x hx
    rcases (mem_filter.mp hx).2 with ⟨p, hpU, hpr⟩
    refine ⟨p, fun v hv => ?_⟩
    refine mem_filter.mpr ⟨hpU v hv, p.dropUntil v hv, ?_, ?_⟩
    · intro w hw
      exact hpU w (p.support_dropUntil_subset_support hv hw)
    · intro hrw
      exact hpr (p.support_dropUntil_subset_support hv hrw)
  have hconn2 : ∀ x ∈ U2, ∃ p : T.Walk x r, ∀ v ∈ p.support, v ∈ U2 := by
    intro x hx
    have hxU : x ∈ U := (mem_sdiff.mp hx).1
    have hx1 : x ∉ U1 := (mem_sdiff.mp hx).2
    rcases hconn x hxU with ⟨p0, hp0U⟩
    let p : T.Walk x r := p0.toPath.val
    have hp_path : p.IsPath := p0.toPath.property
    have hpU : ∀ v ∈ p.support, v ∈ U := fun v hv => hp0U v (p0.support_toPath_subset_support hv)
    refine ⟨p, fun v hv => mem_sdiff.mpr ⟨hpU v hv, ?_⟩⟩
    intro hv1
    rcases (mem_filter.mp hv1).2 with ⟨q, hqU, hqr⟩
    have hvr : v ≠ r := fun h => hr1 (h ▸ hv1)
    let pref := p.takeUntil v hv
    have hr_pref : r ∉ pref.support := by
      intro hr_in
      have hspec := p.take_spec hv
      have hnodup : (pref.append (p.dropUntil v hv)).support.Nodup := by
        rw [hspec]; exact hp_path.support_nodup
      rw [Walk.support_append] at hnodup
      have hdrop_tail : r ∈ (p.dropUntil v hv).support.tail := by
        cases hdrop : p.dropUntil v hv with
        | nil => exact (hvr rfl).elim
        | cons _ rest =>
          simp only [Walk.support_cons, List.tail_cons]
          exact rest.end_mem_support
      exact List.disjoint_of_nodup_append hnodup hr_in hdrop_tail
    apply hx1
    refine mem_filter.mpr ⟨hxU, pref.append q, ?_, ?_⟩
    · intro w hw
      rw [Walk.mem_support_append_iff] at hw
      rcases hw with hw | hw
      · exact hpU w (p.support_takeUntil_subset_support hv hw)
      · exact hqU w hw
    · intro hr_in
      rw [Walk.mem_support_append_iff] at hr_in
      rcases hr_in with hr_in | hr_in
      · exact hr_pref hr_in
      · exact hqr hr_in
  have hcut_edge : ∀ x ∈ U1, ∀ y ∈ U2, T.Adj x y → x = c ∧ y = r := by
    intro x hx1 y hy2 hxy
    rcases (mem_filter.mp hx1).2 with ⟨p0, hp0U, hp0r⟩
    have hyU : y ∈ U := (mem_sdiff.mp hy2).1
    have hy1 : y ∉ U1 := (mem_sdiff.mp hy2).2
    have hyr : y = r := by
      by_contra hne
      apply hy1
      refine mem_filter.mpr ⟨hyU, Walk.cons hxy.symm p0, ?_, ?_⟩
      · intro v hv
        simp only [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact hyU
        · exact hp0U v hv
      · simp only [Walk.support_cons, List.mem_cons]
        rintro (h | h)
        · exact hne h.symm
        · exact hp0r h
    subst y
    refine ⟨?_, rfl⟩
    let p : T.Walk x c := p0.toPath.val
    have hp_path : p.IsPath := p0.toPath.property
    have hpr : r ∉ p.support := fun hr_in => hp0r (p0.support_toPath_subset_support hr_in)
    have hpath1 : (Walk.cons hxy.symm p).IsPath := hp_path.cons hpr
    have hpath2 : (Walk.cons hrc Walk.nil).IsPath := Walk.IsPath.cons Walk.IsPath.nil (by
      simp [hrc.ne])
    have heq : (⟨Walk.cons hxy.symm p, hpath1⟩ : T.Path r c) = ⟨Walk.cons hrc Walk.nil, hpath2⟩ :=
      (hAcyc.subsingleton_path r c).elim _ _
    have hlen := congrArg (fun q : T.Path r c => q.val.length) heq
    simp only [Walk.length_cons, Walk.length_nil] at hlen
    exact Walk.eq_of_length_eq_zero (p := p) (by omega)
  exact ⟨U1, U2, hU1_sub, hU2_sub, hdisj, hunion, hc1, hr2, hconn1, hconn2, hcut_edge⟩

section PermBound
open scoped Classical

/-- Core permutation bound (Riordan-Scott arXiv:2609.15893 Theorem 7) directly on any
connected vertex subset U of an acyclic graph T rooted at r in U. -/
theorem sum_jump_subtree_le {W : Type*} [DecidableEq W] {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) {T : SimpleGraph W} (hAcyc : T.IsAcyclic) :
    ∀ (m : ℕ) (U : Finset W) (r : W), U.card = m → r ∈ U →
      (∀ x ∈ U, ∃ p : T.Walk x r, ∀ v ∈ p.support, v ∈ U) →
      (∑ π : Equiv.Perm (Fin n),
        (Finset.univ.filter fun i : Fin n =>
          G.Adj (π ⟨0, hn⟩) (π i) ∧
            ¬ ∃ f : W → Fin n, f r = π ⟨0, hn⟩ ∧ Set.InjOn f ↑U ∧
              (∀ x ∈ U, f x ∈ (Finset.univ.filter fun j : Fin n => j.val < i.val).image π) ∧
              (∀ x ∈ U, ∀ y ∈ U, T.Adj x y → G.Adj (f x) (f y))).card)
        ≤ (U.card - 1) * n.factorial := by
  classical
  let v0 : Fin n := ⟨0, hn⟩
  let pref : Equiv.Perm (Fin n) → ℕ → Finset (Fin n) := fun π t =>
    (Finset.univ.filter fun j : Fin n => j.val < t).image π
  have hmem_pref : ∀ (π : Equiv.Perm (Fin n)) (t : ℕ) (x : Fin n),
      x ∈ pref π t ↔ (π.symm x).val < t := by
    intro π t x
    simp only [pref, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; simpa using hj
    · intro hx; exact ⟨π.symm x, hx, π.apply_symm_apply x⟩
  have hpref_mono : ∀ (π : Equiv.Perm (Fin n)) {t1 t2 : ℕ}, t1 ≤ t2 → pref π t1 ⊆ pref π t2 := by
    intro π t1 t2 hle x hx
    rw [hmem_pref] at hx ⊢
    omega
  have hpref_zero : ∀ (π : Equiv.Perm (Fin n)), pref π 0 = ∅ := by
    intro π; ext x; simp [hmem_pref]
  have hpref_full : ∀ (π : Equiv.Perm (Fin n)), pref π n = Finset.univ := by
    intro π; ext x; simp [hmem_pref, (π.symm x).isLt]
  let SubEmb (U : Finset W) (r : W) (S : Finset (Fin n)) (v : Fin n) : Prop :=
    ∃ f : W → Fin n, f r = v ∧ Set.InjOn f ↑U ∧
      (∀ x ∈ U, f x ∈ S) ∧ (∀ x ∈ U, ∀ y ∈ U, T.Adj x y → G.Adj (f x) (f y))
  have hEmb_mono : ∀ {U : Finset W} {r : W} {S S' : Finset (Fin n)} {v : Fin n},
      S ⊆ S' → SubEmb U r S v → SubEmb U r S' v := by
    intro U r S S' v hsub ⟨f, hfr, hinj, hmem, hadj⟩
    exact ⟨f, hfr, hinj, fun x hx => hsub (hmem x hx), hadj⟩
  have hEmb_mem : ∀ {U : Finset W} {r : W} {S : Finset (Fin n)} {v : Fin n},
      r ∈ U → SubEmb U r S v → v ∈ S := by
    intro U r S v hr ⟨f, hfr, _, hmem, _⟩
    exact hfr ▸ hmem r hr
  let jump (U : Finset W) (r : W) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n =>
      G.Adj (π v0) (π i) ∧ ¬ SubEmb U r (pref π i.val) (π v0)
  let revTail : Equiv.Perm (Fin n) :=
    { toFun := fun i => if h : i.val = 0 then i else ⟨n - i.val, by omega⟩
      invFun := fun i => if h : i.val = 0 then i else ⟨n - i.val, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val = 0
        · simp [h]
        · have hne : n - i.val ≠ 0 := by omega
          simp only [dif_neg h, dif_neg hne]
          apply Fin.ext
          dsimp only
          omega
      right_inv := fun i => by
        by_cases h : i.val = 0
        · simp [h]
        · have hne : n - i.val ≠ 0 := by omega
          simp only [dif_neg h, dif_neg hne]
          apply Fin.ext
          dsimp only
          omega }
  let revFrom : ℕ → Equiv.Perm (Fin n) := fun cut =>
    { toFun := fun i => if h : i.val < cut then i else ⟨n + cut - 1 - i.val, by omega⟩
      invFun := fun i => if h : i.val < cut then i else ⟨n + cut - 1 - i.val, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val < cut
        · simp [h]
        · have h2 : ¬ (n + cut - 1 - i.val < cut) := by omega
          simp only [dif_neg h, dif_neg h2]
          apply Fin.ext
          dsimp only
          omega
      right_inv := fun i => by
        by_cases h : i.val < cut
        · simp [h]
        · have h2 : ¬ (n + cut - 1 - i.val < cut) := by omega
          simp only [dif_neg h, dif_neg h2]
          apply Fin.ext
          dsimp only
          omega }
  have hattach_step : ∀ (U1 : Finset W) (r c : W),
      r ∉ U1 → c ∈ U1 → T.Adj r c →
      (∀ x ∈ U1, T.Adj r x → x = c) →
      (∑ π : Equiv.Perm (Fin n), (jump (insert r U1) r π).card) ≤
        (∑ π : Equiv.Perm (Fin n), (jump U1 c π).card) + n.factorial := by
    intro U1 r c hr1 hc1 hrc huniq
    let U1' := insert r U1
    let J' (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
      (jump U1' r π).filter fun i => ∃ j ∈ jump U1' r π, i < j
    have hcard_le : ∀ π : Equiv.Perm (Fin n), (jump U1' r π).card ≤ (J' π).card + 1 := by
      intro π
      by_cases hne : (jump U1' r π).Nonempty
      · let mx := (jump U1' r π).max' hne
        have hmx : mx ∈ jump U1' r π := max'_mem _ hne
        have hsub : (jump U1' r π).erase mx ⊆ J' π := by
          intro i hi
          rcases mem_erase.mp hi with ⟨hine, hiJ⟩
          exact mem_filter.mpr ⟨hiJ, mx, hmx, lt_of_le_of_ne (le_max' _ _ hiJ) hine⟩
        have h1 := card_le_card hsub
        have h2 := card_erase_add_one hmx
        omega
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
    let P : Finset (Σ _ : Equiv.Perm (Fin n), Fin n) := Finset.univ.sigma J'
    let Q : Finset (Σ _ : Equiv.Perm (Fin n), Fin n) := Finset.univ.sigma (jump U1 c)
    let φ : (Σ _ : Equiv.Perm (Fin n), Fin n) → (Σ _ : Equiv.Perm (Fin n), Fin n) :=
      fun p => ⟨(Equiv.swap v0 p.2).trans p.1, p.2⟩
    have hφ_inj : Function.Injective φ := by
      refine Function.LeftInverse.injective (g := φ) fun p => ?_
      rcases p with ⟨π, i⟩
      have hfst : (Equiv.swap v0 i).trans ((Equiv.swap v0 i).trans π) = π := by
        apply Equiv.ext
        intro x
        simp [Equiv.trans_apply]
      dsimp only [φ]
      rw [hfst]
    have hφ_maps : ∀ p ∈ P, φ p ∈ Q := by
      intro p hp
      rcases p with ⟨π, i⟩
      have hiJ' : i ∈ J' π := (Finset.mem_sigma.mp hp).2
      rcases mem_filter.mp hiJ' with ⟨hiJ, j, hjJ, hij⟩
      rcases (mem_filter.mp hiJ).2 with ⟨hadj_i, _⟩
      rcases (mem_filter.mp hjJ).2 with ⟨hadj_j, hnot_j⟩
      have hi_pos : 0 < i.val := by
        have hne : i ≠ v0 := fun h => hadj_i.ne (by rw [h])
        have hval : i.val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      have hj_pos : 0 < j.val := lt_trans hi_pos hij
      have h0_mem : π v0 ∈ pref π j.val := by
        rw [hmem_pref, Equiv.symm_apply_apply]; exact hj_pos
      have hi_mem : π i ∈ pref π j.val := by
        rw [hmem_pref, Equiv.symm_apply_apply]; exact hij
      have hnotA_j : ¬ SubEmb U1 c ((pref π j.val).erase (π v0)) (π i) := by
        rintro ⟨f1, hf1c, hf1_inj, hf1_mem, hf1_adj⟩
        apply hnot_j
        let f : W → Fin n := fun x => if x = r then π v0 else f1 x
        refine ⟨f, by simp [f], ?_, ?_, ?_⟩
        · intro x hx y hy hxy
          change x ∈ U1' at hx
          change y ∈ U1' at hy
          rcases mem_insert.mp hx with hxr | hx1 <;> rcases mem_insert.mp hy with hyr | hy1
          · rw [hxr, hyr]
          · exfalso
            subst x
            have hyr : y ≠ r := fun h => hr1 (h ▸ hy1)
            simp only [f, if_pos rfl, if_neg hyr] at hxy
            exact (mem_erase.mp (hf1_mem y hy1)).1 hxy.symm
          · exfalso
            subst y
            have hxr : x ≠ r := fun h => hr1 (h ▸ hx1)
            simp only [f, if_neg hxr, if_pos rfl] at hxy
            exact (mem_erase.mp (hf1_mem x hx1)).1 hxy
          · have hxr : x ≠ r := fun h => hr1 (h ▸ hx1)
            have hyr : y ≠ r := fun h => hr1 (h ▸ hy1)
            simp only [f, if_neg hxr, if_neg hyr] at hxy
            exact hf1_inj hx1 hy1 hxy
        · intro x hx
          rcases mem_insert.mp hx with hxr | hx1
          · subst x
            simpa [f] using h0_mem
          · have hxr : x ≠ r := fun h => hr1 (h ▸ hx1)
            simp only [f, if_neg hxr]
            exact erase_subset _ _ (hf1_mem x hx1)
        · intro x hx y hy hxy
          rcases mem_insert.mp hx with hxr | hx1 <;> rcases mem_insert.mp hy with hyr | hy1
          · subst x; subst y; exact (hxy.ne rfl).elim
          · subst x
            have hyc : y = c := huniq y hy1 hxy
            subst y
            have hcr : c ≠ r := hrc.ne.symm
            simp only [f, if_pos rfl, if_neg hcr, hf1c]
            exact hadj_i
          · subst y
            have hxc : x = c := huniq x hx1 hxy.symm
            subst x
            have hcr : c ≠ r := hrc.ne.symm
            simp only [f, if_neg hcr, if_pos rfl, hf1c]
            exact hadj_i.symm
          · have hxr : x ≠ r := fun h => hr1 (h ▸ hx1)
            have hyr : y ≠ r := fun h => hr1 (h ▸ hy1)
            simp only [f, if_neg hxr, if_neg hyr]
            exact hf1_adj x hx1 y hy1 hxy
      let π' := (Equiv.swap v0 i).trans π
      have hπ'0 : π' v0 = π i := by simp [π', Equiv.trans_apply]
      have hπ'i : π' i = π v0 := by simp [π', Equiv.trans_apply]
      have hsub_pref : pref π' i.val ⊆ (pref π j.val).erase (π v0) := by
        intro x hx
        rw [hmem_pref] at hx
        let t := π'.symm x
        have ht_lt : t.val < i.val := hx
        have hx_eq : x = π' t := (π'.apply_symm_apply x).symm
        rw [hx_eq]
        by_cases ht0 : t = v0
        · rw [ht0, hπ'0]
          exact mem_erase.mpr ⟨hadj_i.ne.symm, hi_mem⟩
        · have hti : t ≠ i := fun h => by rw [h] at ht_lt; exact Nat.lt_irrefl _ ht_lt
          have hπ't : π' t = π t := by
            simp [π', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ht0 hti]
          rw [hπ't]
          refine mem_erase.mpr ⟨fun h => ht0 (π.injective h), ?_⟩
          rw [hmem_pref, Equiv.symm_apply_apply]
          exact lt_trans ht_lt hij
      refine Finset.mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
      · change G.Adj (π' v0) (π' i)
        rw [hπ'0, hπ'i]; exact hadj_i.symm
      · change ¬ SubEmb U1 c (pref π' i.val) (π' v0)
        rw [hπ'0]
        intro hA
        exact hnotA_j (hEmb_mono hsub_pref hA)
    have hPQ : P.card ≤ Q.card := by
      have hsub : P.image φ ⊆ Q := by
        intro q hq
        rcases mem_image.mp hq with ⟨p, hp, rfl⟩
        exact hφ_maps p hp
      calc
        P.card = (P.image φ).card := (card_image_of_injective P hφ_inj).symm
        _ ≤ Q.card := card_le_card hsub
    have hP_card : P.card = ∑ π : Equiv.Perm (Fin n), (J' π).card := Finset.card_sigma _ _
    have hQ_card : Q.card = ∑ π : Equiv.Perm (Fin n), (jump U1 c π).card := Finset.card_sigma _ _
    have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    calc
      (∑ π : Equiv.Perm (Fin n), (jump U1' r π).card)
          ≤ ∑ π : Equiv.Perm (Fin n), ((J' π).card + 1) :=
            Finset.sum_le_sum fun π _ => hcard_le π
      _ = (∑ π : Equiv.Perm (Fin n), (J' π).card) +
            (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = P.card + n.factorial := by rw [hP_card, hcard_perm]
      _ ≤ Q.card + n.factorial := Nat.add_le_add_right hPQ _
      _ = (∑ π : Equiv.Perm (Fin n), (jump U1 c π).card) + n.factorial := by rw [hQ_card]
  have hjoin_step : ∀ (U U1 U2 : Finset W) (r c : W),
      U1 ⊆ U → U2 ⊆ U → Disjoint U1 U2 → U1 ∪ U2 = U →
      c ∈ U1 → r ∈ U2 →
      (∀ x ∈ U1, ∀ y ∈ U2, T.Adj x y → x = c ∧ y = r) →
      (∑ π : Equiv.Perm (Fin n), (jump U r π).card) ≤
        (∑ π : Equiv.Perm (Fin n), (jump (insert r U1) r π).card) +
        (∑ π : Equiv.Perm (Fin n), (jump U2 r π).card) := by
    intro U U1 U2 r c hU1 hU2 hdisj hunion hc1 hr2 hcut
    let U1' := insert r U1
    have hr1 : r ∉ U1 := Finset.disjoint_right.mp hdisj hr2
    have hglue_emb : ∀ {S S1 S2 : Finset (Fin n)} {v : Fin n},
        S1 ⊆ S → S2 ⊆ S → S1 ∩ S2 = {v} →
        SubEmb U1' r S1 v → SubEmb U2 r S2 v → SubEmb U r S v := by
      intro S S1 S2 v hS1 hS2 hcap ⟨f1, hf1r, hf1_inj, hf1_mem, hf1_adj⟩
        ⟨f2, hf2r, hf2_inj, hf2_mem, hf2_adj⟩
      let f : W → Fin n := fun x => if x ∈ U1 then f1 x else f2 x
      have hf1_ne : ∀ x ∈ U1, f1 x ≠ v := by
        intro x hx hxv
        have hxr : x = r := hf1_inj (mem_insert_of_mem hx) (mem_insert_self r U1) (hxv.trans hf1r.symm)
        exact hr1 (hxr ▸ hx)
      have hsep : ∀ x ∈ U1, ∀ y ∈ U2, f1 x ≠ f2 y := by
        intro x hx y hy hxy
        have hin : f1 x ∈ S1 ∩ S2 := mem_inter.mpr ⟨hf1_mem x (mem_insert_of_mem hx), hxy ▸ hf2_mem y hy⟩
        rw [hcap, mem_singleton] at hin
        exact hf1_ne x hx hin
      refine ⟨f, by simp [f, hr1, hf2r], ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        change x ∈ U at hx
        change y ∈ U at hy
        rw [← hunion] at hx hy
        by_cases hx1 : x ∈ U1 <;> by_cases hy1 : y ∈ U1
        · simp only [f, if_pos hx1, if_pos hy1] at hxy
          exact hf1_inj (mem_insert_of_mem hx1) (mem_insert_of_mem hy1) hxy
        · have hy2 : y ∈ U2 := (mem_union.mp hy).resolve_left hy1
          simp only [f, if_pos hx1, if_neg hy1] at hxy
          exact (hsep x hx1 y hy2 hxy).elim
        · have hx2 : x ∈ U2 := (mem_union.mp hx).resolve_left hx1
          simp only [f, if_neg hx1, if_pos hy1] at hxy
          exact (hsep y hy1 x hx2 hxy.symm).elim
        · have hx2 : x ∈ U2 := (mem_union.mp hx).resolve_left hx1
          have hy2 : y ∈ U2 := (mem_union.mp hy).resolve_left hy1
          simp only [f, if_neg hx1, if_neg hy1] at hxy
          exact hf2_inj hx2 hy2 hxy
      · intro x hx
        rw [← hunion] at hx
        by_cases hx1 : x ∈ U1
        · simp only [f, if_pos hx1]
          exact hS1 (hf1_mem x (mem_insert_of_mem hx1))
        · have hx2 : x ∈ U2 := (mem_union.mp hx).resolve_left hx1
          simp only [f, if_neg hx1]
          exact hS2 (hf2_mem x hx2)
      · intro x hx y hy hxy
        rw [← hunion] at hx hy
        by_cases hx1 : x ∈ U1 <;> by_cases hy1 : y ∈ U1
        · simp only [f, if_pos hx1, if_pos hy1]
          exact hf1_adj x (mem_insert_of_mem hx1) y (mem_insert_of_mem hy1) hxy
        · have hy2 : y ∈ U2 := (mem_union.mp hy).resolve_left hy1
          rcases hcut x hx1 y hy2 hxy with ⟨hxc, hyr⟩
          subst x; subst y
          simp only [f, if_pos hx1, if_neg hy1, hf2r, ← hf1r]
          exact hf1_adj c (mem_insert_of_mem hx1) r (mem_insert_self r U1) hxy
        · have hx2 : x ∈ U2 := (mem_union.mp hx).resolve_left hx1
          rcases hcut y hy1 x hx2 hxy.symm with ⟨hyc, hxr⟩
          subst x; subst y
          simp only [f, if_neg hx1, if_pos hy1, hf2r, ← hf1r]
          exact hf1_adj r (mem_insert_self r U1) c (mem_insert_of_mem hy1) hxy
        · have hx2 : x ∈ U2 := (mem_union.mp hx).resolve_left hx1
          have hy2 : y ∈ U2 := (mem_union.mp hy).resolve_left hy1
          simp only [f, if_neg hx1, if_neg hy1]
          exact hf2_adj x hx2 y hy2 hxy
    let hasA (π : Equiv.Perm (Fin n)) : Prop :=
      ∃ t : ℕ, t ≤ n ∧ SubEmb U1' r (pref π t) (π v0)
    let cutVal (π : Equiv.Perm (Fin n)) : ℕ :=
      if h : hasA π then Nat.find h else 0
    let F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun π =>
      if hasA π then (revFrom (cutVal π)).trans π else π
    have hF_v0 : ∀ π, (F π) v0 = π v0 := by
      intro π
      by_cases h : hasA π
      · have hpos : 0 < cutVal π := by
          have hspec := Nat.find_spec h
          have hne0 : cutVal π ≠ 0 := by
            intro hz
            have hmem := hEmb_mem (mem_insert_self r U1) hspec.2
            have hz' : Nat.find h = 0 := by simpa [cutVal, h] using hz
            rw [hz', hpref_zero] at hmem
            exact notMem_empty _ hmem
          omega
        simp only [F, if_pos h, Equiv.trans_apply, revFrom, Equiv.coe_fn_mk, v0]
        simp [hpos]
      · simp [F, h]
    have hF_pref : ∀ π (h : hasA π) (t : ℕ), t ≤ cutVal π → pref (F π) t = pref π t := by
      intro π h t ht
      ext x
      simp only [pref, mem_image, mem_filter, mem_univ, true_and]
      have hfix : ∀ j : Fin n, j.val < t → (F π) j = π j := by
        intro j hj
        have hlt : j.val < cutVal π := lt_of_lt_of_le hj ht
        simp [F, h, Equiv.trans_apply, revFrom, hlt]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (hfix j hj).symm⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, hfix j hj⟩
    have hF_hasA : ∀ π, hasA (F π) ↔ hasA π := by
      intro π
      have hiff : ∀ σ : Equiv.Perm (Fin n), hasA σ ↔ SubEmb U1' r Finset.univ (σ v0) := by
        intro σ
        constructor
        · rintro ⟨t, _, hA⟩; exact hEmb_mono (subset_univ _) hA
        · intro hA; exact ⟨n, le_refl n, by rwa [hpref_full]⟩
      rw [hiff, hiff, hF_v0]
    have hF_cutVal : ∀ π (h : hasA π), cutVal (F π) = cutVal π := by
      intro π h
      have h' : hasA (F π) := (hF_hasA π).mpr h
      simp only [cutVal, dif_pos h, dif_pos h']
      have hle_fwd : Nat.find h' ≤ Nat.find h := by
        refine Nat.find_min' h' ?_
        have hspec := Nat.find_spec h
        refine ⟨hspec.1, ?_⟩
        rw [hF_v0, hF_pref π h (Nat.find h) (by simp [cutVal, h])]
        exact hspec.2
      apply le_antisymm hle_fwd
      refine Nat.find_min' h ?_
      have hspec' := Nat.find_spec h'
      refine ⟨hspec'.1, ?_⟩
      rw [← hF_v0 π, ← hF_pref π h (Nat.find h') (by simpa [cutVal, h] using hle_fwd)]
      exact hspec'.2
    have hF_invol : Function.Involutive F := by
      intro π
      by_cases h : hasA π
      · have h' : hasA (F π) := (hF_hasA π).mpr h
        have hc : cutVal (F π) = cutVal π := hF_cutVal π h
        have h1 : F π = (revFrom (cutVal π)).trans π := if_pos h
        have h2 : F (F π) = (revFrom (cutVal (F π))).trans (F π) := if_pos h'
        rw [h2, hc, h1]
        apply Equiv.ext
        intro x
        simp only [Equiv.trans_apply]
        exact congrArg π ((revFrom (cutVal π)).left_inv x)
      · have h1 : F π = π := if_neg h
        rw [h1, h1]
    let cutFlip : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun π => revTail.trans (F π)
    have hcutFlip_bij : Function.Bijective cutFlip := by
      have hrev_bij : Function.Bijective (fun σ : Equiv.Perm (Fin n) => revTail.trans σ) :=
        Function.Involutive.bijective fun σ => by
          apply Equiv.ext
          intro x
          simp only [Equiv.trans_apply]
          exact congrArg σ (revTail.left_inv x)
      exact hrev_bij.comp hF_invol.bijective
    have hpt : ∀ π : Equiv.Perm (Fin n),
        (jump U r π).card ≤ (jump U1' r π).card + (jump U2 r (cutFlip π)).card := by
      intro π
      by_cases h : hasA π
      · let cut := cutVal π
        have hcut_spec : cut ≤ n ∧ SubEmb U1' r (pref π cut) (π v0) := by
          simpa [cut, cutVal, h] using Nat.find_spec h
        have hcut_le : cut ≤ n := hcut_spec.1
        have hcut_min : ∀ t < cut, ¬ SubEmb U1' r (pref π t) (π v0) := by
          intro t ht hA
          have ht_le : t ≤ n := le_trans (le_of_lt ht) hcut_le
          exact Nat.find_min h (by simpa [cut, cutVal, h] using ht) ⟨ht_le, hA⟩
        have hcut_pos : 1 ≤ cut := by
          by_contra h0
          have hc0 : cut = 0 := by omega
          have hmem := hEmb_mem (mem_insert_self r U1) hcut_spec.2
          rw [hc0, hpref_zero] at hmem
          exact notMem_empty _ hmem
        let π' := cutFlip π
        have hπ'_apply : ∀ t : Fin n,
            (t.val = 0 → π' t = π v0) ∧
            ((ht1 : 1 ≤ t.val) → (htle : t.val ≤ n - cut) →
              π' t = π ⟨cut - 1 + t.val, by omega⟩) := by
          intro t
          constructor
          · intro ht0
            have ht_eq : t = v0 := Fin.ext ht0
            rw [ht_eq]
            simp only [π', cutFlip, Equiv.trans_apply, revTail, Equiv.coe_fn_mk, v0, dite_true]
            exact hF_v0 π
          · intro ht1 htle
            have ht0 : t.val ≠ 0 := by omega
            have hge : ¬ (n - t.val < cutVal π) := by omega
            simp only [π', cutFlip, F, if_pos h, Equiv.trans_apply, revTail, revFrom,
              Equiv.coe_fn_mk, dif_neg ht0, dif_neg hge]
            exact congrArg π (Fin.ext (by change n + cutVal π - 1 - (n - t.val) = cut - 1 + t.val; omega))
        have hπ'0 : π' v0 = π v0 := (hπ'_apply v0).1 rfl
        let J1 := (jump U r π).filter fun i : Fin n => i.val < cut
        let J2 := (jump U r π).filter fun i : Fin n => cut ≤ i.val
        have hsplit : (jump U r π).card = J1.card + J2.card := by
          have hunion_J : J1 ∪ J2 = jump U r π := by
            ext i
            simp only [J1, J2, mem_union, mem_filter]
            constructor
            · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
            · intro hi
              by_cases hlt : i.val < cut
              · exact Or.inl ⟨hi, hlt⟩
              · exact Or.inr ⟨hi, by omega⟩
          have hdisj_J : Disjoint J1 J2 := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            have h1 := (mem_filter.mp hi1).2
            have h2 := (mem_filter.mp hi2).2
            omega
          rw [← hunion_J, card_union_of_disjoint hdisj_J]
        have hJ1 : J1.card ≤ (jump U1' r π).card := by
          refine card_le_card fun i hi => ?_
          rcases mem_filter.mp hi with ⟨hiJ, hic⟩
          rcases (mem_filter.mp hiJ).2 with ⟨hadj, _⟩
          exact mem_filter.mpr ⟨mem_univ _, hadj, hcut_min i.val hic⟩
        have hJ2 : J2.card ≤ (jump U2 r π').card := by
          refine Finset.card_le_card_of_injOn
            (fun i : Fin n => ⟨i.val + 1 - cut, by omega⟩) ?_ ?_
          · intro i hi
            rcases mem_filter.mp hi with ⟨hiJ, hic⟩
            rcases (mem_filter.mp hiJ).2 with ⟨hadj, hnotU⟩
            let i' : Fin n := ⟨i.val + 1 - cut, by omega⟩
            have hi'1 : 1 ≤ i'.val := by change 1 ≤ i.val + 1 - cut; omega
            have hi'le : i'.val ≤ n - cut := by change i.val + 1 - cut ≤ n - cut; omega
            have hπ'i' : π' i' = π i := by
              rw [(hπ'_apply i').2 hi'1 hi'le]
              exact congrArg π (Fin.ext (by change cut - 1 + (i.val + 1 - cut) = i.val; omega))
            refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
            · change G.Adj (π' v0) (π' i')
              rw [hπ'0, hπ'i']; exact hadj
            · change ¬ SubEmb U2 r (pref π' i'.val) (π' v0)
              intro hB
              apply hnotU
              refine hglue_emb (hpref_mono π hic) ?_ ?_ hcut_spec.2 (by rwa [← hπ'0])
              · intro x hx
                rw [hmem_pref] at hx
                let t := π'.symm x
                have ht_lt : t.val < i'.val := hx
                have hx_eq : x = π' t := (π'.apply_symm_apply x).symm
                rw [hx_eq]
                by_cases ht0 : t.val = 0
                · rw [(hπ'_apply t).1 ht0, hmem_pref, Equiv.symm_apply_apply]
                  change 0 < i.val; omega
                · have ht1 : 1 ≤ t.val := by omega
                  have htle : t.val ≤ n - cut := by omega
                  rw [(hπ'_apply t).2 ht1 htle, hmem_pref, Equiv.symm_apply_apply]
                  change cut - 1 + t.val < i.val
                  have : i'.val = i.val + 1 - cut := rfl
                  omega
              · ext x
                simp only [mem_inter, mem_singleton]
                constructor
                · rintro ⟨hx1, hx2⟩
                  rw [hmem_pref] at hx1 hx2
                  let t := π'.symm x
                  have ht_lt : t.val < i'.val := hx2
                  have hx_eq : x = π' t := (π'.apply_symm_apply x).symm
                  by_cases ht0 : t.val = 0
                  · rw [hx_eq, (hπ'_apply t).1 ht0]
                  · exfalso
                    have ht1 : 1 ≤ t.val := by omega
                    have htle : t.val ≤ n - cut := by omega
                    rw [hx_eq, (hπ'_apply t).2 ht1 htle, Equiv.symm_apply_apply] at hx1
                    change cut - 1 + t.val < cut at hx1
                    omega
                · rintro rfl
                  refine ⟨?_, ?_⟩
                  · rw [hmem_pref, Equiv.symm_apply_apply]; exact hcut_pos
                  · rw [← hπ'0, hmem_pref, Equiv.symm_apply_apply]; exact hi'1
          · intro a ha b hb hab
            have ha_ge : cut ≤ a.val := (mem_filter.mp ha).2
            have hb_ge : cut ≤ b.val := (mem_filter.mp hb).2
            have hval : a.val + 1 - cut = b.val + 1 - cut := congrArg Fin.val hab
            exact Fin.ext (by omega)
        change J2.card ≤ (jump U2 r (cutFlip π)).card at hJ2
        omega
      · have hsub : jump U r π ⊆ jump U1' r π := by
          intro i hi
          rcases (mem_filter.mp hi).2 with ⟨hadj, _⟩
          exact mem_filter.mpr ⟨mem_univ _, hadj, fun hA => h ⟨i.val, le_of_lt i.isLt, hA⟩⟩
        exact (card_le_card hsub).trans (Nat.le_add_right _ _)
    calc
      (∑ π : Equiv.Perm (Fin n), (jump U r π).card)
          ≤ ∑ π : Equiv.Perm (Fin n), ((jump U1' r π).card + (jump U2 r (cutFlip π)).card) :=
            Finset.sum_le_sum fun π _ => hpt π
      _ = (∑ π : Equiv.Perm (Fin n), (jump U1' r π).card) +
            (∑ π : Equiv.Perm (Fin n), (jump U2 r (cutFlip π)).card) := Finset.sum_add_distrib
      _ = (∑ π : Equiv.Perm (Fin n), (jump U1' r π).card) +
            (∑ π : Equiv.Perm (Fin n), (jump U2 r π).card) := by
            congr 1
            exact Fintype.sum_bijective cutFlip hcutFlip_bij _ _ fun _ => rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U r hcard hr hconn
    change (∑ π : Equiv.Perm (Fin n), (jump U r π).card) ≤ (U.card - 1) * n.factorial
    by_cases hex : ∃ c ∈ U, T.Adj r c
    · rcases hex with ⟨c, hcU, hrc⟩
      obtain ⟨U1, U2, hU1_sub, hU2_sub, hdisj, hunion, hc1, hr2, hconn1, hconn2, hcut⟩ :=
        acyclic_edge_split hAcyc hr hcU hrc hconn
      have hcard_sum : U1.card + U2.card = U.card := by
        rw [← card_union_of_disjoint hdisj, hunion]
      have hU1_pos : 0 < U1.card := card_pos.mpr ⟨c, hc1⟩
      have hU2_pos : 0 < U2.card := card_pos.mpr ⟨r, hr2⟩
      have hih1 := ih U1.card (by omega) U1 c rfl hc1 hconn1
      have hih2 := ih U2.card (by omega) U2 r rfl hr2 hconn2
      change (∑ π : Equiv.Perm (Fin n), (jump U1 c π).card) ≤ (U1.card - 1) * n.factorial at hih1
      change (∑ π : Equiv.Perm (Fin n), (jump U2 r π).card) ≤ (U2.card - 1) * n.factorial at hih2
      have hhr1 : r ∉ U1 := Finset.disjoint_right.mp hdisj hr2
      have huniq : ∀ x ∈ U1, T.Adj r x → x = c := fun x hx hrx => (hcut x hx r hr2 hrx.symm).1
      have h1 := hjoin_step U U1 U2 r c hU1_sub hU2_sub hdisj hunion hc1 hr2 hcut
      have h2 := hattach_step U1 r c hhr1 hc1 hrc huniq
      have hmul : (U1.card - 1) * n.factorial + n.factorial + (U2.card - 1) * n.factorial =
          (U.card - 1) * n.factorial := by
        have hsum_nat : (U1.card - 1) + 1 + (U2.card - 1) = U.card - 1 := by omega
        calc
          (U1.card - 1) * n.factorial + n.factorial + (U2.card - 1) * n.factorial
              = ((U1.card - 1) + 1 + (U2.card - 1)) * n.factorial := by ring
          _ = (U.card - 1) * n.factorial := by rw [hsum_nat]
      omega
    · push Not at hex
      have hU_eq : U = {r} := by
        ext x
        simp only [mem_singleton]
        constructor
        · intro hx
          rcases hconn x hx with ⟨p, hpU⟩
          cases p with
          | nil => rfl
          | cons hadj rest =>
            exfalso
            have hrev : (Walk.cons hadj rest).reverse.length = rest.length + 1 := by simp
            cases hrw : (Walk.cons hadj rest).reverse with
            | nil => simp [hrw] at hrev
            | cons hadj' rest' =>
              rename_i w
              have hw_in : w ∈ (Walk.cons hadj rest).reverse.support := by
                rw [hrw]; simp [Walk.support_cons]
              rw [Walk.support_reverse, List.mem_reverse] at hw_in
              exact hex w (hpU w hw_in) hadj'
        · rintro rfl; exact hr
      have hzero : ∀ π : Equiv.Perm (Fin n), jump U r π = ∅ := by
        intro π
        rw [Finset.filter_eq_empty_iff]
        intro i _
        rintro ⟨hadj, hnot⟩
        apply hnot
        refine ⟨fun _ => π v0, rfl, ?_, ?_, ?_⟩
        · intro x hx y hy _
          change x ∈ U at hx
          change y ∈ U at hy
          rw [hU_eq, mem_singleton] at hx hy
          rw [hx, hy]
        · intro _ _
          rw [hmem_pref, Equiv.symm_apply_apply]
          have hne : i ≠ v0 := fun h => hadj.ne (by rw [h])
          have hval : i.val ≠ 0 := fun h => hne (Fin.ext h)
          dsimp only [v0]
          omega
        · intro x hx y hy hxy
          rw [hU_eq, mem_singleton] at hx hy
          exact (hxy.ne (hx.trans hy.symm)).elim
      simp [hzero]

end PermBound

/-- A path to b starting away from a leaf l whose only neighbor is b never visits l. -/
lemma leaf_not_mem_path {W : Type*} {T : SimpleGraph W} {l : W} :
    ∀ {x b : W} (p : T.Walk x b), (∀ w, T.Adj l w → w = b) → l ≠ b →
      p.IsPath → x ≠ l → l ∉ p.support := by
  intro x b p
  induction p with
  | nil =>
    intro _ hlb _ _
    simp only [Walk.support_nil, List.mem_singleton]
    exact hlb
  | @cons u y z hadj rest ih =>
    intro hl hlb hp hxl
    have hrest_path : rest.IsPath := hp.of_cons
    have hu_not : u ∉ rest.support := ((Walk.cons_isPath_iff hadj rest).mp hp).2
    have hyl : y ≠ l := by
      rintro rfl
      have hub : u = z := hl u hadj.symm
      exact hu_not (hub ▸ rest.end_mem_support)
    simp only [Walk.support_cons, List.mem_cons]
    rintro (rfl | hmem)
    · exact hxl rfl
    · exact ih hl hlb hrest_path hyl hmem

/-- Full self-contained proof of the Erdos-Sos conjecture via Riordan-Scott (2026) Theorem 7:
every n-vertex graph with sum of degrees > (k - 1) * n contains every tree on k + 1 vertices. -/
theorem erdos_sos_conjecture {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hsum : (k - 1) * n < ∑ v : Fin n, G.degree v)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    Nonempty (T.Copy G) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨⟨⟨fun _ => ⟨0, hn⟩, ?_⟩, ?_⟩⟩
    · intro a b hab
      exact (T.ne_of_adj hab (Fin.ext (by omega))).elim
    · intro a b _
      exact Fin.ext (by omega)
  have hk1 : 1 ≤ k := by omega
  have hnt : Nontrivial (Fin (k + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hdeg_pos : ∀ v : Fin (k + 1), 1 ≤ T.degree v := by
    intro v
    obtain ⟨u, hu⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨u, (T.mem_neighborFinset _ _).mpr hu⟩
  have hT_sum : ∑ v : Fin (k + 1), T.degree v = 2 * k := by
    have h1 := T.sum_degrees_eq_twice_card_edges
    have h2 := hT.card_edgeFinset
    rw [Fintype.card_fin] at h2
    omega
  have hleaf : ∃ l : Fin (k + 1), T.degree l = 1 := by
    by_contra! hge2
    have hlow : 2 * (k + 1) ≤ ∑ v : Fin (k + 1), T.degree v := by
      calc
        2 * (k + 1) = ∑ _v : Fin (k + 1), 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ v : Fin (k + 1), T.degree v :=
          Finset.sum_le_sum fun v _ => by have := hdeg_pos v; have := hge2 v; omega
    omega
  rcases hleaf with ⟨l, hl_deg⟩
  have hl_card : (T.neighborFinset l).card = 1 := by rwa [card_neighborFinset_eq_degree]
  rcases card_eq_one.mp hl_card with ⟨b, hb_eq⟩
  have hlb_adj : T.Adj l b := by
    have : b ∈ T.neighborFinset l := by rw [hb_eq]; exact mem_singleton_self b
    exact (T.mem_neighborFinset l b).mp this
  have hl_uniq : ∀ w, T.Adj l w → w = b := by
    intro w hw
    have : w ∈ T.neighborFinset l := (T.mem_neighborFinset l w).mpr hw
    rw [hb_eq, mem_singleton] at this
    exact this
  let U : Finset (Fin (k + 1)) := Finset.univ.erase l
  have hU_card : U.card = k := by
    rw [card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]
    omega
  have hbU : b ∈ U := mem_erase.mpr ⟨hlb_adj.ne.symm, mem_univ b⟩
  have hU_conn : ∀ x ∈ U, ∃ p : T.Walk x b, ∀ v ∈ p.support, v ∈ U := by
    intro x hx
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path x b
    refine ⟨p, fun v hv => mem_erase.mpr ⟨?_, mem_univ v⟩⟩
    intro hvl
    subst hvl
    exact leaf_not_mem_path p hl_uniq hlb_adj.ne hp (mem_erase.mp hx).1 hv
  by_contra hno
  let v0 : Fin n := ⟨0, hn⟩
  let jumpU (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n =>
      G.Adj (π v0) (π i) ∧
        ¬ ∃ f : Fin (k + 1) → Fin n, f b = π v0 ∧ Set.InjOn f ↑U ∧
          (∀ x ∈ U, f x ∈ (Finset.univ.filter fun j : Fin n => j.val < i.val).image π) ∧
          (∀ x ∈ U, ∀ y ∈ U, T.Adj x y → G.Adj (f x) (f y))
  have hjump_eq : ∀ π : Equiv.Perm (Fin n), (jumpU π).card = G.degree (π v0) := by
    intro π
    have hnot_emb : ∀ i : Fin n, G.Adj (π v0) (π i) →
        ¬ ∃ f : Fin (k + 1) → Fin n, f b = π v0 ∧ Set.InjOn f ↑U ∧
          (∀ x ∈ U, f x ∈ (Finset.univ.filter fun j : Fin n => j.val < i.val).image π) ∧
          (∀ x ∈ U, ∀ y ∈ U, T.Adj x y → G.Adj (f x) (f y)) := by
      intro i hadj ⟨f, hfb, hf_inj, hf_mem, hf_adj⟩
      have hπi_not : π i ∉ (Finset.univ.filter fun j : Fin n => j.val < i.val).image π := by
        intro hmem
        rcases mem_image.mp hmem with ⟨j, hj, hji⟩
        have hjeq : j = i := π.injective hji
        have hjlt : j.val < i.val := (mem_filter.mp hj).2
        rw [hjeq] at hjlt
        exact Nat.lt_irrefl _ hjlt
      let g : Fin (k + 1) → Fin n := fun x => if x = l then π i else f x
      have hg_inj : Function.Injective g := by
        intro x y hxy
        by_cases hx : x = l <;> by_cases hy : y = l
        · rw [hx, hy]
        · exfalso
          simp only [g, if_pos hx, if_neg hy] at hxy
          exact hπi_not (hxy ▸ hf_mem y (mem_erase.mpr ⟨hy, mem_univ y⟩))
        · exfalso
          simp only [g, if_neg hx, if_pos hy] at hxy
          exact hπi_not (hxy.symm ▸ hf_mem x (mem_erase.mpr ⟨hx, mem_univ x⟩))
        · simp only [g, if_neg hx, if_neg hy] at hxy
          exact hf_inj (mem_erase.mpr ⟨hx, mem_univ x⟩) (mem_erase.mpr ⟨hy, mem_univ y⟩) hxy
      have hg_adj : ∀ {x y}, T.Adj x y → G.Adj (g x) (g y) := by
        intro x y hxy
        by_cases hx : x = l
        · subst hx
          have hyb : y = b := hl_uniq y hxy
          subst hyb
          simp only [g, if_pos rfl, if_neg hlb_adj.ne.symm, hfb]
          exact hadj.symm
        · by_cases hy : y = l
          · subst hy
            have hxb : x = b := hl_uniq x hxy.symm
            subst hxb
            simp only [g, if_neg hlb_adj.ne.symm, if_pos rfl, hfb]
            exact hadj
          · simp only [g, if_neg hx, if_neg hy]
            exact hf_adj x (mem_erase.mpr ⟨hx, mem_univ x⟩) y (mem_erase.mpr ⟨hy, mem_univ y⟩) hxy
      exact hno ⟨⟨⟨g, hg_adj⟩, hg_inj⟩⟩
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi
      rw [mem_neighborFinset]
      exact (mem_filter.mp hi).2.1
    · intro a _ b _ hab
      exact π.injective hab
    · intro w hw
      rw [mem_neighborFinset] at hw
      refine ⟨π.symm w, ?_, π.apply_symm_apply w⟩
      have hadj' : G.Adj (π v0) (π (π.symm w)) := by simpa using hw
      exact mem_filter.mpr ⟨mem_univ _, hadj', hnot_emb (π.symm w) hadj'⟩
  let fiber (v : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π => π v0 = v
  let c : ℕ := (fiber v0).card
  have hfiber_card : ∀ v : Fin n, (fiber v).card = c := by
    intro v
    refine Finset.card_bij (fun π _ => π.trans (Equiv.swap v0 v)) ?_ ?_ ?_
    · intro π hπ
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [Equiv.trans_apply, (mem_filter.mp hπ).2, Equiv.swap_apply_right]
    · intro π₁ _ π₂ _ h
      apply Equiv.ext
      intro x
      have hx := Equiv.congr_fun h x
      simp only [Equiv.trans_apply] at hx
      exact (Equiv.swap v0 v).injective hx
    · intro π hπ
      refine ⟨π.trans (Equiv.swap v0 v), ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [Equiv.trans_apply, (mem_filter.mp hπ).2, Equiv.swap_apply_left]
      · ext x
        simp [Equiv.trans_apply]
  have hnc : n * c = n.factorial := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset (Fin n))) (fun π => π v0)
    have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hsum_c : ∑ v : Fin n, (fiber v).card = n * c := by
      simp only [hfiber_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simpa [fiber, hcard_perm, hsum_c] using h1
  have hc_pos : 0 < c := by
    have hfact : 0 < n.factorial := Nat.factorial_pos n
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hnc
    omega
  have hsum_jump : ∑ π : Equiv.Perm (Fin n), (jumpU π).card =
      c * ∑ v : Fin n, G.degree v := by
    calc
      ∑ π : Equiv.Perm (Fin n), (jumpU π).card
          = ∑ π : Equiv.Perm (Fin n), G.degree (π v0) :=
            Finset.sum_congr rfl fun π _ => hjump_eq π
      _ = ∑ v : Fin n, ∑ π ∈ fiber v, G.degree (π v0) :=
            (Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) => π v0)
              (fun _ _ => mem_univ _) _).symm
      _ = ∑ v : Fin n, c * G.degree v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hcongr : ∑ π ∈ fiber v, G.degree (π v0) = ∑ _π ∈ fiber v, G.degree v :=
              Finset.sum_congr rfl fun π hπ => by rw [(mem_filter.mp hπ).2]
            rw [hcongr, Finset.sum_const, hfiber_card v, smul_eq_mul]
      _ = c * ∑ v : Fin n, G.degree v := (Finset.mul_sum _ _ _).symm
  have hbound := sum_jump_subtree_le hn G hT.isAcyclic U.card U b rfl hbU hU_conn
  have hbound_U : (∑ π : Equiv.Perm (Fin n), (jumpU π).card) ≤ (U.card - 1) * n.factorial := by
    refine le_trans (le_of_eq ?_) hbound
    refine Finset.sum_congr rfl fun π _ => ?_
    apply congrArg Finset.card
    ext i
    simp [jumpU, v0]
  rw [hsum_jump, hU_card, ← hnc] at hbound_U
  have hle : ∑ v : Fin n, G.degree v ≤ (k - 1) * n := by
    have hbound' : c * ∑ v : Fin n, G.degree v ≤ c * ((k - 1) * n) := by
      calc
        c * ∑ v : Fin n, G.degree v ≤ (k - 1) * (n * c) := hbound_U
        _ = c * ((k - 1) * n) := by ring
    exact Nat.le_of_mul_le_mul_left hbound' hc_pos
  omega

/-- Greedy embedding of any connected subtree of an acyclic graph T into a subset U of G
whose induced minimum degree is at least k. -/
lemma subtree_embeds_in_kcore {W : Type*} [DecidableEq W] {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (hkcore : ∀ u ∈ U, k ≤ (G.neighborFinset u ∩ U).card)
    {T : SimpleGraph W} (hAcyc : T.IsAcyclic) :
    ∀ (m : ℕ) (UT : Finset W) (r : W), UT.card = m → r ∈ UT →
      (∀ x ∈ UT, ∃ p : T.Walk x r, ∀ v ∈ p.support, v ∈ UT) →
      ∀ (S : Finset (Fin n)) (v : Fin n),
        v ∈ S → S ⊆ U → (U \ S).card + (UT.card - 1) ≤ k →
        ∃ f : W → Fin n, f r = v ∧ Set.InjOn f ↑UT ∧
          (∀ x ∈ UT, f x ∈ S) ∧
          (∀ x ∈ UT, ∀ y ∈ UT, T.Adj x y → G.Adj (f x) (f y)) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro UT r hcard hr hconn S v hv hSU hbud
    by_cases hex : ∃ c ∈ UT, T.Adj r c
    · rcases hex with ⟨c, hcU, hrc⟩
      obtain ⟨U1, U2, hU1_sub, hU2_sub, hdisj, hunion, hc1, hr2, hconn1, hconn2, hcut⟩ :=
        acyclic_edge_split hAcyc hr hcU hrc hconn
      have hcard_sum : U1.card + U2.card = UT.card := by
        rw [← card_union_of_disjoint hdisj, hunion]
      have hU1_pos : 0 < U1.card := card_pos.mpr ⟨c, hc1⟩
      have hU2_pos : 0 < U2.card := card_pos.mpr ⟨r, hr2⟩
      have hvU : v ∈ U := hSU hv
      have hdeg := hkcore v hvU
      have hex_u : ∃ u ∈ G.neighborFinset v ∩ U, u ∈ S := by
        by_contra! hnot
        have hsub : G.neighborFinset v ∩ U ⊆ U \ S := by
          intro u hu
          exact mem_sdiff.mpr ⟨(mem_inter.mp hu).2, hnot u hu⟩
        have hle := card_le_card hsub
        omega
      rcases hex_u with ⟨u, hu_inter, huS⟩
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (mem_inter.mp hu_inter).1
      have hu_erase : u ∈ S.erase v := mem_erase.mpr ⟨hvu.ne.symm, huS⟩
      have hS1_sub : S.erase v ⊆ U := (erase_subset v S).trans hSU
      have hdiff1 : (U \ S.erase v).card = (U \ S).card + 1 := by
        have heq : U \ S.erase v = insert v (U \ S) := by
          ext x
          simp only [mem_sdiff, mem_erase, mem_insert]
          constructor
          · rintro ⟨hxU, hxnot⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨hxU, fun hxS => hxnot ⟨hxv, hxS⟩⟩
          · rintro (rfl | ⟨hxU, hxS⟩)
            · exact ⟨hvU, fun h => h.1 rfl⟩
            · exact ⟨hxU, fun h => hxS h.2⟩
        rw [heq, card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hv)]
      obtain ⟨f1, hf1c, hf1_inj, hf1_mem, hf1_adj⟩ :=
        ih U1.card (by omega) U1 c rfl hc1 hconn1 (S.erase v) u hu_erase hS1_sub (by omega)
      let R1 : Finset (Fin n) := U1.image f1
      have hR1_sub : R1 ⊆ S.erase v := by
        intro z hz
        rcases mem_image.mp hz with ⟨x, hx, rfl⟩
        exact hf1_mem x hx
      have hR1_card : R1.card = U1.card := card_image_of_injOn hf1_inj
      have hv_not_R1 : v ∉ R1 := fun h => (mem_erase.mp (hR1_sub h)).1 rfl
      let S2 : Finset (Fin n) := S \ R1
      have hvS2 : v ∈ S2 := mem_sdiff.mpr ⟨hv, hv_not_R1⟩
      have hS2_sub : S2 ⊆ S := sdiff_subset
      have hS2_U : S2 ⊆ U := hS2_sub.trans hSU
      have hdiff2 : (U \ S2).card = (U \ S).card + U1.card := by
        have heq : U \ S2 = (U \ S) ∪ R1 := by
          ext x
          simp only [S2, mem_sdiff, mem_union]
          constructor
          · rintro ⟨hxU, hxnot⟩
            by_cases hxS : x ∈ S
            · right
              by_contra hxR1
              exact hxnot ⟨hxS, hxR1⟩
            · exact Or.inl ⟨hxU, hxS⟩
          · rintro (⟨hxU, hxS⟩ | hxR1)
            · exact ⟨hxU, fun h => hxS h.1⟩
            · exact ⟨hSU (erase_subset v S (hR1_sub hxR1)), fun h => h.2 hxR1⟩
        have hdj : Disjoint (U \ S) R1 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (mem_sdiff.mp hx1).2 (erase_subset v S (hR1_sub hx2))
        rw [heq, card_union_of_disjoint hdj, hR1_card]
      obtain ⟨f2, hf2r, hf2_inj, hf2_mem, hf2_adj⟩ :=
        ih U2.card (by omega) U2 r rfl hr2 hconn2 S2 v hvS2 hS2_U (by omega)
      have hhr1 : r ∉ U1 := Finset.disjoint_right.mp hdisj hr2
      let f : W → Fin n := fun x => if x ∈ U1 then f1 x else f2 x
      refine ⟨f, by simp [f, hhr1, hf2r], ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        change x ∈ UT at hx
        change y ∈ UT at hy
        rw [← hunion] at hx hy
        by_cases hx1 : x ∈ U1 <;> by_cases hy1 : y ∈ U1
        · simp only [f, if_pos hx1, if_pos hy1] at hxy
          exact hf1_inj hx1 hy1 hxy
        · have hy2 : y ∈ U2 := (mem_union.mp hy).resolve_left hy1
          simp only [f, if_pos hx1, if_neg hy1] at hxy
          exact ((mem_sdiff.mp (hf2_mem y hy2)).2 (hxy ▸ mem_image_of_mem f1 hx1)).elim
        · have hx2 : x ∈ U2 := (mem_union.mp hx).resolve_left hx1
          simp only [f, if_neg hx1, if_pos hy1] at hxy
          exact ((mem_sdiff.mp (hf2_mem x hx2)).2 (hxy.symm ▸ mem_image_of_mem f1 hy1)).elim
        · have hx2 : x ∈ U2 := (mem_union.mp hx).resolve_left hx1
          have hy2 : y ∈ U2 := (mem_union.mp hy).resolve_left hy1
          simp only [f, if_neg hx1, if_neg hy1] at hxy
          exact hf2_inj hx2 hy2 hxy
      · intro x hx
        rw [← hunion] at hx
        by_cases hx1 : x ∈ U1
        · simp only [f, if_pos hx1]
          exact erase_subset v S (hf1_mem x hx1)
        · have hx2 : x ∈ U2 := (mem_union.mp hx).resolve_left hx1
          simp only [f, if_neg hx1]
          exact hS2_sub (hf2_mem x hx2)
      · intro x hx y hy hxy
        rw [← hunion] at hx hy
        by_cases hx1 : x ∈ U1 <;> by_cases hy1 : y ∈ U1
        · simp only [f, if_pos hx1, if_pos hy1]
          exact hf1_adj x hx1 y hy1 hxy
        · have hy2 : y ∈ U2 := (mem_union.mp hy).resolve_left hy1
          rcases hcut x hx1 y hy2 hxy with ⟨rfl, rfl⟩
          simp only [f, if_pos hx1, if_neg hy1, hf1c, hf2r]
          exact hvu.symm
        · have hx2 : x ∈ U2 := (mem_union.mp hx).resolve_left hx1
          rcases hcut y hy1 x hx2 hxy.symm with ⟨rfl, rfl⟩
          simp only [f, if_neg hx1, if_pos hy1, hf1c, hf2r]
          exact hvu
        · have hx2 : x ∈ U2 := (mem_union.mp hx).resolve_left hx1
          have hy2 : y ∈ U2 := (mem_union.mp hy).resolve_left hy1
          simp only [f, if_neg hx1, if_neg hy1]
          exact hf2_adj x hx2 y hy2 hxy
    · push Not at hex
      have hU_eq : UT = {r} := by
        ext x
        simp only [mem_singleton]
        constructor
        · intro hx
          rcases hconn x hx with ⟨p, hpU⟩
          cases p with
          | nil => rfl
          | cons hadj rest =>
            exfalso
            have hrev : (Walk.cons hadj rest).reverse.length = rest.length + 1 := by simp
            cases hrw : (Walk.cons hadj rest).reverse with
            | nil => simp [hrw] at hrev
            | cons hadj' rest' =>
              rename_i w
              have hw_in : w ∈ (Walk.cons hadj rest).reverse.support := by
                rw [hrw]; simp [Walk.support_cons]
              rw [Walk.support_reverse, List.mem_reverse] at hw_in
              exact hex w (hpU w hw_in) hadj'
        · rintro rfl; exact hr
      refine ⟨fun _ => v, rfl, ?_, ?_, ?_⟩
      · intro x hx y hy _
        change x ∈ UT at hx
        change y ∈ UT at hy
        rw [hU_eq, mem_singleton] at hx hy
        rw [hx, hy]
      · intro _ _; exact hv
      · intro x hx y hy hxy
        rw [hU_eq, mem_singleton] at hx hy
        exact (hxy.ne (hx.trans hy.symm)).elim

/-- Either G is (k - 1)-degenerate or G contains a copy of every tree on k + 1 vertices. -/
theorem lks_degenerate_or_copy {n k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    (∀ U : Finset (Fin n), U.Nonempty → ∃ u ∈ U, (G.neighborFinset u ∩ U).card < k) ∨
      Nonempty (T.Copy G) := by
  classical
  by_cases hdeg : ∀ U : Finset (Fin n), U.Nonempty → ∃ u ∈ U, (G.neighborFinset u ∩ U).card < k
  · exact Or.inl hdeg
  right
  push Not at hdeg
  rcases hdeg with ⟨U, ⟨v0, hv0⟩, hkcore⟩
  let r0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  have hconn : ∀ x ∈ (Finset.univ : Finset (Fin (k + 1))),
      ∃ p : T.Walk x r0, ∀ v ∈ p.support, v ∈ (Finset.univ : Finset (Fin (k + 1))) := by
    intro x _
    obtain ⟨p, _, _⟩ := hT.existsUnique_path x r0
    exact ⟨p, fun _ _ => mem_univ _⟩
  obtain ⟨f, _, hf_inj, _, hf_adj⟩ :=
    subtree_embeds_in_kcore G U hkcore hT.isAcyclic (k + 1) Finset.univ r0
      (by rw [card_univ, Fintype.card_fin]) (mem_univ r0) hconn U v0 hv0 Subset.rfl
      (by simp)
  refine ⟨⟨⟨f, fun {x y} hxy => hf_adj x (mem_univ x) y (mem_univ y) hxy⟩, ?_⟩⟩
  intro x y hxy
  exact hf_inj (mem_univ x) (mem_univ y) hxy

end ErdosSosAndDegeneracy

section InternalDegreeBound

/-- Edge double-counting between S and S^c: combining the median degree condition with the
Erdos-Sos degree-sum ceiling forces at least n internal degree sum inside S. -/
theorem lks_internal_S_degree_bound {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (hsum : (∑ v : Fin n, G.degree v) ≤ (k - 1) * n) :
    n ≤ ∑ u ∈ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v),
      (G.neighborFinset u ∩ (Finset.univ.filter fun v : Fin n => k ≤ G.degree v)).card := by
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  have hsplit_deg : ∀ u : Fin n,
      G.degree u = (G.neighborFinset u ∩ S).card + (G.neighborFinset u ∩ Sᶜ).card := by
    intro u
    rw [← card_neighborFinset_eq_degree]
    have hunion : G.neighborFinset u = (G.neighborFinset u ∩ S) ∪ (G.neighborFinset u ∩ Sᶜ) := by
      ext w
      simp only [mem_union, mem_inter, mem_compl]
      tauto
    have hdisj : Disjoint (G.neighborFinset u ∩ S) (G.neighborFinset u ∩ Sᶜ) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (mem_compl.mp (mem_inter.mp hw2).2) (mem_inter.mp hw1).2
    conv_lhs => rw [hunion]
    rw [card_union_of_disjoint hdisj]
  have hcross_eq :
      ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card = ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card := by
    have hL : ∀ u : Fin n, (G.neighborFinset u ∩ Sᶜ).card =
        ∑ w ∈ Sᶜ, if G.Adj u w then 1 else 0 := by
      intro u
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp [mem_inter, mem_neighborFinset, and_comm]
    have hR : ∀ w : Fin n, (G.neighborFinset w ∩ S).card =
        ∑ u ∈ S, if G.Adj u w then 1 else 0 := by
      intro w
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp [mem_inter, mem_neighborFinset, G.adj_comm, and_comm]
    calc
      ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card
          = ∑ u ∈ S, ∑ w ∈ Sᶜ, if G.Adj u w then 1 else 0 :=
            Finset.sum_congr rfl fun u _ => hL u
      _ = ∑ w ∈ Sᶜ, ∑ u ∈ S, if G.Adj u w then 1 else 0 := Finset.sum_comm
      _ = ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card :=
            Finset.sum_congr rfl fun w _ => (hR w).symm
  have hcross_le : ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card ≤ ∑ w ∈ Sᶜ, G.degree w := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  have hsum_split : (∑ u ∈ S, G.degree u) + (∑ w ∈ Sᶜ, G.degree w) = ∑ v : Fin n, G.degree v := by
    exact Finset.sum_add_sum_compl S (fun v => G.degree v)
  have hS_lower : k * S.card ≤ ∑ u ∈ S, G.degree u := by
    calc
      k * S.card = ∑ _u ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ u ∈ S, G.degree u := Finset.sum_le_sum fun u hu => (mem_filter.mp hu).2
  have hsum_S_split :
      ∑ u ∈ S, G.degree u =
        (∑ u ∈ S, (G.neighborFinset u ∩ S).card) + (∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => hsplit_deg u
  change n ≤ 2 * S.card at hS
  change n ≤ ∑ u ∈ S, (G.neighborFinset u ∩ S).card
  have hkn : k * n ≤ 2 * (k * S.card) := by
    calc
      k * n ≤ k * (2 * S.card) := Nat.mul_le_mul_left k hS
      _ = 2 * (k * S.card) := by ring
  have hkn_split : k * n = (k - 1) * n + n := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    rw [Nat.add_mul, one_mul]
  omega

end InternalDegreeBound

theorem main : H1 → H2 → H3 → OMA.R_aist_loebl_komlos_sos_conjecture_R3.H3 := by
  intro h1 h2 h3 n k hn G _ hS T hT hdiam
  have hk_ge6 : 6 ≤ k := by
    have hle := tree_diam_le_edges T hT
    omega
  obtain ⟨m, hm1, G', _, hconn', hS', ⟨hcopy⟩⟩ := lks_reduce_connected hn G hS
  have hcopy_T : Nonempty (T.Copy G') := by
    by_cases hm_small : m ≤ k + 3
    · exact Cut.two_spare m k hm1 hm_small G' hS' T hT
    have hm_ge : k + 4 ≤ m := by omega
    by_cases hes : (k - 1) * m < ∑ v : Fin m, G'.degree v
    · exact erdos_sos_conjecture hm1 G' hes T hT
    have hsum_le : (∑ v : Fin m, G'.degree v) ≤ (k - 1) * m := by omega
    rcases lks_degenerate_or_copy G' T hT with hdeg' | hTcopy
    · have hint' := lks_internal_S_degree_bound (by omega) G' hS' hsum_le
      by_cases hlt : m < 2 * k
      · exact h2 m k hk_ge6 hm_ge hlt G' hconn' hS' hsum_le hdeg' hint' T hT hdiam
      · by_cases heq : m = 2 * k
        · exact h1 m k hk_ge6 heq G' hconn' hS' hsum_le hdeg' hint' T hT hdiam
        · exact h3 m k hk_ge6 (by omega) G' hconn' hS' hsum_le hdeg' hint' T hT hdiam
    · exact hTcopy
  rcases hcopy_T with ⟨cT⟩
  exact ⟨hcopy.comp cT⟩

end OMA.R_aist_loebl_komlos_sos_conjecture_R3_H3_R1
