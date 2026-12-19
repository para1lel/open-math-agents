import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
import Mathlib

/-
# Proof of Burr's conjecture for antidirected trees (step R2.H2.R3.H1)

Credit: @para1lel

We prove `OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3.H1`: every finite digraph `D`
whose underlying undirected graph has chromatic number at least `2k - 2` (`k ≥ 5`) contains every
antidirected tree `T` of order `k` as a subdigraph.

## Proof Structure

1. **Greedy peeling to high arc density:** From `chromaticNumber (fromRel D.Adj) ≥ 2k - 2`,
   peeling vertices of degree `< 2k - 3` produces a nonempty induced loopless subdigraph `D'` on
   `Fin n` with minimum undirected degree at least `2k - 3`, hence strictly more than `(k - 2) * n`
   directed non-loop arcs (average outdegree `> k - 2`).
2. **Jumping-edge theorem for rooted antidirected trees** (Riordan and Scott, arXiv:2609.15893,
   Theorem 8, simplifying GPT-6 Astra's proof of the Erdős-Sós conjecture and settling the
   antidirected tree conjecture of Addario-Berry, Havet, Linhares Sales, Reed, and Thomassé):
   Representing a rooted antidirected tree inductively via `single`, `hang` (degree-1 root), and
   `join` (splitting a root of degree `≥ 2`), we prove in pure `ℕ` arithmetic that the total number
   `J(t)` of `t`-jumping edges summed over all `π : Equiv.Perm (Fin n)` satisfies
   `(n - 1)! * M ≤ J(t) + n! * (t.size - 1)`,
   using the transposition bijection `π ↦ π * swap 0 i` for `hang` and the tail-reversal plus
   canonical minimal-suffix-shift bijection `Φ` for `join`.
3. **Tree-to-`RTree` conversion and leaf attachment:** Deleting a leaf `ℓ` of `T`, converting
   `T \ {ℓ}` rooted at the unique neighbor `r` of `ℓ` into an `RTree` of size `k - 1`, and using
   `(k - 2) * n < M` forces `0 < J(t)`. Any jumping edge `(π, i)` yields an injective embedding of
   `T \ {ℓ}` into `{π 0, ..., π (i - 1)}` with `r ↦ π 0`, which extends by `ℓ ↦ π i` to an
   injective embedding of `T` into `D'` and hence into `D`.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3.Proof

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open Finset SimpleGraph
open scoped Classical

/- ### Part 1: Greedy peeling and arc-density lower bound -/

private lemma greedy_coloring {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℕ) (hp : 0 < p)
    (small : ∀ U : Finset V, U.Nonempty → ∃ u ∈ U, (U.filter (G.Adj u)).card < p)
    (S : Finset V) :
    ∃ c : V → Fin p, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨u, hu, hdeg⟩ := small S hS
      obtain ⟨f, hf⟩ := ih _ (erase_ssubset hu)
      have hlt : ((S.filter (G.Adj u)).image f).card < (univ : Finset (Fin p)).card := by
        rw [card_univ, Fintype.card_fin]
        exact card_image_le.trans_lt hdeg
      obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
      have havoid : ∀ y ∈ S, G.Adj u y → a ≠ f y := fun y hy hadj heq =>
        ha (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hadj⟩, heq.symm⟩)
      refine ⟨fun y => if y = u then a else f y, ?_⟩
      intro x hx y hy hadj
      by_cases hxu : x = u
      · subst hxu
        simpa [hadj.ne.symm] using havoid y hy hadj
      · by_cases hyu : y = u
        · subst hyu
          simpa [hxu] using (havoid x hx hadj.symm).symm
        · simpa [hxu, hyu] using hf x (mem_erase.mpr ⟨hxu, hx⟩) y (mem_erase.mpr ⟨hyu, hy⟩) hadj
    · exact ⟨fun _ => ⟨0, hp⟩, fun x hx => (hS ⟨x, hx⟩).elim⟩

private lemma exists_minDegree_subset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℕ} (hp : 0 < p)
    (hχ : ((p + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    ∃ U : Finset V, U.Nonempty ∧ ∀ u ∈ U, p ≤ (U.filter (G.Adj u)).card := by
  by_contra! h
  obtain ⟨c, hc⟩ := greedy_coloring G p hp h univ
  have hle : G.chromaticNumber ≤ (p : ℕ∞) :=
    chromaticNumber_le_iff_colorable.mpr
      ⟨Coloring.mk c (fun {x y} hadj => hc x (mem_univ x) y (mem_univ y) hadj)⟩
  have hbad : p + 1 ≤ p := by exact_mod_cast hχ.trans hle
  omega

private lemma dense_loopless_subdigraph {k : ℕ} (hk : 2 ≤ k) {V : Type} [Fintype V]
    (D : Digraph V) (hχ : ((2 * k - 2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ (n : ℕ) (_ : 0 < n) (D' : Digraph (Fin n)) (emb : Fin n → V),
      Function.Injective emb ∧
      (∀ x y, D'.Adj x y → D.Adj (emb x) (emb y)) ∧
      (∀ x, ¬ D'.Adj x x) ∧
      (k - 2) * n < (univ.filter (fun p : Fin n × Fin n => D'.Adj p.1 p.2)).card := by
  let G := fromRel D.Adj
  have hχ' : ((2 * k - 3 + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
    have heq : 2 * k - 3 + 1 = 2 * k - 2 := by omega
    rw [heq]
    exact hχ
  obtain ⟨U, hUne, hdeg⟩ := exists_minDegree_subset G (by omega : 0 < 2 * k - 3) hχ'
  let n := U.card
  have hn : 0 < n := hUne.card_pos
  let e : Fin n ≃ ↥U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let D' : Digraph (Fin n) := ⟨fun x y => x ≠ y ∧ D.Adj (e x).1 (e y).1⟩
  let emb : Fin n → V := fun x => (e x).1
  refine ⟨n, hn, D', emb, fun a b hab => e.injective (Subtype.ext hab),
    fun x y hxy => hxy.2, fun x hx => hx.1 rfl, ?_⟩
  let M := (univ.filter (fun p : Fin n × Fin n => D'.Adj p.1 p.2)).card
  have hsum_out : ∑ x : Fin n, (univ.filter (fun y => D'.Adj x y)).card = M := by
    simp only [M, card_filter]
    rw [Fintype.sum_prod_type]
  have hsum_in : ∑ x : Fin n, (univ.filter (fun y => D'.Adj y x)).card = M := by
    simp only [M, card_filter]
    rw [Fintype.sum_prod_type_right]
  have hrow : ∀ x : Fin n, 2 * k - 3 ≤
      (univ.filter (fun y => D'.Adj x y)).card + (univ.filter (fun y => D'.Adj y x)).card := by
    intro x
    have h1 := hdeg (e x).1 (e x).2
    refine h1.trans ?_
    have hcard_eq : (U.filter (G.Adj (e x).1)).card ≤
        (univ.filter (fun y : Fin n => D'.Adj x y ∨ D'.Adj y x)).card := by
      refine card_le_card_of_injOn (fun v => if hv : v ∈ U then e.symm ⟨v, hv⟩ else ⟨0, hn⟩)
        (fun v hv => ?_) (fun v1 hv1 v2 hv2 heq => ?_)
      · obtain ⟨hvU, hadj⟩ := mem_filter.mp hv
        simp only [dif_pos hvU, mem_coe, mem_filter, mem_univ, true_and]
        have hne : (e x).1 ≠ v := hadj.ne
        have hyx : x ≠ e.symm ⟨v, hvU⟩ := by
          intro h
          apply hne
          have := congrArg (fun t => (e t).1) h
          simpa using this
        have hor : D.Adj (e x).1 v ∨ D.Adj v (e x).1 := ((fromRel_adj _ _ _).mp hadj).2
        rcases hor with h | h
        · left
          refine ⟨hyx, ?_⟩
          simpa using h
        · right
          refine ⟨hyx.symm, ?_⟩
          simpa using h
      · obtain ⟨hv1U, _⟩ := mem_filter.mp hv1
        obtain ⟨hv2U, _⟩ := mem_filter.mp hv2
        simp only [dif_pos hv1U, dif_pos hv2U] at heq
        have := congrArg (fun t => (e t).1) heq
        simpa using this
    refine hcard_eq.trans ?_
    have hsub : univ.filter (fun y : Fin n => D'.Adj x y ∨ D'.Adj y x) ⊆
        univ.filter (fun y => D'.Adj x y) ∪ univ.filter (fun y => D'.Adj y x) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
      exact hy
    exact (card_le_card hsub).trans (card_union_le _ _)
  have htot : (2 * k - 3) * n ≤ 2 * M := by
    calc (2 * k - 3) * n = ∑ _x : Fin n, (2 * k - 3) := by simp [mul_comm]
      _ ≤ ∑ x : Fin n, ((univ.filter (fun y => D'.Adj x y)).card +
            (univ.filter (fun y => D'.Adj y x)).card) := sum_le_sum (fun x _ => hrow x)
      _ = M + M := by rw [sum_add_distrib, hsum_out, hsum_in]
      _ = 2 * M := by ring
  have hstrict : 2 * ((k - 2) * n) < (2 * k - 3) * n := by
    have : 2 * (k - 2) < 2 * k - 3 := by omega
    calc 2 * ((k - 2) * n) = (2 * (k - 2)) * n := by ring
      _ < (2 * k - 3) * n := Nat.mul_lt_mul_of_pos_right this hn
  have hlt : (k - 2) * n < M := by omega
  convert hlt

/- ### Part 2: Inductive rooted antidirected trees and embeddings -/

private inductive RTree : Bool → Type
  | single (d : Bool) : RTree d
  | hang {d : Bool} (A : RTree (!d)) : RTree d
  | join {d : Bool} (A B : RTree d) : RTree d

private def RTree.size : {d : Bool} → RTree d → ℕ
  | _, .single _ => 1
  | _, .hang A => A.size + 1
  | _, .join A B => A.size + B.size - 1

private lemma RTree.one_le_size : ∀ {d : Bool} (t : RTree d), 1 ≤ t.size
  | _, .single _ => le_rfl
  | _, .hang A => by simp [RTree.size]
  | _, .join A B => by
    have hA := A.one_le_size
    have hB := B.one_le_size
    simp only [RTree.size]
    omega

private def dirAdj {V : Type} (D' : Digraph V) (d : Bool) (u v : V) : Prop :=
  if d then D'.Adj u v else D'.Adj v u

private lemma dirAdj_not {V : Type} (D' : Digraph V) (d : Bool) (u v : V) :
    dirAdj D' (!d) v u ↔ dirAdj D' d u v := by
  cases d <;> simp [dirAdj]

private def Embeds {V : Type} [DecidableEq V] (D' : Digraph V) :
    {d : Bool} → RTree d → V → Finset V → Prop
  | _, .single _, v, S => v ∈ S
  | d, .hang A, v, S =>
      v ∈ S ∧ ∃ u ∈ S.erase v, dirAdj D' d v u ∧ Embeds D' A u (S.erase v)
  | _, .join A B, v, S =>
      v ∈ S ∧ ∃ SA SB : Finset V, SA ⊆ S ∧ SB ⊆ S ∧
        (∀ x ∈ SA, x ∈ SB → x = v) ∧ Embeds D' A v SA ∧ Embeds D' B v SB

private lemma Embeds.mono {V : Type} [DecidableEq V] {D' : Digraph V} :
    ∀ {d : Bool} {t : RTree d} {v : V} {S S' : Finset V},
      S ⊆ S' → Embeds D' t v S → Embeds D' t v S'
  | _, .single _, _, _, _, hS, hv => hS hv
  | _, .hang _, _, _, _, hS, h => by
      obtain ⟨hv, u, hu, hadj, hA⟩ := h
      exact ⟨hS hv, u, erase_subset_erase _ hS hu, hadj, hA.mono (erase_subset_erase _ hS)⟩
  | _, .join _ _, _, _, _, hS, h => by
      obtain ⟨hv, SA, SB, hSA, hSB, hdisj, hA, hB⟩ := h
      exact ⟨hS hv, SA, SB, hSA.trans hS, hSB.trans hS, hdisj, hA, hB⟩

private lemma RTree.size_cast {d1 d2 : Bool} (h : d1 = d2) (A : RTree d1) :
    (h ▸ A : RTree d2).size = A.size := by
  subst h; rfl

private lemma Embeds.cast_eq {V : Type} [DecidableEq V] {D' : Digraph V} {d1 d2 : Bool}
    (h : d1 = d2) (A : RTree d1) (u : V) (S : Finset V) :
    Embeds D' (h ▸ A : RTree d2) u S → Embeds D' A u S := by
  subst h; exact id

private lemma mem_support_append {V : Type} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {t : V} (ht : t ∈ (p.append q).support) :
    t ∈ p.support ∨ t ∈ q.support := by
  induction p with
  | nil => exact Or.inr ht
  | cons h p' ih =>
    rw [Walk.cons_append, Walk.support_cons, List.mem_cons] at ht
    rcases ht with rfl | ht'
    · exact Or.inl (by simp)
    · rcases ih q ht' with h1 | h2
      · exact Or.inl (by simp [h1])
      · exact Or.inr h2

/- ### Part 3: Permutation sums and the Riordan-Scott jumping-edge bound -/

section Jumping

variable {n : ℕ} (hn : 0 < n) (D' : Digraph (Fin n))

private def z0 : Fin n := ⟨0, hn⟩

private def prefixSet (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (univ.filter (fun j : Fin n => j < i)).image π

private def spanSet (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (univ.filter (fun j : Fin n => 0 < j.val ∧ j ≤ i)).image π

private def suffixSet (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  insert (π (z0 hn)) ((univ.filter (fun j : Fin n => i < j)).image π)

private def suffixR (π : Equiv.Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  insert (π (z0 hn)) ((univ.filter (fun j : Fin n => n - r ≤ j.val)).image π)

private def prefixR (π : Equiv.Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  (univ.filter (fun j : Fin n => j.val ≤ r)).image π

private lemma suffixR_mono (π : Equiv.Perm (Fin n)) {r1 r2 : ℕ} (h : r1 ≤ r2) :
    suffixR hn π r1 ⊆ suffixR hn π r2 := by
  intro x hx
  simp only [suffixR, mem_insert, mem_image, mem_filter, mem_univ, true_and] at hx ⊢
  rcases hx with rfl | ⟨j, hj, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, by omega, rfl⟩

private lemma suffixSet_eq_suffixR (π : Equiv.Perm (Fin n)) (i : Fin n) :
    suffixSet hn π i = suffixR hn π (n - 1 - i.val) := by
  ext x
  simp only [suffixSet, suffixR, mem_insert, mem_image, mem_filter, mem_univ, true_and]
  have hi : i.val < n := i.isLt
  constructor <;> rintro (rfl | ⟨j, hj, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨j, by show n - (n - 1 - i.val) ≤ j.val; have : i.val < j.val := hj; omega, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, by show i.val < j.val; omega, rfl⟩

private lemma notMem_prefixSet (π : Equiv.Perm (Fin n)) (i : Fin n) :
    π i ∉ prefixSet π i := by
  simp only [prefixSet, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
  intro j hj heq
  have := π.injective heq
  subst this
  exact lt_irrefl _ hj

private lemma z0_mem_prefixSet (π : Equiv.Perm (Fin n)) {i : Fin n} (hi : 0 < i.val) :
    π (z0 hn) ∈ prefixSet π i := by
  simp only [prefixSet, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨z0 hn, hi, rfl⟩

private lemma spanSet_swap_eq_prefixSet (π : Equiv.Perm (Fin n)) {i : Fin n} (hi : 0 < i.val) :
    spanSet (π * Equiv.swap (z0 hn) i) i = prefixSet π i := by
  ext x
  simp only [spanSet, prefixSet, mem_image, mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul,
    Function.comp_apply]
  constructor
  · rintro ⟨j, ⟨hj0, hji⟩, rfl⟩
    by_cases hjeq : j = i
    · subst hjeq
      refine ⟨z0 hn, hi, ?_⟩
      simp [Equiv.swap_apply_right]
    · have hjne0 : j ≠ z0 hn := by
        intro h
        have := congrArg Fin.val h
        simp [z0] at this
        omega
      refine ⟨j, lt_of_le_of_ne hji hjeq, ?_⟩
      rw [Equiv.swap_apply_of_ne_of_ne hjne0 hjeq]
  · rintro ⟨j, hji, rfl⟩
    by_cases hj0 : j = z0 hn
    · subst hj0
      refine ⟨i, ⟨hi, le_rfl⟩, ?_⟩
      simp [Equiv.swap_apply_right]
    · have hjpos : 0 < j.val := by
        by_contra h
        apply hj0
        ext
        simp only [z0]
        omega
      refine ⟨j, ⟨hjpos, le_of_lt hji⟩, ?_⟩
      rw [Equiv.swap_apply_of_ne_of_ne hj0 (ne_of_lt hji)]

/-- Tail reversal fixing `0` and reversing `1, ..., n - 1`. -/
private def revTail : Equiv.Perm (Fin n) where
  toFun j := if hj : j.val = 0 then z0 hn else ⟨n - j.val, by omega⟩
  invFun j := if hj : j.val = 0 then z0 hn else ⟨n - j.val, by omega⟩
  left_inv j := by
    by_cases hj : j.val = 0
    · ext; simp [hj, z0]
    · have h1 : n - j.val ≠ 0 := by omega
      ext; simp [hj, h1]; omega
  right_inv j := by
    by_cases hj : j.val = 0
    · ext; simp [hj, z0]
    · have h1 : n - j.val ≠ 0 := by omega
      ext; simp [hj, h1]; omega

private lemma revTail_z0 : revTail hn (z0 hn) = z0 hn := by
  ext; simp [revTail, z0]

private lemma revTail_val_of_ne_zero {j : Fin n} (hj : j.val ≠ 0) :
    (revTail hn j).val = n - j.val := by
  change (if h : j.val = 0 then z0 hn else ⟨n - j.val, by omega⟩).val = n - j.val
  simp [hj]

private lemma revTail_self (j : Fin n) : revTail hn (revTail hn j) = j :=
  (revTail hn).left_inv j

private lemma revTail_pos {i : Fin n} : 0 < (revTail hn i).val ↔ 0 < i.val := by
  by_cases hi : i.val = 0
  · simp [revTail, hi, z0]
  · rw [revTail_val_of_ne_zero hn hi]; omega

private lemma prefixSet_revTail (π : Equiv.Perm (Fin n)) {i : Fin n} (hi : 0 < i.val) :
    prefixSet (π * revTail hn) (revTail hn i) = suffixSet hn π i := by
  have hi0 : i.val ≠ 0 := by omega
  ext x
  simp only [prefixSet, suffixSet, mem_image, mem_filter, mem_univ, true_and, mem_insert,
    Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hj0 : j.val = 0
    · left
      have : j = z0 hn := by ext; exact hj0
      subst this
      rw [revTail_z0]
    · right
      refine ⟨revTail hn j, ?_, rfl⟩
      change i.val < (revTail hn j).val
      have hlt : j.val < (revTail hn i).val := hj
      rw [revTail_val_of_ne_zero hn hi0] at hlt
      rw [revTail_val_of_ne_zero hn hj0]
      omega
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · refine ⟨z0 hn, ?_, by rw [revTail_z0]⟩
      change 0 < (revTail hn i).val
      exact (revTail_pos hn).mpr hi
    · have hj0 : j.val ≠ 0 := by
        have : i.val < j.val := hj
        omega
      refine ⟨revTail hn j, ?_, by rw [revTail_self]⟩
      change (revTail hn j).val < (revTail hn i).val
      have : i.val < j.val := hj
      rw [revTail_val_of_ne_zero hn hj0, revTail_val_of_ne_zero hn hi0]
      omega

/-- Permutation fixing `0`, mapping `1..r` to `n-1..n-r`, and mapping `r+1..n-1` to `1..n-1-r`. -/
private def permShift (r : ℕ) (hr : r < n) : Equiv.Perm (Fin n) where
  toFun j :=
    if h0 : j.val = 0 then z0 hn
    else if h1 : j.val ≤ r then ⟨n - j.val, by omega⟩
    else ⟨j.val - r, by omega⟩
  invFun j :=
    if h0 : j.val = 0 then z0 hn
    else if h1 : j.val + r < n then ⟨j.val + r, by omega⟩
    else ⟨n - j.val, by omega⟩
  left_inv j := by
    by_cases h0 : j.val = 0
    · ext; simp [h0, z0]
    · by_cases h1 : j.val ≤ r
      · have ha : n - j.val ≠ 0 := by omega
        have hb : ¬ n - j.val + r < n := by omega
        ext; simp [h0, h1, ha, hb]; omega
      · have ha : j.val - r ≠ 0 := by omega
        have hb : j.val - r + r < n := by omega
        ext; simp [h0, h1, ha, hb]; omega
  right_inv j := by
    by_cases h0 : j.val = 0
    · ext; simp [h0, z0]
    · by_cases h1 : j.val + r < n
      · have hb : ¬ j.val + r ≤ r := by omega
        ext; simp [h0, h1, hb]
      · have ha : n - j.val ≠ 0 := by omega
        have hb : n - j.val ≤ r := by omega
        ext; simp [h0, h1, ha, hb]; omega

private lemma permShift_z0 {r : ℕ} (hr : r < n) : permShift hn r hr (z0 hn) = z0 hn := by
  ext; simp [permShift, z0]

private lemma permShift_congr {r1 r2 : ℕ} (h1 : r1 < n) (h2 : r2 < n) (heq : r1 = r2) :
    permShift hn r1 h1 = permShift hn r2 h2 := by
  subst heq; rfl

private lemma permShift_val_of_le {r : ℕ} (hr : r < n) {k : Fin n}
    (hk0 : k.val ≠ 0) (hkr : k.val ≤ r) :
    (permShift hn r hr k).val = n - k.val := by
  change (if h0 : k.val = 0 then z0 hn
    else if h1 : k.val ≤ r then ⟨n - k.val, by omega⟩
    else ⟨k.val - r, by omega⟩).val = n - k.val
  simp [hk0, hkr]

private lemma permShift_symm_val_of_add_lt {r : ℕ} (hr : r < n) {j : Fin n}
    (hj0 : 0 < j.val) (hjr : j.val + r < n) :
    ((permShift hn r hr).symm j).val = j.val + r := by
  have hne : j.val ≠ 0 := by omega
  change (if h0 : j.val = 0 then z0 hn
    else if h1 : j.val + r < n then ⟨j.val + r, by omega⟩
    else ⟨n - j.val, by omega⟩).val = j.val + r
  simp [hne, hjr]

private lemma prefixR_permShift_eq_suffixR (π : Equiv.Perm (Fin n)) {r r' : ℕ}
    (hr : r < n) (hle : r' ≤ r) :
    prefixR (π * permShift hn r hr) r' = suffixR hn π r' := by
  ext x
  simp only [prefixR, suffixR, mem_image, mem_filter, mem_univ, true_and, mem_insert,
    Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hk0 : k.val = 0
    · left
      have : k = z0 hn := by ext; exact hk0
      subst this
      rw [permShift_z0]
    · right
      have hkr : k.val ≤ r := le_trans hk hle
      refine ⟨⟨n - k.val, by omega⟩, by dsimp; omega, ?_⟩
      congr 1
      ext
      exact (permShift_val_of_le hn hr hk0 hkr).symm
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · refine ⟨z0 hn, Nat.zero_le r', by rw [permShift_z0]⟩
    · have hjpos : 0 < j.val := by omega
      have hkn : n - j.val < n := by omega
      let k : Fin n := ⟨n - j.val, hkn⟩
      have hk0 : k.val ≠ 0 := by dsimp [k]; omega
      have hkle : k.val ≤ r' := by dsimp [k]; omega
      have hkr : k.val ≤ r := le_trans hkle hle
      refine ⟨k, hkle, ?_⟩
      have hps : permShift hn r hr k = j := by
        ext
        rw [permShift_val_of_le hn hr hk0 hkr]
        dsimp [k]
        omega
      rw [hps]

private def IsJumping (π : Equiv.Perm (Fin n)) {d : Bool} (t : RTree d) (i : Fin n) : Prop :=
  0 < i.val ∧ dirAdj D' d (π (z0 hn)) (π i) ∧ Embeds D' t (π (z0 hn)) (prefixSet π i)

private def IsSpanning (π : Equiv.Perm (Fin n)) {d : Bool} (A : RTree (!d)) (i : Fin n) : Prop :=
  0 < i.val ∧ dirAdj D' d (π (z0 hn)) (π i) ∧ Embeds D' A (π i) (spanSet π i)

private noncomputable def totalJumping {d : Bool} (t : RTree d) : ℕ :=
  ∑ π : Equiv.Perm (Fin n),
    (univ.filter (fun i : Fin n => @IsJumping n hn D' π d t i)).card

private noncomputable def arcCount : ℕ :=
  (univ.filter (fun p : Fin n × Fin n => D'.Adj p.1 p.2)).card

private lemma sum_perm_eval_z0 (f : Fin n → ℕ) :
    ∑ π : Equiv.Perm (Fin n), f (π (z0 hn)) = (n - 1).factorial * ∑ u : Fin n, f u := by
  classical
  have hfiber : ∀ u : Fin n,
      (univ.filter (fun π : Equiv.Perm (Fin n) => π (z0 hn) = u)).card =
      (univ.filter (fun π : Equiv.Perm (Fin n) => π (z0 hn) = z0 hn)).card := by
    intro u
    refine card_bij (fun π _ => Equiv.swap (z0 hn) u * π) ?_ ?_ ?_
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply] at hπ ⊢
      rw [hπ, Equiv.swap_apply_right]
    · intro π1 _ π2 _ heq
      exact mul_left_cancel heq
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ
      refine ⟨Equiv.swap (z0 hn) u * π, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply, hπ,
          Equiv.swap_apply_left]
      · simp [← mul_assoc]
  set c := (univ.filter (fun π : Equiv.Perm (Fin n) => π (z0 hn) = z0 hn)).card
  have hnc : n * c = n.factorial := by
    calc n * c = ∑ _u : Fin n, c := by simp
      _ = ∑ u : Fin n, (univ.filter (fun π : Equiv.Perm (Fin n) => π (z0 hn) = u)).card :=
          sum_congr rfl (fun u _ => (hfiber u).symm)
      _ = (univ : Finset (Equiv.Perm (Fin n))).card := by
          rw [← card_biUnion]
          · congr 1
            ext π
            simp
          · intro u _ v _ huv
            rw [Function.onFun, Finset.disjoint_left]
            intro π h1 h2
            simp only [mem_filter, mem_univ, true_and] at h1 h2
            exact huv (h1.symm.trans h2)
      _ = n.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac : n.factorial = n * (n - 1).factorial := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
    have : n - 1 + 1 = n := by omega
    rw [this]
  have hc : c = (n - 1).factorial := Nat.eq_of_mul_eq_mul_left hn (hnc.trans hfac)
  calc ∑ π : Equiv.Perm (Fin n), f (π (z0 hn))
      = ∑ u : Fin n, ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => π (z0 hn) = u), f (π (z0 hn)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) => π (z0 hn))
            (fun _ _ => mem_univ _)]
    _ = ∑ u : Fin n, (univ.filter (fun π : Equiv.Perm (Fin n) => π (z0 hn) = u)).card * f u := by
          refine sum_congr rfl (fun u _ => ?_)
          rw [sum_congr rfl (fun π hπ => by rw [(mem_filter.mp hπ).2])]
          simp
    _ = ∑ u : Fin n, (n - 1).factorial * f u := by
          refine sum_congr rfl (fun u _ => ?_)
          rw [hfiber u, hc]
    _ = (n - 1).factorial * ∑ u : Fin n, f u := (mul_sum _ _ _).symm

private lemma sum_dirAdj_deg (d : Bool) :
    ∑ π : Equiv.Perm (Fin n), (univ.filter (fun i : Fin n => dirAdj D' d (π (z0 hn)) (π i))).card =
    (n - 1).factorial * arcCount D' := by
  have hperm : ∀ π : Equiv.Perm (Fin n),
      (univ.filter (fun i : Fin n => dirAdj D' d (π (z0 hn)) (π i))).card =
      (univ.filter (fun v : Fin n => dirAdj D' d (π (z0 hn)) v)).card := by
    intro π
    refine card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi
    · intro i1 _ i2 _ heq
      exact π.injective heq
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      exact ⟨π.symm v, by simp [hv], by simp⟩
  simp_rw [hperm]
  rw [sum_perm_eval_z0 hn (fun u => (univ.filter (fun v => dirAdj D' d u v)).card)]
  congr 1
  cases d
  · simp only [dirAdj, Bool.false_eq_true, ↓reduceIte, arcCount, card_filter]
    rw [Fintype.sum_prod_type_right]
  · simp only [dirAdj, ↓reduceIte, arcCount, card_filter]
    rw [Fintype.sum_prod_type]

private lemma totalJumping_single (hloop : ∀ x, ¬ D'.Adj x x) (d : Bool) :
    totalJumping hn D' (.single d) = (n - 1).factorial * arcCount D' := by
  rw [← sum_dirAdj_deg hn D' d]
  unfold totalJumping
  refine sum_congr rfl (fun π _ => ?_)
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  simp only [IsJumping, Embeds]
  constructor
  · exact fun h => h.2.1
  · intro hadj
    have hne : i ≠ z0 hn := by
      intro h
      subst h
      cases d <;> simp [dirAdj] at hadj <;> exact hloop _ hadj
    have hi : 0 < i.val := by
      by_contra h
      apply hne
      ext
      simp only [z0]
      omega
    exact ⟨hi, hadj, z0_mem_prefixSet hn π hi⟩

private lemma totalJumping_hang {d : Bool} (A : RTree (!d)) :
    totalJumping hn D' A ≤ totalJumping hn D' (.hang A) + n.factorial := by
  have hspan_eq : totalJumping hn D' A =
      ∑ π : Equiv.Perm (Fin n),
        (univ.filter (fun i : Fin n => @IsSpanning n hn D' π d A i)).card := by
    unfold totalJumping
    simp only [card_filter]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases hi : 0 < i.val
    · refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (z0 hn) i)) _ _ (fun π => ?_)
      congr 1
      apply propext
      change IsJumping hn D' π A i ↔ IsSpanning hn D' (π * Equiv.swap (z0 hn) i) A i
      unfold IsJumping IsSpanning
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, dirAdj_not, spanSet_swap_eq_prefixSet hn π hi]
    · refine sum_congr rfl (fun π _ => ?_)
      simp [IsJumping, IsSpanning, hi]
  rw [hspan_eq]
  have hper : ∀ π : Equiv.Perm (Fin n),
      (univ.filter (fun i : Fin n => @IsSpanning n hn D' π d A i)).card ≤
      (univ.filter (fun i : Fin n => @IsJumping n hn D' π d (.hang A) i)).card + 1 := by
    intro π
    set S := univ.filter (fun i : Fin n => @IsSpanning n hn D' π d A i)
    by_cases hS : S.Nonempty
    · let i0 := S.min' hS
      have hi0 : i0 ∈ S := min'_mem S hS
      have hsub : S.erase i0 ⊆ univ.filter (fun i : Fin n => @IsJumping n hn D' π d (.hang A) i) := by
        intro j hj
        obtain ⟨hne, hjS⟩ := mem_erase.mp hj
        have hle : i0 ≤ j := min'_le S j hjS
        have hlt : i0 < j := lt_of_le_of_ne hle (Ne.symm hne)
        obtain ⟨hi0_pos, hi0_adj, hi0_emb⟩ := (mem_filter.mp hi0).2
        obtain ⟨hj_pos, hj_adj, _⟩ := (mem_filter.mp hjS).2
        simp only [mem_filter, mem_univ, true_and]
        simp only [IsJumping, Embeds]
        refine ⟨hj_pos, hj_adj, z0_mem_prefixSet hn π hj_pos, π i0, ?_, hi0_adj, ?_⟩
        · rw [mem_erase]
          refine ⟨fun h => ?_, ?_⟩
          · have := congrArg Fin.val (π.injective h)
            simp [z0] at this
            omega
          · simp only [prefixSet, mem_image, mem_filter, mem_univ, true_and]
            exact ⟨i0, hlt, rfl⟩
        · refine hi0_emb.mono ?_
          intro x hx
          simp only [spanSet, mem_image, mem_filter, mem_univ, true_and] at hx
          obtain ⟨k, ⟨hkpos, hkle⟩, rfl⟩ := hx
          rw [mem_erase]
          refine ⟨fun h => ?_, ?_⟩
          · have := congrArg Fin.val (π.injective h)
            simp [z0] at this
            omega
          · simp only [prefixSet, mem_image, mem_filter, mem_univ, true_and]
            exact ⟨k, lt_of_le_of_lt hkle hlt, rfl⟩
      have hcard := card_le_card hsub
      rw [card_erase_of_mem hi0] at hcard
      have hpos : 0 < S.card := hS.card_pos
      omega
    · rw [not_nonempty_iff_eq_empty.mp hS, card_empty]
      exact Nat.zero_le _
  calc ∑ π : Equiv.Perm (Fin n),
        (univ.filter (fun i : Fin n => @IsSpanning n hn D' π d A i)).card
      ≤ ∑ π : Equiv.Perm (Fin n),
          ((univ.filter (fun i : Fin n => @IsJumping n hn D' π d (.hang A) i)).card + 1) :=
        sum_le_sum (fun π _ => hper π)
    _ = totalJumping hn D' (.hang A) + (univ : Finset (Equiv.Perm (Fin n))).card := by
        rw [sum_add_distrib]
        simp [totalJumping]
    _ = totalJumping hn D' (.hang A) + n.factorial := by
        rw [card_univ, Fintype.card_perm, Fintype.card_fin]

private noncomputable def tailCands {d : Bool} (B : RTree d) (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  insert (n - 1) ((range n).filter (fun r => Embeds D' B (π (z0 hn)) (suffixR hn π r)))

private noncomputable def headCands {d : Bool} (B : RTree d) (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  insert (n - 1) ((range n).filter (fun r => Embeds D' B (π (z0 hn)) (prefixR π r)))

private noncomputable def rTail {d : Bool} (B : RTree d) (π : Equiv.Perm (Fin n)) : ℕ :=
  (tailCands hn D' B π).min' ⟨n - 1, mem_insert_self _ _⟩

private noncomputable def rHead {d : Bool} (B : RTree d) (π : Equiv.Perm (Fin n)) : ℕ :=
  (headCands hn D' B π).min' ⟨n - 1, mem_insert_self _ _⟩

private lemma rTail_lt {d : Bool} (B : RTree d) (π : Equiv.Perm (Fin n)) :
    rTail hn D' B π < n := by
  have hle : rTail hn D' B π ≤ n - 1 := min'_le _ _ (mem_insert_self _ _)
  omega

private lemma rHead_lt {d : Bool} (B : RTree d) (π : Equiv.Perm (Fin n)) :
    rHead hn D' B π < n := by
  have hle : rHead hn D' B π ≤ n - 1 := min'_le _ _ (mem_insert_self _ _)
  omega

private lemma rTail_le_of_embeds {d : Bool} (B : RTree d) (π : Equiv.Perm (Fin n))
    {r : ℕ} (hr : r < n) (hemb : Embeds D' B (π (z0 hn)) (suffixR hn π r)) :
    rTail hn D' B π ≤ r ∧ Embeds D' B (π (z0 hn)) (suffixR hn π (rTail hn D' B π)) := by
  have hmem : r ∈ tailCands hn D' B π := by
    unfold tailCands
    rw [mem_insert]
    right
    rw [mem_filter]
    exact ⟨mem_range.mpr hr, hemb⟩
  have hle : rTail hn D' B π ≤ r := min'_le _ _ hmem
  refine ⟨hle, ?_⟩
  have hmin_mem : rTail hn D' B π ∈ tailCands hn D' B π := min'_mem _ _
  unfold tailCands at hmin_mem
  rw [mem_insert] at hmin_mem
  rcases hmin_mem with heq | hfilt
  · refine hemb.mono (suffixR_mono hn π ?_)
    omega
  · exact (mem_filter.mp hfilt).2

private noncomputable def shiftFwd {d : Bool} (B : RTree d) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  π * permShift hn (rTail hn D' B π) (rTail_lt hn D' B π)

private noncomputable def shiftBwd {d : Bool} (B : RTree d) (π' : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  π' * (permShift hn (rHead hn D' B π') (rHead_lt hn D' B π')).symm

private lemma rHead_shiftFwd {d : Bool} (B : RTree d) (π : Equiv.Perm (Fin n)) :
    rHead hn D' B (shiftFwd hn D' B π) = rTail hn D' B π := by
  set r := rTail hn D' B π
  set π' := shiftFwd hn D' B π
  have hπ'0 : π' (z0 hn) = π (z0 hn) := by
    simp [π', shiftFwd, permShift_z0]
  have hle1 : rHead hn D' B π' ≤ r := by
    by_cases htop : r = n - 1
    · rw [htop]
      exact min'_le _ _ (mem_insert_self _ _)
    · have hmem : r ∈ tailCands hn D' B π := min'_mem _ _
      unfold tailCands at hmem
      rw [mem_insert] at hmem
      have hemb : Embeds D' B (π (z0 hn)) (suffixR hn π r) :=
        (mem_filter.mp (hmem.resolve_left htop)).2
      have hemb' : Embeds D' B (π' (z0 hn)) (prefixR π' r) := by
        rw [hπ'0]
        dsimp only [π', shiftFwd, r]
        rw [prefixR_permShift_eq_suffixR hn π (rTail_lt hn D' B π) le_rfl]
        exact hemb
      refine min'_le _ _ ?_
      unfold headCands
      rw [mem_insert]
      right
      rw [mem_filter]
      exact ⟨mem_range.mpr (rTail_lt hn D' B π), hemb'⟩
  have hle2 : r ≤ rHead hn D' B π' := by
    by_contra! hlt
    have hne : rHead hn D' B π' ≠ n - 1 := by
      have := rTail_lt hn D' B π
      omega
    have hmem : rHead hn D' B π' ∈ headCands hn D' B π' := min'_mem _ _
    unfold headCands at hmem
    rw [mem_insert] at hmem
    have hemb' : Embeds D' B (π' (z0 hn)) (prefixR π' (rHead hn D' B π')) :=
      (mem_filter.mp (hmem.resolve_left hne)).2
    have hemb : Embeds D' B (π (z0 hn)) (suffixR hn π (rHead hn D' B π')) := by
      rw [hπ'0] at hemb'
      have hpr : prefixR π' (rHead hn D' B π') = suffixR hn π (rHead hn D' B π') :=
        prefixR_permShift_eq_suffixR hn π (rTail_lt hn D' B π) (le_of_lt hlt)
      rwa [hpr] at hemb'
    have hmem_t : rHead hn D' B π' ∈ tailCands hn D' B π := by
      unfold tailCands
      rw [mem_insert]
      right
      rw [mem_filter]
      exact ⟨mem_range.mpr (rHead_lt hn D' B π'), hemb⟩
    have hle_t : r ≤ rHead hn D' B π' := min'_le _ _ hmem_t
    omega
  exact le_antisymm hle1 hle2

private lemma rTail_shiftBwd {d : Bool} (B : RTree d) (π' : Equiv.Perm (Fin n)) :
    rTail hn D' B (shiftBwd hn D' B π') = rHead hn D' B π' := by
  set r := rHead hn D' B π'
  set π := shiftBwd hn D' B π'
  have hmul : π * permShift hn r (rHead_lt hn D' B π') = π' := by
    dsimp only [π, shiftBwd, r]
    rw [mul_assoc, ← Equiv.Perm.inv_def, inv_mul_cancel, mul_one]
  have hπ0 : π (z0 hn) = π' (z0 hn) := by
    have := congrArg (fun f : Equiv.Perm (Fin n) => f (z0 hn)) hmul
    simpa [permShift_z0] using this
  have hle1 : rTail hn D' B π ≤ r := by
    by_cases htop : r = n - 1
    · rw [htop]
      exact min'_le _ _ (mem_insert_self _ _)
    · have hmem : r ∈ headCands hn D' B π' := min'_mem _ _
      unfold headCands at hmem
      rw [mem_insert] at hmem
      have hemb' : Embeds D' B (π' (z0 hn)) (prefixR π' r) :=
        (mem_filter.mp (hmem.resolve_left htop)).2
      have hemb : Embeds D' B (π (z0 hn)) (suffixR hn π r) := by
        rw [hπ0, ← prefixR_permShift_eq_suffixR hn π (rHead_lt hn D' B π') le_rfl, hmul]
        exact hemb'
      refine min'_le _ _ ?_
      unfold tailCands
      rw [mem_insert]
      right
      rw [mem_filter]
      exact ⟨mem_range.mpr (rHead_lt hn D' B π'), hemb⟩
  have hle2 : r ≤ rTail hn D' B π := by
    by_contra! hlt
    have hne : rTail hn D' B π ≠ n - 1 := by
      have := rHead_lt hn D' B π'
      omega
    have hmem : rTail hn D' B π ∈ tailCands hn D' B π := min'_mem _ _
    unfold tailCands at hmem
    rw [mem_insert] at hmem
    have hemb : Embeds D' B (π (z0 hn)) (suffixR hn π (rTail hn D' B π)) :=
      (mem_filter.mp (hmem.resolve_left hne)).2
    have hemb' : Embeds D' B (π' (z0 hn)) (prefixR π' (rTail hn D' B π)) := by
      rw [← hπ0]
      have hpr : prefixR π' (rTail hn D' B π) = suffixR hn π (rTail hn D' B π) := by
        rw [← hmul]
        exact prefixR_permShift_eq_suffixR hn π (rHead_lt hn D' B π') (le_of_lt hlt)
      rwa [hpr]
    have hmem_h : rTail hn D' B π ∈ headCands hn D' B π' := by
      unfold headCands
      rw [mem_insert]
      right
      rw [mem_filter]
      exact ⟨mem_range.mpr (rTail_lt hn D' B π), hemb'⟩
    have hle_h : r ≤ rTail hn D' B π := min'_le _ _ hmem_h
    omega
  exact le_antisymm hle1 hle2

private noncomputable def shiftEquiv {d : Bool} (B : RTree d) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun := shiftFwd hn D' B
  invFun := shiftBwd hn D' B
  left_inv π := by
    unfold shiftBwd
    rw [permShift_congr hn (rHead_lt hn D' B (shiftFwd hn D' B π)) (rTail_lt hn D' B π)
      (rHead_shiftFwd hn D' B π)]
    dsimp only [shiftFwd]
    rw [mul_assoc, ← Equiv.Perm.inv_def, mul_inv_cancel, mul_one]
  right_inv π' := by
    unfold shiftFwd
    rw [permShift_congr hn (rTail_lt hn D' B (shiftBwd hn D' B π')) (rHead_lt hn D' B π')
      (rTail_shiftBwd hn D' B π')]
    dsimp only [shiftBwd]
    rw [mul_assoc, ← Equiv.Perm.inv_def, inv_mul_cancel, mul_one]

private lemma totalJumping_join {d : Bool} (A B : RTree d) :
    totalJumping hn D' A + totalJumping hn D' B ≤
      (n - 1).factorial * arcCount D' + totalJumping hn D' (.join A B) := by
  let L (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    univ.filter (fun i : Fin n => @IsJumping n hn D' π d A i)
  let R (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    univ.filter (fun i : Fin n => @IsJumping n hn D' (π * revTail hn) d B (revTail hn i))
  let I (π : Equiv.Perm (Fin n)) : Finset (Fin n) := L π ∩ R π
  let N (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    univ.filter (fun i : Fin n => dirAdj D' d (π (z0 hn)) (π i))
  have hsumL : ∑ π : Equiv.Perm (Fin n), (L π).card = totalJumping hn D' A := rfl
  have hsumR : ∑ π : Equiv.Perm (Fin n), (R π).card = totalJumping hn D' B := by
    have hRcard : ∀ π : Equiv.Perm (Fin n),
        (R π).card = (univ.filter (fun i : Fin n => @IsJumping n hn D' (π * revTail hn) d B i)).card := by
      intro π
      refine card_bij (fun i _ => revTail hn i) ?_ ?_ ?_
      · intro i hi
        simp only [R, mem_filter, mem_univ, true_and] at hi ⊢
        exact hi
      · intro i1 _ i2 _ heq
        exact (revTail hn).injective heq
      · intro j hj
        simp only [R, mem_filter, mem_univ, true_and] at hj ⊢
        exact ⟨revTail hn j, by rw [revTail_self]; exact hj, revTail_self hn j⟩
    simp_rw [hRcard]
    exact Fintype.sum_equiv (Equiv.mulRight (revTail hn)) _ _ (fun _ => rfl)
  have hsumN : ∑ π : Equiv.Perm (Fin n), (N π).card = (n - 1).factorial * arcCount D' :=
    sum_dirAdj_deg hn D' d
  have hLR : ∀ π : Equiv.Perm (Fin n), (L π).card + (R π).card ≤ (N π).card + (I π).card := by
    intro π
    have h1 := card_union_add_card_inter (L π) (R π)
    have hsub : L π ∪ R π ⊆ N π := by
      intro i hi
      simp only [mem_union, L, R, N, mem_filter, mem_univ, true_and] at hi ⊢
      simp only [IsJumping] at hi
      rcases hi with h | h
      · exact h.2.1
      · simpa [revTail_z0, revTail_self] using h.2.1
    have h2 := card_le_card hsub
    dsimp only [I]
    omega
  have hI_le : ∀ π : Equiv.Perm (Fin n),
      (I π).card ≤
      (univ.filter (fun i' : Fin n => @IsJumping n hn D' (shiftFwd hn D' B π) d (.join A B) i')).card := by
    intro π
    set r := rTail hn D' B π
    have hr : r < n := rTail_lt hn D' B π
    set π' := shiftFwd hn D' B π
    refine card_le_card_of_injOn (fun i => (permShift hn r hr).symm i) ?_ ?_
    · intro i hi
      simp only [mem_coe, I, mem_inter, L, R, mem_filter, mem_univ, true_and] at hi ⊢
      simp only [IsJumping] at hi ⊢
      obtain ⟨⟨hi_pos, hi_adj, hA⟩, ⟨_, _, hB_rev⟩⟩ := hi
      have hB_suf : Embeds D' B (π (z0 hn)) (suffixR hn π (n - 1 - i.val)) := by
        have hrew : (π * revTail hn) (z0 hn) = π (z0 hn) := by simp [revTail_z0]
        rw [hrew, prefixSet_revTail hn π hi_pos, suffixSet_eq_suffixR hn π i] at hB_rev
        exact hB_rev
      obtain ⟨hr_le, hB_r⟩ := rTail_le_of_embeds hn D' B π (by omega) hB_suf
      have hir : i.val + r < n := by omega
      set i' := (permShift hn r hr).symm i
      have hi'_val : i'.val = i.val + r := permShift_symm_val_of_add_lt hn hr hi_pos hir
      have hπ'0 : π' (z0 hn) = π (z0 hn) := by simp [π', shiftFwd, permShift_z0]
      have hπ'i' : π' i' = π i := by simp [π', shiftFwd, i', r]
      have hi'_pos : 0 < i'.val := by omega
      refine ⟨hi'_pos, by rw [hπ'0, hπ'i']; exact hi_adj, ?_⟩
      unfold Embeds
      refine ⟨z0_mem_prefixSet hn π' hi'_pos, prefixSet π i, suffixR hn π r, ?_, ?_, ?_,
        by rw [hπ'0]; exact hA, by rw [hπ'0]; exact hB_r⟩
      · intro x hx
        simp only [prefixSet, mem_image, mem_filter, mem_univ, true_and] at hx ⊢
        obtain ⟨j, hji, rfl⟩ := hx
        by_cases hj0 : j.val = 0
        · have : j = z0 hn := by ext; exact hj0
          subst this
          exact ⟨z0 hn, hi'_pos, hπ'0⟩
        · have hjpos : 0 < j.val := by omega
          have hjlt : j.val < i.val := hji
          have hjr : j.val + r < n := by omega
          refine ⟨(permShift hn r hr).symm j, ?_, by simp [π', shiftFwd, r]⟩
          change ((permShift hn r hr).symm j).val < i'.val
          rw [permShift_symm_val_of_add_lt hn hr hjpos hjr, hi'_val]
          omega
      · rw [← prefixR_permShift_eq_suffixR hn π hr le_rfl]
        intro x hx
        simp only [prefixR, prefixSet, mem_image, mem_filter, mem_univ, true_and] at hx ⊢
        obtain ⟨k, hkr, rfl⟩ := hx
        refine ⟨k, ?_, rfl⟩
        change k.val < i'.val
        rw [hi'_val]
        omega
      · intro x hxA hxB
        rw [hπ'0]
        simp only [prefixSet, suffixR, mem_image, mem_filter, mem_univ, true_and, mem_insert] at hxA hxB
        obtain ⟨j1, hj1, rfl⟩ := hxA
        rcases hxB with heq | ⟨j2, hj2, heq⟩
        · exact heq
        · have hj12 : j2 = j1 := π.injective heq
          subst hj12
          have : j2.val < i.val := hj1
          omega
    · intro i1 _ i2 _ heq
      exact (permShift hn r hr).symm.injective heq
  have hsumI : ∑ π : Equiv.Perm (Fin n), (I π).card ≤ totalJumping hn D' (.join A B) := by
    calc ∑ π : Equiv.Perm (Fin n), (I π).card
        ≤ ∑ π : Equiv.Perm (Fin n),
            (univ.filter (fun i' : Fin n => @IsJumping n hn D' (shiftFwd hn D' B π) d (.join A B) i')).card :=
          sum_le_sum (fun π _ => hI_le π)
      _ = totalJumping hn D' (.join A B) :=
          Fintype.sum_equiv (shiftEquiv hn D' B) _ _ (fun _ => rfl)
  calc totalJumping hn D' A + totalJumping hn D' B
      = ∑ π : Equiv.Perm (Fin n), ((L π).card + (R π).card) := by
          rw [sum_add_distrib, hsumL, hsumR]
    _ ≤ ∑ π : Equiv.Perm (Fin n), ((N π).card + (I π).card) := sum_le_sum (fun π _ => hLR π)
    _ = (n - 1).factorial * arcCount D' + ∑ π : Equiv.Perm (Fin n), (I π).card := by
          rw [sum_add_distrib, hsumN]
    _ ≤ (n - 1).factorial * arcCount D' + totalJumping hn D' (.join A B) := by omega

/-- Riordan-Scott Theorem 8 in exact `ℕ` arithmetic:
`(n - 1)! * M ≤ J(t) + n! * (t.size - 1)` for every rooted antidirected tree `t`. -/
private theorem jumping_bound (hloop : ∀ x, ¬ D'.Adj x x) :
    ∀ {d : Bool} (t : RTree d),
      (n - 1).factorial * arcCount D' ≤ totalJumping hn D' t + n.factorial * (t.size - 1)
  | d, .single _ => by
      rw [totalJumping_single hn D' hloop d]
      simp [RTree.size]
  | d, .hang A => by
      have ih := jumping_bound hloop A
      have hstep := totalJumping_hang hn D' A
      have hA := A.one_le_size
      have hsz : (RTree.hang A).size - 1 = (A.size - 1) + 1 := by
        simp only [RTree.size]
        omega
      rw [hsz, Nat.mul_add, Nat.mul_one]
      omega
  | d, .join A B => by
      have ihA := jumping_bound hloop A
      have ihB := jumping_bound hloop B
      have hstep := totalJumping_join hn D' A B
      have hA := A.one_le_size
      have hB := B.one_le_size
      have hsz : (RTree.join A B).size - 1 = (A.size - 1) + (B.size - 1) := by
        simp only [RTree.size]
        omega
      rw [hsz, Nat.mul_add]
      omega

end Jumping

/- ### Part 4: Converting an antidirected tree `T` into `RTree` and extending by a leaf -/

section TreeConversion

variable {k : ℕ} (T : Digraph (Fin k))

private noncomputable def isSource (x : Fin k) : Bool :=
  decide (∃ y : Fin k, T.Adj x y)

private lemma isSource_of_adj (hanti : ∀ a b c, T.Adj a b → ¬ T.Adj b c)
    {x y : Fin k} (h : T.Adj x y) :
    isSource T x = true ∧ isSource T y = false := by
  constructor
  · simp [isSource]
    exact ⟨y, h⟩
  · simp only [isSource, decide_eq_false_iff_not, not_exists]
    intro z hz
    exact hanti x y z h hz

private lemma adj_dir_of_undir (hT : IsOrientedTree T)
    (hanti : ∀ a b c, T.Adj a b → ¬ T.Adj b c) {x y : Fin k}
    (h : (fromRel T.Adj).Adj x y) :
    (T.Adj x y ↔ isSource T x = true) ∧
    (T.Adj y x ↔ isSource T x = false) ∧
    isSource T y = !(isSource T x) := by
  rcases ((fromRel_adj _ _ _).mp h).2 with hxy | hyx
  · obtain ⟨hx, hy⟩ := isSource_of_adj T hanti hxy
    have hny : ¬ T.Adj y x := hT.1 x y hxy
    simp [hx, hy, hxy, hny]
  · obtain ⟨hy, hx⟩ := isSource_of_adj T hanti hyx
    have hnx : ¬ T.Adj x y := hT.1 y x hyx
    simp [hx, hy, hyx, hnx]

private lemma exists_leaf (hk : 2 ≤ k) (hT : IsOrientedTree T) :
    ∃ ℓ r : Fin k, (fromRel T.Adj).Adj r ℓ ∧ ∀ z : Fin k, (fromRel T.Adj).Adj ℓ z → z = r := by
  let G := fromRel T.Adj
  have hdeg1 : ∃ ℓ : Fin k, ∀ a b : Fin k, G.Adj ℓ a → G.Adj ℓ b → a = b := by
    by_contra! h
    have grow : ∀ m : ℕ, ∃ x y : Fin k, ∃ p : G.Walk x y, p.IsPath ∧ p.length = m := by
      intro m
      induction m with
      | zero =>
        exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, .nil, by simp, rfl⟩
      | succ m ih =>
        obtain ⟨x, y, p, hp, hlen⟩ := ih
        obtain ⟨a, b, ha, hb, hab⟩ := h x
        have hstep : ∃ z : Fin k, G.Adj z x ∧ s(z, x) ∉ p.edges := by
          cases p with
          | nil => exact ⟨a, ha.symm, by simp⟩
          | @cons _ t _ e q =>
            have hnx : x ∉ q.support := (Walk.cons_isPath_iff e q).mp hp |>.2
            have hunused : ∀ z : Fin k, z ≠ t → s(z, x) ∉ (Walk.cons e q).edges := by
              intro z hzt hm
              rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hm
              rcases hm with (⟨h1, h2⟩ | ⟨h1, _⟩) | hmq
              · exact hzt (h1.trans h2)
              · exact hzt h1
              · exact hnx (Walk.mem_support_of_mem_edges hmq (by simp))
            by_cases hat : a = t
            · exact ⟨b, hb.symm, hunused b (fun hbt => hab (hat.trans hbt.symm))⟩
            · exact ⟨a, ha.symm, hunused a hat⟩
        obtain ⟨z, hzx, hne⟩ := hstep
        exact ⟨z, y, .cons hzx p,
          (hT.2.isAcyclic.isPath_iff_isTrail _).mpr (hp.isTrail.cons hzx hne),
          by rw [Walk.length_cons, hlen]⟩
    obtain ⟨_, _, p, hp, hlen⟩ := grow k
    have hlt := hp.length_lt
    rw [Fintype.card_fin] at hlt
    omega
  obtain ⟨ℓ, hℓ⟩ := hdeg1
  have : Nontrivial (Fin k) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  obtain ⟨r, hℓr⟩ := hT.2.connected.preconnected.exists_adj_of_nontrivial ℓ
  exact ⟨ℓ, r, hℓr.symm, fun z hz => hℓ z r hz hℓr⟩

private lemma leaf_notMem_path {ℓ : Fin k} {G : SimpleGraph (Fin k)}
    (hleaf : ∀ a b : Fin k, G.Adj ℓ a → G.Adj ℓ b → a = b)
    {a b : Fin k} (p : G.Walk a b) (hp : p.IsPath) (ha : a ≠ ℓ) (hb : b ≠ ℓ) :
    ℓ ∉ p.support := by
  induction p with
  | nil => simp [ha.symm]
  | @cons x y z hxy q ih =>
    have ⟨hq, hxq⟩ := (Walk.cons_isPath_iff hxy q).mp hp
    rw [Walk.support_cons, List.mem_cons]
    rintro (rfl | hmem)
    · exact ha rfl
    · by_cases hy : y = ℓ
      · subst hy
        cases q with
        | nil => exact hb rfl
        | @cons _ w _ hℓw q' =>
          have hxw : x = w := hleaf x w hxy.symm hℓw
          subst hxw
          exact hxq (by simp)
      · exact ih hq hy hb hmem

private lemma tree_to_rtree (hT : IsOrientedTree T) (hanti : ∀ a b c, T.Adj a b → ¬ T.Adj b c)
    (U : Finset (Fin k)) :
    ∀ (r : Fin k), r ∈ U →
      (∀ x ∈ U, ∃ w : (fromRel T.Adj).Walk r x, w.IsPath ∧ ∀ z ∈ w.support, z ∈ U) →
      ∃ t : RTree (isSource T r), t.size = U.card ∧
        ∀ {V : Type} [DecidableEq V] (D' : Digraph V) (v : V) (S : Finset V),
          Embeds D' t v S →
          ∃ f : Fin k → V, f r = v ∧ (∀ x ∈ U, f x ∈ S) ∧
            Set.InjOn f U ∧ ∀ x ∈ U, ∀ y ∈ U, T.Adj x y → D'.Adj (f x) (f y) := by
  classical
  let G := fromRel T.Adj
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro r hr hconn
    set N := U.filter (G.Adj r)
    by_cases hN0 : N = ∅
    · have hUeq : U = {r} := by
        ext x
        simp only [mem_singleton]
        constructor
        · intro hx
          obtain ⟨w, _, hw⟩ := hconn x hx
          cases w with
          | nil => rfl
          | @cons _ y _ hry _ =>
            have hyU : y ∈ U := hw y (by simp)
            have hyN : y ∈ N := mem_filter.mpr ⟨hyU, hry⟩
            rw [hN0] at hyN
            exact (notMem_empty _ hyN).elim
        · rintro rfl; exact hr
      refine ⟨.single (isSource T r), by simp [RTree.size, hUeq], ?_⟩
      intro V _ D' v S hv
      refine ⟨fun _ => v, rfl, fun x hx => ?_, fun x hx y hy _ => ?_, fun x hx y hy hxy => ?_⟩
      · rw [hUeq, mem_singleton] at hx; exact hv
      · rw [hUeq, mem_coe, mem_singleton] at hx hy; rw [hx, hy]
      · rw [hUeq, mem_singleton] at hx hy; subst hx; subst hy
        exact (hT.1 _ _ hxy hxy).elim
    · have hNne : N.Nonempty := nonempty_iff_ne_empty.mpr hN0
      by_cases hN1 : N.card = 1
      · obtain ⟨s, hNs⟩ := card_eq_one.mp hN1
        have hsN : s ∈ N := by rw [hNs]; exact mem_singleton_self s
        have hsU : s ∈ U := (mem_filter.mp hsN).1
        have hrs : G.Adj r s := (mem_filter.mp hsN).2
        have hsr : s ≠ r := hrs.ne.symm
        set U' := U.erase r
        have hsU' : s ∈ U' := mem_erase.mpr ⟨hsr, hsU⟩
        have hconn' : ∀ x ∈ U', ∃ w : G.Walk s x, w.IsPath ∧ ∀ z ∈ w.support, z ∈ U' := by
          intro x hx
          obtain ⟨hxr, hxU⟩ := mem_erase.mp hx
          obtain ⟨w, hw, hwU⟩ := hconn x hxU
          cases w with
          | nil => exact (hxr rfl).elim
          | @cons _ y _ hry q =>
            have ⟨hq, hrq⟩ := (Walk.cons_isPath_iff hry q).mp hw
            have hyN : y ∈ N := mem_filter.mpr ⟨hwU y (by simp), hry⟩
            rw [hNs, mem_singleton] at hyN
            subst hyN
            refine ⟨q, hq, fun z hz => mem_erase.mpr ⟨fun hzr => hrq (hzr ▸ hz), hwU z (by simp [hz])⟩⟩
        obtain ⟨A, hAsize, hAemb⟩ := ih U' (erase_ssubset hr) s hsU' hconn'
        have hpol : isSource T s = !(isSource T r) := (adj_dir_of_undir T hT hanti hrs).2.2
        let A' : RTree (!(isSource T r)) := hpol ▸ A
        have hA'size : A'.size = A.size := RTree.size_cast hpol A
        have hA'emb : ∀ {V : Type} [DecidableEq V] (D' : Digraph V) (u : V) (S' : Finset V),
            Embeds D' A' u S' → Embeds D' A u S' :=
          fun D' u S' => Embeds.cast_eq hpol A u S'
        refine ⟨.hang A', ?_, ?_⟩
        · simp only [RTree.size, hA'size, hAsize, U']
          exact card_erase_add_one hr
        · intro V _ D' v S ⟨hvS, u, hu, hadj_vu, hA'u⟩
          obtain ⟨f', hf's, hf'S, hf'inj, hf'adj⟩ := hAemb D' u (S.erase v) (hA'emb D' u (S.erase v) hA'u)
          refine ⟨fun x => if x = r then v else f' x, by simp, ?_, ?_, ?_⟩
          · intro x hx
            by_cases hxr : x = r
            · simpa [hxr] using hvS
            · simp only [if_neg hxr]
              exact (mem_erase.mp (hf'S x (mem_erase.mpr ⟨hxr, hx⟩))).2
          · intro x hx y hy heq
            simp only [mem_coe] at hx hy
            by_cases hxr : x = r <;> by_cases hyr : y = r
            · rw [hxr, hyr]
            · simp only [if_pos hxr, if_neg hyr] at heq
              exact ((mem_erase.mp (hf'S y (mem_erase.mpr ⟨hyr, hy⟩))).1 heq.symm).elim
            · simp only [if_neg hxr, if_pos hyr] at heq
              exact ((mem_erase.mp (hf'S x (mem_erase.mpr ⟨hxr, hx⟩))).1 heq).elim
            · simp only [if_neg hxr, if_neg hyr] at heq
              exact hf'inj (mem_erase.mpr ⟨hxr, hx⟩) (mem_erase.mpr ⟨hyr, hy⟩) heq
          · intro x hx y hy hxy
            have hGxy : G.Adj x y := ⟨fun h => hT.1 x y (h ▸ hxy) (h ▸ hxy), Or.inl hxy⟩
            by_cases hxr : x = r
            · subst hxr
              have hyN : y ∈ N := mem_filter.mpr ⟨hy, hGxy⟩
              rw [hNs, mem_singleton] at hyN
              subst hyN
              simp only [if_neg hsr, hf's]
              have hsrc : isSource T x = true := (isSource_of_adj T hanti hxy).1
              simpa [dirAdj, hsrc] using hadj_vu
            · by_cases hyr : y = r
              · subst hyr
                have hxN : x ∈ N := mem_filter.mpr ⟨hx, hGxy.symm⟩
                rw [hNs, mem_singleton] at hxN
                subst hxN
                simp only [if_neg hsr, hf's]
                have hsrc : isSource T y = false := (isSource_of_adj T hanti hxy).2
                simpa [dirAdj, hsrc] using hadj_vu
              · simp only [if_neg hxr, if_neg hyr]
                exact hf'adj x (mem_erase.mpr ⟨hxr, hx⟩) y (mem_erase.mpr ⟨hyr, hy⟩) hxy
      · have hN2 : 2 ≤ N.card := by
          have := hNne.card_pos
          omega
        obtain ⟨s, hsN⟩ := hNne
        obtain ⟨s', hs'N, hs'ne⟩ := exists_mem_ne (show 1 < N.card by omega) s
        have hsU : s ∈ U := (mem_filter.mp hsN).1
        have hrs : G.Adj r s := (mem_filter.mp hsN).2
        have hrs' : G.Adj r s' := (mem_filter.mp hs'N).2
        let ReachS : Fin k → Prop := fun x =>
          ∃ w : G.Walk s x, ∀ z ∈ w.support, z ∈ U.erase r
        have hnot_reach_s' : ¬ ReachS s' := by
          rintro ⟨w, hw⟩
          let p := w.toPath
          have hpU : ∀ z ∈ p.1.support, z ∈ U.erase r := fun z hz => hw z (Walk.support_toPath_subset_support w hz)
          have hrp : r ∉ p.1.support := fun hr_in => (mem_erase.mp (hpU r hr_in)).1 rfl
          let p1 : G.Walk r s' := Walk.cons hrs' Walk.nil
          let p2 : G.Walk r s' := Walk.cons hrs p.1
          have hp1 : p1.IsPath := by simp [p1, hrs'.ne]
          have hp2 : p2.IsPath := (Walk.cons_isPath_iff hrs p.1).mpr ⟨p.2, hrp⟩
          have heq := (hT.2.isAcyclic.subsingleton_path r s').elim (⟨p1, hp1⟩ : G.Path r s') ⟨p2, hp2⟩
          have hsupp := congrArg (fun q : G.Path r s' => q.1.support) heq
          have hsecond : s' = s := by
            cases hq : p.1 with
            | nil => rfl
            | cons _ _ =>
              simp [p1, p2, hq] at hsupp
          exact hs'ne hsecond
        set U1 := insert r (U.filter (fun x => x ≠ r ∧ ReachS x))
        set U2 := insert r (U.filter (fun x => x ≠ r ∧ ¬ ReachS x))
        have hU1_sub : U1 ⊆ U := by
          intro x hx
          simp only [U1, mem_insert, mem_filter] at hx
          rcases hx with rfl | ⟨hxU, _⟩
          · exact hr
          · exact hxU
        have hU2_sub : U2 ⊆ U := by
          intro x hx
          simp only [U2, mem_insert, mem_filter] at hx
          rcases hx with rfl | ⟨hxU, _⟩
          · exact hr
          · exact hxU
        have hs_in_U1 : s ∈ U1 := by
          simp only [U1, mem_insert, mem_filter]
          right
          exact ⟨hsU, hrs.ne.symm, ⟨Walk.nil, fun z hz => by
            simp only [Walk.support_nil, List.mem_singleton] at hz
            subst hz
            exact mem_erase.mpr ⟨hrs.ne.symm, hsU⟩⟩⟩
        have hs'_in_U2 : s' ∈ U2 := by
          simp only [U2, mem_insert, mem_filter]
          right
          exact ⟨(mem_filter.mp hs'N).1, hrs'.ne.symm, hnot_reach_s'⟩
        have hs'_not_U1 : s' ∉ U1 := by
          simp only [U1, mem_insert, mem_filter, not_or, not_and]
          exact ⟨hrs'.ne.symm, fun _ _ hr' => hnot_reach_s' hr'⟩
        have hs_not_U2 : s ∉ U2 := by
          simp only [U2, mem_insert, mem_filter, not_or, not_and, not_not]
          exact ⟨hrs.ne.symm, fun _ _ => ⟨Walk.nil, fun z hz => by
            simp only [Walk.support_nil, List.mem_singleton] at hz
            subst hz
            exact mem_erase.mpr ⟨hrs.ne.symm, hsU⟩⟩⟩
        have hU1_ssub : U1 ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hU1_sub, fun heq =>
          hs'_not_U1 (heq ▸ (mem_filter.mp hs'N).1)⟩
        have hU2_ssub : U2 ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hU2_sub, fun heq =>
          hs_not_U2 (heq ▸ hsU)⟩
        have hU_union : U1 ∪ U2 = U := by
          ext x
          simp only [mem_union, U1, U2, mem_insert, mem_filter]
          constructor
          · rintro ((rfl | ⟨hx, _⟩) | (rfl | ⟨hx, _⟩)) <;> assumption
          · intro hx
            by_cases hxr : x = r
            · exact Or.inl (Or.inl hxr)
            · by_cases hrx : ReachS x
              · exact Or.inl (Or.inr ⟨hx, hxr, hrx⟩)
              · exact Or.inr (Or.inr ⟨hx, hxr, hrx⟩)
        have hU_inter : U1 ∩ U2 = {r} := by
          ext x
          simp only [mem_inter, U1, U2, mem_insert, mem_filter, mem_singleton]
          constructor
          · rintro ⟨hx1 | ⟨_, _, h1⟩, hx2 | ⟨_, _, h2⟩⟩
            · exact hx1
            · exact hx1
            · exact hx2
            · exact (h2 h1).elim
          · rintro rfl
            exact ⟨Or.inl rfl, Or.inl rfl⟩
        have hconn1 : ∀ x ∈ U1, ∃ w : G.Walk r x, w.IsPath ∧ ∀ z ∈ w.support, z ∈ U1 := by
          intro x hx
          simp only [U1, mem_insert, mem_filter] at hx
          rcases hx with rfl | ⟨_, _, w, hw⟩
          · exact ⟨Walk.nil, by simp, fun z hz => by simp at hz; subst hz; exact mem_insert_self _ _⟩
          · let p := w.toPath
            have hpU : ∀ z ∈ p.1.support, z ∈ U.erase r :=
              fun z hz => hw z (Walk.support_toPath_subset_support w hz)
            have hrp : r ∉ p.1.support := fun hr_in => (mem_erase.mp (hpU r hr_in)).1 rfl
            refine ⟨Walk.cons hrs p.1, (Walk.cons_isPath_iff hrs p.1).mpr ⟨p.2, hrp⟩, fun z hz => ?_⟩
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hzp
            · exact mem_insert_self _ _
            · simp only [U1, mem_insert, mem_filter]
              right
              obtain ⟨hzr, hzU⟩ := mem_erase.mp (hpU z hzp)
              refine ⟨hzU, hzr, p.1.takeUntil z hzp, fun y hy =>
                hpU y (Walk.support_takeUntil_subset_support p.1 hzp hy)⟩
        have hconn2 : ∀ x ∈ U2, ∃ w : G.Walk r x, w.IsPath ∧ ∀ z ∈ w.support, z ∈ U2 := by
          intro x hx
          simp only [U2, mem_insert, mem_filter] at hx
          rcases hx with rfl | ⟨hxU, hxr, hnotx⟩
          · exact ⟨Walk.nil, by simp, fun z hz => by simp at hz; subst hz; exact mem_insert_self _ _⟩
          · obtain ⟨w, hw, hwU⟩ := hconn x hxU
            refine ⟨w, hw, fun z hz => ?_⟩
            by_cases hzr : z = r
            · subst hzr; exact mem_insert_self _ _
            · simp only [U2, mem_insert, mem_filter]
              right
              refine ⟨hwU z hz, hzr, ?_⟩
              rintro ⟨w0, hw0⟩
              cases w with
              | nil => exact hxr rfl
              | @cons _ y _ hry q =>
                have ⟨_, hrq⟩ := (Walk.cons_isPath_iff hry q).mp hw
                rw [Walk.support_cons, List.mem_cons] at hz
                have hzq : z ∈ q.support := hz.resolve_left hzr
                have hq_erase : ∀ t ∈ q.support, t ∈ U.erase r := fun t ht =>
                  mem_erase.mpr ⟨fun htr => hrq (htr ▸ ht), hwU t (by simp [ht])⟩
                refine hnotx ⟨w0.append (q.dropUntil z hzq), fun t ht => ?_⟩
                rcases mem_support_append w0 (q.dropUntil z hzq) ht with h1 | h2
                · exact hw0 t h1
                · exact hq_erase t (Walk.support_dropUntil_subset_support q hzq h2)
        obtain ⟨A, hAsize, hAemb⟩ := ih U1 hU1_ssub r (mem_insert_self _ _) hconn1
        obtain ⟨B, hBsize, hBemb⟩ := ih U2 hU2_ssub r (mem_insert_self _ _) hconn2
        refine ⟨.join A B, ?_, ?_⟩
        · simp only [RTree.size, hAsize, hBsize]
          have hc := card_union_add_card_inter U1 U2
          rw [hU_union, hU_inter, card_singleton] at hc
          omega
        · intro V _ D' v S ⟨_, SA, SB, hSA, hSB, hdisj, hA, hB⟩
          obtain ⟨f1, hf1r, hf1S, hf1inj, hf1adj⟩ := hAemb D' v SA hA
          obtain ⟨f2, hf2r, hf2S, hf2inj, hf2adj⟩ := hBemb D' v SB hB
          refine ⟨fun x => if x ∈ U1 then f1 x else f2 x,
            by dsimp only; rw [if_pos (show r ∈ U1 from mem_insert_self r _)]; exact hf1r, ?_, ?_, ?_⟩
          · intro x hx
            by_cases hx1 : x ∈ U1
            · simp only [if_pos hx1]; exact hSA (hf1S x hx1)
            · have hx2 : x ∈ U2 := by
                rw [← hU_union, mem_union] at hx
                exact hx.resolve_left hx1
              simp only [if_neg hx1]; exact hSB (hf2S x hx2)
          · intro x hx y hy heq
            simp only [mem_coe] at hx hy
            by_cases hx1 : x ∈ U1 <;> by_cases hy1 : y ∈ U1
            · simp only [if_pos hx1, if_pos hy1] at heq
              exact hf1inj hx1 hy1 heq
            · have hy2 : y ∈ U2 := by rw [← hU_union, mem_union] at hy; exact hy.resolve_left hy1
              simp only [if_pos hx1, if_neg hy1] at heq
              have hv_eq : f2 y = v := hdisj (f2 y) (heq ▸ hf1S x hx1) (hf2S y hy2)
              have hyr : y = r := hf2inj hy2 (mem_insert_self _ _) (hv_eq.trans hf2r.symm)
              exact (hy1 (hyr ▸ mem_insert_self _ _)).elim
            · have hx2 : x ∈ U2 := by rw [← hU_union, mem_union] at hx; exact hx.resolve_left hx1
              simp only [if_neg hx1, if_pos hy1] at heq
              have hv_eq : f2 x = v := hdisj (f2 x) (heq.symm ▸ hf1S y hy1) (hf2S x hx2)
              have hxr : x = r := hf2inj hx2 (mem_insert_self _ _) (hv_eq.trans hf2r.symm)
              exact (hx1 (hxr ▸ mem_insert_self _ _)).elim
            · have hx2 : x ∈ U2 := by rw [← hU_union, mem_union] at hx; exact hx.resolve_left hx1
              have hy2 : y ∈ U2 := by rw [← hU_union, mem_union] at hy; exact hy.resolve_left hy1
              simp only [if_neg hx1, if_neg hy1] at heq
              exact hf2inj hx2 hy2 heq
          · intro x hx y hy hxy
            have hGxy : G.Adj x y := ⟨fun h => hT.1 x y (h ▸ hxy) (h ▸ hxy), Or.inl hxy⟩
            have hnocross : ∀ a ∈ U1, ∀ b ∈ U2, a ≠ r → b ≠ r → ¬ G.Adj a b := by
              intro a ha b hb har hbr hab
              simp only [U1, mem_insert, mem_filter] at ha
              simp only [U2, mem_insert, mem_filter] at hb
              obtain ⟨_, _, w, hw⟩ := ha.resolve_left har
              obtain ⟨hbU, _, hnotb⟩ := hb.resolve_left hbr
              refine hnotb ⟨w.append (Walk.cons hab Walk.nil), fun t ht => ?_⟩
              rcases mem_support_append w (Walk.cons hab Walk.nil) ht with h1 | h2
              · exact hw t h1
              · simp at h2
                rcases h2 with rfl | rfl
                · exact hw _ (Walk.end_mem_support w)
                · exact mem_erase.mpr ⟨hbr, hbU⟩
            by_cases hx1 : x ∈ U1 <;> by_cases hy1 : y ∈ U1
            · simp only [if_pos hx1, if_pos hy1]
              exact hf1adj x hx1 y hy1 hxy
            · have hy2 : y ∈ U2 := by rw [← hU_union, mem_union] at hy; exact hy.resolve_left hy1
              have hyr : y ≠ r := fun h => hy1 (h ▸ mem_insert_self _ _)
              have hxr : x = r := by
                by_contra hne
                exact hnocross x hx1 y hy2 hne hyr hGxy
              subst hxr
              simp only [if_pos hx1, if_neg hy1, hf1r, ← hf2r]
              exact hf2adj x (mem_insert_self _ _) y hy2 hxy
            · have hx2 : x ∈ U2 := by rw [← hU_union, mem_union] at hx; exact hx.resolve_left hx1
              have hxr : x ≠ r := fun h => hx1 (h ▸ mem_insert_self _ _)
              have hyr : y = r := by
                by_contra hne
                exact hnocross y hy1 x hx2 hne hxr hGxy.symm
              subst hyr
              simp only [if_neg hx1, if_pos hy1, hf1r, ← hf2r]
              exact hf2adj x hx2 y (mem_insert_self _ _) hxy
            · have hx2 : x ∈ U2 := by rw [← hU_union, mem_union] at hx; exact hx.resolve_left hx1
              have hy2 : y ∈ U2 := by rw [← hU_union, mem_union] at hy; exact hy.resolve_left hy1
              simp only [if_neg hx1, if_neg hy1]
              exact hf2adj x hx2 y hy2 hxy

end TreeConversion

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3.Proof

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3.Proof
open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3.H1 := by
  intro k hk V _ D hχ T hT _ hanti
  obtain ⟨n, hn, D', emb, hemb_inj, hemb_adj, hloop, hdense⟩ :=
    dense_loopless_subdigraph (by omega : 2 ≤ k) D hχ
  obtain ⟨ℓ, r, hrℓ, hℓuniq⟩ := exists_leaf T (by omega : 2 ≤ k) hT
  have hrne : r ≠ ℓ := hrℓ.ne
  set U_T : Finset (Fin k) := univ.erase ℓ
  have hrU : r ∈ U_T := mem_erase.mpr ⟨hrne, mem_univ r⟩
  have hconn : ∀ x ∈ U_T, ∃ w : (fromRel T.Adj).Walk r x, w.IsPath ∧ ∀ z ∈ w.support, z ∈ U_T := by
    intro x hx
    have hxne : x ≠ ℓ := (mem_erase.mp hx).1
    obtain ⟨w⟩ := hT.2.connected r x
    let p := w.toPath
    have hnotℓ : ℓ ∉ p.1.support :=
      leaf_notMem_path (fun a b ha hb => (hℓuniq a ha).trans (hℓuniq b hb).symm) p.1 p.2 hrne hxne
    exact ⟨p.1, p.2, fun z hz => mem_erase.mpr ⟨fun h => hnotℓ (h ▸ hz), mem_univ z⟩⟩
  obtain ⟨t, htsize, htemb⟩ := tree_to_rtree T hT hanti U_T r hrU hconn
  have htsize' : t.size = k - 1 := by
    rw [htsize, card_erase_of_mem (mem_univ ℓ), card_univ, Fintype.card_fin]
  have hbound := jumping_bound hn D' hloop t
  have hfac : n.factorial = n * (n - 1).factorial := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
    have : n - 1 + 1 = n := by omega
    rw [this]
  have hJpos : 0 < totalJumping hn D' t := by
    have h1 : n.factorial * (t.size - 1) < (n - 1).factorial * arcCount D' := by
      have htsz : t.size - 1 = k - 2 := by omega
      rw [htsz, hfac]
      calc n * (n - 1).factorial * (k - 2) = (n - 1).factorial * ((k - 2) * n) := by ring
        _ < (n - 1).factorial * arcCount D' :=
            Nat.mul_lt_mul_of_pos_left hdense (Nat.factorial_pos _)
    omega
  have hex : ∃ π : Equiv.Perm (Fin n), ∃ i : Fin n, IsJumping hn D' π t i := by
    by_contra! hno
    have hzero : totalJumping hn D' t = 0 := by
      unfold totalJumping
      refine sum_eq_zero (fun π _ => ?_)
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _
      exact hno π i
    omega
  obtain ⟨π, i, hi_pos, hi_adj, hi_emb⟩ := hex
  obtain ⟨f', hf'r, hf'S, hf'inj, hf'adj⟩ := htemb D' (π (z0 hn)) (prefixSet π i) hi_emb
  let g : Fin k → Fin n := fun x => if x = ℓ then π i else f' x
  have hg_inj : Function.Injective g := by
    intro x y heq
    have hnotmem := notMem_prefixSet π i
    by_cases hx : x = ℓ <;> by_cases hy : y = ℓ
    · rw [hx, hy]
    · simp only [g, if_pos hx, if_neg hy] at heq
      exact (hnotmem (heq ▸ hf'S y (mem_erase.mpr ⟨hy, mem_univ y⟩))).elim
    · simp only [g, if_neg hx, if_pos hy] at heq
      exact (hnotmem (heq.symm ▸ hf'S x (mem_erase.mpr ⟨hx, mem_univ x⟩))).elim
    · simp only [g, if_neg hx, if_neg hy] at heq
      exact hf'inj (mem_erase.mpr ⟨hx, mem_univ x⟩) (mem_erase.mpr ⟨hy, mem_univ y⟩) heq
  have hg_adj : ∀ x y : Fin k, T.Adj x y → D'.Adj (g x) (g y) := by
    intro x y hxy
    have hGxy : (fromRel T.Adj).Adj x y := ⟨fun h => hT.1 x y (h ▸ hxy) (h ▸ hxy), Or.inl hxy⟩
    by_cases hx : x = ℓ
    · subst hx
      have hyr : y = r := hℓuniq y hGxy
      subst hyr
      simp only [g, if_pos rfl, if_neg hrne, hf'r]
      have hsrc : isSource T y = false := (isSource_of_adj T hanti hxy).2
      simpa [dirAdj, hsrc] using hi_adj
    · by_cases hy : y = ℓ
      · subst hy
        have hxr : x = r := hℓuniq x hGxy.symm
        subst hxr
        simp only [g, if_neg hrne, if_pos rfl, hf'r]
        have hsrc : isSource T x = true := (isSource_of_adj T hanti hxy).1
        simpa [dirAdj, hsrc] using hi_adj
      · simp only [g, if_neg hx, if_neg hy]
        exact hf'adj x (mem_erase.mpr ⟨hx, mem_univ x⟩) y (mem_erase.mpr ⟨hy, mem_univ y⟩) hxy
  exact ⟨emb ∘ g, hemb_inj.comp hg_inj, fun a b hab => hemb_adj _ _ (hg_adj a b hab)⟩
