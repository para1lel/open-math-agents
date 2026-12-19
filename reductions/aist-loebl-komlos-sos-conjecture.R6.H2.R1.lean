import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R6
import Mathlib

/-
# Structural, component-averaging, and Erdős-Sós reduction for sparse Loebl-Komlós-Sós (step R6.H2)

Reduction `aist-loebl-komlos-sos-conjecture.R6.H2.R1` of `aist-loebl-komlos-sos-conjecture.R6.H2`.
Credit: @para1lel

For any instance `(n, k, G, T)` of the sparse Loebl-Komlós-Sós conjecture (`1 ≤ n`, `2 * k < n`,
`n ≤ 2 * |S|` where `S = {v | k ≤ G.degree v}`, `T` a tree on `Fin (k + 1)`), we prove
unconditionally:

1. **Full Erdős-Sós Conjecture (`erdos_sos`, exported):**
   Formalizing Riordan and Scott (arXiv:2609.15893, Theorem 7, simplifying GPT-6 Astra's proof)
   in exact `ℕ` permutation sums via inductive rooted trees (`single`, `hang`, `join`), the
   transposition bijection `π ↦ π * swap 0 i`, and the tail-reversal plus canonical minimal-suffix
   shift bijection `shiftEquiv`, we prove that every graph `G` on `Fin n` with
   `(k - 1) * n < ∑ v, G.degree v` contains every tree `T` on `Fin (k + 1)` as a subgraph.
2. **Connected-component averaging and spanning-tree discharge (`k + 2 ≤ m`):**
   By strong induction over `G`-closed subsets of `Fin n`, there exists a connected component `C`
   of `G` with `1 ≤ |C| ≤ 2 * |S ∩ C|`. Pulling `G` back to a connected graph `G'` on `Fin m`
   (`m = |C|`), every case `m ≤ k + 1` (including the spanning case `m = k + 1`) is discharged
   unconditionally by placing the smaller bipartition class of `T` inside the universal set `S'`,
   and every case `(k - 1) * m < ∑ v, G'.degree v` is discharged by `erdos_sos`.
3. **Sharp internal-edge lower bound inside `S'` (`m ≤ ∑ u ∈ S', deg_{S'}(u)`):**
   By exact `(S', S'ᶜ)` handshaking combined with `∑ deg ≤ (k - 1) * m` and `m ≤ 2 * |S'|`,
   we prove `m ≤ ∑ u ∈ S', (G'.neighborFinset u ∩ S').card`, ruling out all independent-`S'`
   instances and guaranteeing an edge `G'.Adj u v` inside `S'`.
4. **Complete diameter `≤ 3` discharge (all stars, double stars, and `k ≤ 3`):**
   `k = 0` is trivial; every tree on `k + 1` vertices (`1 ≤ k`) without a 4-edge simple path is
   covered by a single edge `x - y` (double star) and embeds onto any edge `u - v` inside `S'`.
   Thus every remaining instance has `4 ≤ k` and a 4-edge path in `T`.

The remaining connected low-average-degree core splits orthogonally into three disjoint hypotheses
(each strictly implied by `R6.H2`, with `H1` implied by passing to two disjoint copies `G ⊔ G`
of order `2 * m > 2 * k`):
* `H1`: dense connected component (`4 ≤ k`, `k + 2 ≤ m ≤ 2 * k`, 4-edge path),
* `H2`: sparse connected small-diameter trees (`4 ≤ k`, `2 * k < m`, 4-edge path, no 6-edge path;
  Piguet-Stein `diam ∈ {4, 5}` regime),
* `H3`: sparse connected large-diameter trees (`6 ≤ k`, `2 * k < m`, 6-edge path; open sparse LKS core).
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R6_H2_R1

open Finset SimpleGraph
open scoped Classical

/- ### Part 1: Inductive rooted trees and the Erdős-Sós jumping-edge theorem -/

private inductive UTree : Type
  | single : UTree
  | hang (A : UTree) : UTree
  | join (A B : UTree) : UTree

private def UTree.size : UTree → ℕ
  | .single => 1
  | .hang A => A.size + 1
  | .join A B => A.size + B.size - 1

private lemma UTree.one_le_size : ∀ t : UTree, 1 ≤ t.size
  | .single => le_rfl
  | .hang A => by simp [UTree.size]
  | .join A B => by
    have hA := A.one_le_size
    have hB := B.one_le_size
    simp only [UTree.size]
    omega

private def UEmbeds {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    UTree → V → Finset V → Prop
  | .single, v, S => v ∈ S
  | .hang A, v, S =>
      v ∈ S ∧ ∃ u ∈ S.erase v, G.Adj v u ∧ UEmbeds G A u (S.erase v)
  | .join A B, v, S =>
      v ∈ S ∧ ∃ SA SB : Finset V, SA ⊆ S ∧ SB ⊆ S ∧
        (∀ x ∈ SA, x ∈ SB → x = v) ∧ UEmbeds G A v SA ∧ UEmbeds G B v SB

private lemma UEmbeds.mono {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {t : UTree} {v : V} {S S' : Finset V},
      S ⊆ S' → UEmbeds G t v S → UEmbeds G t v S'
  | .single, _, _, _, hS, hv => hS hv
  | .hang _, _, _, _, hS, h => by
      obtain ⟨hv, u, hu, hadj, hA⟩ := h
      exact ⟨hS hv, u, erase_subset_erase _ hS hu, hadj, hA.mono (erase_subset_erase _ hS)⟩
  | .join _ _, _, _, _, hS, h => by
      obtain ⟨hv, SA, SB, hSA, hSB, hdisj, hA, hB⟩ := h
      exact ⟨hS hv, SA, SB, hSA.trans hS, hSB.trans hS, hdisj, hA, hB⟩

private lemma mem_support_append {V : Type} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {t : V} (ht : t ∈ (p.append q).support) :
    t ∈ p.support ∨ t ∈ q.support := by
  induction p with
  | nil => exact Or.inr ht
  | cons _ p' ih =>
    rw [Walk.cons_append, Walk.support_cons, List.mem_cons] at ht
    rcases ht with rfl | ht'
    · exact Or.inl (by simp)
    · rcases ih q ht' with h1 | h2
      · exact Or.inl (by simp [h1])
      · exact Or.inr h2

section Jumping

variable {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))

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

private def IsJumping (π : Equiv.Perm (Fin n)) (t : UTree) (i : Fin n) : Prop :=
  0 < i.val ∧ G.Adj (π (z0 hn)) (π i) ∧ UEmbeds G t (π (z0 hn)) (prefixSet π i)

private def IsSpanning (π : Equiv.Perm (Fin n)) (A : UTree) (i : Fin n) : Prop :=
  0 < i.val ∧ G.Adj (π (z0 hn)) (π i) ∧ UEmbeds G A (π i) (spanSet π i)

private noncomputable def totalJumping (t : UTree) : ℕ :=
  ∑ π : Equiv.Perm (Fin n),
    (univ.filter (fun i : Fin n => IsJumping hn G π t i)).card

private noncomputable def degSum : ℕ :=
  ∑ u : Fin n, (univ.filter (fun v : Fin n => G.Adj u v)).card

private lemma sum_perm_eval_z0 (f : Fin n → ℕ) :
    ∑ π : Equiv.Perm (Fin n), f (π (z0 hn)) = (n - 1).factorial * ∑ u : Fin n, f u := by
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

private lemma sum_adj_deg :
    ∑ π : Equiv.Perm (Fin n), (univ.filter (fun i : Fin n => G.Adj (π (z0 hn)) (π i))).card =
    (n - 1).factorial * degSum G := by
  have hperm : ∀ π : Equiv.Perm (Fin n),
      (univ.filter (fun i : Fin n => G.Adj (π (z0 hn)) (π i))).card =
      (univ.filter (fun v : Fin n => G.Adj (π (z0 hn)) v)).card := by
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
  exact sum_perm_eval_z0 hn (fun u => (univ.filter (fun v => G.Adj u v)).card)

private lemma totalJumping_single :
    totalJumping hn G .single = (n - 1).factorial * degSum G := by
  rw [← sum_adj_deg hn G]
  unfold totalJumping
  refine sum_congr rfl (fun π _ => ?_)
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  simp only [IsJumping, UEmbeds]
  constructor
  · exact fun h => h.2.1
  · intro hadj
    have hne : i ≠ z0 hn := by
      intro h
      subst h
      exact hadj.ne rfl
    have hi : 0 < i.val := by
      by_contra h
      apply hne
      ext
      simp only [z0]
      omega
    exact ⟨hi, hadj, z0_mem_prefixSet hn π hi⟩

private lemma totalJumping_hang (A : UTree) :
    totalJumping hn G A ≤ totalJumping hn G (.hang A) + n.factorial := by
  have hspan_eq : totalJumping hn G A =
      ∑ π : Equiv.Perm (Fin n),
        (univ.filter (fun i : Fin n => IsSpanning hn G π A i)).card := by
    unfold totalJumping
    simp only [card_filter]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases hi : 0 < i.val
    · refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (z0 hn) i)) _ _ (fun π => ?_)
      congr 1
      apply propext
      change IsJumping hn G π A i ↔ IsSpanning hn G (π * Equiv.swap (z0 hn) i) A i
      unfold IsJumping IsSpanning
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, spanSet_swap_eq_prefixSet hn π hi]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3⟩⟩
    · refine sum_congr rfl (fun π _ => ?_)
      simp [IsJumping, IsSpanning, hi]
  rw [hspan_eq]
  have hper : ∀ π : Equiv.Perm (Fin n),
      (univ.filter (fun i : Fin n => IsSpanning hn G π A i)).card ≤
      (univ.filter (fun i : Fin n => IsJumping hn G π (.hang A) i)).card + 1 := by
    intro π
    set S := univ.filter (fun i : Fin n => IsSpanning hn G π A i)
    by_cases hS : S.Nonempty
    · let i0 := S.min' hS
      have hi0 : i0 ∈ S := min'_mem S hS
      have hsub : S.erase i0 ⊆ univ.filter (fun i : Fin n => IsJumping hn G π (.hang A) i) := by
        intro j hj
        obtain ⟨hne, hjS⟩ := mem_erase.mp hj
        have hle : i0 ≤ j := min'_le S j hjS
        have hlt : i0 < j := lt_of_le_of_ne hle (Ne.symm hne)
        obtain ⟨hi0_pos, hi0_adj, hi0_emb⟩ := (mem_filter.mp hi0).2
        obtain ⟨hj_pos, hj_adj, _⟩ := (mem_filter.mp hjS).2
        simp only [mem_filter, mem_univ, true_and]
        simp only [IsJumping, UEmbeds]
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
        (univ.filter (fun i : Fin n => IsSpanning hn G π A i)).card
      ≤ ∑ π : Equiv.Perm (Fin n),
          ((univ.filter (fun i : Fin n => IsJumping hn G π (.hang A) i)).card + 1) :=
        sum_le_sum (fun π _ => hper π)
    _ = totalJumping hn G (.hang A) + (univ : Finset (Equiv.Perm (Fin n))).card := by
        rw [sum_add_distrib]
        simp [totalJumping]
    _ = totalJumping hn G (.hang A) + n.factorial := by
        rw [card_univ, Fintype.card_perm, Fintype.card_fin]

private noncomputable def tailCands (B : UTree) (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  insert (n - 1) ((range n).filter (fun r => UEmbeds G B (π (z0 hn)) (suffixR hn π r)))

private noncomputable def headCands (B : UTree) (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  insert (n - 1) ((range n).filter (fun r => UEmbeds G B (π (z0 hn)) (prefixR π r)))

private noncomputable def rTail (B : UTree) (π : Equiv.Perm (Fin n)) : ℕ :=
  (tailCands hn G B π).min' ⟨n - 1, mem_insert_self _ _⟩

private noncomputable def rHead (B : UTree) (π : Equiv.Perm (Fin n)) : ℕ :=
  (headCands hn G B π).min' ⟨n - 1, mem_insert_self _ _⟩

private lemma rTail_lt (B : UTree) (π : Equiv.Perm (Fin n)) : rTail hn G B π < n := by
  have hle : rTail hn G B π ≤ n - 1 := min'_le _ _ (mem_insert_self _ _)
  omega

private lemma rHead_lt (B : UTree) (π : Equiv.Perm (Fin n)) : rHead hn G B π < n := by
  have hle : rHead hn G B π ≤ n - 1 := min'_le _ _ (mem_insert_self _ _)
  omega

private lemma rTail_le_of_embeds (B : UTree) (π : Equiv.Perm (Fin n))
    {r : ℕ} (hr : r < n) (hemb : UEmbeds G B (π (z0 hn)) (suffixR hn π r)) :
    rTail hn G B π ≤ r ∧ UEmbeds G B (π (z0 hn)) (suffixR hn π (rTail hn G B π)) := by
  have hmem : r ∈ tailCands hn G B π := by
    unfold tailCands
    rw [mem_insert]
    right
    rw [mem_filter]
    exact ⟨mem_range.mpr hr, hemb⟩
  have hle : rTail hn G B π ≤ r := min'_le _ _ hmem
  refine ⟨hle, ?_⟩
  have hmin_mem : rTail hn G B π ∈ tailCands hn G B π := min'_mem _ _
  unfold tailCands at hmin_mem
  rw [mem_insert] at hmin_mem
  rcases hmin_mem with heq | hfilt
  · refine hemb.mono (suffixR_mono hn π ?_)
    omega
  · exact (mem_filter.mp hfilt).2

private noncomputable def shiftFwd (B : UTree) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π * permShift hn (rTail hn G B π) (rTail_lt hn G B π)

private noncomputable def shiftBwd (B : UTree) (π' : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π' * (permShift hn (rHead hn G B π') (rHead_lt hn G B π')).symm

private lemma rHead_shiftFwd (B : UTree) (π : Equiv.Perm (Fin n)) :
    rHead hn G B (shiftFwd hn G B π) = rTail hn G B π := by
  set r := rTail hn G B π
  set π' := shiftFwd hn G B π
  have hπ'0 : π' (z0 hn) = π (z0 hn) := by simp [π', shiftFwd, permShift_z0]
  have hle1 : rHead hn G B π' ≤ r := by
    by_cases htop : r = n - 1
    · rw [htop]
      exact min'_le _ _ (mem_insert_self _ _)
    · have hmem : r ∈ tailCands hn G B π := min'_mem _ _
      unfold tailCands at hmem
      rw [mem_insert] at hmem
      have hemb : UEmbeds G B (π (z0 hn)) (suffixR hn π r) :=
        (mem_filter.mp (hmem.resolve_left htop)).2
      have hemb' : UEmbeds G B (π' (z0 hn)) (prefixR π' r) := by
        rw [hπ'0]
        dsimp only [π', shiftFwd, r]
        rw [prefixR_permShift_eq_suffixR hn π (rTail_lt hn G B π) le_rfl]
        exact hemb
      refine min'_le _ _ ?_
      unfold headCands
      rw [mem_insert]
      right
      rw [mem_filter]
      exact ⟨mem_range.mpr (rTail_lt hn G B π), hemb'⟩
  have hle2 : r ≤ rHead hn G B π' := by
    by_contra! hlt
    have hne : rHead hn G B π' ≠ n - 1 := by
      have := rTail_lt hn G B π
      omega
    have hmem : rHead hn G B π' ∈ headCands hn G B π' := min'_mem _ _
    unfold headCands at hmem
    rw [mem_insert] at hmem
    have hemb' : UEmbeds G B (π' (z0 hn)) (prefixR π' (rHead hn G B π')) :=
      (mem_filter.mp (hmem.resolve_left hne)).2
    have hemb : UEmbeds G B (π (z0 hn)) (suffixR hn π (rHead hn G B π')) := by
      rw [hπ'0] at hemb'
      have hpr : prefixR π' (rHead hn G B π') = suffixR hn π (rHead hn G B π') :=
        prefixR_permShift_eq_suffixR hn π (rTail_lt hn G B π) (le_of_lt hlt)
      rwa [hpr] at hemb'
    have hmem_t : rHead hn G B π' ∈ tailCands hn G B π := by
      unfold tailCands
      rw [mem_insert]
      right
      rw [mem_filter]
      exact ⟨mem_range.mpr (rHead_lt hn G B π'), hemb⟩
    have hle_t : r ≤ rHead hn G B π' := min'_le _ _ hmem_t
    omega
  exact le_antisymm hle1 hle2

private lemma rTail_shiftBwd (B : UTree) (π' : Equiv.Perm (Fin n)) :
    rTail hn G B (shiftBwd hn G B π') = rHead hn G B π' := by
  set r := rHead hn G B π'
  set π := shiftBwd hn G B π'
  have hmul : π * permShift hn r (rHead_lt hn G B π') = π' := by
    dsimp only [π, shiftBwd, r]
    rw [mul_assoc, ← Equiv.Perm.inv_def, inv_mul_cancel, mul_one]
  have hπ0 : π (z0 hn) = π' (z0 hn) := by
    have := congrArg (fun f : Equiv.Perm (Fin n) => f (z0 hn)) hmul
    simpa [permShift_z0] using this
  have hle1 : rTail hn G B π ≤ r := by
    by_cases htop : r = n - 1
    · rw [htop]
      exact min'_le _ _ (mem_insert_self _ _)
    · have hmem : r ∈ headCands hn G B π' := min'_mem _ _
      unfold headCands at hmem
      rw [mem_insert] at hmem
      have hemb' : UEmbeds G B (π' (z0 hn)) (prefixR π' r) :=
        (mem_filter.mp (hmem.resolve_left htop)).2
      have hemb : UEmbeds G B (π (z0 hn)) (suffixR hn π r) := by
        rw [hπ0, ← prefixR_permShift_eq_suffixR hn π (rHead_lt hn G B π') le_rfl, hmul]
        exact hemb'
      refine min'_le _ _ ?_
      unfold tailCands
      rw [mem_insert]
      right
      rw [mem_filter]
      exact ⟨mem_range.mpr (rHead_lt hn G B π'), hemb⟩
  have hle2 : r ≤ rTail hn G B π := by
    by_contra! hlt
    have hne : rTail hn G B π ≠ n - 1 := by
      have := rHead_lt hn G B π'
      omega
    have hmem : rTail hn G B π ∈ tailCands hn G B π := min'_mem _ _
    unfold tailCands at hmem
    rw [mem_insert] at hmem
    have hemb : UEmbeds G B (π (z0 hn)) (suffixR hn π (rTail hn G B π)) :=
      (mem_filter.mp (hmem.resolve_left hne)).2
    have hemb' : UEmbeds G B (π' (z0 hn)) (prefixR π' (rTail hn G B π)) := by
      rw [← hπ0]
      have hpr : prefixR π' (rTail hn G B π) = suffixR hn π (rTail hn G B π) := by
        rw [← hmul]
        exact prefixR_permShift_eq_suffixR hn π (rHead_lt hn G B π') (le_of_lt hlt)
      rwa [hpr]
    have hmem_h : rTail hn G B π ∈ headCands hn G B π' := by
      unfold headCands
      rw [mem_insert]
      right
      rw [mem_filter]
      exact ⟨mem_range.mpr (rTail_lt hn G B π), hemb'⟩
    have hle_h : r ≤ rTail hn G B π := min'_le _ _ hmem_h
    omega
  exact le_antisymm hle1 hle2

private noncomputable def shiftEquiv (B : UTree) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun := shiftFwd hn G B
  invFun := shiftBwd hn G B
  left_inv π := by
    unfold shiftBwd
    rw [permShift_congr hn (rHead_lt hn G B (shiftFwd hn G B π)) (rTail_lt hn G B π)
      (rHead_shiftFwd hn G B π)]
    dsimp only [shiftFwd]
    rw [mul_assoc, ← Equiv.Perm.inv_def, mul_inv_cancel, mul_one]
  right_inv π' := by
    unfold shiftFwd
    rw [permShift_congr hn (rTail_lt hn G B (shiftBwd hn G B π')) (rHead_lt hn G B π')
      (rTail_shiftBwd hn G B π')]
    dsimp only [shiftBwd]
    rw [mul_assoc, ← Equiv.Perm.inv_def, inv_mul_cancel, mul_one]

private lemma totalJumping_join (A B : UTree) :
    totalJumping hn G A + totalJumping hn G B ≤
      (n - 1).factorial * degSum G + totalJumping hn G (.join A B) := by
  let L (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    univ.filter (fun i : Fin n => IsJumping hn G π A i)
  let R (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    univ.filter (fun i : Fin n => IsJumping hn G (π * revTail hn) B (revTail hn i))
  let I (π : Equiv.Perm (Fin n)) : Finset (Fin n) := L π ∩ R π
  let N (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    univ.filter (fun i : Fin n => G.Adj (π (z0 hn)) (π i))
  have hsumL : ∑ π : Equiv.Perm (Fin n), (L π).card = totalJumping hn G A := rfl
  have hsumR : ∑ π : Equiv.Perm (Fin n), (R π).card = totalJumping hn G B := by
    have hRcard : ∀ π : Equiv.Perm (Fin n),
        (R π).card = (univ.filter (fun i : Fin n => IsJumping hn G (π * revTail hn) B i)).card := by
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
  have hsumN : ∑ π : Equiv.Perm (Fin n), (N π).card = (n - 1).factorial * degSum G :=
    sum_adj_deg hn G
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
      (univ.filter (fun i' : Fin n => IsJumping hn G (shiftFwd hn G B π) (.join A B) i')).card := by
    intro π
    set r := rTail hn G B π
    have hr : r < n := rTail_lt hn G B π
    set π' := shiftFwd hn G B π
    refine card_le_card_of_injOn (fun i => (permShift hn r hr).symm i) ?_ ?_
    · intro i hi
      simp only [mem_coe, I, mem_inter, L, R, mem_filter, mem_univ, true_and] at hi ⊢
      simp only [IsJumping] at hi ⊢
      obtain ⟨⟨hi_pos, hi_adj, hA⟩, ⟨_, _, hB_rev⟩⟩ := hi
      have hB_suf : UEmbeds G B (π (z0 hn)) (suffixR hn π (n - 1 - i.val)) := by
        have hrew : (π * revTail hn) (z0 hn) = π (z0 hn) := by simp [revTail_z0]
        rw [hrew, prefixSet_revTail hn π hi_pos, suffixSet_eq_suffixR hn π i] at hB_rev
        exact hB_rev
      obtain ⟨hr_le, hB_r⟩ := rTail_le_of_embeds hn G B π (by omega) hB_suf
      have hir : i.val + r < n := by omega
      set i' := (permShift hn r hr).symm i
      have hi'_val : i'.val = i.val + r := permShift_symm_val_of_add_lt hn hr hi_pos hir
      have hπ'0 : π' (z0 hn) = π (z0 hn) := by simp [π', shiftFwd, permShift_z0]
      have hπ'i' : π' i' = π i := by simp [π', shiftFwd, i', r]
      have hi'_pos : 0 < i'.val := by omega
      refine ⟨hi'_pos, by rw [hπ'0, hπ'i']; exact hi_adj, ?_⟩
      unfold UEmbeds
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
  have hsumI : ∑ π : Equiv.Perm (Fin n), (I π).card ≤ totalJumping hn G (.join A B) := by
    calc ∑ π : Equiv.Perm (Fin n), (I π).card
        ≤ ∑ π : Equiv.Perm (Fin n),
            (univ.filter (fun i' : Fin n => IsJumping hn G (shiftFwd hn G B π) (.join A B) i')).card :=
          sum_le_sum (fun π _ => hI_le π)
      _ = totalJumping hn G (.join A B) :=
          Fintype.sum_equiv (shiftEquiv hn G B) _ _ (fun _ => rfl)
  calc totalJumping hn G A + totalJumping hn G B
      = ∑ π : Equiv.Perm (Fin n), ((L π).card + (R π).card) := by
          rw [sum_add_distrib, hsumL, hsumR]
    _ ≤ ∑ π : Equiv.Perm (Fin n), ((N π).card + (I π).card) := sum_le_sum (fun π _ => hLR π)
    _ = (n - 1).factorial * degSum G + ∑ π : Equiv.Perm (Fin n), (I π).card := by
          rw [sum_add_distrib, hsumN]
    _ ≤ (n - 1).factorial * degSum G + totalJumping hn G (.join A B) := by omega

private theorem jumping_bound :
    ∀ t : UTree, (n - 1).factorial * degSum G ≤ totalJumping hn G t + n.factorial * (t.size - 1)
  | .single => by
      rw [totalJumping_single hn G]
      simp [UTree.size]
  | .hang A => by
      have ih := jumping_bound A
      have hstep := totalJumping_hang hn G A
      have hA := A.one_le_size
      have hsz : (UTree.hang A).size - 1 = (A.size - 1) + 1 := by
        simp only [UTree.size]
        omega
      rw [hsz, Nat.mul_add, Nat.mul_one]
      omega
  | .join A B => by
      have ihA := jumping_bound A
      have ihB := jumping_bound B
      have hstep := totalJumping_join hn G A B
      have hA := A.one_le_size
      have hB := B.one_le_size
      have hsz : (UTree.join A B).size - 1 = (A.size - 1) + (B.size - 1) := by
        simp only [UTree.size]
        omega
      rw [hsz, Nat.mul_add]
      omega

end Jumping

/- ### Part 2: Tree-to-`UTree` conversion and exported Erdős-Sós theorem -/

private lemma exists_leaf {m : ℕ} (hm : 2 ≤ m) (T : SimpleGraph (Fin m)) (hT : T.IsTree) :
    ∃ ℓ r : Fin m, T.Adj r ℓ ∧ ∀ z : Fin m, T.Adj ℓ z → z = r := by
  have hdeg1 : ∃ ℓ : Fin m, ∀ a b : Fin m, T.Adj ℓ a → T.Adj ℓ b → a = b := by
    by_contra! h
    have grow : ∀ d : ℕ, ∃ x y : Fin m, ∃ p : T.Walk x y, p.IsPath ∧ p.length = d := by
      intro d
      induction d with
      | zero => exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, .nil, by simp, rfl⟩
      | succ d ih =>
        obtain ⟨x, y, p, hp, hlen⟩ := ih
        obtain ⟨a, b, ha, hb, hab⟩ := h x
        have hstep : ∃ z : Fin m, T.Adj z x ∧ s(z, x) ∉ p.edges := by
          cases p with
          | nil => exact ⟨a, ha.symm, by simp⟩
          | @cons _ t _ e q =>
            have hnx : x ∉ q.support := (Walk.cons_isPath_iff e q).mp hp |>.2
            have hunused : ∀ z : Fin m, z ≠ t → s(z, x) ∉ (Walk.cons e q).edges := by
              intro z hzt hm_edge
              rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hm_edge
              rcases hm_edge with (⟨h1, h2⟩ | ⟨h1, _⟩) | hmq
              · exact hzt (h1.trans h2)
              · exact hzt h1
              · exact hnx (Walk.mem_support_of_mem_edges hmq (by simp))
            by_cases hat : a = t
            · exact ⟨b, hb.symm, hunused b (fun hbt => hab (hat.trans hbt.symm))⟩
            · exact ⟨a, ha.symm, hunused a hat⟩
        obtain ⟨z, hzx, hne⟩ := hstep
        exact ⟨z, y, .cons hzx p,
          (hT.isAcyclic.isPath_iff_isTrail _).mpr (hp.isTrail.cons hzx hne),
          by rw [Walk.length_cons, hlen]⟩
    obtain ⟨_, _, p, hp, hlen⟩ := grow m
    have hlt := hp.length_lt
    rw [Fintype.card_fin] at hlt
    omega
  obtain ⟨ℓ, hℓ⟩ := hdeg1
  have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  obtain ⟨r, hℓr⟩ := hT.connected.preconnected.exists_adj_of_nontrivial ℓ
  exact ⟨ℓ, r, hℓr.symm, fun z hz => hℓ z r hz hℓr⟩

private lemma leaf_notMem_path {m : ℕ} {T : SimpleGraph (Fin m)} {ℓ : Fin m}
    (hleaf : ∀ a b : Fin m, T.Adj ℓ a → T.Adj ℓ b → a = b)
    {a b : Fin m} (p : T.Walk a b) (hp : p.IsPath) (ha : a ≠ ℓ) (hb : b ≠ ℓ) :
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

private lemma tree_to_utree {m : ℕ} (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (U : Finset (Fin m)) :
    ∀ (r : Fin m), r ∈ U →
      (∀ x ∈ U, ∃ w : T.Walk r x, w.IsPath ∧ ∀ z ∈ w.support, z ∈ U) →
      ∃ t : UTree, t.size = U.card ∧
        ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (v : V) (S : Finset V),
          UEmbeds G t v S →
          ∃ f : Fin m → V, f r = v ∧ (∀ x ∈ U, f x ∈ S) ∧
            Set.InjOn f U ∧ ∀ x ∈ U, ∀ y ∈ U, T.Adj x y → G.Adj (f x) (f y) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro r hr hconn
    set N := U.filter (T.Adj r)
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
            have hyN : y ∈ N := mem_filter.mpr ⟨hw y (by simp), hry⟩
            rw [hN0] at hyN
            exact (notMem_empty _ hyN).elim
        · rintro rfl; exact hr
      refine ⟨.single, by simp [UTree.size, hUeq], ?_⟩
      intro V _ G v S hv
      refine ⟨fun _ => v, rfl, fun x hx => ?_, fun x hx y hy _ => ?_, fun x hx y hy hxy => ?_⟩
      · rw [hUeq, mem_singleton] at hx; exact hv
      · rw [hUeq, mem_coe, mem_singleton] at hx hy; rw [hx, hy]
      · rw [hUeq, mem_singleton] at hx hy; subst hx; subst hy
        exact (hxy.ne rfl).elim
    · have hNne : N.Nonempty := nonempty_iff_ne_empty.mpr hN0
      by_cases hN1 : N.card = 1
      · obtain ⟨s, hNs⟩ := card_eq_one.mp hN1
        have hsN : s ∈ N := by rw [hNs]; exact mem_singleton_self s
        have hsU : s ∈ U := (mem_filter.mp hsN).1
        have hrs : T.Adj r s := (mem_filter.mp hsN).2
        have hsr : s ≠ r := hrs.ne.symm
        set U' := U.erase r
        have hsU' : s ∈ U' := mem_erase.mpr ⟨hsr, hsU⟩
        have hconn' : ∀ x ∈ U', ∃ w : T.Walk s x, w.IsPath ∧ ∀ z ∈ w.support, z ∈ U' := by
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
        refine ⟨.hang A, ?_, ?_⟩
        · simp only [UTree.size, hAsize, U']
          exact card_erase_add_one hr
        · intro V _ G v S ⟨hvS, u, hu, hadj_vu, hAu⟩
          obtain ⟨f', hf's, hf'S, hf'inj, hf'adj⟩ := hAemb G u (S.erase v) hAu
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
            by_cases hxr : x = r
            · subst hxr
              have hyN : y ∈ N := mem_filter.mpr ⟨hy, hxy⟩
              rw [hNs, mem_singleton] at hyN
              subst hyN
              simp only [if_neg hsr, hf's]
              exact hadj_vu
            · by_cases hyr : y = r
              · subst hyr
                have hxN : x ∈ N := mem_filter.mpr ⟨hx, hxy.symm⟩
                rw [hNs, mem_singleton] at hxN
                subst hxN
                simp only [if_neg hsr, hf's]
                exact hadj_vu.symm
              · simp only [if_neg hxr, if_neg hyr]
                exact hf'adj x (mem_erase.mpr ⟨hxr, hx⟩) y (mem_erase.mpr ⟨hyr, hy⟩) hxy
      · have hN2 : 2 ≤ N.card := by
          have := hNne.card_pos
          omega
        obtain ⟨s, hsN⟩ := hNne
        obtain ⟨s', hs'N, hs'ne⟩ := exists_mem_ne (show 1 < N.card by omega) s
        have hsU : s ∈ U := (mem_filter.mp hsN).1
        have hrs : T.Adj r s := (mem_filter.mp hsN).2
        have hrs' : T.Adj r s' := (mem_filter.mp hs'N).2
        let ReachS : Fin m → Prop := fun x =>
          ∃ w : T.Walk s x, ∀ z ∈ w.support, z ∈ U.erase r
        have hnot_reach_s' : ¬ ReachS s' := by
          rintro ⟨w, hw⟩
          let p := w.toPath
          have hpU : ∀ z ∈ p.1.support, z ∈ U.erase r :=
            fun z hz => hw z (Walk.support_toPath_subset_support w hz)
          have hrp : r ∉ p.1.support := fun hr_in => (mem_erase.mp (hpU r hr_in)).1 rfl
          let p1 : T.Walk r s' := Walk.cons hrs' Walk.nil
          let p2 : T.Walk r s' := Walk.cons hrs p.1
          have hp1 : p1.IsPath := by simp [p1, hrs'.ne]
          have hp2 : p2.IsPath := (Walk.cons_isPath_iff hrs p.1).mpr ⟨p.2, hrp⟩
          have heq := (hT.isAcyclic.subsingleton_path r s').elim (⟨p1, hp1⟩ : T.Path r s') ⟨p2, hp2⟩
          have hsupp := congrArg (fun q : T.Path r s' => q.1.support) heq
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
        have hconn1 : ∀ x ∈ U1, ∃ w : T.Walk r x, w.IsPath ∧ ∀ z ∈ w.support, z ∈ U1 := by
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
        have hconn2 : ∀ x ∈ U2, ∃ w : T.Walk r x, w.IsPath ∧ ∀ z ∈ w.support, z ∈ U2 := by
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
        · simp only [UTree.size, hAsize, hBsize]
          have hc := card_union_add_card_inter U1 U2
          rw [hU_union, hU_inter, card_singleton] at hc
          omega
        · intro V _ G v S ⟨_, SA, SB, hSA, hSB, hdisj, hA, hB⟩
          obtain ⟨f1, hf1r, hf1S, hf1inj, hf1adj⟩ := hAemb G v SA hA
          obtain ⟨f2, hf2r, hf2S, hf2inj, hf2adj⟩ := hBemb G v SB hB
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
            have hnocross : ∀ a ∈ U1, ∀ b ∈ U2, a ≠ r → b ≠ r → ¬ T.Adj a b := by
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
                exact hnocross x hx1 y hy2 hne hyr hxy
              subst hxr
              simp only [if_pos hx1, if_neg hy1, hf1r, ← hf2r]
              exact hf2adj x (mem_insert_self _ _) y hy2 hxy
            · have hx2 : x ∈ U2 := by rw [← hU_union, mem_union] at hx; exact hx.resolve_left hx1
              have hxr : x ≠ r := fun h => hx1 (h ▸ mem_insert_self _ _)
              have hyr : y = r := by
                by_contra hne
                exact hnocross y hy1 x hx2 hne hxr hxy.symm
              subst hyr
              simp only [if_neg hx1, if_pos hy1, hf1r, ← hf2r]
              exact hf2adj x hx2 y (mem_insert_self _ _) hxy
            · have hx2 : x ∈ U2 := by rw [← hU_union, mem_union] at hx; exact hx.resolve_left hx1
              have hy2 : y ∈ U2 := by rw [← hU_union, mem_union] at hy; exact hy.resolve_left hy1
              simp only [if_neg hx1, if_neg hy1]
              exact hf2adj x hx2 y hy2 hxy

/-- **Erdős-Sós Conjecture** (proved via Riordan and Scott, arXiv:2609.15893, Theorem 7):
every `n`-vertex graph with average degree strictly greater than `k - 1`
(i.e. `(k - 1) * n < ∑ v, G.degree v`) contains every tree on `k + 1` vertices. Exported for reuse. -/
theorem erdos_sos {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (havg : (k - 1) * n < ∑ v : Fin n, G.degree v)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    Nonempty (T.Copy G) := by
  obtain ⟨ℓ, r, hrℓ, hℓuniq⟩ := exists_leaf (by omega : 2 ≤ k + 1) T hT
  have hrne : r ≠ ℓ := hrℓ.ne
  set U_T : Finset (Fin (k + 1)) := univ.erase ℓ
  have hrU : r ∈ U_T := mem_erase.mpr ⟨hrne, mem_univ r⟩
  have hconn : ∀ x ∈ U_T, ∃ w : T.Walk r x, w.IsPath ∧ ∀ z ∈ w.support, z ∈ U_T := by
    intro x hx
    have hxne : x ≠ ℓ := (mem_erase.mp hx).1
    obtain ⟨w⟩ := hT.connected r x
    let p := w.toPath
    have hnotℓ : ℓ ∉ p.1.support :=
      leaf_notMem_path (fun a b ha hb => (hℓuniq a ha).trans (hℓuniq b hb).symm) p.1 p.2 hrne hxne
    exact ⟨p.1, p.2, fun z hz => mem_erase.mpr ⟨fun h => hnotℓ (h ▸ hz), mem_univ z⟩⟩
  obtain ⟨t, htsize, htemb⟩ := tree_to_utree T hT U_T r hrU hconn
  have htsize' : t.size = k := by
    rw [htsize, card_erase_of_mem (mem_univ ℓ), card_univ, Fintype.card_fin]
    omega
  have hdegEq : degSum G = ∑ v : Fin n, G.degree v := by
    unfold degSum
    refine sum_congr rfl (fun v _ => ?_)
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  have hbound := jumping_bound hn G t
  have hfac : n.factorial = n * (n - 1).factorial := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
    have : n - 1 + 1 = n := by omega
    rw [this]
  have hJpos : 0 < totalJumping hn G t := by
    have h1 : n.factorial * (t.size - 1) < (n - 1).factorial * degSum G := by
      rw [htsize', hdegEq, hfac]
      calc n * (n - 1).factorial * (k - 1) = (n - 1).factorial * ((k - 1) * n) := by ring
        _ < (n - 1).factorial * ∑ v : Fin n, G.degree v :=
            Nat.mul_lt_mul_of_pos_left havg (Nat.factorial_pos _)
    omega
  have hex : ∃ π : Equiv.Perm (Fin n), ∃ i : Fin n, IsJumping hn G π t i := by
    by_contra! hno
    have hzero : totalJumping hn G t = 0 := by
      unfold totalJumping
      refine sum_eq_zero (fun π _ => ?_)
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _
      exact hno π i
    omega
  obtain ⟨π, i, _, hi_adj, hi_emb⟩ := hex
  obtain ⟨f', hf'r, hf'S, hf'inj, hf'adj⟩ := htemb G (π (z0 hn)) (prefixSet π i) hi_emb
  let g : Fin (k + 1) → Fin n := fun x => if x = ℓ then π i else f' x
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
  have hg_adj : ∀ {x y : Fin (k + 1)}, T.Adj x y → G.Adj (g x) (g y) := by
    intro x y hxy
    by_cases hx : x = ℓ
    · subst hx
      have hyr : y = r := hℓuniq y hxy
      subst hyr
      simp only [g, if_pos rfl, if_neg hrne, hf'r]
      exact hi_adj.symm
    · by_cases hy : y = ℓ
      · subst hy
        have hxr : x = r := hℓuniq x hxy.symm
        subst hxr
        simp only [g, if_neg hrne, if_pos rfl, hf'r]
        exact hi_adj
      · simp only [g, if_neg hx, if_neg hy]
        exact hf'adj x (mem_erase.mpr ⟨hx, mem_univ x⟩) y (mem_erase.mpr ⟨hy, mem_univ y⟩) hxy
  exact ⟨⟨⟨g, hg_adj⟩, hg_inj⟩⟩

/- ### Part 3: Tree bipartition, spanning discharge, component averaging, internal-`S` bound, and diameter `≤ 3` -/

private lemma tree_bipartition {k : ℕ} (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    ∃ col : Fin (k + 1) → Bool, ∀ x y : Fin (k + 1), T.Adj x y → col x ≠ col y := by
  let r0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  let pathTo (x : Fin (k + 1)) : T.Path x r0 := (hT.connected x r0).some.toPath
  refine ⟨fun x => decide (Odd (pathTo x).1.length), ?_⟩
  intro x y hxy
  have hstep : (pathTo x).1.length = (pathTo y).1.length + 1 ∨
      (pathTo y).1.length = (pathTo x).1.length + 1 := by
    by_cases hx : x ∈ (pathTo y).1.support
    · right
      have hy_not_x : y ∉ (pathTo x).1.support := by
        cases hpy : (pathTo y).1 with
        | nil =>
          rw [hpy] at hx
          simp only [Walk.support_nil, List.mem_singleton] at hx
          exact (hxy.ne hx).elim
        | @cons _ z _ hyz q =>
          have ⟨hq, hyq⟩ := (Walk.cons_isPath_iff hyz q).mp (hpy ▸ (pathTo y).2)
          rw [hpy, Walk.support_cons, List.mem_cons] at hx
          have hxq : x ∈ q.support := hx.resolve_left hxy.ne
          have hpx : pathTo x = ⟨q.dropUntil x hxq, hq.dropUntil hxq⟩ :=
            (hT.isAcyclic.subsingleton_path x r0).elim _ _
          intro hyx
          rw [hpx] at hyx
          exact hyq (Walk.support_dropUntil_subset_support q hxq hyx)
      have hpy_eq : pathTo y = ⟨Walk.cons hxy.symm (pathTo x).1,
          (Walk.cons_isPath_iff hxy.symm (pathTo x).1).mpr ⟨(pathTo x).2, hy_not_x⟩⟩ :=
        (hT.isAcyclic.subsingleton_path y r0).elim _ _
      have := congrArg (fun p : T.Path y r0 => p.1.length) hpy_eq
      simpa using this
    · left
      have hpx_eq : pathTo x = ⟨Walk.cons hxy (pathTo y).1,
          (Walk.cons_isPath_iff hxy (pathTo y).1).mpr ⟨(pathTo y).2, hx⟩⟩ :=
        (hT.isAcyclic.subsingleton_path x r0).elim _ _
      have := congrArg (fun p : T.Path x r0 => p.1.length) hpx_eq
      simpa using this
  dsimp only
  rcases hstep with h | h <;> rw [h]
  · simp [Nat.odd_add_one, -Nat.not_odd_iff_even]
  · simp [Nat.odd_add_one, -Nat.not_odd_iff_even]

private lemma exists_inj_of_card_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (hcard : A.card ≤ B.card) :
    ∃ f : ↥A → ↥B, Function.Injective f := by
  let eA : ↥A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eB : ↥B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  refine ⟨fun a => eB.symm (Fin.castLE hcard (eA a)), ?_⟩
  intro a1 a2 heq
  exact eA.injective (Fin.castLE_injective hcard (eB.symm.injective heq))

private lemma spanning_tree_embeds {n k : ℕ} (hn : 1 ≤ n) (hle : n ≤ k + 1)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    Nonempty (T.Copy G) := by
  set S := univ.filter (fun v : Fin n => k ≤ G.degree v)
  have hSne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨v0, hv0⟩ := hSne
  have hv0deg : k ≤ G.degree v0 := (mem_filter.mp hv0).2
  have hv0lt : G.degree v0 < n := by
    have := G.degree_lt_card_verts v0
    simpa using this
  have hneq : n = k + 1 := by omega
  subst hneq
  have huniv : ∀ u ∈ S, ∀ w : Fin (k + 1), w ≠ u → G.Adj u w := by
    intro u hu w hwu
    have hdeg : k ≤ (G.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree]
      exact (mem_filter.mp hu).2
    have hsub : G.neighborFinset u ⊆ univ.erase u := by
      intro z hz
      exact mem_erase.mpr ⟨(mem_neighborFinset G u z).mp hz |>.ne.symm, mem_univ z⟩
    have hcard_eq : (G.neighborFinset u).card = (univ.erase u).card := by
      have hle_c := card_le_card hsub
      rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at hle_c ⊢
      omega
    have heq : G.neighborFinset u = univ.erase u := eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have : w ∈ G.neighborFinset u := by rw [heq]; exact mem_erase.mpr ⟨hwu, mem_univ w⟩
    exact (mem_neighborFinset G u w).mp this
  obtain ⟨col, hcol⟩ := tree_bipartition T hT
  set A := univ.filter (fun x : Fin (k + 1) => col x = true)
  set B := univ.filter (fun x : Fin (k + 1) => col x = false)
  have hAB : A.card + B.card = k + 1 := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [A, B, mem_filter, mem_univ, true_and] at h1 h2
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hunion : A ∪ B = univ := by
      ext x
      simp only [mem_union, A, B, mem_filter, mem_univ, true_and, iff_true]
      cases col x <;> simp
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hsmall : ∃ P : Finset (Fin (k + 1)), P.card ≤ S.card ∧
      ∀ x y : Fin (k + 1), T.Adj x y → x ∈ P ∨ y ∈ P := by
    by_cases hab : A.card ≤ B.card
    · refine ⟨A, by omega, fun x y hxy => ?_⟩
      have hne := hcol x y hxy
      cases hx : col x <;> cases hy : col y <;> simp_all [A]
    · refine ⟨B, by omega, fun x y hxy => ?_⟩
      have hne := hcol x y hxy
      cases hx : col x <;> cases hy : col y <;> simp_all [B]
  obtain ⟨P, hPS, hPcov⟩ := hsmall
  obtain ⟨g, hg_inj⟩ := exists_inj_of_card_le P S hPS
  let img : Finset (Fin (k + 1)) := univ.image (fun x : ↥P => (g x).1)
  have himg_card : img.card = P.card := by
    rw [card_image_of_injective _ (fun a b hab => hg_inj (Subtype.ext hab)), card_univ, Fintype.card_coe]
  let remT : Finset (Fin (k + 1)) := univ \ P
  let remG : Finset (Fin (k + 1)) := univ \ img
  have hrem_card : remT.card ≤ remG.card := by
    rw [card_sdiff_of_subset (subset_univ P), card_sdiff_of_subset (subset_univ img), himg_card]
  obtain ⟨h, hh_inj⟩ := exists_inj_of_card_le remT remG hrem_card
  let f : Fin (k + 1) → Fin (k + 1) := fun x =>
    if hx : x ∈ P then (g ⟨x, hx⟩).1
    else (h ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).1
  have hf_inj : Function.Injective f := by
    intro x y heq
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · simp only [f, dif_pos hx, dif_pos hy] at heq
      exact congrArg Subtype.val (hg_inj (Subtype.ext heq))
    · exfalso
      simp only [f, dif_pos hx, dif_neg hy] at heq
      have h1 : (g ⟨x, hx⟩).1 ∈ img := mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩
      have h2 : (h ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).1 ∉ img :=
        (mem_sdiff.mp (h ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).2).2
      exact h2 (heq ▸ h1)
    · exfalso
      simp only [f, dif_neg hx, dif_pos hy] at heq
      have h1 : (g ⟨y, hy⟩).1 ∈ img := mem_image.mpr ⟨⟨y, hy⟩, mem_univ _, rfl⟩
      have h2 : (h ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).1 ∉ img :=
        (mem_sdiff.mp (h ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).2).2
      exact h2 (heq.symm ▸ h1)
    · simp only [f, dif_neg hx, dif_neg hy] at heq
      exact congrArg Subtype.val (hh_inj (Subtype.ext heq))
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro x y hxy
  have hne : f x ≠ f y := fun h => hxy.ne (hf_inj h)
  rcases hPcov x y hxy with hxP | hyP
  · have hfxS : f x ∈ S := by simp only [f, dif_pos hxP]; exact (g ⟨x, hxP⟩).2
    exact huniv (f x) hfxS (f y) hne.symm
  · have hfyS : f y ∈ S := by simp only [f, dif_pos hyP]; exact (g ⟨y, hyP⟩).2
    exact (huniv (f y) hfyS (f x) hne).symm

/-- Averaging over connected components: any nonempty `G`-closed subset with at least half its
vertices satisfying `P` contains a connected component with at least half its vertices satisfying `P`. -/
private lemma exists_good_component {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Prop)
    [DecidablePred P] (V0 : Finset (Fin n)) :
    V0.Nonempty →
    (∀ u ∈ V0, ∀ w : Fin n, G.Adj u w → w ∈ V0) →
    V0.card ≤ 2 * (V0.filter P).card →
    ∃ C : Finset (Fin n), C.Nonempty ∧
      (∀ u ∈ C, ∀ w : Fin n, G.Adj u w → w ∈ C) ∧
      (∀ u ∈ C, ∀ w ∈ C, G.Reachable u w) ∧
      C.card ≤ 2 * (C.filter P).card := by
  induction V0 using Finset.strongInductionOn with
  | _ V0 ih =>
    intro hne hclosed hhalf
    obtain ⟨v0, hv0⟩ := hne
    set C := V0.filter (fun w => G.Reachable v0 w)
    have hCne : C.Nonempty := ⟨v0, mem_filter.mpr ⟨hv0, Reachable.refl v0⟩⟩
    have hCsub : C ⊆ V0 := filter_subset _ V0
    have hCclosed : ∀ u ∈ C, ∀ w : Fin n, G.Adj u w → w ∈ C := by
      intro u hu w huw
      obtain ⟨huV, hreach⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hclosed u huV w huw, hreach.trans huw.reachable⟩
    have hCreach : ∀ u ∈ C, ∀ w ∈ C, G.Reachable u w := by
      intro u hu w hw
      exact (mem_filter.mp hu).2.symm.trans (mem_filter.mp hw).2
    by_cases hCgood : C.card ≤ 2 * (C.filter P).card
    · exact ⟨C, hCne, hCclosed, hCreach, hCgood⟩
    · set R := V0 \ C
      have hRsub : R ⊆ V0 := sdiff_subset
      have hRssub : R ⊂ V0 := Finset.ssubset_iff_subset_ne.mpr ⟨hRsub, fun heq =>
        (mem_sdiff.mp (heq.symm ▸ hv0)).2 (mem_filter.mpr ⟨hv0, Reachable.refl v0⟩)⟩
      have hcard_split : C.card + R.card = V0.card := by
        rw [add_comm]
        exact card_sdiff_add_card_eq_card hCsub
      have hfilt_split : (C.filter P).card + (R.filter P).card = (V0.filter P).card := by
        have hdisj : Disjoint (C.filter P) (R.filter P) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
        have hunion : C.filter P ∪ R.filter P = V0.filter P := by
          ext x
          simp only [mem_union, mem_filter, R, mem_sdiff]
          constructor
          · rintro (⟨hxC, hxP⟩ | ⟨⟨hxV, _⟩, hxP⟩)
            · exact ⟨hCsub hxC, hxP⟩
            · exact ⟨hxV, hxP⟩
          · rintro ⟨hxV, hxP⟩
            by_cases hxC : x ∈ C
            · exact Or.inl ⟨hxC, hxP⟩
            · exact Or.inr ⟨⟨hxV, hxC⟩, hxP⟩
        rw [← card_union_of_disjoint hdisj, hunion]
      have hRhalf : R.card ≤ 2 * (R.filter P).card := by omega
      have hRne : R.Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro hRe
        rw [hRe, card_empty, add_zero] at hcard_split
        rw [hRe, filter_empty, card_empty, add_zero] at hfilt_split
        omega
      have hRclosed : ∀ u ∈ R, ∀ w : Fin n, G.Adj u w → w ∈ R := by
        intro u hu w huw
        obtain ⟨huV, huC⟩ := mem_sdiff.mp hu
        refine mem_sdiff.mpr ⟨hclosed u huV w huw, fun hwC => ?_⟩
        exact huC (hCclosed w hwC u huw.symm)
      exact ih R hRssub hRne hRclosed hRhalf

private lemma connected_averaging_reduction {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (univ.filter fun v : Fin n => k ≤ G.degree v).card) :
    ∃ (m : ℕ) (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj) (emb : Fin m → Fin n),
      1 ≤ m ∧ m ≤ n ∧ G'.Connected ∧
      m ≤ 2 * (univ.filter fun v : Fin m => k ≤ G'.degree v).card ∧
      Function.Injective emb ∧ (∀ x y, G'.Adj x y → G.Adj (emb x) (emb y)) := by
  have huniv_ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hhalf : (univ : Finset (Fin n)).card ≤ 2 * (univ.filter fun v : Fin n => k ≤ G.degree v).card := by
    rw [card_univ, Fintype.card_fin]
    exact hS
  obtain ⟨C, hCne, hCclosed, hCreach, hChalf⟩ :=
    exists_good_component G (fun v : Fin n => k ≤ G.degree v) univ huniv_ne
      (fun _ _ w _ => mem_univ w) hhalf
  let m := C.card
  have hm1 : 1 ≤ m := hCne.card_pos
  have hmle : m ≤ n := by
    calc m = C.card := rfl
      _ ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ C)
      _ = n := by rw [card_univ, Fintype.card_fin]
  let e : Fin m ≃ ↥C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let G' : SimpleGraph (Fin m) :=
    { Adj := fun x y => G.Adj (e x).1 (e y).1
      symm := ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
      loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
  let _ : DecidableRel G'.Adj := fun x y => inferInstanceAs (Decidable (G.Adj (e x).1 (e y).1))
  have hlift_walk : ∀ {a b : Fin n} (ha : a ∈ C), ∀ w : G.Walk a b,
      ∃ (hb : b ∈ C), G'.Reachable (e.symm ⟨a, ha⟩) (e.symm ⟨b, hb⟩) := by
    intro a b ha w
    induction w with
    | nil => exact ⟨ha, Reachable.refl _⟩
    | @cons x y z hxy q ih =>
      have hy : y ∈ C := hCclosed x ha y hxy
      obtain ⟨hz, hreach⟩ := ih hy
      have hadj' : G'.Adj (e.symm ⟨x, ha⟩) (e.symm ⟨y, hy⟩) := by
        show G.Adj (e (e.symm ⟨x, ha⟩)).1 (e (e.symm ⟨y, hy⟩)).1
        simpa using hxy
      exact ⟨hz, hadj'.reachable.trans hreach⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hG'conn : G'.Connected := by
    refine Connected.mk (fun x y => ?_)
    obtain ⟨w⟩ := hCreach (e x).1 (e x).2 (e y).1 (e y).2
    obtain ⟨_, hr⟩ := hlift_walk (e x).2 w
    have hx_eq : e.symm ⟨(e x).1, (e x).2⟩ = x := by
      have : (⟨(e x).1, (e x).2⟩ : ↥C) = e x := Subtype.eta (e x) (e x).2
      rw [this, e.symm_apply_apply]
    have hy_eq : e.symm ⟨(e y).1, (e y).2⟩ = y := by
      have : (⟨(e y).1, (e y).2⟩ : ↥C) = e y := Subtype.eta (e y) (e y).2
      rw [this, e.symm_apply_apply]
    rw [hx_eq, hy_eq] at hr
    exact hr
  have hdeg_eq : ∀ x : Fin m, G'.degree x = G.degree (e x).1 := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine card_bij (fun y _ => (e y).1) ?_ ?_ ?_
    · intro y hy
      rw [mem_neighborFinset] at hy ⊢
      exact hy
    · intro y1 _ y2 _ heq
      exact e.injective (Subtype.ext heq)
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwC : w ∈ C := hCclosed (e x).1 (e x).2 w hw
      refine ⟨e.symm ⟨w, hwC⟩, ?_, by simp⟩
      rw [mem_neighborFinset]
      show G.Adj (e x).1 (e (e.symm ⟨w, hwC⟩)).1
      simpa using hw
  have hS_eq : (C.filter fun v : Fin n => k ≤ G.degree v).card =
      (univ.filter fun v : Fin m => k ≤ G'.degree v).card := by
    refine card_bij (fun u hu => e.symm ⟨u, (mem_filter.mp hu).1⟩) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and]
      rw [hdeg_eq, e.apply_symm_apply]
      exact (mem_filter.mp hu).2
    · intro u1 hu1 u2 hu2 heq
      have := congrArg (fun t => (e t).1) heq
      simpa using this
    · intro x hx
      refine ⟨(e x).1, mem_filter.mpr ⟨(e x).2, ?_⟩, ?_⟩
      · rw [← hdeg_eq x]
        exact (mem_filter.mp hx).2
      · have : (⟨(e x).1, (e x).2⟩ : ↥C) = e x := Subtype.eta (e x) (e x).2
        rw [this, e.symm_apply_apply]
  refine ⟨m, G', inferInstance, fun x => (e x).1, hm1, hmle, hG'conn, ?_,
    fun a b hab => e.injective (Subtype.ext hab), fun x y hxy => hxy⟩
  rw [← hS_eq]
  exact hChalf

/-- Sharp `(S, Sᶜ)` handshaking bound: whenever `1 ≤ n`, `1 ≤ k`, `n ≤ 2 * |S|`, and
`∑ v, G.degree v ≤ (k - 1) * n`, the induced subgraph on `S` satisfies
`n ≤ ∑ u ∈ S, (G.neighborFinset u ∩ S).card` and in particular contains an edge inside `S`. -/
private lemma internal_S_degree_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (havg : ∑ v : Fin n, G.degree v ≤ (k - 1) * n) :
    n ≤ ∑ u ∈ univ.filter (fun v : Fin n => k ≤ G.degree v),
      (G.neighborFinset u ∩ univ.filter (fun v : Fin n => k ≤ G.degree v)).card ∧
    ∃ u v : Fin n, k ≤ G.degree u ∧ k ≤ G.degree v ∧ G.Adj u v := by
  set S := univ.filter (fun v : Fin n => k ≤ G.degree v)
  have hcnt : ∀ (A B : Finset (Fin n)),
      ∑ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ u ∈ A, ∑ w ∈ B, if G.Adj u w then 1 else 0 := by
    intro A B
    refine sum_congr rfl (fun u _ => ?_)
    rw [← card_filter]
    congr 1
    ext w
    simp [and_comm]
  have hcross : ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card =
      ∑ w ∈ Sᶜ, (G.neighborFinset w ∩ S).card := by
    rw [hcnt, hcnt, sum_comm]
    refine sum_congr rfl (fun w _ => sum_congr rfl (fun u _ => ?_))
    simp [G.adj_comm]
  have hsplit_u : ∀ u : Fin n,
      G.degree u = (G.neighborFinset u ∩ S).card + (G.neighborFinset u ∩ Sᶜ).card := by
    intro u
    rw [← card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G.neighborFinset u ∩ S) (G.neighborFinset u ∩ Sᶜ) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (mem_compl.mp (mem_inter.mp h2).2) (mem_inter.mp h1).2
    have hunion : (G.neighborFinset u ∩ S) ∪ (G.neighborFinset u ∩ Sᶜ) = G.neighborFinset u := by
      ext w
      simp only [mem_union, mem_inter, mem_compl]
      tauto
    rw [← card_union_of_disjoint hdisj, hunion]
  have hdegS_eq : ∑ u ∈ S, G.degree u =
      ∑ u ∈ S, (G.neighborFinset u ∩ S).card + ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun u _ => hsplit_u u)
  have hcross_le : ∑ u ∈ S, (G.neighborFinset u ∩ Sᶜ).card ≤ ∑ w ∈ Sᶜ, G.degree w := by
    rw [hcross]
    refine sum_le_sum (fun w _ => ?_)
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card inter_subset_left
  have htot_split : ∑ v : Fin n, G.degree v = ∑ u ∈ S, G.degree u + ∑ w ∈ Sᶜ, G.degree w :=
    (sum_add_sum_compl S (fun v => G.degree v)).symm
  have hS_lb : S.card * k ≤ ∑ u ∈ S, G.degree u := by
    calc S.card * k = ∑ _u ∈ S, k := by simp
      _ ≤ ∑ u ∈ S, G.degree u := sum_le_sum (fun u hu => (mem_filter.mp hu).2)
  have hnk : n * k ≤ 2 * (S.card * k) := by
    calc n * k ≤ (2 * S.card) * k := Nat.mul_le_mul_right k hS
      _ = 2 * (S.card * k) := by ring
  have h2S : 2 * ∑ u ∈ S, G.degree u ≤
      ∑ u ∈ S, (G.neighborFinset u ∩ S).card + ∑ v : Fin n, G.degree v := by
    omega
  have hnk_eq : n * k = (k - 1) * n + n := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have hint_lb : n ≤ ∑ u ∈ S, (G.neighborFinset u ∩ S).card := by omega
  refine ⟨hint_lb, ?_⟩
  have hpos : 0 < ∑ u ∈ S, (G.neighborFinset u ∩ S).card := by omega
  obtain ⟨u, huS, hu_pos⟩ : ∃ u ∈ S, 0 < (G.neighborFinset u ∩ S).card := by
    by_contra! hzero
    have : ∑ u ∈ S, (G.neighborFinset u ∩ S).card = 0 :=
      sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (hzero u hu))
    omega
  obtain ⟨v, hv⟩ := card_pos.mp hu_pos
  obtain ⟨huv, hvS⟩ := mem_inter.mp hv
  exact ⟨u, v, (mem_filter.mp huS).2, (mem_filter.mp hvS).2, (mem_neighborFinset G u v).mp huv⟩

private lemma tree_double_star_or_four_path {m : ℕ} (hm : 2 ≤ m) (T : SimpleGraph (Fin m))
    (hT : T.IsTree) :
    (∃ x y : Fin m, T.Adj x y ∧ ∀ a b : Fin m, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y) ∨
    (∃ a b : Fin m, ∃ w : T.Walk a b, w.IsPath ∧ w.length = 4) := by
  by_cases hcov : ∃ x y : Fin m, T.Adj x y ∧ ∀ a b : Fin m, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y
  · exact Or.inl hcov
  right
  have hmiss : ∀ x y : Fin m, T.Adj x y →
      ∃ a b : Fin m, T.Adj a b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y := by
    intro x y hxy
    by_contra h
    push Not at h
    exact hcov ⟨x, y, hxy, fun a b hab => by
      by_contra hnot
      push Not at hnot
      exact hnot.2.2.2 (h a b hab hnot.1 hnot.2.1 hnot.2.2.1)⟩
  have hcont : ∀ x y : Fin m,
      (∃ a b : Fin m, T.Adj a b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y) →
      ∃ a b : Fin m, T.Adj a b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ (T.Adj x a ∨ T.Adj y a) := by
    intro x y ⟨a0, b0, hab0, ha0x, ha0y, hb0x, hb0y⟩
    by_contra hno
    let P (v : Fin m) : Prop := v = x ∨ v = y ∨ T.Adj x v ∨ T.Adj y v
    have hstep : ∀ u v : Fin m, P u → T.Adj u v → P v := by
      intro u v hpu huv
      rcases hpu with rfl | rfl | hp
      · exact Or.inr (Or.inr (Or.inl huv))
      · exact Or.inr (Or.inr (Or.inr huv))
      · by_contra hnv
        unfold P at hnv
        push Not at hnv
        rcases hnv with ⟨hvx, hvy, hnx, hny⟩
        exact hno ⟨u, v, huv, by rintro rfl; exact hnx huv, by rintro rfl; exact hny huv,
          hvx, hvy, hp⟩
    have hmove : ∀ {u v : Fin m}, T.Walk u v → P u → P v := by
      intro u v w
      induction w with
      | nil => exact id
      | cons h _ ih => exact fun pu => ih (hstep _ _ pu h)
    obtain ⟨w⟩ := hT.connected x a0
    have hpa0 := hmove w (Or.inl rfl)
    exact hno ⟨a0, b0, hab0, ha0x, ha0y, hb0x, hb0y, (hpa0.resolve_left ha0x).resolve_left ha0y⟩
  have hfour : ∀ {a b c d e : Fin m}, T.Adj a b → T.Adj b c → T.Adj c d → T.Adj d e →
      a ≠ c → b ≠ d → c ≠ e →
      ∃ u v : Fin m, ∃ w : T.Walk u v, w.IsPath ∧ w.length = 4 := by
    intro a b c d e hab hbc hcd hde hac hbd hce
    let p : T.Walk a e := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde Walk.nil)))
    refine ⟨a, e, p, ?_, rfl⟩
    rw [hT.isAcyclic.isPath_iff_isChain]
    simp [p, List.isChain_cons_cons, hab.ne, hbc.ne, hcd.ne, hac, hbd, hce]
  have hextend : ∀ {a b c d : Fin m}, T.Adj a b → T.Adj b c → T.Adj c d → a ≠ c → b ≠ d →
      ∃ u v : Fin m, ∃ w : T.Walk u v, w.IsPath ∧ w.length = 4 := by
    intro a b c d hab hbc hcd hac hbd
    obtain ⟨p, q, hpq, hpb, hpc, hqb, hqc, h | h⟩ := hcont b c (hmiss b c hbc)
    · exact hfour hcd.symm hbc.symm h hpq hbd.symm hpc.symm hqb.symm
    · exact hfour hab hbc h hpq hac hpb.symm hqc.symm
  have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  let x0 : Fin m := ⟨0, by omega⟩
  obtain ⟨y0, hxy0⟩ := hT.connected.preconnected.exists_adj_of_nontrivial x0
  obtain ⟨a, b, hab, hax, hay, hbx, hby, h | h⟩ := hcont x0 y0 (hmiss x0 y0 hxy0)
  · exact hextend hxy0.symm h hab hay.symm hbx.symm
  · exact hextend hxy0 h hab hax.symm hby.symm

private lemma double_star_embeds {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (hu : k ≤ G.degree u) (hv : k ≤ G.degree v) (huv : G.Adj u v)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    {x y : Fin (k + 1)} (hxy : T.Adj x y)
    (hcov : ∀ a b : Fin (k + 1), T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y) :
    Nonempty (T.Copy G) := by
  set Ax := (univ.erase y).filter (T.Adj x)
  set Ay := (univ.erase x).filter (T.Adj y)
  have hxy_ne : x ≠ y := hxy.ne
  have hAx_disj_Ay : Disjoint Ax Ay := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have hax : T.Adj x a := (mem_filter.mp ha1).2
    have hay : T.Adj y a := (mem_filter.mp ha2).2
    let p1 : T.Walk x y := Walk.cons hxy Walk.nil
    let p2 : T.Walk x y := Walk.cons hax (Walk.cons hay.symm Walk.nil)
    have hp1 : p1.IsPath := by simp [p1, hxy.ne]
    have hp2 : p2.IsPath := by simp [p2, hax.ne, hay.ne.symm, hxy.ne]
    have heq := (hT.isAcyclic.subsingleton_path x y).elim (⟨p1, hp1⟩ : T.Path x y) ⟨p2, hp2⟩
    have := congrArg (fun p : T.Path x y => p.1.length) heq
    simp [p1, p2] at this
  have hAx_Ay_union : Ax ∪ Ay = (univ.erase x).erase y := by
    ext a
    simp only [mem_union, Ax, Ay, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro (⟨hay, hax⟩ | ⟨hax, hay⟩)
      · exact ⟨hay, hax.ne.symm⟩
      · exact ⟨hay.ne.symm, hax⟩
    · rintro ⟨hay, hax⟩
      obtain ⟨w⟩ := hT.connected a x
      cases w with
      | nil => exact (hax rfl).elim
      | @cons _ w' _ haw' _ =>
        rcases hcov a w' haw' with h1 | h2 | h3 | h4
        · exact (hax h1).elim
        · exact (hay h2).elim
        · exact Or.inl ⟨hay, h3 ▸ haw'.symm⟩
        · exact Or.inr ⟨hax, h4 ▸ haw'.symm⟩
  have hcard_sum : Ax.card + Ay.card = k - 1 := by
    rw [← card_union_of_disjoint hAx_disj_Ay, hAx_Ay_union]
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy_ne.symm, mem_univ y⟩),
      card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
    omega
  set Nu := (G.neighborFinset u).erase v
  have hNu_card : k - 1 ≤ Nu.card := by
    have hvNu : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv
    rw [card_erase_of_mem hvNu, card_neighborFinset_eq_degree]
    omega
  obtain ⟨gx, hgx_inj⟩ := exists_inj_of_card_le Ax Nu (by omega)
  let imgX : Finset (Fin n) := univ.image (fun a : ↥Ax => (gx a).1)
  have himgX_card : imgX.card = Ax.card := by
    rw [card_image_of_injective _ (fun a b hab => hgx_inj (Subtype.ext hab)), card_univ, Fintype.card_coe]
  set Nv := (G.neighborFinset v).erase u \ imgX
  have hNv_card : Ay.card ≤ Nv.card := by
    have huNv : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr huv.symm
    have h1 : k - 1 ≤ ((G.neighborFinset v).erase u).card := by
      rw [card_erase_of_mem huNv, card_neighborFinset_eq_degree]
      omega
    have h2 : ((G.neighborFinset v).erase u).card - imgX.card ≤ Nv.card := by
      have := le_card_sdiff imgX ((G.neighborFinset v).erase u)
      exact this
    omega
  obtain ⟨gy, hgy_inj⟩ := exists_inj_of_card_le Ay Nv hNv_card
  have hAx_not_x : x ∉ Ax := fun h => (mem_filter.mp h).2.ne rfl
  have hAx_not_y : y ∉ Ax := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hAy_not_x : x ∉ Ay := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hAy_not_y : y ∉ Ay := fun h => (mem_filter.mp h).2.ne rfl
  let f : Fin (k + 1) → Fin n := fun z =>
    if z = x then u
    else if z = y then v
    else if hz : z ∈ Ax then (gx ⟨z, hz⟩).1
    else if hz' : z ∈ Ay then (gy ⟨z, hz'⟩).1
    else u
  have hgx_ne_u : ∀ a : ↥Ax, (gx a).1 ≠ u := fun a =>
    ((mem_neighborFinset G u _).mp (mem_erase.mp (gx a).2).2).ne.symm
  have hgx_ne_v : ∀ a : ↥Ax, (gx a).1 ≠ v := fun a => (mem_erase.mp (gx a).2).1
  have hgy_ne_u : ∀ b : ↥Ay, (gy b).1 ≠ u := fun b => (mem_erase.mp (mem_sdiff.mp (gy b).2).1).1
  have hgy_ne_v : ∀ b : ↥Ay, (gy b).1 ≠ v := fun b =>
    ((mem_neighborFinset G v _).mp (mem_erase.mp (mem_sdiff.mp (gy b).2).1).2).ne.symm
  have hgy_not_imgX : ∀ b : ↥Ay, (gy b).1 ∉ imgX := fun b => (mem_sdiff.mp (gy b).2).2
  have hmem_part : ∀ z : Fin (k + 1), z ≠ x → z ≠ y → z ∈ Ax ∨ z ∈ Ay := by
    intro z hzx hzy
    have hz : z ∈ Ax ∪ Ay := by
      rw [hAx_Ay_union]
      exact mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩
    exact mem_union.mp hz
  have hf_inj : Function.Injective f := by
    intro a b heq
    by_cases hax : a = x <;> by_cases hbx : b = x
    · rw [hax, hbx]
    · simp only [f, if_pos hax, if_neg hbx] at heq
      by_cases hby : b = y
      · simp only [if_pos hby] at heq; exact (huv.ne heq).elim
      · simp only [if_neg hby] at heq
        rcases hmem_part b hbx hby with hbA | hbB
        · simp only [dif_pos hbA] at heq; exact (hgx_ne_u _ heq.symm).elim
        · have hbA : b ∉ Ax := fun h => (Finset.disjoint_left.mp hAx_disj_Ay) h hbB
          simp only [dif_neg hbA, dif_pos hbB] at heq; exact (hgy_ne_u _ heq.symm).elim
    · simp only [f, if_neg hax, if_pos hbx] at heq
      by_cases hay : a = y
      · simp only [if_pos hay] at heq; exact (huv.ne heq.symm).elim
      · simp only [if_neg hay] at heq
        rcases hmem_part a hax hay with haA | haB
        · simp only [dif_pos haA] at heq; exact (hgx_ne_u _ heq).elim
        · have haA : a ∉ Ax := fun h => (Finset.disjoint_left.mp hAx_disj_Ay) h haB
          simp only [dif_neg haA, dif_pos haB] at heq; exact (hgy_ne_u _ heq).elim
    · simp only [f, if_neg hax, if_neg hbx] at heq
      by_cases hay : a = y <;> by_cases hby : b = y
      · rw [hay, hby]
      · simp only [if_pos hay, if_neg hby] at heq
        rcases hmem_part b hbx hby with hbA | hbB
        · simp only [dif_pos hbA] at heq; exact (hgx_ne_v _ heq.symm).elim
        · have hbA : b ∉ Ax := fun h => (Finset.disjoint_left.mp hAx_disj_Ay) h hbB
          simp only [dif_neg hbA, dif_pos hbB] at heq; exact (hgy_ne_v _ heq.symm).elim
      · simp only [if_neg hay, if_pos hby] at heq
        rcases hmem_part a hax hay with haA | haB
        · simp only [dif_pos haA] at heq; exact (hgx_ne_v _ heq).elim
        · have haA : a ∉ Ax := fun h => (Finset.disjoint_left.mp hAx_disj_Ay) h haB
          simp only [dif_neg haA, dif_pos haB] at heq; exact (hgy_ne_v _ heq).elim
      · simp only [if_neg hay, if_neg hby] at heq
        rcases hmem_part a hax hay with haA | haB <;> rcases hmem_part b hbx hby with hbA | hbB
        · simp only [dif_pos haA, dif_pos hbA] at heq
          exact congrArg Subtype.val (hgx_inj (Subtype.ext heq))
        · have hbA : b ∉ Ax := fun h => (Finset.disjoint_left.mp hAx_disj_Ay) h hbB
          simp only [dif_pos haA, dif_neg hbA, dif_pos hbB] at heq
          exact (hgy_not_imgX ⟨b, hbB⟩ (heq ▸ mem_image.mpr ⟨⟨a, haA⟩, mem_univ _, rfl⟩)).elim
        · have haA : a ∉ Ax := fun h => (Finset.disjoint_left.mp hAx_disj_Ay) h haB
          simp only [dif_neg haA, dif_pos haB, dif_pos hbA] at heq
          exact (hgy_not_imgX ⟨a, haB⟩ (heq.symm ▸ mem_image.mpr ⟨⟨b, hbA⟩, mem_univ _, rfl⟩)).elim
        · have haA : a ∉ Ax := fun h => (Finset.disjoint_left.mp hAx_disj_Ay) h haB
          have hbA : b ∉ Ax := fun h => (Finset.disjoint_left.mp hAx_disj_Ay) h hbB
          simp only [dif_neg haA, dif_pos haB, dif_neg hbA, dif_pos hbB] at heq
          exact congrArg Subtype.val (hgy_inj (Subtype.ext heq))
  have hf_x : f x = u := by simp [f]
  have hf_y : f y = v := by simp [f, hxy_ne.symm]
  have hf_Ax : ∀ z (hz : z ∈ Ax), f z = (gx ⟨z, hz⟩).1 := fun z hz => by
    have hzx : z ≠ x := fun h => hAx_not_x (h ▸ hz)
    have hzy : z ≠ y := fun h => hAx_not_y (h ▸ hz)
    simp [f, hzx, hzy, hz]
  have hf_Ay : ∀ z (hz : z ∈ Ay), f z = (gy ⟨z, hz⟩).1 := fun z hz => by
    have hzx : z ≠ x := fun h => hAy_not_x (h ▸ hz)
    have hzy : z ≠ y := fun h => hAy_not_y (h ▸ hz)
    have hzAx : z ∉ Ax := fun h => (Finset.disjoint_left.mp hAx_disj_Ay) h hz
    simp [f, hzx, hzy, hzAx, hz]
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro a b hab
  rcases hcov a b hab with rfl | rfl | rfl | rfl
  · by_cases hby : b = y
    · subst hby; rw [hf_x, hf_y]; exact huv
    · have hbAx : b ∈ Ax := mem_filter.mpr ⟨mem_erase.mpr ⟨hby, mem_univ b⟩, hab⟩
      rw [hf_x, hf_Ax b hbAx]
      exact (mem_neighborFinset G u _).mp (mem_erase.mp (gx ⟨b, hbAx⟩).2).2
  · by_cases hbx : b = x
    · subst hbx; rw [hf_y, hf_x]; exact huv.symm
    · have hbAy : b ∈ Ay := mem_filter.mpr ⟨mem_erase.mpr ⟨hbx, mem_univ b⟩, hab⟩
      rw [hf_y, hf_Ay b hbAy]
      exact (mem_neighborFinset G v _).mp (mem_erase.mp (mem_sdiff.mp (gy ⟨b, hbAy⟩).2).1).2
  · by_cases hay : a = y
    · subst hay; rw [hf_y, hf_x]; exact huv.symm
    · have haAx : a ∈ Ax := mem_filter.mpr ⟨mem_erase.mpr ⟨hay, mem_univ a⟩, hab.symm⟩
      rw [hf_x, hf_Ax a haAx]
      exact ((mem_neighborFinset G u _).mp (mem_erase.mp (gx ⟨a, haAx⟩).2).2).symm
  · by_cases hax : a = x
    · subst hax; rw [hf_x, hf_y]; exact huv
    · have haAy : a ∈ Ay := mem_filter.mpr ⟨mem_erase.mpr ⟨hax, mem_univ a⟩, hab.symm⟩
      rw [hf_y, hf_Ay a haAy]
      exact ((mem_neighborFinset G v _).mp (mem_erase.mp (mem_sdiff.mp (gy ⟨a, haAy⟩).2).1).2).symm

/- ### Part 4: Reduced hypotheses and main theorem -/

/-- Hypothesis 1 (dense connected component `k + 2 ≤ n ≤ 2 * k` extracted by component averaging,
strictly implied by `R6.H2` via two disjoint copies `G ⊔ G` of order `2 * n > 2 * k`):
`4 ≤ k`, `k + 2 ≤ n ≤ 2 * k`, `G.Connected`, `n ≤ 2 * |S|`, `∑ deg ≤ (k - 1) * n`,
`n ≤ ∑_{u ∈ S} deg_S(u)`, and `T` contains a 4-edge path. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 4 ≤ k → k + 2 ≤ n → n ≤ 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∑ v : Fin n, G.degree v ≤ (k - 1) * n →
      n ≤ ∑ u ∈ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v),
        (G.neighborFinset u ∩ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v)).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree →
        (∃ a b : Fin (k + 1), ∃ w : T.Walk a b, w.IsPath ∧ w.length = 4) →
        Nonempty (T.Copy G)

/-- Hypothesis 2 (sparse connected small-diameter trees, Piguet-Stein `diam ∈ {4, 5}` regime):
`4 ≤ k`, `2 * k < n`, `G.Connected`, `n ≤ 2 * |S|`, `∑ deg ≤ (k - 1) * n`,
`n ≤ ∑_{u ∈ S} deg_S(u)`, and `T` has a 4-edge path but no 6-edge path. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 4 ≤ k → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∑ v : Fin n, G.degree v ≤ (k - 1) * n →
      n ≤ ∑ u ∈ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v),
        (G.neighborFinset u ∩ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v)).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree →
        (∃ a b : Fin (k + 1), ∃ w : T.Walk a b, w.IsPath ∧ w.length = 4) →
        (¬ ∃ a b : Fin (k + 1), ∃ w : T.Walk a b, w.IsPath ∧ w.length = 6) →
        Nonempty (T.Copy G)

/-- Hypothesis 3 (sparse connected large-diameter trees, open sparse LKS core):
`6 ≤ k`, `2 * k < n`, `G.Connected`, `n ≤ 2 * |S|`, `∑ deg ≤ (k - 1) * n`,
`n ≤ ∑_{u ∈ S} deg_S(u)`, and `T` contains a 6-edge path. -/
def H3 : Prop :=
  ∀ (n k : ℕ), 6 ≤ k → 2 * k < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∑ v : Fin n, G.degree v ≤ (k - 1) * n →
      n ≤ ∑ u ∈ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v),
        (G.neighborFinset u ∩ Finset.univ.filter (fun v : Fin n => k ≤ G.degree v)).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree →
        (∃ a b : Fin (k + 1), ∃ w : T.Walk a b, w.IsPath ∧ w.length = 6) →
        Nonempty (T.Copy G)

theorem main : H1 → H2 → H3 → OMA.R_aist_loebl_komlos_sos_conjecture_R6.H2 := by
  intro h1 h2 h3 n k hn _ G _ hS T hT
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨⟨⟨fun _ => ⟨0, by omega⟩, fun {a b} h => (h.ne (by ext; omega)).elim⟩,
      fun a b _ => by ext; omega⟩⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨m, G', inst', emb, hm1, _, hG'conn, hS', hemb_inj, hemb_adj⟩ :=
    connected_averaging_reduction hn G hS
  have hlift : Nonempty (T.Copy G') → Nonempty (T.Copy G) := by
    rintro ⟨c⟩
    exact ⟨⟨⟨emb ∘ c.toHom, fun h => hemb_adj _ _ (c.toHom.map_rel h)⟩,
      hemb_inj.comp c.injective⟩⟩
  apply hlift
  by_cases hspan : m ≤ k + 1
  · exact spanning_tree_embeds hm1 hspan G' hS' T hT
  have hmk2 : k + 2 ≤ m := by omega
  by_cases havg : (k - 1) * m < ∑ v : Fin m, G'.degree v
  · exact erdos_sos (by omega) hk1 G' havg T hT
  push Not at havg
  obtain ⟨hint_lb, ⟨u, v, hu, hv, huv⟩⟩ := internal_S_degree_bound hm1 hk1 G' hS' havg
  rcases tree_double_star_or_four_path (by omega : 2 ≤ k + 1) T hT with
    ⟨x, y, hxy, hcov⟩ | h4
  · exact double_star_embeds G' hu hv huv T hT hxy hcov
  · have hk4 : 4 ≤ k := by
      obtain ⟨_, _, w, hw, hlen⟩ := h4
      have hlt := hw.length_lt
      rw [hlen, Fintype.card_fin] at hlt
      omega
    by_cases hdense : m ≤ 2 * k
    · exact h1 m k hk4 hmk2 hdense G' hG'conn hS' havg hint_lb T hT h4
    · have hm2k : 2 * k < m := by omega
      by_cases h6 : ∃ a b : Fin (k + 1), ∃ w : T.Walk a b, w.IsPath ∧ w.length = 6
      · have hk6 : 6 ≤ k := by
          obtain ⟨_, _, w, hw, hlen⟩ := h6
          have hlt := hw.length_lt
          rw [hlen, Fintype.card_fin] at hlt
          omega
        exact h3 m k hk6 hm2k G' hG'conn hS' havg hint_lb T hT h6
      · exact h2 m k hk4 hm2k G' hG'conn hS' havg hint_lb T hT h4 h6

end OMA.R_aist_loebl_komlos_sos_conjecture_R6_H2_R1
