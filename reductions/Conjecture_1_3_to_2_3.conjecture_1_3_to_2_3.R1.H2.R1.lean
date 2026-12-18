import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1
import Mathlib

/-
# Structural Reduction of the 1/3-2/3 Conjecture for 6-Thin Posets

This file reduces `OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1.H2` (the 1/3-2/3
conjecture for 6-thin finite posets, proved by Peczarski 2008 following Brightwell-Wright 1992
for 5-thin posets) to two independent extremal-count cores on ordinally indecomposable 6-thin
posets of width at least 3 that are not 3-thin:

* `H1`: ordinally indecomposable 6-thin posets of width >= 3, not 3-thin, with exactly 2 minimal
  elements (which by order duality also resolves the case of exactly 2 maximal elements).
* `H2`: ordinally indecomposable 6-thin posets of width >= 3, not 3-thin, with at least 3 minimal
  elements and at least 3 maximal elements.

Unconditionally proved in this file:
1. Existence, finiteness, bijectivity, OrderIso transport, and OrderDual reversal symmetry of
   linear extensions (`OrderHom P ℕ` with range `Set.Icc 1 (Nat.card P)`).
2. Exact lower-set splitting bijection `LinExtSplit I ≃ LinExt I × LinExt Iᶜ`, yielding:
   - Strong-induction ordinal decomposition onto ordinally indecomposable posets (whence at least
     2 minimal and 2 maximal elements).
   - First-element partition and sum-of-children monotonicity.
   - Minimal-element insertion upper bound `e(Q) ≤ (1 + |I_Q(v)|) * e(Q \ {v})`.
   - Exact minimal-element ideal decomposition `L(P) ≃ Σ K : Ideal(I(y)), L(K) × L(P \ (K ∪ {y}))`.
3. Canonical strict total order `x ≺* y ↔ 2 * e(P) < 3 * e(P; x < y)` under no balanced pair.
4. Full unconditional proofs of the 1/3-2/3 conjecture for:
   - All width-2 posets (Linial 1984) via the chain-ideal theorem.
   - All 1-thin, 2-thin, and 3-thin posets via exact ideal-weight inequalities and the 3-thin
     insertion bound for the V-ideal case.
-/

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H2_R1

open scoped Classical

/- ### Part 1: Linear extensions, counting, OrderIso transport, and OrderDual symmetry -/

private def LinExt (P : Type*) [PartialOrder P] : Set (OrderHom P ℕ) :=
  {σ | Set.range σ = Set.Icc 1 (Nat.card P)}

private noncomputable def extCount (P : Type*) [PartialOrder P] : ℕ :=
  (LinExt P).ncard

private noncomputable def pairCount {P : Type*} [PartialOrder P] (x y : P) : ℕ :=
  {σ ∈ LinExt P | σ x < σ y}.ncard

private def HasBalancedPair (P : Type*) [PartialOrder P] : Prop :=
  ∃ x y : P, extCount P ≤ 3 * pairCount x y ∧ 3 * pairCount x y ≤ 2 * extCount P

private lemma linExt_mem_Icc {P : Type*} [PartialOrder P] {σ : OrderHom P ℕ}
    (hσ : σ ∈ LinExt P) (x : P) : 1 ≤ σ x ∧ σ x ≤ Nat.card P := by
  have hx : σ x ∈ Set.Icc 1 (Nat.card P) := hσ ▸ Set.mem_range_self x
  exact hx

private lemma linExt_injective {P : Type*} [Finite P] [PartialOrder P] {σ : OrderHom P ℕ}
    (hσ : σ ∈ LinExt P) : Function.Injective σ := by
  have : Fintype P := Fintype.ofFinite P
  let f : P → Finset.Icc 1 (Fintype.card P) := fun x =>
    ⟨σ x, Finset.mem_Icc.mpr (by simpa [Nat.card_eq_fintype_card] using linExt_mem_Icc hσ x)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨k, hk⟩
    have hk' : k ∈ Set.range σ := by
      rw [hσ, Nat.card_eq_fintype_card]
      exact Finset.mem_Icc.mp hk
    obtain ⟨x, hx⟩ := hk'
    exact ⟨x, Subtype.ext hx⟩
  have hcard : Fintype.card P = Fintype.card (Finset.Icc 1 (Fintype.card P)) := by
    simp [Fintype.card_coe]
  have hinj : Function.Injective f := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsurj, hcard⟩ |>.1
  intro a b hab
  exact hinj (Subtype.ext hab)

private lemma linExt_strictMono {P : Type*} [Finite P] [PartialOrder P] {σ : OrderHom P ℕ}
    (hσ : σ ∈ LinExt P) : StrictMono σ :=
  σ.monotone.strictMono_of_injective (linExt_injective hσ)

private lemma linExt_finite (P : Type*) [Finite P] [PartialOrder P] : (LinExt P).Finite := by
  let g : LinExt P → (P → Set.Icc 1 (Nat.card P)) := fun σ x => ⟨σ.1 x, linExt_mem_Icc σ.2 x⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    exact congrArg Subtype.val (congrFun hab x)
  have : Finite (Set.Icc 1 (Nat.card P)) := (Set.finite_Icc 1 (Nat.card P)).to_subtype
  have : Finite (LinExt P) := Finite.of_injective g hg
  exact Set.toFinite (LinExt P)

private lemma pairCount_add_pairCount {P : Type*} [Finite P] [PartialOrder P]
    {x y : P} (hxy : x ≠ y) :
    pairCount x y + pairCount y x = extCount P := by
  unfold pairCount extCount
  have hfin := linExt_finite P
  have hdisj : Disjoint {σ ∈ LinExt P | σ x < σ y} {σ ∈ LinExt P | σ y < σ x} := by
    rw [Set.disjoint_left]
    intro σ h1 h2
    exact lt_asymm h1.2 h2.2
  have hunion : {σ ∈ LinExt P | σ x < σ y} ∪ {σ ∈ LinExt P | σ y < σ x} = LinExt P := by
    ext σ
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hσ
      rcases lt_or_gt_of_ne (fun heq => hxy (linExt_injective hσ heq)) with h | h
      · exact Or.inl ⟨hσ, h⟩
      · exact Or.inr ⟨hσ, h⟩
  rw [← Set.ncard_union_eq hdisj (hfin.subset (fun _ h => h.1)) (hfin.subset (fun _ h => h.1)),
    hunion]

private lemma pairCount_eq_extCount_of_lt {P : Type*} [Finite P] [PartialOrder P]
    {x y : P} (hxy : x < y) : pairCount x y = extCount P := by
  unfold pairCount extCount
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro hσ
  exact linExt_strictMono hσ hxy

private lemma pairCount_eq_zero_of_lt {P : Type*} [Finite P] [PartialOrder P]
    {x y : P} (hxy : x < y) : pairCount y x = 0 := by
  have h1 := pairCount_add_pairCount hxy.ne
  rw [pairCount_eq_extCount_of_lt hxy] at h1
  omega

private lemma pairCount_le_extCount {P : Type*} [Finite P] [PartialOrder P] (x y : P) :
    pairCount x y ≤ extCount P :=
  Set.ncard_le_ncard (fun _ h => h.1) (linExt_finite P)

private lemma hasBalancedPair_iff_rat {P : Type*} [Finite P] [PartialOrder P]
    (hpos : 0 < extCount P) (total_ext : Set (OrderHom P ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    HasBalancedPair P ↔
      ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ) ∈ Set.Icc (1/3) (2/3) := by
  have hte : total_ext = LinExt P := Set.ext total_ext_def
  subst hte
  have hposQ : (0 : ℚ) < (extCount P : ℚ) := by exact_mod_cast hpos
  constructor
  · rintro ⟨x, y, h1, h2⟩
    refine ⟨x, y, ?_, ?_⟩
    · change (1 / 3 : ℚ) ≤ (pairCount x y : ℚ) / (extCount P : ℚ)
      rw [div_le_div_iff₀ (by norm_num) hposQ]
      have h1Q : (extCount P : ℚ) ≤ 3 * (pairCount x y : ℚ) := by exact_mod_cast h1
      linarith
    · change (pairCount x y : ℚ) / (extCount P : ℚ) ≤ 2 / 3
      rw [div_le_div_iff₀ hposQ (by norm_num)]
      have h2Q : 3 * (pairCount x y : ℚ) ≤ 2 * (extCount P : ℚ) := by exact_mod_cast h2
      linarith
  · rintro ⟨x, y, h1, h2⟩
    refine ⟨x, y, ?_, ?_⟩
    · change (1 / 3 : ℚ) ≤ (pairCount x y : ℚ) / (extCount P : ℚ) at h1
      rw [div_le_div_iff₀ (by norm_num) hposQ] at h1
      have : (extCount P : ℚ) ≤ 3 * (pairCount x y : ℚ) := by linarith
      exact_mod_cast this
    · change (pairCount x y : ℚ) / (extCount P : ℚ) ≤ 2 / 3 at h2
      rw [div_le_div_iff₀ hposQ (by norm_num)] at h2
      have : 3 * (pairCount x y : ℚ) ≤ 2 * (extCount P : ℚ) := by linarith
      exact_mod_cast this

private noncomputable def linExtEquivOfOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : LinExt P ≃ LinExt Q where
  toFun σ := ⟨⟨fun q => σ.1 (e.symm q), fun _ _ h => σ.1.monotone (e.symm.monotone h)⟩, by
    change Set.range (fun q => σ.1 (e.symm q)) = Set.Icc 1 (Nat.card Q)
    rw [← Nat.card_congr e.toEquiv, ← σ.2]
    ext k
    simp only [Set.mem_range]
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨e.symm q, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨e p, by simp⟩⟩
  invFun τ := ⟨⟨fun p => τ.1 (e p), fun _ _ h => τ.1.monotone (e.monotone h)⟩, by
    change Set.range (fun p => τ.1 (e p)) = Set.Icc 1 (Nat.card P)
    rw [Nat.card_congr e.toEquiv, ← τ.2]
    ext k
    simp only [Set.mem_range]
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨e p, rfl⟩
    · rintro ⟨q, rfl⟩; exact ⟨e.symm q, by simp⟩⟩
  left_inv σ := by
    apply Subtype.ext; apply DFunLike.ext; intro p
    change σ.1 (e.symm (e p)) = σ.1 p
    simp
  right_inv τ := by
    apply Subtype.ext; apply DFunLike.ext; intro q
    change τ.1 (e (e.symm q)) = τ.1 q
    simp

private lemma extCount_of_orderIso {P Q : Type*} [Finite P] [Finite Q]
    [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    extCount P = extCount Q := by
  unfold extCount
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (linExtEquivOfOrderIso e)

private lemma pairCount_of_orderIso {P Q : Type*} [Finite P] [Finite Q]
    [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) (x y : P) :
    pairCount x y = pairCount (e x) (e y) := by
  unfold pairCount
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ?_
  exact {
    toFun := fun ⟨σ, hσ, hlt⟩ =>
      ⟨(linExtEquivOfOrderIso e ⟨σ, hσ⟩).1, (linExtEquivOfOrderIso e ⟨σ, hσ⟩).2, by
        change σ (e.symm (e x)) < σ (e.symm (e y))
        simpa using hlt⟩
    invFun := fun ⟨τ, hτ, hlt⟩ =>
      ⟨((linExtEquivOfOrderIso e).symm ⟨τ, hτ⟩).1, ((linExtEquivOfOrderIso e).symm ⟨τ, hτ⟩).2, by
        exact hlt⟩
    left_inv := fun ⟨σ, hσ, _⟩ => by
      apply Subtype.ext; apply DFunLike.ext; intro p
      change σ (e.symm (e p)) = σ p; simp
    right_inv := fun ⟨τ, hτ, _⟩ => by
      apply Subtype.ext; apply DFunLike.ext; intro q
      change τ (e (e.symm q)) = τ q; simp
  }

private noncomputable def linExtDualEquiv (P : Type*) [Finite P] [PartialOrder P] :
    LinExt P ≃ LinExt Pᵒᵈ where
  toFun σ :=
    ⟨⟨fun x => Nat.card P + 1 - σ.1 (OrderDual.ofDual x), by
        intro a b hab
        have hba : OrderDual.ofDual b ≤ OrderDual.ofDual a := hab
        exact Nat.sub_le_sub_left (σ.1.monotone hba) _⟩, by
      change Set.range (fun x : Pᵒᵈ => Nat.card P + 1 - σ.1 (OrderDual.ofDual x)) =
        Set.Icc 1 (Nat.card Pᵒᵈ)
      rw [Nat.card_congr OrderDual.ofDual]
      ext k
      simp only [Set.mem_range, Set.mem_Icc]
      constructor
      · rintro ⟨x, rfl⟩
        have hb := linExt_mem_Icc σ.2 (OrderDual.ofDual x)
        omega
      · rintro ⟨hk1, hkn⟩
        have hmem : Nat.card P + 1 - k ∈ Set.range σ.1 := by
          rw [σ.2]; exact ⟨by omega, by omega⟩
        obtain ⟨p, hp⟩ := hmem
        exact ⟨OrderDual.toDual p, by simp [hp]; omega⟩⟩
  invFun τ :=
    ⟨⟨fun x => Nat.card P + 1 - τ.1 (OrderDual.toDual x), by
        intro a b hab
        have hba : OrderDual.toDual b ≤ OrderDual.toDual a := hab
        exact Nat.sub_le_sub_left (τ.1.monotone hba) _⟩, by
      change Set.range (fun x : P => Nat.card P + 1 - τ.1 (OrderDual.toDual x)) =
        Set.Icc 1 (Nat.card P)
      ext k
      simp only [Set.mem_range, Set.mem_Icc]
      constructor
      · rintro ⟨x, rfl⟩
        have hb := linExt_mem_Icc τ.2 (OrderDual.toDual x)
        rw [Nat.card_congr OrderDual.ofDual] at hb
        omega
      · rintro ⟨hk1, hkn⟩
        have hmem : Nat.card P + 1 - k ∈ Set.range τ.1 := by
          rw [τ.2, Nat.card_congr OrderDual.ofDual]; exact ⟨by omega, by omega⟩
        obtain ⟨q, hq⟩ := hmem
        exact ⟨OrderDual.ofDual q, by simp [hq]; omega⟩⟩
  left_inv σ := by
    apply Subtype.ext; apply DFunLike.ext; intro p
    have hb := linExt_mem_Icc σ.2 p
    change Nat.card P + 1 - (Nat.card P + 1 - σ.1 p) = σ.1 p
    omega
  right_inv τ := by
    apply Subtype.ext; apply DFunLike.ext; intro q
    have hb := linExt_mem_Icc τ.2 q
    rw [Nat.card_congr OrderDual.ofDual] at hb
    change Nat.card P + 1 - (Nat.card P + 1 - τ.1 q) = τ.1 q
    omega

private lemma extCount_dual (P : Type*) [Finite P] [PartialOrder P] :
    extCount Pᵒᵈ = extCount P := by
  unfold extCount
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (linExtDualEquiv P)).symm

private lemma pairCount_dual {P : Type*} [Finite P] [PartialOrder P] (x y : P) :
    pairCount (OrderDual.toDual x) (OrderDual.toDual y) = pairCount y x := by
  unfold pairCount
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr ?_).symm
  exact {
    toFun := fun ⟨σ, hσ, hlt⟩ =>
      ⟨(linExtDualEquiv P ⟨σ, hσ⟩).1, (linExtDualEquiv P ⟨σ, hσ⟩).2, by
        have hx := linExt_mem_Icc hσ x
        have hy := linExt_mem_Icc hσ y
        change Nat.card P + 1 - σ x < Nat.card P + 1 - σ y
        omega⟩
    invFun := fun ⟨τ, hτ, hlt⟩ =>
      ⟨((linExtDualEquiv P).symm ⟨τ, hτ⟩).1, ((linExtDualEquiv P).symm ⟨τ, hτ⟩).2, by
        have hx := linExt_mem_Icc hτ (OrderDual.toDual x)
        have hy := linExt_mem_Icc hτ (OrderDual.toDual y)
        rw [Nat.card_congr OrderDual.ofDual] at hx hy
        change Nat.card P + 1 - τ (OrderDual.toDual y) < Nat.card P + 1 - τ (OrderDual.toDual x)
        omega⟩
    left_inv := fun ⟨σ, hσ, _⟩ => by
      apply Subtype.ext; apply DFunLike.ext; intro p
      have hb := linExt_mem_Icc hσ p
      change Nat.card P + 1 - (Nat.card P + 1 - σ p) = σ p
      omega
    right_inv := fun ⟨τ, hτ, _⟩ => by
      apply Subtype.ext; apply DFunLike.ext; intro q
      have hb := linExt_mem_Icc hτ q
      rw [Nat.card_congr OrderDual.ofDual] at hb
      change Nat.card P + 1 - (Nat.card P + 1 - τ q) = τ q
      omega
  }

private lemma hasBalancedPair_of_dual {P : Type*} [Finite P] [PartialOrder P]
    (h : HasBalancedPair Pᵒᵈ) : HasBalancedPair P := by
  obtain ⟨x, y, h1, h2⟩ := h
  refine ⟨OrderDual.ofDual y, OrderDual.ofDual x, ?_, ?_⟩
  · rw [← extCount_dual P, ← pairCount_dual (OrderDual.ofDual x) (OrderDual.ofDual y)]
    exact h1
  · rw [← extCount_dual P, ← pairCount_dual (OrderDual.ofDual x) (OrderDual.ofDual y)]
    exact h2

/- ### Part 2: Lower-set splitting bijection, existence of extensions, and ordinal decomposition -/

private def LinExtSplit {P : Type*} [PartialOrder P] (I : Set P) : Set (OrderHom P ℕ) :=
  {σ ∈ LinExt P | ∀ x ∈ I, σ x ≤ Nat.card I}

private lemma natCard_add_compl {P : Type*} [Finite P] (I : Set P) :
    Nat.card I + Nat.card (Iᶜ : Set P) = Nat.card P := by
  have : Fintype P := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have e : (↥I ⊕ ↥(Iᶜ : Set P)) ≃ P := Equiv.Set.sumCompl I
  simpa [Fintype.card_sum] using Fintype.card_congr e

private lemma linExtSplit_gt_of_not_mem {P : Type*} [Finite P] [PartialOrder P]
    {I : Set P} {σ : OrderHom P ℕ} (hσ : σ ∈ LinExtSplit I) {y : P} (hy : y ∉ I) :
    Nat.card I < σ y := by
  by_contra! hle
  have : Fintype P := Fintype.ofFinite P
  have : Fintype I := Fintype.ofFinite I
  let f : ↥I → Finset.Icc 1 (Fintype.card I) := fun x =>
    ⟨σ x.1, Finset.mem_Icc.mpr ⟨(linExt_mem_Icc hσ.1 x.1).1, by
      simpa [Nat.card_eq_fintype_card] using hσ.2 x.1 x.2⟩⟩
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext (linExt_injective hσ.1 (congrArg Subtype.val hab))
  have hcard : Fintype.card I = Fintype.card (Finset.Icc 1 (Fintype.card I)) := by
    simp [Fintype.card_coe]
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2
  have hy_mem : σ y ∈ Finset.Icc 1 (Fintype.card I) :=
    Finset.mem_Icc.mpr ⟨(linExt_mem_Icc hσ.1 y).1, by
      simpa [Nat.card_eq_fintype_card] using hle⟩
  obtain ⟨⟨x, hx⟩, hfx⟩ := hsurj ⟨σ y, hy_mem⟩
  have hxy : x = y := linExt_injective hσ.1 (congrArg Subtype.val hfx)
  exact hy (hxy ▸ hx)

private noncomputable def linExtSplitEquiv {P : Type*} [Finite P] [PartialOrder P]
    {I : Set P} (hI : IsLowerSet I) :
    LinExtSplit I ≃ LinExt (↥I) × LinExt (↥(Iᶜ : Set P)) where
  toFun σ :=
    (⟨⟨fun x => σ.1 x.1, fun a b hab => σ.1.monotone hab⟩, by
        have : Fintype I := Fintype.ofFinite I
        let f : ↥I → Finset.Icc 1 (Fintype.card I) := fun x =>
          ⟨σ.1 x.1, Finset.mem_Icc.mpr ⟨(linExt_mem_Icc σ.2.1 x.1).1, by
            simpa [Nat.card_eq_fintype_card] using σ.2.2 x.1 x.2⟩⟩
        have hinj : Function.Injective f := fun a b hab =>
          Subtype.ext (linExt_injective σ.2.1 (congrArg Subtype.val hab))
        have hsurj : Function.Surjective f :=
          ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [Fintype.card_coe]⟩).2
        ext k
        simp only [Set.mem_range, Set.mem_Icc]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨(linExt_mem_Icc σ.2.1 x.1).1, σ.2.2 x.1 x.2⟩
        · rintro ⟨hk1, hkn⟩
          have hk' : k ∈ Finset.Icc 1 (Fintype.card I) :=
            Finset.mem_Icc.mpr ⟨hk1, by simpa [Nat.card_eq_fintype_card] using hkn⟩
          obtain ⟨x, hx⟩ := hsurj ⟨k, hk'⟩
          exact ⟨x, congrArg Subtype.val hx⟩⟩,
     ⟨⟨fun y => σ.1 y.1 - Nat.card I, fun a b hab => Nat.sub_le_sub_right (σ.1.monotone hab) _⟩, by
        have hsum := natCard_add_compl I
        ext k
        simp only [Set.mem_range, Set.mem_Icc]
        constructor
        · rintro ⟨y, rfl⟩
          have hgt := linExtSplit_gt_of_not_mem σ.2 y.2
          have hle := (linExt_mem_Icc σ.2.1 y.1).2
          change 1 ≤ σ.1 y.1 - Nat.card I ∧ σ.1 y.1 - Nat.card I ≤ Nat.card (Iᶜ : Set P)
          omega
        · rintro ⟨hk1, hkn⟩
          have hmem : Nat.card I + k ∈ Set.range σ.1 := by
            rw [σ.2.1]; exact ⟨by omega, by omega⟩
          obtain ⟨p, hp⟩ := hmem
          have hpI : p ∉ I := by
            intro hp_in
            have := σ.2.2 p hp_in
            omega
          exact ⟨⟨p, hpI⟩, by change σ.1 p - Nat.card I = k; omega⟩⟩)
  invFun p :=
    ⟨⟨fun z => if hz : z ∈ I then p.1.1 ⟨z, hz⟩ else Nat.card I + p.2.1 ⟨z, hz⟩, by
        intro a b hab
        by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
        · simp only [ha, hb, dif_pos]
          exact p.1.1.monotone hab
        · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true]
          have h1 := (linExt_mem_Icc p.1.2 ⟨a, ha⟩).2
          have h2 := (linExt_mem_Icc p.2.2 ⟨b, hb⟩).1
          omega
        · exact absurd (hI hab hb) ha
        · simp only [ha, hb, dif_neg, not_false_eq_true]
          exact Nat.add_le_add_left (p.2.1.monotone hab) _⟩,
      ⟨by
        have hsum := natCard_add_compl I
        ext k
        simp only [Set.mem_range, Set.mem_Icc]
        constructor
        · rintro ⟨z, rfl⟩
          change 1 ≤ (if hz : z ∈ I then p.1.1 ⟨z, hz⟩ else Nat.card I + p.2.1 ⟨z, hz⟩) ∧
            (if hz : z ∈ I then p.1.1 ⟨z, hz⟩ else Nat.card I + p.2.1 ⟨z, hz⟩) ≤ Nat.card P
          by_cases hz : z ∈ I
          · simp only [hz, dif_pos]
            have hb := linExt_mem_Icc p.1.2 ⟨z, hz⟩
            omega
          · simp only [hz, dif_neg, not_false_eq_true]
            have hb := linExt_mem_Icc p.2.2 ⟨z, hz⟩
            omega
        · rintro ⟨hk1, hkn⟩
          by_cases hk : k ≤ Nat.card I
          · have hmem : k ∈ Set.range p.1.1 := by rw [p.1.2]; exact ⟨hk1, hk⟩
            obtain ⟨⟨z, hz⟩, hzk⟩ := hmem
            exact ⟨z, by
              change (if h : z ∈ I then p.1.1 ⟨z, h⟩ else Nat.card I + p.2.1 ⟨z, h⟩) = k
              simp [hz, hzk]⟩
          · have hmem : k - Nat.card I ∈ Set.range p.2.1 := by
              rw [p.2.2]; exact ⟨by omega, by omega⟩
            obtain ⟨⟨z, hz⟩, hzk⟩ := hmem
            have hz' : z ∉ I := hz
            exact ⟨z, by
              change (if h : z ∈ I then p.1.1 ⟨z, h⟩ else Nat.card I + p.2.1 ⟨z, h⟩) = k
              simp only [hz', dif_neg, not_false_eq_true, hzk]
              omega⟩,
      by
        intro z hz
        change (if h : z ∈ I then p.1.1 ⟨z, h⟩ else Nat.card I + p.2.1 ⟨z, h⟩) ≤ Nat.card I
        simp only [hz, dif_pos]
        exact (linExt_mem_Icc p.1.2 ⟨z, hz⟩).2⟩⟩
  left_inv σ := by
    apply Subtype.ext; apply DFunLike.ext; intro z
    change (if hz : z ∈ I then σ.1 z else Nat.card I + (σ.1 z - Nat.card I)) = σ.1 z
    by_cases hz : z ∈ I
    · simp [hz]
    · simp only [hz, dif_neg, not_false_eq_true]
      have hgt := linExtSplit_gt_of_not_mem σ.2 hz
      omega
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext; apply DFunLike.ext; intro x
      change (if h : x.1 ∈ I then p.1.1 ⟨x.1, h⟩ else _) = p.1.1 x
      simp [x.2]
    · apply Subtype.ext; apply DFunLike.ext; intro y
      have hy : y.1 ∉ I := y.2
      change (if h : y.1 ∈ I then _ else Nat.card I + p.2.1 ⟨y.1, h⟩) - Nat.card I = p.2.1 y
      simp [hy]

private lemma extCount_pos (P : Type*) [Finite P] [PartialOrder P] : 0 < extCount P := by
  suffices ∀ n : ℕ, ∀ (Q : Type _) [Finite Q] [PartialOrder Q], Nat.card Q = n → 0 < extCount Q from
    this (Nat.card P) P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q _ _ hn
    by_cases hne : Nonempty Q
    · obtain ⟨m, hm⟩ := Set.toFinite (Set.univ : Set Q) |>.exists_minimal Set.univ_nonempty
      have hI : IsLowerSet ({m} : Set Q) := by
        intro a b hba ha
        rw [Set.mem_singleton_iff] at ha ⊢
        subst ha
        exact ((hm.2 (Set.mem_univ b) hba).antisymm hba).symm
      have hcard_m : Nat.card ({m} : Set Q) = 1 := by simp
      have hcard_c : Nat.card (({m} : Set Q)ᶜ : Set Q) < n := by
        have hsum := natCard_add_compl ({m} : Set Q)
        omega
      have hpos_c : 0 < extCount (↥(({m} : Set Q)ᶜ : Set Q)) :=
        ih _ hcard_c _ rfl
      have hne_c : (LinExt (↥(({m} : Set Q)ᶜ : Set Q))).Nonempty :=
        Set.nonempty_of_ncard_ne_zero hpos_c.ne'
      obtain ⟨σ₂, hσ₂⟩ := hne_c
      let σ₁ : OrderHom (↥({m} : Set Q)) ℕ := ⟨fun _ => 1, fun _ _ _ => le_rfl⟩
      have hσ₁ : σ₁ ∈ LinExt (↥({m} : Set Q)) := by
        change Set.range (fun _ : ↥({m} : Set Q) => (1 : ℕ)) = Set.Icc 1 (Nat.card ({m} : Set Q))
        rw [hcard_m]
        ext k
        simp only [Set.mem_range, Set.mem_Icc]
        constructor
        · rintro ⟨_, rfl⟩; omega
        · rintro ⟨h1, h2⟩; exact ⟨⟨m, Set.mem_singleton m⟩, by omega⟩
      let σ := (linExtSplitEquiv hI).symm (⟨σ₁, hσ₁⟩, ⟨σ₂, hσ₂⟩)
      have hne_Q : (LinExt Q).Nonempty := ⟨σ.1, σ.2.1⟩
      exact Set.ncard_pos (linExt_finite Q) |>.mpr hne_Q
    · rw [not_nonempty_iff] at hne
      have h0 : Nat.card Q = 0 := Nat.card_eq_zero.mpr (Or.inl hne)
      let σ₀ : OrderHom Q ℕ := ⟨fun x => hne.elim x, fun x => hne.elim x⟩
      have hσ₀ : σ₀ ∈ LinExt Q := by
        change Set.range σ₀ = Set.Icc 1 (Nat.card Q)
        rw [h0]
        ext k
        simp only [Set.mem_range, Set.mem_Icc]
        constructor
        · rintro ⟨x, _⟩; exact hne.elim x
        · intro ⟨h1, h2⟩; omega
      exact (Set.ncard_pos (linExt_finite Q)).mpr ⟨σ₀, hσ₀⟩

private lemma linExt_subsingleton_extCount {P : Type*} [Finite P] [PartialOrder P]
    [Subsingleton P] : extCount P = 1 := by
  have hpos := extCount_pos P
  obtain ⟨σ₀, hσ₀⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  have huniq : LinExt P = {σ₀} := by
    ext σ
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hσ
      apply DFunLike.ext
      intro x
      have h1 : Nat.card P = 1 := by
        have : Unique P := ⟨⟨x⟩, fun y => Subsingleton.elim y x⟩
        exact Nat.card_unique
      have ha := linExt_mem_Icc hσ x
      have hb := linExt_mem_Icc hσ₀ x
      omega
    · rintro rfl; exact hσ₀
  unfold extCount
  rw [huniq, Set.ncard_singleton]

private lemma extCount_linExtSplit {P : Type*} [Finite P] [PartialOrder P]
    {I : Set P} (hI : IsLowerSet I) :
    (LinExtSplit I).ncard = extCount (↥I) * extCount (↥(Iᶜ : Set P)) := by
  unfold extCount
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr (linExtSplitEquiv hI)

private lemma hasBalancedPair_of_ordinal_decomp {P : Type*} [Finite P] [PartialOrder P]
    {I : Set P} (hI : IsLowerSet I) (hord : ∀ a ∈ I, ∀ b ∉ I, a ≤ b) :
    (HasBalancedPair (↥I) ∨ HasBalancedPair (↥(Iᶜ : Set P))) → HasBalancedPair P := by
  have hsplit_eq : LinExtSplit I = LinExt P := by
    ext σ
    simp only [LinExtSplit, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hσ x hx
    by_contra! hgt
    have : Fintype P := Fintype.ofFinite P
    have : Fintype I := Fintype.ofFinite I
    have hcard_lt : (Finset.Icc 1 (Nat.card I)).card < (Finset.univ : Finset ↥I).card + 1 := by
      simp [Nat.card_eq_fintype_card]
    -- At least one element of Iᶜ must map into Icc 1 (Nat.card I)
    have hex : ∃ y ∉ I, σ y ≤ Nat.card I := by
      by_contra hall
      push Not at hall
      let g : ↥I → Finset.Icc 1 (Nat.card I) := fun z =>
        ⟨σ z.1, Finset.mem_Icc.mpr ⟨(linExt_mem_Icc hσ z.1).1, by
          by_contra! hgz
          -- Count elements mapping to <= Nat.card I: none from Iᶜ, so all from I, impossible
          -- Actually even simpler: every k in Icc 1 (Nat.card I) is in range σ, and preimage must be in I!
          exfalso
          have hmap : ∀ k ∈ Finset.Icc 1 (Nat.card I), ∃ z : ↥I, σ z.1 = k := by
            intro k hk
            have hk_icc := Finset.mem_Icc.mp hk
            have hsum := natCard_add_compl I
            have hk' : k ∈ Set.range σ := by rw [hσ]; exact ⟨hk_icc.1, by omega⟩
            obtain ⟨z, hz⟩ := hk'
            by_cases hzI : z ∈ I
            · exact ⟨⟨z, hzI⟩, hz⟩
            · have := hall z hzI
              omega
          let h : Finset.Icc 1 (Nat.card I) → ↥I := fun k => (hmap k.1 k.2).choose
          have hinj : Function.Injective h := by
            intro k₁ k₂ heq
            apply Subtype.ext
            have h1 := (hmap k₁.1 k₁.2).choose_spec
            have h2 := (hmap k₂.1 k₂.2).choose_spec
            change σ (h k₁).1 = k₁.1 at h1
            change σ (h k₂).1 = k₂.1 at h2
            rw [heq] at h1
            exact h1.symm.trans h2
          have hsurj : Function.Surjective h :=
            ((Fintype.bijective_iff_injective_and_card h).mpr ⟨hinj, by
              rw [Fintype.card_coe, Nat.card_Icc, Nat.card_eq_fintype_card]; omega⟩).2
          obtain ⟨k, hk⟩ := hsurj z
          have hspec := (hmap k.1 k.2).choose_spec
          change σ (h k).1 = k.1 at hspec
          rw [hk] at hspec
          have := (Finset.mem_Icc.mp k.2).2
          omega⟩⟩
      have := (Finset.mem_Icc.mp (g ⟨x, hx⟩).2).2
      change σ x ≤ Nat.card I at this
      omega
    obtain ⟨y, hy, hyle⟩ := hex
    have hxy : x < y := lt_of_le_of_ne (hord x hx y hy) (fun heq => hy (heq ▸ hx))
    have hlt := linExt_strictMono hσ hxy
    omega
  have hext : extCount P = extCount (↥I) * extCount (↥(Iᶜ : Set P)) := by
    rw [← extCount_linExtSplit hI, hsplit_eq]; rfl
  rintro (⟨⟨x, hx⟩, ⟨y, hy⟩, h1, h2⟩ | ⟨⟨x, hx⟩, ⟨y, hy⟩, h1, h2⟩)
  · have hp : pairCount x y = pairCount (⟨x, hx⟩ : ↥I) ⟨y, hy⟩ * extCount (↥(Iᶜ : Set P)) := by
      unfold pairCount extCount
      rw [← hsplit_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
        ← Nat.card_prod]
      refine Nat.card_congr ?_
      exact {
        toFun := fun ⟨σ, hσ, hlt⟩ =>
          let p := linExtSplitEquiv hI ⟨σ, hσ⟩
          (⟨p.1.1, p.1.2, hlt⟩, p.2)
        invFun := fun ⟨⟨σ₁, hσ₁, hlt⟩, σ₂⟩ =>
          let σ := (linExtSplitEquiv hI).symm (⟨σ₁, hσ₁⟩, σ₂)
          ⟨σ.1, σ.2, by
            change (if h : x ∈ I then σ₁ ⟨x, h⟩ else _) < (if h : y ∈ I then σ₁ ⟨y, h⟩ else _)
            simpa [hx, hy] using hlt⟩
        left_inv := fun ⟨σ, hσ, _⟩ => by
          apply Subtype.ext
          change ((linExtSplitEquiv hI).symm (linExtSplitEquiv hI ⟨σ, hσ⟩)).1 = σ
          exact congrArg Subtype.val ((linExtSplitEquiv hI).symm_apply_apply ⟨σ, hσ⟩)
        right_inv := fun ⟨⟨σ₁, hσ₁, _⟩, σ₂⟩ => by
          have h := (linExtSplitEquiv hI).apply_symm_apply (⟨σ₁, hσ₁⟩, σ₂)
          apply Prod.ext
          · apply Subtype.ext
            change ((linExtSplitEquiv hI ((linExtSplitEquiv hI).symm (⟨σ₁, hσ₁⟩, σ₂))).1).1 = σ₁
            exact congrArg (fun q => q.1.1) h
          · change (linExtSplitEquiv hI ((linExtSplitEquiv hI).symm (⟨σ₁, hσ₁⟩, σ₂))).2 = σ₂
            exact congrArg Prod.snd h
      }
    refine ⟨x, y, ?_, ?_⟩
    · rw [hext, hp]; nlinarith
    · rw [hext, hp]; nlinarith
  · have hp : pairCount x y = extCount (↥I) * pairCount (⟨x, hx⟩ : ↥(Iᶜ : Set P)) ⟨y, hy⟩ := by
      unfold pairCount extCount
      rw [← hsplit_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
        ← Nat.card_prod]
      refine Nat.card_congr ?_
      exact {
        toFun := fun ⟨σ, hσ, hlt⟩ =>
          let p := linExtSplitEquiv hI ⟨σ, hσ⟩
          (p.1, ⟨p.2.1, p.2.2, by
            have hgx := linExtSplit_gt_of_not_mem hσ hx
            have hgy := linExtSplit_gt_of_not_mem hσ hy
            change σ x - Nat.card I < σ y - Nat.card I
            omega⟩)
        invFun := fun ⟨σ₁, ⟨σ₂, hσ₂, hlt⟩⟩ =>
          let σ := (linExtSplitEquiv hI).symm (σ₁, ⟨σ₂, hσ₂⟩)
          ⟨σ.1, σ.2, by
            have hx' : x ∉ I := hx
            have hy' : y ∉ I := hy
            change (if h : x ∈ I then _ else Nat.card I + σ₂ ⟨x, h⟩) <
              (if h : y ∈ I then _ else Nat.card I + σ₂ ⟨y, h⟩)
            simp only [hx', hy', dif_neg, not_false_eq_true]
            omega⟩
        left_inv := fun ⟨σ, hσ, _⟩ => by
          apply Subtype.ext
          change ((linExtSplitEquiv hI).symm (linExtSplitEquiv hI ⟨σ, hσ⟩)).1 = σ
          exact congrArg Subtype.val ((linExtSplitEquiv hI).symm_apply_apply ⟨σ, hσ⟩)
        right_inv := fun ⟨σ₁, ⟨σ₂, hσ₂, _⟩⟩ => by
          have h := (linExtSplitEquiv hI).apply_symm_apply (σ₁, ⟨σ₂, hσ₂⟩)
          apply Prod.ext
          · change (linExtSplitEquiv hI ((linExtSplitEquiv hI).symm (σ₁, ⟨σ₂, hσ₂⟩))).1 = σ₁
            exact congrArg Prod.fst h
          · apply Subtype.ext
            change ((linExtSplitEquiv hI ((linExtSplitEquiv hI).symm (σ₁, ⟨σ₂, hσ₂⟩))).2).1 = σ₂
            exact congrArg (fun q => q.2.1) h
      }
    refine ⟨x, y, ?_, ?_⟩
    · rw [hext, hp]; nlinarith
    · rw [hext, hp]; nlinarith

private lemma thin_subtype {P : Type*} [Finite P] [PartialOrder P] {k : ℕ}
    (hthin : ∀ x : P, Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ k) (S : Set P) (x : ↥S) :
    Set.ncard {y : ↥S | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ k := by
  let f : ↥{y : ↥S | ¬ x ≤ y ∧ ¬ y ≤ x} → ↥{y : P | ¬ x.1 ≤ y ∧ ¬ y ≤ x.1} :=
    fun y => ⟨y.1.1, y.2⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun z : ↥{y : P | ¬ x.1 ≤ y ∧ ¬ y ≤ x.1} => z.1) hab
  have hle : Set.ncard {y : ↥S | ¬ x ≤ y ∧ ¬ y ≤ x} ≤
      Set.ncard {y : P | ¬ x.1 ≤ y ∧ ¬ y ≤ x.1} := by
    have : Fintype ↥{y : ↥S | ¬ x ≤ y ∧ ¬ y ≤ x} := Fintype.ofFinite _
    have : Fintype ↥{y : P | ¬ x.1 ≤ y ∧ ¬ y ≤ x.1} := Fintype.ofFinite _
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hinj
  exact hle.trans (hthin x.1)

private lemma reduce_to_indecomposable {k : ℕ}
    (hind : ∀ (P : Type) [Finite P] [PartialOrder P],
      (¬ Std.Total (α := P) (· ≤ ·)) →
      (∀ x : P, Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ k) →
      (∀ I : Set P, I.Nonempty → I ≠ Set.univ → IsLowerSet I → ∃ a ∈ I, ∃ b ∉ I, ¬ a ≤ b) →
      HasBalancedPair P) :
    ∀ (P : Type) [Finite P] [PartialOrder P],
      (¬ Std.Total (α := P) (· ≤ ·)) →
      (∀ x : P, Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ k) →
      HasBalancedPair P := by
  suffices ∀ n : ℕ, ∀ (P : Type) [Finite P] [PartialOrder P],
      Nat.card P = n →
      (¬ Std.Total (α := P) (· ≤ ·)) →
      (∀ x : P, Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ k) →
      HasBalancedPair P from
    fun P _ _ hnt hthin => this (Nat.card P) P rfl hnt hthin
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P _ _ hn hnt hthin
    by_cases hdec : ∀ I : Set P, I.Nonempty → I ≠ Set.univ → IsLowerSet I →
        ∃ a ∈ I, ∃ b ∉ I, ¬ a ≤ b
    · exact hind P hnt hthin hdec
    · push Not at hdec
      obtain ⟨I, hIne, hInu, hIlow, hord⟩ := hdec
      have hIcne : (Iᶜ : Set P).Nonempty := Set.nonempty_compl.mpr hInu
      have hposI : 0 < Nat.card I := by
        have : Nonempty ↥I := hIne.to_subtype
        exact Nat.card_pos
      have hposIc : 0 < Nat.card (Iᶜ : Set P) := by
        have : Nonempty ↥(Iᶜ : Set P) := hIcne.to_subtype
        exact Nat.card_pos
      have hsum := natCard_add_compl I
      have hltI : Nat.card I < n := by omega
      have hltIc : Nat.card (Iᶜ : Set P) < n := by omega
      have hor : ¬ Std.Total (α := ↥I) (· ≤ ·) ∨ ¬ Std.Total (α := ↥(Iᶜ : Set P)) (· ≤ ·) := by
        by_contra hboth
        push Not at hboth
        apply hnt
        refine ⟨fun a b => ?_⟩
        by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
        · exact hboth.1.total ⟨a, ha⟩ ⟨b, hb⟩
        · exact Or.inl (hord a ha b hb)
        · exact Or.inr (hord b hb a ha)
        · exact hboth.2.total ⟨a, ha⟩ ⟨b, hb⟩
      apply hasBalancedPair_of_ordinal_decomp hIlow hord
      rcases hor with hntI | hntIc
      · exact Or.inl (ih _ hltI (↥I) rfl hntI (thin_subtype hthin I))
      · exact Or.inr (ih _ hltIc (↥(Iᶜ : Set P)) rfl hntIc (thin_subtype hthin Iᶜ))

/- ### Part 3: Canonical strict total order under no balanced pair -/

private lemma canonical_total_order {P : Type*} [Finite P] [PartialOrder P]
    (hno : ¬ HasBalancedPair P) :
    (∀ x y : P, x ≠ y → 2 * extCount P < 3 * pairCount x y ∨ 2 * extCount P < 3 * pairCount y x) ∧
    (∀ x y z : P, 2 * extCount P < 3 * pairCount x y → 2 * extCount P < 3 * pairCount y z →
      2 * extCount P < 3 * pairCount x z) ∧
    (∀ x y : P, x < y → 2 * extCount P < 3 * pairCount x y) := by
  have hnb : ∀ x y : P, 3 * pairCount x y < extCount P ∨ 2 * extCount P < 3 * pairCount x y := by
    intro x y
    by_contra h
    push Not at h
    exact hno ⟨x, y, h.1, h.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have hsum := pairCount_add_pairCount hxy
    rcases hnb x y with h | h
    · right; omega
    · left; omega
  · intro x y z hxy hyz
    have hfin := linExt_finite P
    let A := {σ ∈ LinExt P | σ x < σ y}
    let B := {σ ∈ LinExt P | σ y < σ z}
    let C := {σ ∈ LinExt P | σ x < σ z}
    have hsub : A ∩ B ⊆ C := fun σ ⟨h1, h2⟩ => ⟨h1.1, lt_trans h1.2 h2.2⟩
    have hA : A.Finite := hfin.subset (fun _ h => h.1)
    have hB : B.Finite := hfin.subset (fun _ h => h.1)
    have hC : C.Finite := hfin.subset (fun _ h => h.1)
    have hu : (A ∪ B).ncard ≤ extCount P :=
      Set.ncard_le_ncard (fun _ h => h.elim (fun h1 => h1.1) (fun h2 => h2.1)) hfin
    have hie := Set.ncard_union_add_ncard_inter A B hA hB
    have hle : (A ∩ B).ncard ≤ pairCount x z := Set.ncard_le_ncard hsub hC
    have h3 : extCount P < 3 * pairCount x z := by
      have : A.ncard = pairCount x y := rfl
      have : B.ncard = pairCount y z := rfl
      omega
    rcases hnb x z with h | h
    · omega
    · exact h
  · intro x y hxy
    rw [pairCount_eq_extCount_of_lt hxy]
    have := extCount_pos P
    omega

private lemma exists_canonical_min {P : Type*} [Finite P] [PartialOrder P] [Nonempty P]
    (hno : ¬ HasBalancedPair P) :
    ∃ x₁ : P, (∀ y : P, ¬ y < x₁) ∧
      ∀ y : P, y ≠ x₁ → 2 * extCount P < 3 * pairCount x₁ y := by
  obtain ⟨htot, htrans, hlt⟩ := canonical_total_order hno
  let R : P → P → Prop := fun a b => 2 * extCount P < 3 * pairCount a b
  have hirr : ∀ a : P, ¬ R a a := by
    intro a h
    have h0 : pairCount a a = 0 := by
      unfold pairCount
      have : {σ ∈ LinExt P | σ a < σ a} = ∅ := by ext σ; simp
      rw [this, Set.ncard_empty]
    omega
  have hfin : (Set.univ : Set P).Finite := Set.toFinite _
  -- Strong induction on cardinality of subsets to find R-minimum
  suffices hmin_fin : ∀ S : Finset P, S.Nonempty → ∃ m ∈ S, ∀ y ∈ S, y ≠ m → R m y by
    have : Fintype P := Fintype.ofFinite P
    obtain ⟨x₁, _, hx₁⟩ := hmin_fin Finset.univ Finset.univ_nonempty
    refine ⟨x₁, ?_, fun y hy => hx₁ y (Finset.mem_univ y) hy⟩
    intro y hyx
    have h1 := hlt y x₁ hyx
    have h2 := hx₁ y (Finset.mem_univ y) hyx.ne
    exact hirr x₁ (htrans x₁ y x₁ h2 h1)
  intro S
  induction S using Finset.induction with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | @insert a s has ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs
      have ham : a ≠ m := fun h => has (h ▸ hm)
      rcases htot a m ham with h | h
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy hya => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact (hya rfl).elim
        · by_cases hym : y = m
          · exact hym ▸ h
          · exact htrans a m y h (hmin y hys hym)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy hym => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact h
        · exact hmin y hys hym
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun y hy hya => (hya (Finset.mem_singleton.mp hy)).elim⟩

/- ### Part 4: First-element partition, insertion bound, and minimal-element ideal decomposition -/

private lemma min_first_extCount {P : Type*} [Finite P] [PartialOrder P]
    {m : P} (hm : ∀ y : P, ¬ y < m) :
    {σ ∈ LinExt P | σ m = 1}.ncard = extCount (↥(({m} : Set P)ᶜ : Set P)) := by
  have hI : IsLowerSet ({m} : Set P) := by
    intro a b hba ha
    rw [Set.mem_singleton_iff] at ha ⊢
    subst ha
    exact eq_of_le_of_not_lt hba (hm b)
  have heq : {σ ∈ LinExt P | σ m = 1} = LinExtSplit ({m} : Set P) := by
    ext σ
    simp only [LinExtSplit, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.card_unique]
    constructor
    · rintro ⟨hσ, h1⟩; exact ⟨hσ, fun x hx => hx ▸ h1.le⟩
    · rintro ⟨hσ, hle⟩
      have hge := (linExt_mem_Icc hσ m).1
      have hle' := hle m rfl
      exact ⟨hσ, by omega⟩
  rw [heq, extCount_linExtSplit hI, linExt_subsingleton_extCount, one_mul]

private lemma sum_min_extCount_le {P : Type*} [Finite P] [PartialOrder P]
    (S : Finset P) (hS : ∀ m ∈ S, ∀ y : P, ¬ y < m) :
    ∑ m ∈ S, extCount (↥(({m} : Set P)ᶜ : Set P)) ≤ extCount P := by
  have hfin := linExt_finite P
  have hdisj : Set.PairwiseDisjoint (S : Set P) (fun m => {σ ∈ LinExt P | σ m = 1}) := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro σ h1 h2
    exact hne (linExt_injective h1.1 (h1.2.trans h2.2.symm))
  have hfin_each : ∀ m ∈ S, ({σ ∈ LinExt P | σ m = 1}).Finite := fun m _ =>
    hfin.subset (fun _ h => h.1)
  have hbi : (⋃ m ∈ S, {σ ∈ LinExt P | σ m = 1}).ncard =
      ∑ m ∈ S, ({σ ∈ LinExt P | σ m = 1}).ncard := by
    induction S using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      have hU : (⋃ m ∈ insert a s, {σ ∈ LinExt P | σ m = 1}) =
          {σ ∈ LinExt P | σ a = 1} ∪ ⋃ m ∈ s, {σ ∈ LinExt P | σ m = 1} := by
        ext σ; simp
      have hdisj_a : Disjoint {σ ∈ LinExt P | σ a = 1} (⋃ m ∈ s, {σ ∈ LinExt P | σ m = 1}) := by
        rw [Set.disjoint_iUnion_right]
        intro m
        rw [Set.disjoint_iUnion_right]
        intro hm
        exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hm)
          (fun h => has (h ▸ hm))
      rw [hU, Set.ncard_union_eq hdisj_a (hfin_each a (Finset.mem_insert_self a s))
        (s.finite_toSet.biUnion (fun m hm => hfin_each m (Finset.mem_insert_of_mem hm)))]
      rw [ih (fun m hm => hS m (Finset.mem_insert_of_mem hm))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun m hm => hfin_each m (Finset.mem_insert_of_mem hm))]
  have hsub : (⋃ m ∈ S, {σ ∈ LinExt P | σ m = 1}) ⊆ LinExt P := by
    intro σ hσ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hσ
    obtain ⟨_, _, h, _⟩ := hσ
    exact h
  have hle := Set.ncard_le_ncard hsub hfin
  rw [hbi] at hle
  calc ∑ m ∈ S, extCount (↥(({m} : Set P)ᶜ : Set P))
      = ∑ m ∈ S, ({σ ∈ LinExt P | σ m = 1}).ncard :=
        Finset.sum_congr rfl (fun m hm => (min_first_extCount (hS m hm)).symm)
    _ ≤ extCount P := hle

private lemma min_first_pairCount_le {P : Type*} [Finite P] [PartialOrder P]
    {m u v : P} (hm : ∀ y : P, ¬ y < m) (hmu : u ≠ m) (hmv : v ≠ m) :
    pairCount (⟨u, hmu⟩ : ↥(({m} : Set P)ᶜ : Set P)) ⟨v, hmv⟩ ≤ pairCount u v := by
  have hI : IsLowerSet ({m} : Set P) := by
    intro a b hba ha
    rw [Set.mem_singleton_iff] at ha ⊢
    subst ha
    exact eq_of_le_of_not_lt hba (hm b)
  have hfin := linExt_finite P
  have hsub : {σ ∈ LinExtSplit ({m} : Set P) | σ u < σ v} ⊆ {σ ∈ LinExt P | σ u < σ v} :=
    fun _ ⟨h1, h2⟩ => ⟨h1.1, h2⟩
  have hle : {σ ∈ LinExtSplit ({m} : Set P) | σ u < σ v}.ncard ≤ pairCount u v :=
    Set.ncard_le_ncard hsub (hfin.subset (fun _ h => h.1))
  have heq : {σ ∈ LinExtSplit ({m} : Set P) | σ u < σ v}.ncard =
      extCount (↥({m} : Set P)) * pairCount (⟨u, hmu⟩ : ↥(({m} : Set P)ᶜ : Set P)) ⟨v, hmv⟩ := by
    unfold pairCount extCount
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
    refine Nat.card_congr ?_
    exact {
      toFun := fun ⟨σ, hσ, hlt⟩ =>
        let p := linExtSplitEquiv hI ⟨σ, hσ⟩
        (p.1, ⟨p.2.1, p.2.2, by
          have hgu := linExtSplit_gt_of_not_mem hσ hmu
          have hgv := linExtSplit_gt_of_not_mem hσ hmv
          change σ u - Nat.card ({m} : Set P) < σ v - Nat.card ({m} : Set P)
          omega⟩)
      invFun := fun ⟨σ₁, ⟨σ₂, hσ₂, hlt⟩⟩ =>
        let σ := (linExtSplitEquiv hI).symm (σ₁, ⟨σ₂, hσ₂⟩)
        ⟨σ.1, σ.2, by
          have hu' : u ∉ ({m} : Set P) := hmu
          have hv' : v ∉ ({m} : Set P) := hmv
          change (if h : u ∈ ({m} : Set P) then _ else Nat.card ({m} : Set P) + σ₂ ⟨u, h⟩) <
            (if h : v ∈ ({m} : Set P) then _ else Nat.card ({m} : Set P) + σ₂ ⟨v, h⟩)
          simp only [hu', hv', dif_neg, not_false_eq_true]
          omega⟩
      left_inv := fun ⟨σ, hσ, _⟩ => by
        apply Subtype.ext
        change ((linExtSplitEquiv hI).symm (linExtSplitEquiv hI ⟨σ, hσ⟩)).1 = σ
        exact congrArg Subtype.val ((linExtSplitEquiv hI).symm_apply_apply ⟨σ, hσ⟩)
      right_inv := fun ⟨σ₁, ⟨σ₂, hσ₂, _⟩⟩ => by
        have h := (linExtSplitEquiv hI).apply_symm_apply (σ₁, ⟨σ₂, hσ₂⟩)
        apply Prod.ext
        · change (linExtSplitEquiv hI ((linExtSplitEquiv hI).symm (σ₁, ⟨σ₂, hσ₂⟩))).1 = σ₁
          exact congrArg Prod.fst h
        · apply Subtype.ext
          change ((linExtSplitEquiv hI ((linExtSplitEquiv hI).symm (σ₁, ⟨σ₂, hσ₂⟩))).2).1 = σ₂
          exact congrArg (fun q => q.2.1) h
    }
  rw [linExt_subsingleton_extCount, one_mul] at heq
  omega

private lemma min_pairCount_ge_compl {P : Type*} [Finite P] [PartialOrder P]
    {m u : P} (hm : ∀ y : P, ¬ y < m) (hmu : u ≠ m) :
    extCount (↥(({m} : Set P)ᶜ : Set P)) ≤ pairCount m u := by
  rw [← min_first_extCount hm]
  refine Set.ncard_le_ncard ?_ ((linExt_finite P).subset (fun _ h => h.1))
  intro σ ⟨hσ, h1⟩
  refine ⟨hσ, ?_⟩
  have hu1 := (linExt_mem_Icc hσ u).1
  have hne : σ u ≠ 1 := fun hu => hmu (linExt_injective hσ (hu.trans h1.symm))
  omega

private noncomputable def insertPredTag {Q : Type*} [Finite Q] [PartialOrder Q]
    {v : Q} (hv : ∀ y : Q, ¬ y < v) (σ : LinExt Q) :
    Option (↥{y : Q | ¬ v ≤ y ∧ ¬ y ≤ v}) :=
  if h1 : σ.1 v = 1 then none
  else
    have hmem : σ.1 v - 1 ∈ Set.range σ.1 := by
      rw [σ.2]; have hb := linExt_mem_Icc σ.2 v; exact ⟨by omega, by omega⟩
    let w := hmem.choose
    have hw : σ.1 w = σ.1 v - 1 := hmem.choose_spec
    have hwIv : w ∈ {y : Q | ¬ v ≤ y ∧ ¬ y ≤ v} := by
      have hb := linExt_mem_Icc σ.2 v
      have hlt : σ.1 w < σ.1 v := by omega
      refine ⟨fun hvw => not_lt_of_ge (σ.1.monotone hvw) hlt, fun hwv => ?_⟩
      exact hv w (lt_of_le_of_ne hwv (fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt))
    some ⟨w, hwIv⟩

private lemma extCount_le_insert_min {Q : Type*} [Finite Q] [PartialOrder Q]
    {v : Q} (hv : ∀ y : Q, ¬ y < v) :
    extCount Q ≤ (1 + Set.ncard {y : Q | ¬ v ≤ y ∧ ¬ y ≤ v}) *
      extCount (↥(({v} : Set Q)ᶜ : Set Q)) := by
  let Iv : Set Q := {y : Q | ¬ v ≤ y ∧ ¬ y ≤ v}
  let res : LinExt Q → LinExt (↥(({v} : Set Q)ᶜ : Set Q)) := fun σ =>
    ⟨⟨fun w => if σ.1 w.1 < σ.1 v then σ.1 w.1 else σ.1 w.1 - 1, by
        intro a b hab
        have hle := σ.1.monotone hab
        by_cases ha : σ.1 a.1 < σ.1 v <;> by_cases hb : σ.1 b.1 < σ.1 v
        · simp [ha, hb, hle]
        · simp only [ha, hb, ite_true, ite_false]
          have hne : σ.1 b.1 ≠ σ.1 v := fun heq => b.2 (linExt_injective σ.2 heq)
          omega
        · omega
        · simp only [ha, hb, ite_false]; omega⟩, by
      have hsum := natCard_add_compl ({v} : Set Q)
      have hcard1 : Nat.card ({v} : Set Q) = 1 := by simp
      have hbv := linExt_mem_Icc σ.2 v
      ext k
      simp only [Set.mem_range, Set.mem_Icc]
      constructor
      · rintro ⟨w, rfl⟩
        have hb := linExt_mem_Icc σ.2 w.1
        have hne : σ.1 w.1 ≠ σ.1 v := fun heq => w.2 (linExt_injective σ.2 heq)
        change 1 ≤ (if σ.1 w.1 < σ.1 v then σ.1 w.1 else σ.1 w.1 - 1) ∧
          (if σ.1 w.1 < σ.1 v then σ.1 w.1 else σ.1 w.1 - 1) ≤ Nat.card (({v} : Set Q)ᶜ : Set Q)
        split_ifs <;> omega
      · rintro ⟨hk1, hkn⟩
        change k ≤ Nat.card (({v} : Set Q)ᶜ : Set Q) at hkn
        by_cases hlt : k < σ.1 v
        · have hmem : k ∈ Set.range σ.1 := by rw [σ.2]; exact ⟨hk1, by omega⟩
          obtain ⟨w, hw⟩ := hmem
          have hwv : w ≠ v := fun heq => by subst heq; omega
          exact ⟨⟨w, hwv⟩, by
            change (if σ.1 w < σ.1 v then σ.1 w else σ.1 w - 1) = k
            simp [hw, hlt]⟩
        · have hmem : k + 1 ∈ Set.range σ.1 := by rw [σ.2]; exact ⟨by omega, by omega⟩
          obtain ⟨w, hw⟩ := hmem
          have hwv : w ≠ v := fun heq => by subst heq; omega
          have hnotlt : ¬ σ.1 w < σ.1 v := by omega
          exact ⟨⟨w, hwv⟩, by
            change (if σ.1 w < σ.1 v then σ.1 w else σ.1 w - 1) = k
            rw [if_neg hnotlt, hw]
            omega⟩⟩
  let enc : LinExt Q → Option (↥Iv) × LinExt (↥(({v} : Set Q)ᶜ : Set Q)) :=
    fun σ => (insertPredTag hv σ, res σ)
  have henc_inj : Function.Injective enc := by
    intro σ₁ σ₂ heq
    have htag : insertPredTag hv σ₁ = insertPredTag hv σ₂ := congrArg Prod.fst heq
    have hres : res σ₁ = res σ₂ := congrArg Prod.snd heq
    have hv_eq : σ₁.1 v = σ₂.1 v := by
      by_cases h1 : σ₁.1 v = 1 <;> by_cases h2 : σ₂.1 v = 1
      · omega
      · exfalso
        have ht1 : insertPredTag hv σ₁ = none := dif_pos h1
        have ht2 : ∃ a, insertPredTag hv σ₂ = some a := ⟨_, dif_neg h2⟩
        obtain ⟨a, ha⟩ := ht2
        rw [ht1, ha] at htag; cases htag
      · exfalso
        have ht1 : ∃ a, insertPredTag hv σ₁ = some a := ⟨_, dif_neg h1⟩
        have ht2 : insertPredTag hv σ₂ = none := dif_pos h2
        obtain ⟨a, ha⟩ := ht1
        rw [ha, ht2] at htag; cases htag
      · have hmem1 : σ₁.1 v - 1 ∈ Set.range σ₁.1 := by
          rw [σ₁.2]; have hb := linExt_mem_Icc σ₁.2 v; exact ⟨by omega, by omega⟩
        have hmem2 : σ₂.1 v - 1 ∈ Set.range σ₂.1 := by
          rw [σ₂.2]; have hb := linExt_mem_Icc σ₂.2 v; exact ⟨by omega, by omega⟩
        have ht1 : insertPredTag hv σ₁ = some ⟨hmem1.choose, _⟩ := dif_neg h1
        have ht2 : insertPredTag hv σ₂ = some ⟨hmem2.choose, _⟩ := dif_neg h2
        rw [ht1, ht2] at htag
        have hw_eq : hmem1.choose = hmem2.choose :=
          congrArg Subtype.val (Option.some.inj htag)
        let w := hmem1.choose
        have hw1 : σ₁.1 w = σ₁.1 v - 1 := hmem1.choose_spec
        have hw2 : σ₂.1 w = σ₂.1 v - 1 := by
          have hspec2 := hmem2.choose_spec
          rw [← hw_eq] at hspec2
          exact hspec2
        have hwv : w ≠ v := fun h => by
          have hb1 := (linExt_mem_Icc σ₁.2 v).1
          rw [h] at hw1; omega
        have hresw := congrArg (fun τ : LinExt (↥(({v} : Set Q)ᶜ : Set Q)) => τ.1 ⟨w, hwv⟩) hres
        change (if σ₁.1 w < σ₁.1 v then σ₁.1 w else σ₁.1 w - 1) =
          (if σ₂.1 w < σ₂.1 v then σ₂.1 w else σ₂.1 w - 1) at hresw
        have hlt1 : σ₁.1 w < σ₁.1 v := by have := (linExt_mem_Icc σ₁.2 v).1; omega
        have hlt2 : σ₂.1 w < σ₂.1 v := by have := (linExt_mem_Icc σ₂.2 v).1; omega
        simp only [hlt1, hlt2, ite_true] at hresw
        have hb1 := (linExt_mem_Icc σ₁.2 v).1
        have hb2 := (linExt_mem_Icc σ₂.2 v).1
        omega
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    by_cases hxv : x = v
    · exact hxv ▸ hv_eq
    · have hresx := congrArg (fun τ : LinExt (↥(({v} : Set Q)ᶜ : Set Q)) => τ.1 ⟨x, hxv⟩) hres
      change (if σ₁.1 x < σ₁.1 v then σ₁.1 x else σ₁.1 x - 1) =
        (if σ₂.1 x < σ₂.1 v then σ₂.1 x else σ₂.1 x - 1) at hresx
      have hne1 : σ₁.1 x ≠ σ₁.1 v := fun h => hxv (linExt_injective σ₁.2 h)
      have hne2 : σ₂.1 x ≠ σ₂.1 v := fun h => hxv (linExt_injective σ₂.2 h)
      by_cases h1 : σ₁.1 x < σ₁.1 v <;> by_cases h2 : σ₂.1 x < σ₂.1 v
      · simp only [h1, h2, ite_true] at hresx; exact hresx
      · simp only [h1, h2, ite_true, ite_false] at hresx; omega
      · simp only [h1, h2, ite_true, ite_false] at hresx; omega
      · simp only [h1, h2, ite_false] at hresx; omega
  have : Fintype (LinExt Q) := (linExt_finite Q).fintype
  have : Fintype (LinExt (↥(({v} : Set Q)ᶜ : Set Q))) := (linExt_finite _).fintype
  have : Fintype (↥Iv) := Fintype.ofFinite _
  have hle : Nat.card (LinExt Q) ≤
      Nat.card (Option (↥Iv) × LinExt (↥(({v} : Set Q)ᶜ : Set Q))) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective enc henc_inj
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle
  have hopt : Nat.card (Option (↥Iv)) = 1 + Iv.ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, add_comm]
  rw [hopt] at hle
  simpa [extCount] using hle

/- ### Part 5: Exact minimal-element ideal decomposition -/

private def IdealOf {P : Type*} [PartialOrder P] (I : Set P) : Type _ :=
  {K : Set P // K ⊆ I ∧ IsLowerSet K}

private instance instFiniteIdealOf {P : Type*} [Finite P] [PartialOrder P] (I : Set P) :
    Finite (IdealOf I) := Subtype.finite

private lemma incomp_isLowerSet_of_min {P : Type*} [PartialOrder P]
    {y : P} (hy : ∀ z : P, ¬ z < y) :
    IsLowerSet {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} := by
  intro a b hba ⟨hay, hya⟩
  refine ⟨fun hby => ?_, fun hyb => hya (hyb.trans hba)⟩
  have heq : b = y := eq_of_le_of_not_lt hby (hy b)
  exact hya (heq ▸ hba)

private lemma sigma_ext_ideal {P : Type*} [PartialOrder P] {I : Set P}
    {K₁ K₂ : IdealOf I} (hK : K₁.1 = K₂.1)
    {y : P} {a : LinExt (↥K₁.1) × LinExt (↥((K₁.1 ∪ {y})ᶜ : Set P))}
    {b : LinExt (↥K₂.1) × LinExt (↥((K₂.1 ∪ {y})ᶜ : Set P))}
    (h1 : ∀ x (hx₁ : x ∈ K₁.1) (hx₂ : x ∈ K₂.1), a.1.1 ⟨x, hx₁⟩ = b.1.1 ⟨x, hx₂⟩)
    (h2 : ∀ z (hz₁ : z ∉ K₁.1 ∪ {y}) (hz₂ : z ∉ K₂.1 ∪ {y}), a.2.1 ⟨z, hz₁⟩ = b.2.1 ⟨z, hz₂⟩) :
    (⟨K₁, a⟩ : Σ K : IdealOf I, LinExt (↥K.1) × LinExt (↥((K.1 ∪ {y})ᶜ : Set P))) =
      ⟨K₂, b⟩ := by
  have hK' : K₁ = K₂ := Subtype.ext hK
  subst hK'
  congr 1
  apply Prod.ext
  · apply Subtype.ext; apply DFunLike.ext; intro x; exact h1 x.1 x.2 x.2
  · apply Subtype.ext; apply DFunLike.ext; intro z; exact h2 z.1 z.2 z.2

private lemma nat_card_Icc_one (n : ℕ) : Nat.card (Set.Icc 1 n) = n := by
  have e : ↥(Set.Icc 1 n) ≃ Fin n := {
    toFun := fun ⟨k, hk1, hkn⟩ => ⟨k - 1, by omega⟩
    invFun := fun ⟨i, hi⟩ => ⟨i + 1, by omega, by omega⟩
    left_inv := fun ⟨k, hk1, _⟩ => Subtype.ext (by dsimp only; omega)
    right_inv := fun ⟨i, _⟩ => Fin.ext (by dsimp only; omega)
  }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma card_lt_union_self {P : Type*} [Finite P] [PartialOrder P]
    {σ : OrderHom P ℕ} (hσ : σ ∈ LinExt P) (y : P) :
    Nat.card ({u : P | σ u < σ y} ∪ {y} : Set P) = σ y := by
  have hset : ({u : P | σ u < σ y} ∪ {y} : Set P) = {u : P | σ u ≤ σ y} := by
    ext u
    simp only [Set.mem_union, Set.mem_singleton_iff]
    change (σ u < σ y ∨ u = y) ↔ σ u ≤ σ y
    constructor
    · rintro (h | rfl); exact h.le; exact le_rfl
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (linExt_injective hσ heq)
  rw [hset]
  have e : ↥{u : P | σ u ≤ σ y} ≃ ↥(Set.Icc 1 (σ y)) := {
    toFun := fun u => ⟨σ u.1, (linExt_mem_Icc hσ u.1).1, u.2⟩
    invFun := fun k =>
      have hmem : k.1 ∈ Set.range σ := by
        rw [hσ]; have hb := linExt_mem_Icc hσ y; exact ⟨k.2.1, k.2.2.trans hb.2⟩
      ⟨hmem.choose, hmem.choose_spec.le.trans k.2.2⟩
    left_inv := fun u => by
      apply Subtype.ext
      have hmem : σ u.1 ∈ Set.range σ := Set.mem_range_self u.1
      exact linExt_injective hσ hmem.choose_spec
    right_inv := fun k => by
      apply Subtype.ext
      have hmem : k.1 ∈ Set.range σ := by
        rw [hσ]; have hb := linExt_mem_Icc hσ y; exact ⟨k.2.1, k.2.2.trans hb.2⟩
      exact hmem.choose_spec
  }
  rw [Nat.card_congr e, nat_card_Icc_one]

private noncomputable def minIdealDecompToFun {P : Type*} [Finite P] [PartialOrder P]
    {y : P} (hy : ∀ z : P, ¬ z < y) (σ : LinExt P) :
    Σ K : IdealOf {u : P | ¬ u ≤ y ∧ ¬ y ≤ u},
      LinExt (↥K.1) × LinExt (↥((K.1 ∪ {y})ᶜ : Set P)) :=
  let K : Set P := {u : P | σ.1 u < σ.1 y}
  have hKsub : K ⊆ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} := by
    intro u hu
    have hlt : σ.1 u < σ.1 y := hu
    refine ⟨fun huy => ?_, fun hyu => not_lt_of_ge (σ.1.monotone hyu) hlt⟩
    have heq : u = y := eq_of_le_of_not_lt huy (hy u)
    rw [heq] at hlt; exact lt_irrefl _ hlt
  have hKlow : IsLowerSet K := fun a b hba ha => lt_of_le_of_lt (σ.1.monotone hba) ha
  have hyK : y ∉ K := fun h => lt_irrefl (σ.1 y) h
  have hKylow : IsLowerSet (K ∪ {y}) := by
    intro a b hba ha
    rcases ha with haK | rfl
    · exact Or.inl (hKlow hba haK)
    · exact Or.inr (eq_of_le_of_not_lt hba (hy b))
  have hcardKy : Nat.card (K ∪ {y} : Set P) = σ.1 y := card_lt_union_self σ.2 y
  have hcardK : Nat.card K = σ.1 y - 1 := by
    have hnc := Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hyK)
      (Set.toFinite K) (Set.finite_singleton y)
    rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcardKy] at hnc
    omega
  have hσ_splitK : σ.1 ∈ LinExtSplit K := ⟨σ.2, fun u hu => by
    have : σ.1 u < σ.1 y := hu; omega⟩
  have hσ_splitKy : σ.1 ∈ LinExtSplit (K ∪ {y}) := ⟨σ.2, fun u hu => by
    rw [hcardKy]; rcases hu with huK | rfl; exact huK.le; exact le_rfl⟩
  ⟨⟨K, hKsub, hKlow⟩, (linExtSplitEquiv hKlow ⟨σ.1, hσ_splitK⟩).1,
    (linExtSplitEquiv hKylow ⟨σ.1, hσ_splitKy⟩).2⟩

private noncomputable def minIdealDecompInvFun {P : Type*} [Finite P] [PartialOrder P]
    {y : P} (hy : ∀ z : P, ¬ z < y) :
    (Σ K : IdealOf {u : P | ¬ u ≤ y ∧ ¬ y ≤ u},
      LinExt (↥K.1) × LinExt (↥((K.1 ∪ {y})ᶜ : Set P))) → LinExt P
  | ⟨K, σ₁, σ₂⟩ =>
    have hyK : y ∉ K.1 := fun h => (K.2.1 h).1 le_rfl
    have hcardKy : Nat.card (K.1 ∪ {y} : Set P) = Nat.card K.1 + 1 := by
      have hnc := Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hyK)
        (Set.toFinite K.1) (Set.finite_singleton y)
      rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hnc
      exact hnc
    have hKylow : IsLowerSet (K.1 ∪ {y}) := by
      intro a b hba ha
      rcases ha with haK | rfl
      · exact Or.inl (K.2.2 hba haK)
      · exact Or.inr (eq_of_le_of_not_lt hba (hy b))
    let τ₁ : OrderHom (↥(K.1 ∪ {y} : Set P)) ℕ :=
      ⟨fun z => if hz : z.1 ∈ K.1 then σ₁.1 ⟨z.1, hz⟩ else Nat.card K.1 + 1, by
        intro a b hab
        by_cases ha : a.1 ∈ K.1 <;> by_cases hb : b.1 ∈ K.1
        · simp only [ha, hb, dif_pos]; exact σ₁.1.monotone hab
        · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true]
          exact (linExt_mem_Icc σ₁.2 ⟨a.1, ha⟩).2.trans (Nat.le_succ _)
        · exact absurd (K.2.2 hab hb) ha
        · simp [ha, hb]⟩
    have hτ₁ : τ₁ ∈ LinExt (↥(K.1 ∪ {y} : Set P)) := by
      rw [LinExt, hcardKy]
      ext k
      simp only [Set.mem_range, Set.mem_Icc]
      constructor
      · rintro ⟨z, rfl⟩
        change 1 ≤ (if hz : z.1 ∈ K.1 then σ₁.1 ⟨z.1, hz⟩ else Nat.card K.1 + 1) ∧
          (if hz : z.1 ∈ K.1 then σ₁.1 ⟨z.1, hz⟩ else Nat.card K.1 + 1) ≤ Nat.card K.1 + 1
        split_ifs with hz
        · have hb := linExt_mem_Icc σ₁.2 ⟨z.1, hz⟩; exact ⟨hb.1, by omega⟩
        · exact ⟨by omega, le_rfl⟩
      · rintro ⟨hk1, hkn⟩
        by_cases hk : k ≤ Nat.card K.1
        · have hmem : k ∈ Set.range σ₁.1 := by rw [σ₁.2]; exact ⟨hk1, hk⟩
          obtain ⟨⟨z, hz⟩, hzk⟩ := hmem
          exact ⟨⟨z, Or.inl hz⟩, by
            change (if h : z ∈ K.1 then σ₁.1 ⟨z, h⟩ else Nat.card K.1 + 1) = k
            simp [hz, hzk]⟩
        · exact ⟨⟨y, Or.inr rfl⟩, by
            change (if h : y ∈ K.1 then σ₁.1 ⟨y, h⟩ else Nat.card K.1 + 1) = k
            simp only [hyK, dif_neg, not_false_eq_true]
            omega⟩
    let σ := (linExtSplitEquiv hKylow).symm (⟨τ₁, hτ₁⟩, σ₂)
    ⟨σ.1, σ.2.1⟩

private lemma minIdealDecompInvFun_apply_mem {P : Type*} [Finite P] [PartialOrder P]
    {y : P} (hy : ∀ z : P, ¬ z < y)
    (K : IdealOf {u : P | ¬ u ≤ y ∧ ¬ y ≤ u})
    (σ₁ : LinExt (↥K.1)) (σ₂ : LinExt (↥((K.1 ∪ {y})ᶜ : Set P)))
    {x : P} (hx : x ∈ K.1) :
    (minIdealDecompInvFun hy ⟨K, σ₁, σ₂⟩).1 x = σ₁.1 ⟨x, hx⟩ := by
  unfold minIdealDecompInvFun
  dsimp only [linExtSplitEquiv]
  simp [hx]

private lemma minIdealDecompInvFun_apply_y {P : Type*} [Finite P] [PartialOrder P]
    {y : P} (hy : ∀ z : P, ¬ z < y)
    (K : IdealOf {u : P | ¬ u ≤ y ∧ ¬ y ≤ u})
    (σ₁ : LinExt (↥K.1)) (σ₂ : LinExt (↥((K.1 ∪ {y})ᶜ : Set P))) :
    (minIdealDecompInvFun hy ⟨K, σ₁, σ₂⟩).1 y = Nat.card K.1 + 1 := by
  have hyK : y ∉ K.1 := fun h => (K.2.1 h).1 le_rfl
  unfold minIdealDecompInvFun
  dsimp only [linExtSplitEquiv]
  simp [hyK]

private lemma minIdealDecompInvFun_apply_not_mem {P : Type*} [Finite P] [PartialOrder P]
    {y : P} (hy : ∀ z : P, ¬ z < y)
    (K : IdealOf {u : P | ¬ u ≤ y ∧ ¬ y ≤ u})
    (σ₁ : LinExt (↥K.1)) (σ₂ : LinExt (↥((K.1 ∪ {y})ᶜ : Set P)))
    {z : P} (hz : z ∉ K.1 ∪ {y}) :
    (minIdealDecompInvFun hy ⟨K, σ₁, σ₂⟩).1 z = Nat.card (K.1 ∪ {y} : Set P) + σ₂.1 ⟨z, hz⟩ := by
  simp only [minIdealDecompInvFun, linExtSplitEquiv, Equiv.coe_fn_symm_mk, OrderHom.coe_mk,
    dif_neg hz]

private noncomputable def minIdealDecompEquiv {P : Type*} [Finite P] [PartialOrder P]
    {y : P} (hy : ∀ z : P, ¬ z < y) :
    LinExt P ≃ Σ K : IdealOf {u : P | ¬ u ≤ y ∧ ¬ y ≤ u},
      LinExt (↥K.1) × LinExt (↥((K.1 ∪ {y})ᶜ : Set P)) where
  toFun := minIdealDecompToFun hy
  invFun := minIdealDecompInvFun hy
  left_inv σ := by
    apply Subtype.ext; apply DFunLike.ext; intro z
    let p := minIdealDecompToFun hy σ
    have hK_def : p.1.1 = {u : P | σ.1 u < σ.1 y} := rfl
    have hy_card : Nat.card (p.1.1 ∪ {y} : Set P) = σ.1 y := card_lt_union_self σ.2 y
    have hyK : y ∉ p.1.1 := fun h => lt_irrefl (σ.1 y) h
    have hK_card : Nat.card p.1.1 = σ.1 y - 1 := by
      have hnc := Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hyK)
        (Set.toFinite p.1.1) (Set.finite_singleton y)
      rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hy_card] at hnc
      omega
    by_cases hzK : z ∈ p.1.1
    · exact minIdealDecompInvFun_apply_mem hy p.1 p.2.1 p.2.2 hzK
    · by_cases hzy : z = y
      · subst hzy
        rw [minIdealDecompInvFun_apply_y hy p.1 p.2.1 p.2.2, hK_card]
        have := (linExt_mem_Icc σ.2 z).1
        omega
      · have hz_out : z ∉ p.1.1 ∪ {y} := fun h => h.elim hzK hzy
        rw [minIdealDecompInvFun_apply_not_mem hy p.1 p.2.1 p.2.2 hz_out]
        have hp2 : p.2.2.1 ⟨z, hz_out⟩ = σ.1 z - Nat.card (p.1.1 ∪ {y} : Set P) := rfl
        rw [hp2, hy_card]
        have hnotlt : ¬ σ.1 z < σ.1 y := hzK
        have hne : σ.1 z ≠ σ.1 y := fun h => hzy (linExt_injective σ.2 h)
        omega
  right_inv := by
    rintro ⟨K, σ₁, σ₂⟩
    have hyK : y ∉ K.1 := fun h => (K.2.1 h).1 le_rfl
    have hcardKy : Nat.card (K.1 ∪ {y} : Set P) = Nat.card K.1 + 1 := by
      have hnc := Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hyK)
        (Set.toFinite K.1) (Set.finite_singleton y)
      rw [Set.ncard_singleton, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hnc
      exact hnc
    have hval_y := minIdealDecompInvFun_apply_y hy K σ₁ σ₂
    have hKeq : {u : P | (minIdealDecompInvFun hy ⟨K, σ₁, σ₂⟩).1 u <
        (minIdealDecompInvFun hy ⟨K, σ₁, σ₂⟩).1 y} = K.1 := by
      ext u
      change (minIdealDecompInvFun hy ⟨K, σ₁, σ₂⟩).1 u <
        (minIdealDecompInvFun hy ⟨K, σ₁, σ₂⟩).1 y ↔ u ∈ K.1
      rw [hval_y]
      by_cases hu : u ∈ K.1
      · rw [minIdealDecompInvFun_apply_mem hy K σ₁ σ₂ hu]
        have hb := (linExt_mem_Icc σ₁.2 ⟨u, hu⟩).2
        simp only [hu, iff_true]; omega
      · by_cases huy : u = y
        · subst huy; rw [hval_y]; simp [hyK]
        · have hu' : u ∉ K.1 ∪ {y} := fun h => h.elim hu huy
          rw [minIdealDecompInvFun_apply_not_mem hy K σ₁ σ₂ hu', hcardKy]
          have hb := (linExt_mem_Icc σ₂.2 ⟨u, hu'⟩).1
          simp only [hu, iff_false]; omega
    refine sigma_ext_ideal hKeq ?_ ?_
    · intro x _ hx₂
      exact minIdealDecompInvFun_apply_mem hy K σ₁ σ₂ hx₂
    · intro z _ hz₂
      change (minIdealDecompInvFun hy ⟨K, σ₁, σ₂⟩).1 z -
        Nat.card ({u : P | (minIdealDecompInvFun hy ⟨K, σ₁, σ₂⟩).1 u <
          (minIdealDecompInvFun hy ⟨K, σ₁, σ₂⟩).1 y} ∪ {y} : Set P) = σ₂.1 ⟨z, hz₂⟩
      rw [hKeq, minIdealDecompInvFun_apply_not_mem hy K σ₁ σ₂ hz₂]
      omega

private noncomputable def idealWeight {P : Type*} [PartialOrder P] (y : P) (K : Set P) : ℕ :=
  extCount (↥((K ∪ {y})ᶜ : Set P))

private lemma minIdealDecomp_fst {P : Type*} [Finite P] [PartialOrder P]
    {y : P} (hy : ∀ z : P, ¬ z < y) (σ : LinExt P) :
    (minIdealDecompEquiv hy σ).1.1 = {u : P | σ.1 u < σ.1 y} := rfl

private lemma extCount_eq_sum_ideals {P : Type*} [Finite P] [PartialOrder P]
    {y : P} (hy : ∀ z : P, ¬ z < y)
    [Fintype (IdealOf {u : P | ¬ u ≤ y ∧ ¬ y ≤ u})] :
    extCount P = ∑ K : IdealOf {u : P | ¬ u ≤ y ∧ ¬ y ≤ u},
      extCount (↥K.1) * idealWeight y K.1 := by
  let Iy : Set P := {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}
  have : ∀ K : IdealOf Iy, Fintype (LinExt (↥K.1)) := fun K => (linExt_finite _).fintype
  have : ∀ K : IdealOf Iy, Fintype (LinExt (↥((K.1 ∪ {y})ᶜ : Set P))) :=
    fun K => (linExt_finite _).fintype
  have : Fintype (LinExt P) := (linExt_finite P).fintype
  unfold extCount idealWeight
  rw [← Nat.card_coe_set_eq, Nat.card_congr (minIdealDecompEquiv hy),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl (fun K _ => ?_)
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  rfl

private lemma pairCount_incomp_min_eq_sum {P : Type*} [Finite P] [PartialOrder P]
    {y u : P} (hy : ∀ z : P, ¬ z < y)
    [Fintype (IdealOf {w : P | ¬ w ≤ y ∧ ¬ y ≤ w})] :
    pairCount u y = ∑ K ∈ Finset.univ.filter (fun K : IdealOf {w : P | ¬ w ≤ y ∧ ¬ y ≤ w} => u ∈ K.1),
      extCount (↥K.1) * idealWeight y K.1 := by
  let Iy : Set P := {w : P | ¬ w ≤ y ∧ ¬ y ≤ w}
  let e := minIdealDecompEquiv hy
  have : ∀ K : IdealOf Iy, Fintype (LinExt (↥K.1)) := fun K => (linExt_finite _).fintype
  have : ∀ K : IdealOf Iy, Fintype (LinExt (↥((K.1 ∪ {y})ᶜ : Set P))) :=
    fun K => (linExt_finite _).fintype
  have : Fintype (LinExt P) := (linExt_finite P).fintype
  have e_sub : {σ ∈ LinExt P | σ u < σ y} ≃
      {p : Σ K : IdealOf Iy, LinExt (↥K.1) × LinExt (↥((K.1 ∪ {y})ᶜ : Set P)) // u ∈ p.1.1} := {
    toFun := fun ⟨σ, hσ, hlt⟩ => ⟨e ⟨σ, hσ⟩, hlt⟩
    invFun := fun ⟨p, hp⟩ =>
      ⟨(e.symm p).1, (e.symm p).2, by
        have h : (e (e.symm p)).1.1 = p.1.1 := congrArg (fun q => q.1.1) (e.apply_symm_apply p)
        change u ∈ (e (e.symm p)).1.1
        rw [h]; exact hp⟩
    left_inv := fun ⟨σ, hσ, _⟩ => by
      apply Subtype.ext
      change (e.symm (e ⟨σ, hσ⟩)).1 = σ
      exact congrArg Subtype.val (e.symm_apply_apply ⟨σ, hσ⟩)
    right_inv := fun ⟨p, _⟩ => by
      apply Subtype.ext
      exact e.apply_symm_apply p
  }
  unfold pairCount
  rw [← Nat.card_coe_set_eq, Nat.card_congr e_sub, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun K _ => ?_)
  by_cases hu : u ∈ K.1
  · simp only [hu, ite_true, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_prod]
    unfold extCount idealWeight
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    rfl
  · simp [hu]

private lemma idealWeight_mono_sum {P : Type*} [Finite P] [PartialOrder P]
    {y : P} (_hy : ∀ z : P, ¬ z < y) (K : Set P) (_hKy : y ∉ K) (_hKlow : IsLowerSet K)
    (S : Finset P) (hS : ∀ z ∈ S, z ∉ K ∪ {y} ∧ ∀ w : P, w < z → w ∈ K) :
    ∑ z ∈ S, idealWeight y (K ∪ {z}) ≤ idealWeight y K := by
  let Q := ↥((K ∪ {y})ᶜ : Set P)
  let S' : Finset Q := S.attach.map ⟨fun z => ⟨z.1, (hS z.1 z.2).1⟩, by
    intro a b hab
    exact Subtype.ext (congrArg (fun q : Q => q.1) hab)⟩
  have hS'_min : ∀ m ∈ S', ∀ w : Q, ¬ w < m := by
    intro m hm w hwm
    simp only [S', Finset.mem_map, Finset.mem_attach, true_and] at hm
    obtain ⟨⟨z, hz⟩, rfl⟩ := hm
    have hwK : w.1 ∈ K := (hS z hz).2 w.1 hwm
    exact w.2 (Or.inl hwK)
  have hle := sum_min_extCount_le S' hS'_min
  have hsum_eq : ∑ z ∈ S, idealWeight y (K ∪ {z}) =
      ∑ m ∈ S', extCount (↥(({m} : Set Q)ᶜ : Set Q)) := by
    rw [Finset.sum_map, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl (fun ⟨z, hz⟩ _ => ?_)
    dsimp only [idealWeight, Function.Embedding.coeFn_mk]
    have e : ↥(((K ∪ {z}) ∪ {y})ᶜ : Set P) ≃o ↥(({(⟨z, (hS z hz).1⟩ : Q)} : Set Q)ᶜ : Set Q) := {
      toFun := fun x => ⟨⟨x.1, fun hx => x.2 (by rcases hx with h | h; exact Or.inl (Or.inl h); exact Or.inr h)⟩,
        fun hxz => x.2 (Or.inl (Or.inr (congrArg (fun q : Q => q.1) hxz)))⟩
      invFun := fun x => ⟨x.1.1, by
        rintro ((hK | hxz) | hy')
        · exact x.1.2 (Or.inl hK)
        · exact x.2 (Subtype.ext hxz)
        · exact x.1.2 (Or.inr hy')⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_rel_iff' := Iff.rfl
    }
    exact extCount_of_orderIso e
  rw [hsum_eq]
  exact hle

private lemma idealWeight_mono_one {P : Type*} [Finite P] [PartialOrder P]
    {y z : P} (hy : ∀ w : P, ¬ w < y) (K : Set P) (hKy : y ∉ K) (hKlow : IsLowerSet K)
    (hz : z ∉ K ∪ {y}) (hmin : ∀ w : P, w < z → w ∈ K) :
    idealWeight y (K ∪ {z}) ≤ idealWeight y K := by
  simpa using idealWeight_mono_sum hy K hKy hKlow {z} (fun w hw => by
    rw [Finset.mem_singleton.mp hw]; exact ⟨hz, hmin⟩)

private lemma idealWeight_mono_two {P : Type*} [Finite P] [PartialOrder P]
    {y z₁ z₂ : P} (hy : ∀ w : P, ¬ w < y) (K : Set P) (hKy : y ∉ K) (hKlow : IsLowerSet K)
    (hne : z₁ ≠ z₂) (hz₁ : z₁ ∉ K ∪ {y}) (hz₂ : z₂ ∉ K ∪ {y})
    (hm₁ : ∀ w : P, w < z₁ → w ∈ K) (hm₂ : ∀ w : P, w < z₂ → w ∈ K) :
    idealWeight y (K ∪ {z₁}) + idealWeight y (K ∪ {z₂}) ≤ idealWeight y K := by
  have h := idealWeight_mono_sum hy K hKy hKlow {z₁, z₂} (by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨hz₁, hm₁⟩
    · rw [Finset.mem_singleton.mp hw]; exact ⟨hz₂, hm₂⟩)
  rwa [Finset.sum_pair hne] at h

private lemma idealWeight_mono_three {P : Type*} [Finite P] [PartialOrder P]
    {y z₁ z₂ z₃ : P} (hy : ∀ w : P, ¬ w < y) (K : Set P) (hKy : y ∉ K) (hKlow : IsLowerSet K)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (hz₁ : z₁ ∉ K ∪ {y}) (hz₂ : z₂ ∉ K ∪ {y}) (hz₃ : z₃ ∉ K ∪ {y})
    (hm₁ : ∀ w : P, w < z₁ → w ∈ K) (hm₂ : ∀ w : P, w < z₂ → w ∈ K)
    (hm₃ : ∀ w : P, w < z₃ → w ∈ K) :
    idealWeight y (K ∪ {z₁}) + idealWeight y (K ∪ {z₂}) + idealWeight y (K ∪ {z₃}) ≤
      idealWeight y K := by
  have h := idealWeight_mono_sum hy K hKy hKlow {z₁, z₂, z₃} (by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨hz₁, hm₁⟩
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨hz₂, hm₂⟩
      · rw [Finset.mem_singleton.mp hw]; exact ⟨hz₃, hm₃⟩)
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at h
  omega

private lemma idealWeight_le_insert {P : Type*} [Finite P] [PartialOrder P]
    {y z : P} {k : ℕ} (K : Set P)
    (hthin : Set.ncard {w : P | ¬ z ≤ w ∧ ¬ w ≤ z} ≤ k)
    (hz : z ∉ K ∪ {y}) (hmin : ∀ w : P, w < z → w ∈ K)
    (S_out : Set P) (hSout_sub : S_out ⊆ K ∪ {y})
    (hSout_inc : ∀ w ∈ S_out, ¬ z ≤ w ∧ ¬ w ≤ z) :
    idealWeight y K ≤ (1 + k - S_out.ncard) * idealWeight y (K ∪ {z}) := by
  let Q := ↥((K ∪ {y})ᶜ : Set P)
  let zQ : Q := ⟨z, hz⟩
  have hz_min : ∀ w : Q, ¬ w < zQ := fun w hw => w.2 (Or.inl (hmin w.1 hw))
  have hins := extCount_le_insert_min hz_min
  let A : Set P := {w : P | w ∉ K ∪ {y} ∧ ¬ z ≤ w ∧ ¬ w ≤ z}
  have hA_card : Set.ncard {w : Q | ¬ zQ ≤ w ∧ ¬ w ≤ zQ} = A.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr ?_
    exact {
      toFun := fun ⟨⟨w, hw⟩, hinc⟩ => ⟨w, hw, hinc⟩
      invFun := fun ⟨w, hw, hinc⟩ => ⟨⟨w, hw⟩, hinc⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl
    }
  have hdisj : Disjoint A S_out := by
    rw [Set.disjoint_left]
    intro w hwA hwS
    exact hwA.1 (hSout_sub hwS)
  have hunion_sub : A ∪ S_out ⊆ {w : P | ¬ z ≤ w ∧ ¬ w ≤ z} := by
    rintro w (hwA | hwS)
    · exact hwA.2
    · exact hSout_inc w hwS
  have hsum_le : A.ncard + S_out.ncard ≤ k := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite S_out)]
    exact (Set.ncard_le_ncard hunion_sub (Set.toFinite _)).trans hthin
  have hiso : extCount (↥(({zQ} : Set Q)ᶜ : Set Q)) = idealWeight y (K ∪ {z}) := by
    dsimp only [idealWeight]
    have e : ↥(({zQ} : Set Q)ᶜ : Set Q) ≃o ↥(((K ∪ {z}) ∪ {y})ᶜ : Set P) := {
      toFun := fun x => ⟨x.1.1, by
        rintro ((hK | hxz) | hy')
        · exact x.1.2 (Or.inl hK)
        · exact x.2 (Subtype.ext hxz)
        · exact x.1.2 (Or.inr hy')⟩
      invFun := fun x => ⟨⟨x.1, fun hx => x.2 (by rcases hx with h | h; exact Or.inl (Or.inl h); exact Or.inr h)⟩,
        fun hxz => x.2 (Or.inl (Or.inr (congrArg (fun q : Q => q.1) hxz)))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_rel_iff' := Iff.rfl
    }
    exact extCount_of_orderIso e
  rw [hA_card, hiso] at hins
  have hbound : 1 + A.ncard ≤ 1 + k - S_out.ncard := by omega
  exact hins.trans (Nat.mul_le_mul_right _ hbound)

/- ### Part 6: Unconditional proofs of Chain-Ideal (Width-2 / Linial) and all 1-, 2-, 3-thin posets -/

private lemma extCount_eq_one_of_total {P : Type*} [Finite P] [PartialOrder P]
    (htot : ∀ a b : P, a ≤ b ∨ b ≤ a) : extCount P = 1 := by
  have hpos := extCount_pos P
  obtain ⟨σ₀, hσ₀⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  have huniq : LinExt P = {σ₀} := by
    ext σ
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hσ
      -- Two strictly monotone bijections from a finite total order onto Icc 1 n must be equal
      apply DFunLike.ext
      intro x
      -- Count elements <= x: equal to σ x in any linear extension of a total order!
      have hcount : ∀ τ ∈ LinExt P, τ x = Set.ncard {u : P | u ≤ x} := by
        intro τ hτ
        have e : ↥{u : P | u ≤ x} ≃ ↥(Set.Icc 1 (τ x)) := {
          toFun := fun u => ⟨τ u.1, (linExt_mem_Icc hτ u.1).1, τ.monotone u.2⟩
          invFun := fun k =>
            have hmem : k.1 ∈ Set.range τ := by
              rw [hτ]; have hb := linExt_mem_Icc hτ x; exact ⟨k.2.1, k.2.2.trans hb.2⟩
            ⟨hmem.choose, by
              rcases htot hmem.choose x with h | h
              · exact h
              · have hle := τ.monotone h
                have heq : τ x = τ hmem.choose := le_antisymm hle (hmem.choose_spec.le.trans k.2.2)
                exact (linExt_injective hτ heq.symm).le⟩
          left_inv := fun u => by
            apply Subtype.ext
            have hmem : τ u.1 ∈ Set.range τ := Set.mem_range_self u.1
            exact linExt_injective hτ hmem.choose_spec
          right_inv := fun k => by
            apply Subtype.ext
            have hmem : k.1 ∈ Set.range τ := by
              rw [hτ]; have hb := linExt_mem_Icc hτ x; exact ⟨k.2.1, k.2.2.trans hb.2⟩
            exact hmem.choose_spec
        }
        rw [← Nat.card_coe_set_eq, Nat.card_congr e, nat_card_Icc_one]
      rw [hcount σ hσ, hcount σ₀ hσ₀]
    · rintro rfl; exact hσ₀
  unfold extCount
  rw [huniq, Set.ncard_singleton]

private lemma discrete_ivt {m S : ℕ} (t : ℕ → ℕ) (hm : 1 ≤ m)
    (hhi : 2 * S < 3 * t 0) (hlo : 3 * t (m - 1) < S)
    (hstep : ∀ r, r + 1 < m → t (r + 1) ≤ t r ∧ 3 * (t r - t (r + 1)) < S) :
    ∃ r < m, S ≤ 3 * t r ∧ 3 * t r ≤ 2 * S := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ r, r < m → 2 * S < 3 * t r := by
    intro r
    induction r with
    | zero => intro _; exact hhi
    | succ r ih =>
      intro hr
      have hr' : r < m := by omega
      have hprev := ih hr'
      have ⟨hle, hgap⟩ := hstep r hr
      by_contra! hle2
      have hlt1 : 3 * t (r + 1) < S := by
        by_contra! hge
        have := hnone (r + 1) hr hge
        omega
      omega
  have := hall (m - 1) (by omega)
  omega

private lemma chain_ideal_balanced {P : Type*} [Finite P] [PartialOrder P]
    {y x₁ : P} (hy : ∀ z : P, ¬ z < y)
    (hx₁ : ¬ x₁ ≤ y ∧ ¬ y ≤ x₁)
    (hgt : 2 * extCount P < 3 * pairCount x₁ y)
    (hchain : ∀ a b : P, (¬ a ≤ y ∧ ¬ y ≤ a) → (¬ b ≤ y ∧ ¬ y ≤ b) → a ≤ b ∨ b ≤ a) :
    HasBalancedPair P := by
  let Iy : Set P := {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}
  have : Fintype (↥Iy) := Fintype.ofFinite _
  let : LinearOrder (↥Iy) := {
    (inferInstance : PartialOrder (↥Iy)) with
    le_total := fun a b => hchain a.1 b.1 a.2 b.2
    toDecidableLE := Classical.decRel _
  }
  let m := Fintype.card (↥Iy)
  have hm : 1 ≤ m := by
    have : Nonempty (↥Iy) := ⟨⟨x₁, hx₁⟩⟩
    exact Fintype.card_pos
  let e : Fin m ≃o ↥Iy := Fintype.orderIsoFinOfCardEq (α := ↥Iy) rfl
  let f : Fin m → P := fun i => (e i).1
  have hf_strict : StrictMono f := fun i j hij => e.strictMono hij
  have hf_mem : ∀ i : Fin m, f i ∈ Iy := fun i => (e i).2
  let Kset : ℕ → Set P := fun j => {u : P | ∃ i : Fin m, i.1 < j ∧ f i = u}
  have hKset_ideal : ∀ j, Kset j ⊆ Iy ∧ IsLowerSet (Kset j) := by
    intro j
    refine ⟨?_, ?_⟩
    · rintro u ⟨i, _, rfl⟩; exact hf_mem i
    · rintro a b hba ⟨i, hi, rfl⟩
      have hbIy : b ∈ Iy := incomp_isLowerSet_of_min hy hba (hf_mem i)
      let i' : Fin m := e.symm ⟨b, hbIy⟩
      have hfi' : f i' = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, hbIy⟩)
      have hle : i' ≤ i := by
        rw [← e.le_iff_le]
        change (e i').1 ≤ (e i).1
        simpa [f, hfi'] using hba
      exact ⟨i', lt_of_le_of_lt hle hi, hfi'⟩
  let Kof : Fin (m + 1) → IdealOf Iy := fun j => ⟨Kset j.1, hKset_ideal j.1⟩
  have hKof_bij : Function.Bijective Kof := by
    constructor
    · intro j₁ j₂ heq
      have hset : Kset j₁.1 = Kset j₂.1 := congrArg Subtype.val heq
      apply Fin.ext
      by_contra hne
      have hlt_aux : ∀ a b : Fin (m + 1), Kset a.1 = Kset b.1 → a.1 < b.1 → False := by
        intro a b hab hlt
        let i : Fin m := ⟨a.1, by omega⟩
        have hmem2 : f i ∈ Kset b.1 := ⟨i, hlt, rfl⟩
        rw [← hab] at hmem2
        obtain ⟨i', hi', hfi⟩ := hmem2
        have : i' = i := hf_strict.injective hfi
        subst this
        exact lt_irrefl _ hi'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_aux j₁ j₂ hset hlt
      · exact hlt_aux j₂ j₁ hset.symm hgt
    · intro K
      let S : Finset (Fin m) := Finset.univ.filter (fun i => f i ∈ K.1)
      refine ⟨⟨S.card, Nat.lt_succ_of_le (by simpa [m] using Finset.card_le_univ S)⟩, ?_⟩
      apply Subtype.ext
      change Kset S.card = K.1
      -- Since K is a lower set in a Fin m chain, S is an initial segment {i | i.1 < S.card}
      have hS_down : ∀ i j : Fin m, i < j → j ∈ S → i ∈ S := by
        intro i j hij hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, K.2.2 (hf_strict hij).le hj.2⟩
      have hS_eq : ∀ i : Fin m, i ∈ S ↔ i.1 < S.card := by
        intro i
        constructor
        · intro hi
          have hsub : Finset.univ.filter (fun j : Fin m => j.1 ≤ i.1) ⊆ S := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rcases lt_or_eq_of_le hj.2 with hlt | heq
            · exact hS_down j i hlt hi
            · have : j = i := Fin.ext heq; exact this ▸ hi
          have hcard_le := Finset.card_le_card hsub
          have hcard_init : (Finset.univ.filter (fun j : Fin m => j.1 ≤ i.1)).card = i.1 + 1 := by
            have hbi : (Finset.univ.filter (fun j : Fin m => j.1 ≤ i.1)) =
                (Finset.range (i.1 + 1)).attach.map ⟨fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩,
                  fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Finset.mem_attach]
              constructor
              · intro hj; exact ⟨⟨j.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩
              · rintro ⟨⟨k, hk⟩, hkj⟩
                have hkr := Finset.mem_range.mp hk
                have hval : k = j.1 := congrArg Fin.val hkj
                omega
            rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
          omega
        · intro hlt
          by_contra hi
          have hsub : S ⊆ Finset.univ.filter (fun j : Fin m => j.1 < i.1) := by
            intro j hj
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra! hge
            rcases lt_or_eq_of_le hge with hgt | heq
            · exact hi (hS_down i j hgt hj)
            · exact hi (Fin.ext heq ▸ hj)
          have hcard_le := Finset.card_le_card hsub
          have hcard_init : (Finset.univ.filter (fun j : Fin m => j.1 < i.1)).card = i.1 := by
            have hbi : (Finset.univ.filter (fun j : Fin m => j.1 < i.1)) =
                (Finset.range i.1).attach.map ⟨fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩,
                  fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Finset.mem_attach]
              constructor
              · intro hj; exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩
              · rintro ⟨⟨k, hk⟩, rfl⟩; exact Finset.mem_range.mp hk
            rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
          omega
      ext u
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp ((hS_eq i).mpr hi)).2
      · intro hu
        have huIy : u ∈ Iy := K.2.1 hu
        let i : Fin m := e.symm ⟨u, huIy⟩
        have hfi : f i = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, huIy⟩)
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi.symm ▸ hu⟩
        exact ⟨i, (hS_eq i).mp hiS, hfi⟩
  let N : ℕ → ℕ := fun j => idealWeight y (Kset j)
  have hK_ext1 : ∀ j : Fin (m + 1), extCount (↥(Kof j).1) = 1 := fun j =>
    extCount_eq_one_of_total (fun a b => hchain a.1 b.1 ((Kof j).2.1 a.2) ((Kof j).2.1 b.2))
  have : Fintype (IdealOf Iy) := Fintype.ofFinite _
  have hS_eq : extCount P = ∑ j : Fin (m + 1), N j.1 := by
    rw [extCount_eq_sum_ideals hy]
    rw [← Fintype.sum_equiv (Equiv.ofBijective Kof hKof_bij)
      (fun j => extCount (↥(Kof j).1) * idealWeight y (Kof j).1)
      (fun K => extCount (↥K.1) * idealWeight y K.1) (fun _ => rfl)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hK_ext1 j, one_mul]
  have hp_eq : ∀ r : Fin m, pairCount (f r) y =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => r.1 < j.1), N j.1 := by
    intro r
    rw [pairCount_incomp_min_eq_sum hy]
    let eK := Equiv.ofBijective Kof hKof_bij
    have hmem_iff : ∀ j : Fin (m + 1), f r ∈ (Kof j).1 ↔ r.1 < j.1 := by
      intro j
      constructor
      · rintro ⟨i, hi, hfi⟩
        have : i = r := hf_strict.injective hfi
        exact this ▸ hi
      · intro hr; exact ⟨r, hr, rfl⟩
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Fintype.sum_equiv eK
      (fun j => if f r ∈ (Kof j).1 then extCount (↥(Kof j).1) * idealWeight y (Kof j).1 else 0)
      (fun K => if f r ∈ K.1 then extCount (↥K.1) * idealWeight y K.1 else 0)
      (fun x => by simp only [eK, Equiv.ofBijective_apply]; split_ifs <;> rfl)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hK_ext1 j, one_mul, hmem_iff j]
    rfl
  have hN_anti : ∀ j, j < m → N (j + 1) ≤ N j := by
    intro j hj
    let r : Fin m := ⟨j, hj⟩
    have hset : Kset (j + 1) = Kset j ∪ {f r} := by
      ext u
      simp only [Kset, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · exact Or.inl ⟨i, hlt, rfl⟩
        · exact Or.inr (congrArg f (Fin.ext heq))
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨r, by change j < j + 1; omega, rfl⟩
    dsimp only [N]
    rw [hset]
    have hyK : y ∉ Kset j := fun h => ((hKset_ideal j).1 h).1 le_rfl
    have hfr_not : f r ∉ Kset j ∪ {y} := by
      rintro (⟨i, hi, hfi⟩ | hfy)
      · have : i = r := hf_strict.injective hfi; subst this; exact lt_irrefl _ hi
      · exact (hf_mem r).1 (hfy ▸ le_rfl)
    have hfr_min : ∀ w : P, w < f r → w ∈ Kset j := by
      intro w hw
      have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le (hf_mem r)
      let i : Fin m := e.symm ⟨w, hwIy⟩
      have hfi : f i = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwIy⟩)
      have hlt : i < r := by
        rw [← e.lt_iff_lt]
        change (e i).1 < (e r).1
        simpa [f, hfi] using hw
      exact ⟨i, hlt, hfi⟩
    exact idealWeight_mono_one hy (Kset j) hyK (hKset_ideal j).2 hfr_not hfr_min
  have hN_le_0 : ∀ j, j ≤ m → N j ≤ N 0 := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro hj; exact (hN_anti j (by omega)).trans (ih (by omega))
  -- Rewrite sums in terms of Finset.range
  have hS_range : extCount P = ∑ j ∈ Finset.range (m + 1), N j := by
    rw [hS_eq, Fin.sum_univ_eq_sum_range]
  let tail : ℕ → ℕ := fun r => ∑ j ∈ Finset.Ico (r + 1) (m + 1), N j
  have htail_eq : ∀ r : Fin m, pairCount (f r) y = tail r.1 := by
    intro r
    rw [hp_eq r]
    dsimp only [tail]
    have hbi : (Finset.univ.filter (fun j : Fin (m + 1) => r.1 < j.1)).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico (r.1 + 1) (m + 1) := by
      ext k
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_Ico]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, j.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, by change r.1 < k; omega, rfl⟩
    rw [← hbi, Finset.sum_map]
    rfl
  have htail0 : extCount P = N 0 + tail 0 := by
    rw [hS_range, show Finset.range (m + 1) = Finset.Ico 0 (m + 1) by ext k; simp]
    dsimp only [tail]
    exact Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m) N
  -- f 0 ≤ x₁ implies pairCount x₁ y ≤ pairCount (f 0) y
  have hf0_le : f ⟨0, hm⟩ ≤ x₁ := by
    let i₁ : Fin m := e.symm ⟨x₁, hx₁⟩
    have hfi₁ : f i₁ = x₁ := congrArg Subtype.val (e.apply_symm_apply ⟨x₁, hx₁⟩)
    rw [← hfi₁]
    exact hf_strict.monotone (Nat.zero_le i₁.1)
  have hp0_ge : pairCount x₁ y ≤ pairCount (f ⟨0, hm⟩) y := by
    refine Set.ncard_le_ncard ?_ ((linExt_finite P).subset (fun _ h => h.1))
    intro σ ⟨hσ, hlt⟩
    exact ⟨hσ, lt_of_le_of_lt (σ.monotone hf0_le) hlt⟩
  have hhi : 2 * extCount P < 3 * tail 0 := by
    rw [← htail_eq ⟨0, hm⟩]; omega
  have h3N0 : 3 * N 0 < extCount P := by omega
  have hlo : 3 * tail (m - 1) < extCount P := by
    have htlast : tail (m - 1) = N m := by
      dsimp only [tail]
      rw [show m - 1 + 1 = m by omega, Nat.Ico_succ_singleton, Finset.sum_singleton]
    rw [htlast]
    have := hN_le_0 m le_rfl
    omega
  have hstep : ∀ r, r + 1 < m → tail (r + 1) ≤ tail r ∧ 3 * (tail r - tail (r + 1)) < extCount P := by
    intro r hr
    have hsplit : tail r = N (r + 1) + tail (r + 1) := by
      dsimp only [tail]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hle := hN_le_0 (r + 1) (by omega)
    omega
  obtain ⟨r, hr, h1, h2⟩ := discrete_ivt tail hm hhi hlo hstep
  refine ⟨f ⟨r, hr⟩, y, ?_, ?_⟩
  · rw [htail_eq ⟨r, hr⟩]; exact h1
  · rw [htail_eq ⟨r, hr⟩]; exact h2

private lemma exists_incomp_min {P : Type*} [Finite P] [PartialOrder P]
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hind : ∀ I : Set P, I.Nonempty → I ≠ Set.univ → IsLowerSet I → ∃ a ∈ I, ∃ b ∉ I, ¬ a ≤ b)
    (x₁ : P) (hx₁ : ∀ z : P, ¬ z < x₁) :
    ∃ y : P, (∀ z : P, ¬ z < y) ∧ ¬ x₁ ≤ y ∧ ¬ y ≤ x₁ := by
  have hnot_all : ∃ z : P, ¬ x₁ ≤ z := by
    have hlow : IsLowerSet ({x₁} : Set P) := by
      intro a b hba ha
      rw [Set.mem_singleton_iff] at ha ⊢; subst ha
      exact eq_of_le_of_not_lt hba (hx₁ b)
    have hnu : ({x₁} : Set P) ≠ Set.univ := by
      intro heq
      apply hnt
      refine ⟨fun a b => ?_⟩
      have ha : a = x₁ := Set.mem_singleton_iff.mp (heq ▸ Set.mem_univ a)
      have hb : b = x₁ := Set.mem_singleton_iff.mp (heq ▸ Set.mem_univ b)
      exact Or.inl (by rw [ha, hb])
    obtain ⟨a, ha, b, hb, hab⟩ := hind {x₁} (Set.singleton_nonempty x₁) hnu hlow
    rw [Set.mem_singleton_iff] at ha; subst ha
    exact ⟨b, hab⟩
  obtain ⟨y, hy⟩ := (Set.toFinite {z : P | ¬ x₁ ≤ z}).exists_minimal hnot_all
  refine ⟨y, ?_, hy.1, ?_⟩
  · intro z hzy
    have hz : ¬ x₁ ≤ z := fun h => hy.1 (h.trans hzy.le)
    have hyz : y ≤ z := hy.2 hz hzy.le
    exact not_lt_of_ge hyz hzy
  · intro hyx
    have : y = x₁ := eq_of_le_of_not_lt hyx (hx₁ y)
    exact hy.1 (this ▸ le_rfl)

private lemma width_le_two_balanced {P : Type*} [Finite P] [PartialOrder P]
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hind : ∀ I : Set P, I.Nonempty → I ≠ Set.univ → IsLowerSet I → ∃ a ∈ I, ∃ b ∉ I, ¬ a ≤ b)
    (hw2 : ∀ a b c : P, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b) :
    HasBalancedPair P := by
  by_contra hno
  have : Nonempty P := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hnt ⟨fun a => hempty.elim a⟩
  obtain ⟨x₁, hx₁_min, hx₁_gt⟩ := exists_canonical_min hno
  obtain ⟨y, hy_min, hxy, hyx⟩ := exists_incomp_min hnt hind x₁ hx₁_min
  have hne : y ≠ x₁ := fun h => hxy (h ▸ le_rfl)
  have hchain : ∀ a b : P, (¬ a ≤ y ∧ ¬ y ≤ a) → (¬ b ≤ y ∧ ¬ y ≤ b) → a ≤ b ∨ b ≤ a := by
    intro a b ⟨hay, hya⟩ ⟨hby, hyb⟩
    rcases hw2 y a b with h | h | h | h | h | h
    · exact (hya h).elim
    · exact (hay h).elim
    · exact (hyb h).elim
    · exact (hby h).elim
    · exact Or.inl h
    · exact Or.inr h
  exact hno (chain_ideal_balanced hy_min ⟨hxy, hyx⟩ (hx₁_gt y hne) hchain)

private lemma ideal_ne_of_mem {P : Type*} [PartialOrder P] {I : Set P}
    {K₁ K₂ : IdealOf I} {x : P} (h1 : x ∈ K₁.1) (h2 : x ∉ K₂.1) : K₁ ≠ K₂ :=
  fun h => h2 (h ▸ h1)

private lemma union_singleton_pair {α : Type*} (a b : α) :
    ({a} : Set α) ∪ {b} = {a, b} := by
  ext u; simp [or_comm]

private lemma union_singleton_pair_comm {α : Type*} (a b : α) :
    ({b} : Set α) ∪ {a} = {a, b} := by
  ext u; simp

private lemma union_pair_singleton {α : Type*} (a b c : α) :
    ({a, b} : Set α) ∪ {c} = {a, b, c} := by
  ext u; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma union_pair_singleton_mid {α : Type*} (a b c : α) :
    ({a, c} : Set α) ∪ {b} = {a, b, c} := by
  ext u; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma extCount_antichain2 {P : Type*} [Finite P] [PartialOrder P]
    {a b : P} (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) (hP : (Set.univ : Set P) = {a, b}) :
    extCount P = 2 := by
  have hne : a ≠ b := fun h => hab (h ▸ le_rfl)
  have hsum := pairCount_add_pairCount hne
  have hcard : Nat.card P = 2 := by rw [← Set.ncard_univ, hP, Set.ncard_pair hne]
  have ha_min : ∀ z : P, ¬ z < a := by
    intro z hz; have := hP ▸ Set.mem_univ z
    rcases this with rfl | rfl; exact lt_irrefl _ hz; exact hba hz.le
  have hb_min : ∀ z : P, ¬ z < b := by
    intro z hz; have := hP ▸ Set.mem_univ z
    rcases this with rfl | rfl; exact hab hz.le; exact lt_irrefl _ hz
  have hp1 : pairCount a b = 1 := by
    have hsub : {σ ∈ LinExt P | σ a < σ b} = {σ ∈ LinExt P | σ a = 1} := by
      ext σ; change (σ ∈ LinExt P ∧ σ a < σ b) ↔ (σ ∈ LinExt P ∧ σ a = 1)
      rw [and_congr_right_iff]; intro hσ
      have h1 := linExt_mem_Icc hσ a; have h2 := linExt_mem_Icc hσ b
      rw [hcard] at h1 h2
      have hne' : σ a ≠ σ b := fun h => hne (linExt_injective hσ h)
      omega
    unfold pairCount; rw [hsub, min_first_extCount ha_min]
    have : Subsingleton ↥(({a} : Set P)ᶜ : Set P) := ⟨fun x y => by
      apply Subtype.ext
      have hx := hP ▸ Set.mem_univ x.1; have hy' := hP ▸ Set.mem_univ y.1
      rcases hx with hxa | hxb
      · exact (x.2 hxa).elim
      · rcases hy' with hya | hyb
        · exact (y.2 hya).elim
        · exact hxb.trans hyb.symm⟩
    exact linExt_subsingleton_extCount
  have hp2 : pairCount b a = 1 := by
    have hsub : {σ ∈ LinExt P | σ b < σ a} = {σ ∈ LinExt P | σ b = 1} := by
      ext σ; change (σ ∈ LinExt P ∧ σ b < σ a) ↔ (σ ∈ LinExt P ∧ σ b = 1)
      rw [and_congr_right_iff]; intro hσ
      have h1 := linExt_mem_Icc hσ a; have h2 := linExt_mem_Icc hσ b
      rw [hcard] at h1 h2
      have hne' : σ a ≠ σ b := fun h => hne (linExt_injective hσ h)
      omega
    unfold pairCount; rw [hsub, min_first_extCount hb_min]
    have : Subsingleton ↥(({b} : Set P)ᶜ : Set P) := ⟨fun x y => by
      apply Subtype.ext
      have hx := hP ▸ Set.mem_univ x.1; have hy' := hP ▸ Set.mem_univ y.1
      rcases hx with hxa | hxb
      · rcases hy' with hya | hyb
        · exact hxa.trans hya.symm
        · exact (y.2 hyb).elim
      · exact (x.2 hxb).elim⟩
    exact linExt_subsingleton_extCount
  omega

private lemma antichain2_ideal_balanced {P : Type*} [Finite P] [PartialOrder P]
    {y a b : P} (hy : ∀ z : P, ¬ z < y)
    (hIy : {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} = {a, b})
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a)
    (hgt : 2 * extCount P < 3 * pairCount a y) : False := by
  let Iy : Set P := {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}
  have hne : a ≠ b := fun h => hab (h ▸ le_rfl)
  have haIy : a ∈ Iy := by change a ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have hbIy : b ∈ Iy := by change b ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have ha_min : ∀ w : P, ¬ w < a := by
    intro w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le haIy
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy
    rw [hIy] at hwIy
    rcases hwIy with rfl | rfl
    · exact lt_irrefl _ hw
    · exact hba hw.le
  have hb_min : ∀ w : P, ¬ w < b := by
    intro w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le hbIy
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy
    rw [hIy] at hwIy
    rcases hwIy with rfl | rfl
    · exact hab hw.le
    · exact lt_irrefl _ hw
  have hlow_any : ∀ K : Set P, K ⊆ Iy → IsLowerSet K := by
    intro K hK z w hwz hz
    rcases lt_or_eq_of_le hwz with hlt | rfl
    · have hzIy : z ∈ Iy := hK hz
      change z ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hzIy
      rw [hIy] at hzIy
      rcases hzIy with rfl | rfl
      · exact (ha_min w hlt).elim
      · exact (hb_min w hlt).elim
    · exact hz
  let K0 : IdealOf Iy := ⟨∅, Set.empty_subset _, hlow_any _ (Set.empty_subset _)⟩
  let Ka : IdealOf Iy := ⟨{a}, by intro x hx; exact hx ▸ haIy, hlow_any _ (by intro x hx; exact hx ▸ haIy)⟩
  let Kb : IdealOf Iy := ⟨{b}, by intro x hx; exact hx ▸ hbIy, hlow_any _ (by intro x hx; exact hx ▸ hbIy)⟩
  let Kab : IdealOf Iy := ⟨{a, b}, by change ({a, b} : Set P) ⊆ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy],
    hlow_any _ (by change ({a, b} : Set P) ⊆ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy])⟩
  have : Fintype (IdealOf Iy) := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset (IdealOf Iy)) = {K0, Ka, Kb, Kab} := by
    ext K
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases ha : a ∈ K.1 <;> by_cases hb : b ∈ K.1
    · right; right; right; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this; exact this
      · rintro (rfl | rfl); exact ha; exact hb
    · right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub; exact hua; exact (hb (hub ▸ hu)).elim
      · intro hu; rw [Set.mem_singleton_iff.mp hu]; exact ha
    · right; right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub; exact (ha (hua ▸ hu)).elim; exact hub
      · intro hu; rw [Set.mem_singleton_iff.mp hu]; exact hb
    · left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub; exact (ha (hua ▸ hu)).elim; exact (hb (hub ▸ hu)).elim
      · intro hu; exact hu.elim
  have hK0_ne : K0 ≠ Ka ∧ K0 ≠ Kb ∧ K0 ≠ Kab ∧ Ka ≠ Kb ∧ Ka ≠ Kab ∧ Kb ≠ Kab :=
    ⟨(ideal_ne_of_mem (x := a) (Set.mem_singleton a) (Set.notMem_empty a)).symm,
     (ideal_ne_of_mem (x := b) (Set.mem_singleton b) (Set.notMem_empty b)).symm,
     (ideal_ne_of_mem (x := a) (Set.mem_insert a {b}) (Set.notMem_empty a)).symm,
     ideal_ne_of_mem (x := a) (Set.mem_singleton a) (fun (h : a ∈ ({b} : Set P)) => hne h),
     (ideal_ne_of_mem (x := b) (Set.mem_insert_of_mem a (Set.mem_singleton b)) (fun (h : b ∈ ({a} : Set P)) => hne h.symm)).symm,
     (ideal_ne_of_mem (x := a) (Set.mem_insert a {b}) (fun (h : a ∈ ({b} : Set P)) => hne h)).symm⟩
  have he0 : extCount (↥K0.1) = 1 := extCount_eq_one_of_total (fun x => x.2.elim)
  have hea : extCount (↥Ka.1) = 1 := extCount_eq_one_of_total (fun x y => by
    have hx := Set.mem_singleton_iff.mp x.2; have hy' := Set.mem_singleton_iff.mp y.2; left; exact (hx.trans hy'.symm).le)
  have heb : extCount (↥Kb.1) = 1 := extCount_eq_one_of_total (fun x y => by
    have hx := Set.mem_singleton_iff.mp x.2; have hy' := Set.mem_singleton_iff.mp y.2; left; exact (hx.trans hy'.symm).le)
  have heab : extCount (↥Kab.1) = 2 := by
    let aK : ↥Kab.1 := ⟨a, Set.mem_insert a {b}⟩
    let bK : ↥Kab.1 := ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩
    exact extCount_antichain2 (a := aK) (b := bK) hab hba (by
      ext x; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      rcases x.2 with hx | hx; exact Or.inl (Subtype.ext hx); exact Or.inr (Subtype.ext hx))
  have hS : extCount P = idealWeight y ∅ + idealWeight y {a} + idealWeight y {b} +
      2 * idealWeight y {a, b} := by
    rw [extCount_eq_sum_ideals hy, huniv]
    rw [Finset.sum_insert (by simp [hK0_ne]), Finset.sum_insert (by simp [hK0_ne]),
      Finset.sum_pair hK0_ne.2.2.2.2.2]
    rw [he0, hea, heb, heab]
    dsimp only [K0, Ka, Kb, Kab]
    omega
  have hpa : pairCount a y = idealWeight y {a} + 2 * idealWeight y {a, b} := by
    rw [pairCount_incomp_min_eq_sum hy, huniv]
    have hfilt : ({K0, Ka, Kb, Kab} : Finset (IdealOf Iy)).filter (fun K => a ∈ K.1) = {Ka, Kab} := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, ha⟩
        · exact ha.elim
        · exact Or.inl rfl
        · exact (hne ha).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), Set.mem_singleton a⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Set.mem_insert a {b}⟩
    rw [hfilt, Finset.sum_pair hK0_ne.2.2.2.2.1, hea, heab]
    dsimp only [Ka, Kab]
    omega
  have hN0 : idealWeight y {a} + idealWeight y {b} ≤ idealWeight y ∅ := by
    simpa [Set.empty_union] using idealWeight_mono_two hy ∅ (Set.notMem_empty y) isLowerSet_empty
      hne (by simp; exact fun h => haIy.1 (h ▸ le_rfl)) (by simp; exact fun h => hbIy.1 (h ▸ le_rfl))
      (fun w hw => (ha_min w hw).elim) (fun w hw => (hb_min w hw).elim)
  have hNb : idealWeight y {a, b} ≤ idealWeight y {b} := by
    rw [← union_singleton_pair_comm a b]
    exact idealWeight_mono_one hy {b} (fun h => hbIy.1 (h ▸ le_rfl))
      (hlow_any {b} (by intro x hx; exact hx ▸ hbIy))
      (by rintro (h | h); exact hne h; exact haIy.1 (h ▸ le_rfl))
      (fun w hw => (ha_min w hw).elim)
  omega

private lemma antichain3_ideal_balanced {P : Type*} [Finite P] [PartialOrder P]
    {y a b c : P} (hy : ∀ z : P, ¬ z < y)
    (hIy : {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} = {a, b, c})
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) (hac : ¬ a ≤ c) (hca : ¬ c ≤ a)
    (hbc : ¬ b ≤ c) (hcb : ¬ c ≤ b)
    (hgt : 2 * extCount P < 3 * pairCount a y) : False := by
  let Iy : Set P := {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}
  have hne_ab : a ≠ b := fun h => hab (h ▸ le_rfl)
  have hne_ac : a ≠ c := fun h => hac (h ▸ le_rfl)
  have hne_bc : b ≠ c := fun h => hbc (h ▸ le_rfl)
  have haIy : a ∈ Iy := by change a ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have hbIy : b ∈ Iy := by change b ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have hcIy : c ∈ Iy := by change c ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have hall_min : ∀ z ∈ Iy, ∀ w : P, ¬ w < z := by
    intro z hz w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le hz
    change z ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hz
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy
    rw [hIy] at hz hwIy
    rcases hz with rfl | rfl | rfl <;> rcases hwIy with rfl | rfl | rfl
    · exact lt_irrefl _ hw
    · exact hba hw.le
    · exact hca hw.le
    · exact hab hw.le
    · exact lt_irrefl _ hw
    · exact hcb hw.le
    · exact hac hw.le
    · exact hbc hw.le
    · exact lt_irrefl _ hw
  -- For an antichain S ⊆ Iy, extCount S = (S.ncard)!
  have hext_antichain : ∀ (S : Set P), S ⊆ Iy → extCount (↥S) = (S.ncard).factorial := by
    intro S hS
    -- Strong induction on S.ncard via first-element partition
    suffices ∀ k : ℕ, ∀ (T : Set P), T ⊆ Iy → T.ncard = k → extCount (↥T) = k.factorial from
      this S.ncard S hS rfl
    intro k
    induction k with
    | zero =>
      intro T _ hT
      have hTe : T = ∅ := (Set.ncard_eq_zero (Set.toFinite T)).mp hT
      subst hTe
      exact extCount_eq_one_of_total (fun x => x.2.elim)
    | succ k ih =>
      intro T hT hTcard
      have : Fintype (↥T) := Fintype.ofFinite _
      have hdisj : Set.PairwiseDisjoint (Set.univ : Set (↥T))
          (fun m : ↥T => {σ ∈ LinExt (↥T) | σ m = 1}) := by
        intro m₁ _ m₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro σ h1 h2
        exact hne (linExt_injective h1.1 (h1.2.trans h2.2.symm))
      have hunion : (⋃ m : ↥T, {σ ∈ LinExt (↥T) | σ m = 1}) = LinExt (↥T) := by
        ext σ
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, h, _⟩; exact h
        · intro hσ
          have h1 : 1 ∈ Set.range σ := by
            rw [hσ, Nat.card_coe_set_eq, hTcard]; exact ⟨le_rfl, Nat.succ_pos k⟩
          obtain ⟨m, hm⟩ := h1
          exact ⟨m, hσ, hm⟩
      have hcard_sum : extCount (↥T) = ∑ m : ↥T, ({σ ∈ LinExt (↥T) | σ m = 1}).ncard := by
        have hbi : (⋃ m ∈ (Finset.univ : Finset (↥T)), {σ ∈ LinExt (↥T) | σ m = 1}) = LinExt (↥T) := by
          simpa using hunion
        have hfin := linExt_finite (↥T)
        have hpart : ∀ F : Finset (↥T),
            (⋃ m ∈ F, {σ ∈ LinExt (↥T) | σ m = 1}).ncard =
              ∑ m ∈ F, ({σ ∈ LinExt (↥T) | σ m = 1}).ncard := by
          intro F
          induction F using Finset.induction with
          | empty => simp
          | @insert m s hms ihs =>
            rw [Finset.sum_insert hms]
            have hU : (⋃ x ∈ insert m s, {σ ∈ LinExt (↥T) | σ x = 1}) =
                {σ ∈ LinExt (↥T) | σ m = 1} ∪ ⋃ x ∈ s, {σ ∈ LinExt (↥T) | σ x = 1} := by
              ext σ; simp
            have hdisj_m : Disjoint {σ ∈ LinExt (↥T) | σ m = 1}
                (⋃ x ∈ s, {σ ∈ LinExt (↥T) | σ x = 1}) := by
              rw [Set.disjoint_iUnion_right]; intro x; rw [Set.disjoint_iUnion_right]; intro hx
              exact hdisj (Set.mem_univ m) (Set.mem_univ x) (fun h => hms (h ▸ hx))
            rw [hU, Set.ncard_union_eq hdisj_m (hfin.subset (fun _ h => h.1))
              (s.finite_toSet.biUnion (fun _ _ => hfin.subset (fun _ h => h.1))), ihs]
        calc extCount (↥T)
            = (⋃ m ∈ (Finset.univ : Finset (↥T)), {σ ∈ LinExt (↥T) | σ m = 1}).ncard := by
              unfold extCount; rw [hbi]
          _ = ∑ m : ↥T, ({σ ∈ LinExt (↥T) | σ m = 1}).ncard := hpart Finset.univ
      rw [hcard_sum]
      have heach : ∀ m : ↥T, ({σ ∈ LinExt (↥T) | σ m = 1}).ncard = k.factorial := by
        intro m
        have hm_min : ∀ z : ↥T, ¬ z < m := fun z hz => hall_min m.1 (hT m.2) z.1 hz
        rw [min_first_extCount hm_min]
        have e : ↥(({m} : Set (↥T))ᶜ : Set (↥T)) ≃o ↥(T \ {m.1} : Set P) := {
          toFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl
        }
        rw [extCount_of_orderIso e]
        apply ih (T \ {m.1}) (Set.sdiff_subset.trans hT)
        have hnc := Set.ncard_sdiff_singleton_of_mem m.2
        omega
      simp_rw [heach]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, hTcard, Nat.factorial_succ]
  -- Now evaluate the 8 subsets of {a, b, c} via Finset (Fin 3)
  let v : Fin 3 → P := ![a, b, c]
  have hv_inj : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
    · exact (hne_ab hij).elim
    · exact (hne_ac hij).elim
    · exact (hne_ab hij.symm).elim
    · exact (hne_bc hij).elim
    · exact (hne_ac hij.symm).elim
    · exact (hne_bc hij.symm).elim
  have hv_range : Set.range v = Iy := by
    rw [show Iy = {a, b, c} from hIy]
    ext u; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, v, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff,
      IsEmpty.exists_iff, or_false]
    tauto
  let mkI : Finset (Fin 3) → IdealOf Iy := fun s =>
    ⟨(s.image v : Set P),
      by intro u hu; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; rw [← hv_range]; exact Set.mem_range_self i,
      by intro z w hwz hz
         rcases lt_or_eq_of_le hwz with hlt | rfl
         · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
           have hzIy : v i ∈ Iy := hv_range ▸ Set.mem_range_self i
           exact (hall_min (v i) hzIy w hlt).elim
         · exact hz⟩
  have hmkI_bij : Function.Bijective mkI := by
    constructor
    · intro s₁ s₂ heq
      have hs : (s₁.image v : Set P) = (s₂.image v : Set P) := congrArg Subtype.val heq
      ext i
      have : v i ∈ (s₁.image v : Set P) ↔ v i ∈ (s₂.image v : Set P) := by rw [hs]
      simpa [Finset.mem_image, hv_inj.eq_iff] using this
    · intro K
      refine ⟨Finset.univ.filter (fun i : Fin 3 => v i ∈ K.1), ?_⟩
      apply Subtype.ext
      ext u
      simp only [mkI, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hu
        have huIy : u ∈ Set.range v := hv_range.symm ▸ K.2.1 hu
        obtain ⟨i, rfl⟩ := huIy
        exact ⟨i, hu, rfl⟩
  have hmk_ext : ∀ s : Finset (Fin 3), extCount (↥(mkI s).1) = s.card.factorial := by
    intro s
    rw [hext_antichain (mkI s).1 (mkI s).2.1]
    change ((s.image v : Set P).ncard).factorial = s.card.factorial
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective s hv_inj]
  have : Fintype (IdealOf Iy) := Fintype.ofFinite _
  let eI := Equiv.ofBijective mkI hmkI_bij
  let w : Finset (Fin 3) → ℕ := fun s => idealWeight y (mkI s).1
  have hS : extCount P = ∑ s : Finset (Fin 3), s.card.factorial * w s := by
    rw [extCount_eq_sum_ideals hy, ← Fintype.sum_equiv eI
      (fun s => extCount (↥(mkI s).1) * idealWeight y (mkI s).1)
      (fun K => extCount (↥K.1) * idealWeight y K.1) (fun _ => rfl)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [hmk_ext s]
  have hpa : pairCount a y = ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin 3) => (0 : Fin 3) ∈ s),
      s.card.factorial * w s := by
    rw [pairCount_incomp_min_eq_sum hy, Finset.sum_filter, Finset.sum_filter]
    rw [← Fintype.sum_equiv eI
      (fun s => if a ∈ (mkI s).1 then extCount (↥(mkI s).1) * idealWeight y (mkI s).1 else 0)
      (fun K => if a ∈ K.1 then extCount (↥K.1) * idealWeight y K.1 else 0)
      (fun x => by simp only [eI, Equiv.ofBijective_apply]; split_ifs <;> rfl)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hmem : a ∈ (mkI s).1 ↔ (0 : Fin 3) ∈ s := by
      change v 0 ∈ (s.image v : Set P) ↔ 0 ∈ s
      simp [hv_inj.eq_iff]
    simp only [hmem, hmk_ext s]
    rfl
  -- Expand the 8-term sums explicitly
  have hS_exp : extCount P = w ∅ + w {0} + w {1} + w {2} +
      2 * w {0, 1} + 2 * w {0, 2} + 2 * w {1, 2} + 6 * w {0, 1, 2} := by
    rw [hS]
    have hpow : (Finset.univ : Finset (Finset (Fin 3))) =
        {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
    rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    have hc0 : (∅ : Finset (Fin 3)).card.factorial = 1 := by decide
    have hc1 : ({0} : Finset (Fin 3)).card.factorial = 1 := by decide
    have hc2 : ({1} : Finset (Fin 3)).card.factorial = 1 := by decide
    have hc3 : ({2} : Finset (Fin 3)).card.factorial = 1 := by decide
    have hc01 : ({0, 1} : Finset (Fin 3)).card.factorial = 2 := by decide
    have hc02 : ({0, 2} : Finset (Fin 3)).card.factorial = 2 := by decide
    have hc12 : ({1, 2} : Finset (Fin 3)).card.factorial = 2 := by decide
    have hc012 : ({0, 1, 2} : Finset (Fin 3)).card.factorial = 6 := by decide
    rw [hc0, hc1, hc2, hc3, hc01, hc02, hc12, hc012]
    ring
  have hpa_exp : pairCount a y = w {0} + 2 * w {0, 1} + 2 * w {0, 2} + 6 * w {0, 1, 2} := by
    rw [hpa]
    have hpow : Finset.univ.filter (fun s : Finset (Fin 3) => (0 : Fin 3) ∈ s) =
        {{0}, {0, 1}, {0, 2}, {0, 1, 2}} := by decide
    rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    have hc1 : ({0} : Finset (Fin 3)).card.factorial = 1 := by decide
    have hc01 : ({0, 1} : Finset (Fin 3)).card.factorial = 2 := by decide
    have hc02 : ({0, 2} : Finset (Fin 3)).card.factorial = 2 := by decide
    have hc012 : ({0, 1, 2} : Finset (Fin 3)).card.factorial = 6 := by decide
    rw [hc1, hc01, hc02, hc012]
    ring
  -- Monotonicity inequalities on w
  have hw_step : ∀ (s : Finset (Fin 3)) (t : Finset (Fin 3)), Disjoint s t →
      ∑ i ∈ t, w (insert i s) ≤ w s := by
    intro s t hdisj
    have h := idealWeight_mono_sum hy (mkI s).1 (fun h => ((mkI s).2.1 h).1 le_rfl) (mkI s).2.2
      (t.image v) (by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        refine ⟨?_, fun u hu => (hall_min (v i) (hv_range ▸ Set.mem_range_self i) u hu).elim⟩
        rintro (hK | hvy)
        · obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hK
          have := hv_inj hij
          exact Finset.disjoint_left.mp hdisj hj (this ▸ hi)
        · exact (hv_range ▸ Set.mem_range_self i : v i ∈ Iy).1 (hvy ▸ le_rfl))
    rw [Finset.sum_image (fun i _ j _ hij => hv_inj hij)] at h
    refine (Finset.sum_congr rfl (fun i _ => ?_)).le.trans h
    dsimp only [w, mkI]
    congr 1
    ext u
    simp [Finset.image_insert]
  have h1 : w {0} + w {1} + w {2} ≤ w ∅ := by
    have h := hw_step ∅ {0, 1, 2} (by decide)
    have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), w (insert i ∅) = w {0} + w {1} + w {2} := by
      simp [Finset.sum_insert, add_assoc]
    omega
  have h2 : w {0, 1} + w {1, 2} ≤ w {1} := by
    have h := hw_step {1} {0, 2} (by decide)
    have h01 : insert (0 : Fin 3) ({1} : Finset (Fin 3)) = {0, 1} := by decide
    have h21 : insert (2 : Fin 3) ({1} : Finset (Fin 3)) = {1, 2} := by decide
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), h01, h21] at h
    exact h
  have h3 : w {0, 2} + w {1, 2} ≤ w {2} := by
    have h := hw_step {2} {0, 1} (by decide)
    have h02 : insert (0 : Fin 3) ({2} : Finset (Fin 3)) = {0, 2} := by decide
    have h12 : insert (1 : Fin 3) ({2} : Finset (Fin 3)) = {1, 2} := by decide
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), h02, h12] at h
    exact h
  have h4 : w {0, 1, 2} ≤ w {1, 2} := by
    have h := hw_step {1, 2} {0} (by decide)
    have h012 : insert (0 : Fin 3) ({1, 2} : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [Finset.sum_singleton, h012] at h
    exact h
  omega

private lemma extCount_two_plus_one {P : Type*} [Finite P] [PartialOrder P]
    {a b c : P} (hab : a < b) (hac : ¬ a ≤ c) (hca : ¬ c ≤ a)
    (hbc : ¬ b ≤ c) (hcb : ¬ c ≤ b)
    (hP : (Set.univ : Set P) = {a, b, c}) : extCount P = 3 := by
  have hne_ab : a ≠ b := hab.ne
  have hne_ac : a ≠ c := fun h => hac (h ▸ le_rfl)
  have hne_bc : b ≠ c := fun h => hbc (h ▸ le_rfl)
  have ha_min : ∀ z : P, ¬ z < a := by
    intro z hz
    have hz' : z ∈ ({a, b, c} : Set P) := hP ▸ Set.mem_univ z
    rcases hz' with rfl | rfl | rfl
    · exact lt_irrefl _ hz
    · exact not_lt_of_ge hab.le hz
    · exact hca hz.le
  have hc_min : ∀ z : P, ¬ z < c := by
    intro z hz
    have hz' : z ∈ ({a, b, c} : Set P) := hP ▸ Set.mem_univ z
    rcases hz' with rfl | rfl | rfl
    · exact hac hz.le
    · exact hbc hz.le
    · exact lt_irrefl _ hz
  have hunion : LinExt P = {σ ∈ LinExt P | σ a = 1} ∪ {σ ∈ LinExt P | σ c = 1} := by
    ext σ
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hσ
      have hcard : Nat.card P = 3 := by
        rw [← Set.ncard_univ, hP, Set.ncard_insert_of_notMem (by simp [hne_ab, hne_ac]),
          Set.ncard_pair hne_bc]
      have h1 : 1 ∈ Set.range σ := by rw [hσ, hcard]; exact ⟨le_rfl, by omega⟩
      obtain ⟨z, hz⟩ := h1
      have hz' : z ∈ ({a, b, c} : Set P) := hP ▸ Set.mem_univ z
      rcases hz' with rfl | rfl | rfl
      · exact Or.inl ⟨hσ, hz⟩
      · have := linExt_strictMono hσ hab
        have := (linExt_mem_Icc hσ a).1
        omega
      · exact Or.inr ⟨hσ, hz⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint {σ ∈ LinExt P | σ a = 1} {σ ∈ LinExt P | σ c = 1} := by
    rw [Set.disjoint_left]; intro σ h1 h2; exact hne_ac (linExt_injective h1.1 (h1.2.trans h2.2.symm))
  have hfin := linExt_finite P
  have hsplit : extCount P = extCount (↥(({a} : Set P)ᶜ : Set P)) +
      extCount (↥(({c} : Set P)ᶜ : Set P)) := by
    change (LinExt P).ncard = _
    rw [hunion, Set.ncard_union_eq hdisj (hfin.subset (fun _ h => h.1))
      (hfin.subset (fun _ h => h.1)), min_first_extCount ha_min, min_first_extCount hc_min]
  have hec : extCount (↥(({c} : Set P)ᶜ : Set P)) = 1 := by
    apply extCount_eq_one_of_total
    intro x y
    have hx : x.1 ∈ ({a, b, c} : Set P) := hP ▸ Set.mem_univ x.1
    have hy' : y.1 ∈ ({a, b, c} : Set P) := hP ▸ Set.mem_univ y.1
    rcases hx with hx | hx | hx <;> rcases hy' with hy' | hy' | hy'
    · left; exact (hx.trans hy'.symm).le
    · left; change x.1 ≤ y.1; rw [hx, hy']; exact hab.le
    · exact (y.2 hy').elim
    · right; change y.1 ≤ x.1; rw [hx, hy']; exact hab.le
    · left; exact (hx.trans hy'.symm).le
    · exact (y.2 hy').elim
    · exact (x.2 hx).elim
    · exact (x.2 hx).elim
    · exact (x.2 hx).elim
  have hea : extCount (↥(({a} : Set P)ᶜ : Set P)) = 2 := by
    let b' : ↥(({a} : Set P)ᶜ : Set P) := ⟨b, hne_ab.symm⟩
    let c' : ↥(({a} : Set P)ᶜ : Set P) := ⟨c, hne_ac.symm⟩
    exact extCount_antichain2 (a := b') (b := c') hbc hcb (by
      ext z; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      have hz : z.1 ∈ ({a, b, c} : Set P) := hP ▸ Set.mem_univ z.1
      rcases hz with hza | hzb | hzc
      · exact (z.2 hza).elim
      · exact Or.inl (Subtype.ext hzb)
      · exact Or.inr (Subtype.ext hzc))
  omega

private lemma twoPlusOne_ideal_balanced {P : Type*} [Finite P] [PartialOrder P]
    {y a b c : P} (hy : ∀ z : P, ¬ z < y)
    (hno : ¬ HasBalancedPair P)
    (hIy : {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} = {a, b, c})
    (hab : a < b) (hac : ¬ a ≤ c) (hca : ¬ c ≤ a) (hbc : ¬ b ≤ c) (hcb : ¬ c ≤ b)
    (hgt : 2 * extCount P < 3 * pairCount a y ∨ 2 * extCount P < 3 * pairCount c y) : False := by
  let Iy : Set P := {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}
  have hne_ab : a ≠ b := hab.ne
  have hne_ac : a ≠ c := fun h => hac (h ▸ le_rfl)
  have hne_bc : b ≠ c := fun h => hbc (h ▸ le_rfl)
  have haIy : a ∈ Iy := by change a ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have hbIy : b ∈ Iy := by change b ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have hcIy : c ∈ Iy := by change c ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have ha_min : ∀ w : P, ¬ w < a := by
    intro w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le haIy
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy; rw [hIy] at hwIy
    rcases hwIy with rfl | rfl | rfl
    · exact lt_irrefl _ hw
    · exact not_lt_of_ge hab.le hw
    · exact hca hw.le
  have hc_min : ∀ w : P, ¬ w < c := by
    intro w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le hcIy
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy; rw [hIy] at hwIy
    rcases hwIy with rfl | rfl | rfl
    · exact hac hw.le
    · exact hbc hw.le
    · exact lt_irrefl _ hw
  have hb_below : ∀ w : P, w < b → w = a := by
    intro w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le hbIy
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy; rw [hIy] at hwIy
    rcases hwIy with rfl | rfl | rfl
    · rfl
    · exact (lt_irrefl _ hw).elim
    · exact (hcb hw.le).elim
  have hlow_check : ∀ K : Set P, K ⊆ Iy → (b ∈ K → a ∈ K) → IsLowerSet K := by
    intro K hK hba z w hwz hz
    rcases lt_or_eq_of_le hwz with hlt | rfl
    · have hzIy : z ∈ Iy := hK hz
      change z ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hzIy; rw [hIy] at hzIy
      rcases hzIy with rfl | rfl | rfl
      · exact (ha_min w hlt).elim
      · exact (hb_below w hlt) ▸ hba hz
      · exact (hc_min w hlt).elim
    · exact hz
  let K0 : IdealOf Iy := ⟨∅, Set.empty_subset _, hlow_check _ (Set.empty_subset _) (fun h => h.elim)⟩
  let Ka : IdealOf Iy := ⟨{a}, by intro x hx; exact hx ▸ haIy,
    hlow_check _ (by intro x hx; exact hx ▸ haIy) (fun h => (hne_ab h.symm).elim)⟩
  let Kc : IdealOf Iy := ⟨{c}, by intro x hx; exact hx ▸ hcIy,
    hlow_check _ (by intro x hx; exact hx ▸ hcIy) (fun h => (hne_bc h).elim)⟩
  let Kab : IdealOf Iy := ⟨{a, b}, by rintro x (rfl | rfl); exact haIy; exact hbIy,
    hlow_check _ (by rintro x (rfl | rfl); exact haIy; exact hbIy) (fun _ => Set.mem_insert a {b})⟩
  let Kac : IdealOf Iy := ⟨{a, c}, by rintro x (rfl | rfl); exact haIy; exact hcIy,
    hlow_check _ (by rintro x (rfl | rfl); exact haIy; exact hcIy) (by rintro (h | h); exact (hne_ab h.symm).elim; exact (hne_bc h).elim)⟩
  let Kabc : IdealOf Iy := ⟨{a, b, c}, by change ({a, b, c} : Set P) ⊆ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy],
    hlow_check _ (by change ({a, b, c} : Set P) ⊆ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]) (fun _ => Set.mem_insert a {b, c})⟩
  have : Fintype (IdealOf Iy) := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset (IdealOf Iy)) = {K0, Ka, Kc, Kab, Kac, Kabc} := by
    ext K
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases ha : a ∈ K.1 <;> by_cases hb : b ∈ K.1 <;> by_cases hc : c ∈ K.1
    · right; right; right; right; right; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this; exact this
      · rintro (rfl | rfl | rfl); exact ha; exact hb; exact hc
    · right; right; right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact Or.inl hua; exact Or.inr hub; exact (hc (huc ▸ hu)).elim
      · rintro (rfl | rfl); exact ha; exact hb
    · right; right; right; right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact Or.inl hua; exact (hb (hub ▸ hu)).elim; exact Or.inr huc
      · rintro (rfl | rfl); exact ha; exact hc
    · right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact hua; exact (hb (hub ▸ hu)).elim; exact (hc (huc ▸ hu)).elim
      · intro hu; rw [Set.mem_singleton_iff.mp hu]; exact ha
    · exact (ha (K.2.2 hab.le hb)).elim
    · exact (ha (K.2.2 hab.le hb)).elim
    · right; right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact (ha (hua ▸ hu)).elim; exact (hb (hub ▸ hu)).elim; exact huc
      · intro hu; rw [Set.mem_singleton_iff.mp hu]; exact hc
    · left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact (ha (hua ▸ hu)).elim; exact (hb (hub ▸ hu)).elim; exact (hc (huc ▸ hu)).elim
      · intro hu; exact hu.elim
  have hdist : K0 ∉ ({Ka, Kc, Kab, Kac, Kabc} : Finset (IdealOf Iy)) ∧
      Ka ∉ ({Kc, Kab, Kac, Kabc} : Finset (IdealOf Iy)) ∧
      Kc ∉ ({Kab, Kac, Kabc} : Finset (IdealOf Iy)) ∧
      Kab ∉ ({Kac, Kabc} : Finset (IdealOf Iy)) ∧ Kac ≠ Kabc := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(ideal_ne_of_mem (Set.mem_singleton a) (Set.notMem_empty a)).symm,
        (ideal_ne_of_mem (Set.mem_singleton c) (Set.notMem_empty c)).symm,
        (ideal_ne_of_mem (Set.mem_insert a {b}) (Set.notMem_empty a)).symm,
        (ideal_ne_of_mem (Set.mem_insert a {c}) (Set.notMem_empty a)).symm,
        (ideal_ne_of_mem (Set.mem_insert a {b, c}) (Set.notMem_empty a)).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ideal_ne_of_mem (Set.mem_singleton a) (fun (h : a ∈ ({c} : Set P)) => hne_ac h),
        (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_singleton b)) (fun (h : b ∈ ({a} : Set P)) => hne_ab h.symm)).symm,
        (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_singleton c)) (fun (h : c ∈ ({a} : Set P)) => hne_ac h.symm)).symm,
        (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_insert b {c})) (fun (h : b ∈ ({a} : Set P)) => hne_ab h.symm)).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(ideal_ne_of_mem (Set.mem_insert a {b}) (fun (h : a ∈ ({c} : Set P)) => hne_ac h)).symm,
        (ideal_ne_of_mem (Set.mem_insert a {c}) (fun (h : a ∈ ({c} : Set P)) => hne_ac h)).symm,
        (ideal_ne_of_mem (Set.mem_insert a {b, c}) (fun (h : a ∈ ({c} : Set P)) => hne_ac h)).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_singleton b))
          (by rintro (h | h); exact hne_ab h.symm; exact hne_bc h),
        (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))
          (by rintro (h | h); exact hne_ac h.symm; exact hne_bc h.symm)).symm⟩
    · exact (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
        (by rintro (h | h); exact hne_ab h.symm; exact hne_bc h)).symm
  have he0 : extCount (↥K0.1) = 1 := extCount_eq_one_of_total (fun x => x.2.elim)
  have hea : extCount (↥Ka.1) = 1 := extCount_eq_one_of_total (fun x y => by
    left; exact ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm).le)
  have hec : extCount (↥Kc.1) = 1 := extCount_eq_one_of_total (fun x y => by
    left; exact ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm).le)
  have heab : extCount (↥Kab.1) = 1 := extCount_eq_one_of_total (fun x y => by
    rcases x.2 with hx | hx <;> rcases y.2 with hy' | hy'
    · left; change x.1 ≤ y.1; rw [hx, hy']
    · left; change x.1 ≤ y.1; rw [hx, hy']; exact hab.le
    · right; change y.1 ≤ x.1; rw [hx, hy']; exact hab.le
    · left; change x.1 ≤ y.1; rw [hx, hy'])
  have heac : extCount (↥Kac.1) = 2 := by
    let a' : ↥Kac.1 := ⟨a, Set.mem_insert a {c}⟩
    let c' : ↥Kac.1 := ⟨c, Set.mem_insert_of_mem a (Set.mem_singleton c)⟩
    exact extCount_antichain2 (a := a') (b := c') hac hca (by
      ext x; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      rcases x.2 with hx | hx; left; exact Subtype.ext hx; right; exact Subtype.ext hx)
  have heabc : extCount (↥Kabc.1) = 3 := by
    let a' : ↥Kabc.1 := ⟨a, Set.mem_insert a {b, c}⟩
    let b' : ↥Kabc.1 := ⟨b, Set.mem_insert_of_mem a (Set.mem_insert b {c})⟩
    let c' : ↥Kabc.1 := ⟨c, Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c))⟩
    exact extCount_two_plus_one (a := a') (b := b') (c := c') hab hac hca hbc hcb (by
      ext x; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      rcases x.2 with hx | hx | hx
      · left; exact Subtype.ext hx
      · right; left; exact Subtype.ext hx
      · right; right; exact Subtype.ext hx)
  let N0 := idealWeight y ∅
  let Na := idealWeight y {a}
  let Nc := idealWeight y {c}
  let Nab := idealWeight y {a, b}
  let Nac := idealWeight y {a, c}
  let Nabc := idealWeight y {a, b, c}
  have hS : extCount P = N0 + Na + Nc + Nab + 2 * Nac + 3 * Nabc := by
    rw [extCount_eq_sum_ideals hy, huniv]
    rw [Finset.sum_insert hdist.1, Finset.sum_insert hdist.2.1, Finset.sum_insert hdist.2.2.1,
      Finset.sum_insert hdist.2.2.2.1, Finset.sum_pair hdist.2.2.2.2]
    rw [he0, hea, hec, heab, heac, heabc]
    dsimp only [K0, Ka, Kc, Kab, Kac, Kabc, N0, Na, Nc, Nab, Nac, Nabc]
    omega
  have hpa : pairCount a y = Na + Nab + 2 * Nac + 3 * Nabc := by
    rw [pairCount_incomp_min_eq_sum hy, huniv]
    have hfilt : ({K0, Ka, Kc, Kab, Kac, Kabc} : Finset (IdealOf Iy)).filter (fun K => a ∈ K.1) =
        {Ka, Kab, Kac, Kabc} := by
      ext K; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, ha⟩
        · exact ha.elim
        · exact Or.inl rfl
        · exact (hne_ac ha).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), Set.mem_singleton a⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Set.mem_insert a {b}⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Set.mem_insert a {c}⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), Set.mem_insert a {b, c}⟩
    rw [hfilt, Finset.sum_insert (fun h => hdist.2.1 (Finset.mem_insert_of_mem h)),
      Finset.sum_insert hdist.2.2.2.1, Finset.sum_pair hdist.2.2.2.2]
    rw [hea, heab, heac, heabc]
    dsimp only [Ka, Kab, Kac, Kabc, Na, Nab, Nac, Nabc]; omega
  have hpb : pairCount b y = Nab + 3 * Nabc := by
    rw [pairCount_incomp_min_eq_sum hy, huniv]
    have hfilt : ({K0, Ka, Kc, Kab, Kac, Kabc} : Finset (IdealOf Iy)).filter (fun K => b ∈ K.1) =
        {Kab, Kabc} := by
      ext K; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hb⟩
        · exact hb.elim
        · exact (hne_ab hb.symm).elim
        · exact (hne_bc hb).elim
        · exact Or.inl rfl
        · rcases hb with h | h; exact (hne_ab h.symm).elim; exact (hne_bc h).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Set.mem_insert_of_mem a (Set.mem_singleton b)⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), Set.mem_insert_of_mem a (Set.mem_insert b {c})⟩
    rw [hfilt, Finset.sum_pair (fun h => hdist.2.2.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))),
      heab, heabc]
    dsimp only [Kab, Kabc, Nab, Nabc]; omega
  have hpc : pairCount c y = Nc + 2 * Nac + 3 * Nabc := by
    rw [pairCount_incomp_min_eq_sum hy, huniv]
    have hfilt : ({K0, Ka, Kc, Kab, Kac, Kabc} : Finset (IdealOf Iy)).filter (fun K => c ∈ K.1) =
        {Kc, Kac, Kabc} := by
      ext K; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hc⟩
        · exact hc.elim
        · exact (hne_ac hc.symm).elim
        · exact Or.inl rfl
        · rcases hc with h | h; exact (hne_ac h.symm).elim; exact (hne_bc h.symm).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Set.mem_singleton c⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Set.mem_insert_of_mem a (Set.mem_singleton c)⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c))⟩
    rw [hfilt, Finset.sum_insert (fun h => hdist.2.2.1 (Finset.mem_insert_of_mem h)),
      Finset.sum_pair hdist.2.2.2.2, hec, heac, heabc]
    dsimp only [Kc, Kac, Kabc, Nc, Nac, Nabc]; omega
  -- Monotonicity inequalities
  have hN0 : Na + Nc ≤ N0 := by
    simpa [Set.empty_union, N0, Na, Nc] using idealWeight_mono_two hy ∅ (Set.notMem_empty y)
      isLowerSet_empty hne_ac (by simp; exact fun h => haIy.1 (h ▸ le_rfl))
      (by simp; exact fun h => hcIy.1 (h ▸ le_rfl))
      (fun w hw => (ha_min w hw).elim) (fun w hw => (hc_min w hw).elim)
  have hNa : Nab + Nac ≤ Na := by
    have h := idealWeight_mono_two hy {a} (fun h => haIy.1 (h ▸ le_rfl))
      Ka.2.2 hne_bc (by rintro (h | h); exact hne_ab h.symm; exact hbIy.1 (h ▸ le_rfl))
      (by rintro (h | h); exact hne_ac h.symm; exact hcIy.1 (h ▸ le_rfl))
      (fun w hw => hb_below w hw) (fun w hw => (hc_min w hw).elim)
    rw [union_singleton_pair a b, union_singleton_pair a c] at h; exact h
  have hNc : Nac ≤ Nc := by
    have h := idealWeight_mono_one hy {c} (fun h => hcIy.1 (h ▸ le_rfl))
      Kc.2.2 (by rintro (h | h); exact hne_ac h; exact haIy.1 (h ▸ le_rfl))
      (fun w hw => (ha_min w hw).elim)
    rw [union_singleton_pair_comm a c] at h; exact h
  have hNab : Nabc ≤ Nab := by
    have h := idealWeight_mono_one hy {a, b}
      (by rintro (h | h); exact haIy.1 (h ▸ le_rfl); exact hbIy.1 (h ▸ le_rfl))
      Kab.2.2 (by rintro ((h | h) | h); exact hne_ac h.symm; exact hne_bc h.symm; exact hcIy.1 (h ▸ le_rfl))
      (fun w hw => (hc_min w hw).elim)
    rw [union_pair_singleton a b c] at h; exact h
  have hNac : Nabc ≤ Nac := by
    have h := idealWeight_mono_one hy {a, c}
      (by rintro (h | h); exact haIy.1 (h ▸ le_rfl); exact hcIy.1 (h ▸ le_rfl))
      Kac.2.2 (by rintro ((h | h) | h); exact hne_ab h.symm; exact hne_bc h; exact hbIy.1 (h ▸ le_rfl))
      (fun w hw => Set.mem_insert_iff.mpr (Or.inl (hb_below w hw)))
    rw [union_pair_singleton_mid a b c] at h; exact h
  -- No balanced pair for (b, y)
  have hnb_b : 3 * pairCount b y < extCount P ∨ 2 * extCount P < 3 * pairCount b y := by
    by_contra h; push Not at h; exact hno ⟨b, y, h.1, h.2⟩
  rcases hgt with hgta | hgtc
  · rcases hnb_b with hblo | hbhi <;> omega
  · omega

private lemma lambda_ideal_balanced {P : Type*} [Finite P] [PartialOrder P]
    {y a b c : P} (hy : ∀ z : P, ¬ z < y)
    (hIy : {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} = {a, b, c})
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) (hac : a < c) (hbc : b < c)
    (hgt : 2 * extCount P < 3 * pairCount a y) : False := by
  let Iy : Set P := {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}
  have hne_ab : a ≠ b := fun h => hab (h ▸ le_rfl)
  have hne_ac : a ≠ c := hac.ne
  have hne_bc : b ≠ c := hbc.ne
  have haIy : a ∈ Iy := by change a ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have hbIy : b ∈ Iy := by change b ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have hcIy : c ∈ Iy := by change c ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have ha_min : ∀ w : P, ¬ w < a := by
    intro w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le haIy
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy; rw [hIy] at hwIy
    rcases hwIy with rfl | rfl | rfl
    · exact lt_irrefl _ hw
    · exact hba hw.le
    · exact not_lt_of_ge hac.le hw
  have hb_min : ∀ w : P, ¬ w < b := by
    intro w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le hbIy
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy; rw [hIy] at hwIy
    rcases hwIy with rfl | rfl | rfl
    · exact hab hw.le
    · exact lt_irrefl _ hw
    · exact not_lt_of_ge hbc.le hw
  have hc_below : ∀ w : P, w < c → w = a ∨ w = b := by
    intro w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le hcIy
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy; rw [hIy] at hwIy
    rcases hwIy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (lt_irrefl _ hw).elim
  have hlow_check : ∀ K : Set P, K ⊆ Iy → (c ∈ K → a ∈ K ∧ b ∈ K) → IsLowerSet K := by
    intro K hK hcab z w hwz hz
    rcases lt_or_eq_of_le hwz with hlt | rfl
    · have hzIy : z ∈ Iy := hK hz
      change z ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hzIy; rw [hIy] at hzIy
      rcases hzIy with rfl | rfl | rfl
      · exact (ha_min w hlt).elim
      · exact (hb_min w hlt).elim
      · rcases hc_below w hlt with rfl | rfl
        · exact (hcab hz).1
        · exact (hcab hz).2
    · exact hz
  let K0 : IdealOf Iy := ⟨∅, Set.empty_subset _, hlow_check _ (Set.empty_subset _) (fun h => h.elim)⟩
  let Ka : IdealOf Iy := ⟨{a}, by intro x hx; exact hx ▸ haIy,
    hlow_check _ (by intro x hx; exact hx ▸ haIy) (fun h => (hne_ac h.symm).elim)⟩
  let Kb : IdealOf Iy := ⟨{b}, by intro x hx; exact hx ▸ hbIy,
    hlow_check _ (by intro x hx; exact hx ▸ hbIy) (fun h => (hne_bc h.symm).elim)⟩
  let Kab : IdealOf Iy := ⟨{a, b}, by rintro x (rfl | rfl); exact haIy; exact hbIy,
    hlow_check _ (by rintro x (rfl | rfl); exact haIy; exact hbIy)
      (by rintro (h | h); exact (hne_ac h.symm).elim; exact (hne_bc h.symm).elim)⟩
  let Kabc : IdealOf Iy := ⟨{a, b, c}, by change ({a, b, c} : Set P) ⊆ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy],
    hlow_check _ (by change ({a, b, c} : Set P) ⊆ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy])
      (fun _ => ⟨Set.mem_insert a {b, c}, Set.mem_insert_of_mem a (Set.mem_insert b {c})⟩)⟩
  have : Fintype (IdealOf Iy) := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset (IdealOf Iy)) = {K0, Ka, Kb, Kab, Kabc} := by
    ext K
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases ha : a ∈ K.1 <;> by_cases hb : b ∈ K.1 <;> by_cases hc : c ∈ K.1
    · right; right; right; right; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this; exact this
      · rintro (rfl | rfl | rfl); exact ha; exact hb; exact hc
    · right; right; right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact Or.inl hua; exact Or.inr hub; exact (hc (huc ▸ hu)).elim
      · rintro (rfl | rfl); exact ha; exact hb
    · exact (hb (K.2.2 hbc.le hc)).elim
    · right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact hua; exact (hb (hub ▸ hu)).elim; exact (hc (huc ▸ hu)).elim
      · intro hu; rw [Set.mem_singleton_iff.mp hu]; exact ha
    · exact (ha (K.2.2 hac.le hc)).elim
    · right; right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact (ha (hua ▸ hu)).elim; exact hub; exact (hc (huc ▸ hu)).elim
      · intro hu; rw [Set.mem_singleton_iff.mp hu]; exact hb
    · exact (ha (K.2.2 hac.le hc)).elim
    · left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact (ha (hua ▸ hu)).elim; exact (hb (hub ▸ hu)).elim; exact (hc (huc ▸ hu)).elim
      · intro hu; exact hu.elim
  have hdist : K0 ∉ ({Ka, Kb, Kab, Kabc} : Finset (IdealOf Iy)) ∧
      Ka ∉ ({Kb, Kab, Kabc} : Finset (IdealOf Iy)) ∧
      Kb ∉ ({Kab, Kabc} : Finset (IdealOf Iy)) ∧ Kab ≠ Kabc := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(ideal_ne_of_mem (Set.mem_singleton a) (Set.notMem_empty a)).symm,
        (ideal_ne_of_mem (Set.mem_singleton b) (Set.notMem_empty b)).symm,
        (ideal_ne_of_mem (Set.mem_insert a {b}) (Set.notMem_empty a)).symm,
        (ideal_ne_of_mem (Set.mem_insert a {b, c}) (Set.notMem_empty a)).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ideal_ne_of_mem (Set.mem_singleton a) (fun (h : a ∈ ({b} : Set P)) => hne_ab h),
        (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_singleton b)) (fun (h : b ∈ ({a} : Set P)) => hne_ab h.symm)).symm,
        (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_insert b {c})) (fun (h : b ∈ ({a} : Set P)) => hne_ab h.symm)).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(ideal_ne_of_mem (Set.mem_insert a {b}) (fun (h : a ∈ ({b} : Set P)) => hne_ab h)).symm,
        (ideal_ne_of_mem (Set.mem_insert a {b, c}) (fun (h : a ∈ ({b} : Set P)) => hne_ab h)).symm⟩
    · exact (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))
        (by rintro (h | h); exact hne_ac h.symm; exact hne_bc h.symm)).symm
  have he0 : extCount (↥K0.1) = 1 := extCount_eq_one_of_total (fun x => x.2.elim)
  have hea : extCount (↥Ka.1) = 1 := extCount_eq_one_of_total (fun x y => by
    left; exact ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm).le)
  have heb : extCount (↥Kb.1) = 1 := extCount_eq_one_of_total (fun x y => by
    left; exact ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm).le)
  have heab : extCount (↥Kab.1) = 2 := by
    let a' : ↥Kab.1 := ⟨a, Set.mem_insert a {b}⟩
    let b' : ↥Kab.1 := ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩
    exact extCount_antichain2 (a := a') (b := b') hab hba (by
      ext x; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      rcases x.2 with hx | hx; left; exact Subtype.ext hx; right; exact Subtype.ext hx)
  have heabc : extCount (↥Kabc.1) = 2 := by
    -- c is maximum in Kabc, so Kabc = {a,b} ⊕ {c}
    let S : Set (↥Kabc.1) := {x : ↥Kabc.1 | x.1 ≠ c}
    have hSlow : IsLowerSet S := fun v u huv hv huc => hv (by
      have hv' : v.1 ∈ ({a, b, c} : Set P) := v.2
      have hcv : c ≤ v.1 := huc ▸ huv
      rcases hv' with hva | hvb | hvc
      · exact (not_lt_of_ge hcv (hva ▸ hac)).elim
      · exact (not_lt_of_ge hcv (hvb ▸ hbc)).elim
      · exact hvc)
    have hsplit : LinExtSplit S = LinExt (↥Kabc.1) := by
      ext σ
      change (σ ∈ LinExt (↥Kabc.1) ∧ ∀ x ∈ S, σ x ≤ Nat.card S) ↔ σ ∈ LinExt (↥Kabc.1)
      rw [and_iff_left_iff_imp]; intro hσ x hx
      have hcardS : Nat.card S = 2 := by
        have e : ↥S ≃ ↥Kab.1 := {
          toFun := fun u => ⟨u.1.1, by
            rcases u.1.2 with h | h | h; exact Or.inl h; exact Or.inr h; exact (u.2 h).elim⟩
          invFun := fun u => ⟨⟨u.1, by rcases u.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩,
            fun huc => by rcases u.2 with h | h; exact hne_ac (h.symm.trans huc); exact hne_bc (h.symm.trans huc)⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl
        }
        rw [Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_pair hne_ab]
      have hcard3 : Nat.card (↥Kabc.1) = 3 := by
        rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp [hne_ab, hne_ac]),
          Set.ncard_pair hne_bc]
      let c' : ↥Kabc.1 := ⟨c, Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c))⟩
      have hxc : x < c' := by
        rcases x.2 with h | h | h
        · change x.1 < c; exact h ▸ hac
        · change x.1 < c; exact h ▸ hbc
        · exact (hx h).elim
      have hlt := linExt_strictMono hσ hxc
      have hc_le := (linExt_mem_Icc hσ c').2
      rw [hcard3] at hc_le; rw [hcardS]; omega
    have heq := extCount_linExtSplit hSlow
    rw [hsplit] at heq
    have h1 : extCount (↥S) = 2 := by
      have e : ↥S ≃o ↥Kab.1 := {
        toFun := fun u => ⟨u.1.1, by
          rcases u.1.2 with h | h | h; exact Or.inl h; exact Or.inr h; exact (u.2 h).elim⟩
        invFun := fun u => ⟨⟨u.1, by rcases u.2 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩,
          fun huc => by rcases u.2 with h | h; exact hne_ac (h.symm.trans huc); exact hne_bc (h.symm.trans huc)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_rel_iff' := Iff.rfl
      }
      rw [extCount_of_orderIso e, heab]
    have h2 : extCount (↥(Sᶜ : Set (↥Kabc.1))) = 1 := by
      have : Subsingleton ↥(Sᶜ : Set (↥Kabc.1)) := ⟨fun x y => by
        apply Subtype.ext; apply Subtype.ext
        have hx : x.1.1 = c := not_not.mp x.2
        have hy' : y.1.1 = c := not_not.mp y.2
        exact hx.trans hy'.symm⟩
      exact linExt_subsingleton_extCount
    rw [h1, h2, mul_one] at heq
    exact heq
  let N0 := idealWeight y ∅
  let Na := idealWeight y {a}
  let Nb := idealWeight y {b}
  let Nab := idealWeight y {a, b}
  let Nabc := idealWeight y {a, b, c}
  have hS : extCount P = N0 + Na + Nb + 2 * Nab + 2 * Nabc := by
    rw [extCount_eq_sum_ideals hy, huniv]
    rw [Finset.sum_insert hdist.1, Finset.sum_insert hdist.2.1, Finset.sum_insert hdist.2.2.1,
      Finset.sum_pair hdist.2.2.2, he0, hea, heb, heab, heabc]
    dsimp only [K0, Ka, Kb, Kab, Kabc, N0, Na, Nb, Nab, Nabc]; omega
  have hpa : pairCount a y = Na + 2 * Nab + 2 * Nabc := by
    rw [pairCount_incomp_min_eq_sum hy, huniv]
    have hfilt : ({K0, Ka, Kb, Kab, Kabc} : Finset (IdealOf Iy)).filter (fun K => a ∈ K.1) =
        {Ka, Kab, Kabc} := by
      ext K; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, ha⟩
        · exact ha.elim
        · exact Or.inl rfl
        · exact (hne_ab ha).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), Set.mem_singleton a⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Set.mem_insert a {b}⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), Set.mem_insert a {b, c}⟩
    rw [hfilt, Finset.sum_insert (fun h => hdist.2.1 (Finset.mem_insert_of_mem h)),
      Finset.sum_pair hdist.2.2.2, hea, heab, heabc]
    dsimp only [Ka, Kab, Kabc, Na, Nab, Nabc]; omega
  have hN0 : Na + Nb ≤ N0 := by
    have h := idealWeight_mono_two hy ∅ (Set.notMem_empty y)
      isLowerSet_empty hne_ab (by simp; exact fun h => haIy.1 (h ▸ le_rfl))
      (by simp; exact fun h => hbIy.1 (h ▸ le_rfl))
      (fun w hw => (ha_min w hw).elim) (fun w hw => (hb_min w hw).elim)
    rw [Set.empty_union, Set.empty_union] at h; exact h
  have hNb : Nab ≤ Nb := by
    have h := idealWeight_mono_one hy {b} (fun h => hbIy.1 (h ▸ le_rfl))
      Kb.2.2 (by rintro (h | h); exact hne_ab h; exact haIy.1 (h ▸ le_rfl))
      (fun w hw => (ha_min w hw).elim)
    rw [union_singleton_pair_comm a b] at h; exact h
  have hNab : Nabc ≤ Nab := by
    have h := idealWeight_mono_one hy {a, b}
      (by rintro (h | h); exact haIy.1 (h ▸ le_rfl); exact hbIy.1 (h ▸ le_rfl))
      Kab.2.2 (by rintro ((h | h) | h); exact hne_ac h.symm; exact hne_bc h.symm; exact hcIy.1 (h ▸ le_rfl))
      (fun w hw => by rcases hc_below w hw with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
    rw [union_pair_singleton a b c] at h; exact h
  omega

private lemma vee_three_thin_balanced {P : Type*} [Finite P] [PartialOrder P]
    {y a b c : P} (hy : ∀ z : P, ¬ z < y)
    (hno : ¬ HasBalancedPair P)
    (hthin : ∀ x : P, Set.ncard {z : P | ¬ x ≤ z ∧ ¬ z ≤ x} ≤ 3)
    (hIy : {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} = {a, b, c})
    (hab : a < b) (hac : a < c) (hbc : ¬ b ≤ c) (hcb : ¬ c ≤ b)
    (hgt : 2 * extCount P < 3 * pairCount a y) : False := by
  -- WLOG 2 * extCount P < 3 * pairCount b c (by symmetry of b and c)
  have hne_bc : b ≠ c := fun h => hbc (h ▸ le_rfl)
  have htot_bc : 2 * extCount P < 3 * pairCount b c ∨ 2 * extCount P < 3 * pairCount c b :=
    (canonical_total_order hno).1 b c hne_bc
  wlog hbc_gt : 2 * extCount P < 3 * pairCount b c generalizing b c
  · have hcb_gt : 2 * extCount P < 3 * pairCount c b := htot_bc.resolve_left hbc_gt
    have hIy' : {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} = {a, c, b} := by
      rw [hIy]; ext u; simp [or_comm]
    exact this hIy' hac hab hcb hbc hne_bc.symm htot_bc.symm hcb_gt
  let Iy : Set P := {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}
  have hne_ab : a ≠ b := hab.ne
  have hne_ac : a ≠ c := hac.ne
  have haIy : a ∈ Iy := by change a ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have hbIy : b ∈ Iy := by change b ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have hcIy : c ∈ Iy := by change c ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]; simp
  have ha_min : ∀ w : P, ¬ w < a := by
    intro w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le haIy
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy; rw [hIy] at hwIy
    rcases hwIy with rfl | rfl | rfl
    · exact lt_irrefl _ hw
    · exact not_lt_of_ge hab.le hw
    · exact not_lt_of_ge hac.le hw
  have hb_below : ∀ w : P, w < b → w = a := by
    intro w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le hbIy
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy; rw [hIy] at hwIy
    rcases hwIy with rfl | rfl | rfl
    · rfl
    · exact (lt_irrefl _ hw).elim
    · exact (hcb hw.le).elim
  have hc_below : ∀ w : P, w < c → w = a := by
    intro w hw
    have hwIy : w ∈ Iy := incomp_isLowerSet_of_min hy hw.le hcIy
    change w ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hwIy; rw [hIy] at hwIy
    rcases hwIy with rfl | rfl | rfl
    · rfl
    · exact (hbc hw.le).elim
    · exact (lt_irrefl _ hw).elim
  have hlow_check : ∀ K : Set P, K ⊆ Iy → (b ∈ K → a ∈ K) → (c ∈ K → a ∈ K) → IsLowerSet K := by
    intro K hK hba hca z w hwz hz
    rcases lt_or_eq_of_le hwz with hlt | rfl
    · have hzIy : z ∈ Iy := hK hz
      change z ∈ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u} at hzIy; rw [hIy] at hzIy
      rcases hzIy with rfl | rfl | rfl
      · exact (ha_min w hlt).elim
      · exact (hb_below w hlt) ▸ hba hz
      · exact (hc_below w hlt) ▸ hca hz
    · exact hz
  let K0 : IdealOf Iy := ⟨∅, Set.empty_subset _, hlow_check _ (Set.empty_subset _) (fun h => h.elim) (fun h => h.elim)⟩
  let Ka : IdealOf Iy := ⟨{a}, by intro x hx; exact hx ▸ haIy,
    hlow_check _ (by intro x hx; exact hx ▸ haIy) (fun h => (hne_ab h.symm).elim) (fun h => (hne_ac h.symm).elim)⟩
  let Kab : IdealOf Iy := ⟨{a, b}, by rintro x (rfl | rfl); exact haIy; exact hbIy,
    hlow_check _ (by rintro x (rfl | rfl); exact haIy; exact hbIy) (fun _ => Set.mem_insert a {b})
      (by rintro (h | h); exact (hne_ac h.symm).elim; exact (hne_bc h.symm).elim)⟩
  let Kac : IdealOf Iy := ⟨{a, c}, by rintro x (rfl | rfl); exact haIy; exact hcIy,
    hlow_check _ (by rintro x (rfl | rfl); exact haIy; exact hcIy)
      (by rintro (h | h); exact (hne_ab h.symm).elim; exact (hne_bc h).elim) (fun _ => Set.mem_insert a {c})⟩
  let Kabc : IdealOf Iy := ⟨{a, b, c}, by change ({a, b, c} : Set P) ⊆ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy],
    hlow_check _ (by change ({a, b, c} : Set P) ⊆ {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}; rw [hIy]) (fun _ => Set.mem_insert a {b, c}) (fun _ => Set.mem_insert a {b, c})⟩
  have : Fintype (IdealOf Iy) := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset (IdealOf Iy)) = {K0, Ka, Kab, Kac, Kabc} := by
    ext K
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases ha : a ∈ K.1 <;> by_cases hb : b ∈ K.1 <;> by_cases hc : c ∈ K.1
    · right; right; right; right; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this; exact this
      · rintro (rfl | rfl | rfl); exact ha; exact hb; exact hc
    · right; right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact Or.inl hua; exact Or.inr hub; exact (hc (huc ▸ hu)).elim
      · rintro (rfl | rfl); exact ha; exact hb
    · right; right; right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact Or.inl hua; exact (hb (hub ▸ hu)).elim; exact Or.inr huc
      · rintro (rfl | rfl); exact ha; exact hc
    · right; left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact hua; exact (hb (hub ▸ hu)).elim; exact (hc (huc ▸ hu)).elim
      · intro hu; rw [Set.mem_singleton_iff.mp hu]; exact ha
    · exact (ha (K.2.2 hab.le hb)).elim
    · exact (ha (K.2.2 hab.le hb)).elim
    · exact (ha (K.2.2 hac.le hc)).elim
    · left; apply Subtype.ext; ext u; constructor
      · intro hu; have := K.2.1 hu; change u ∈ {v : P | ¬ v ≤ y ∧ ¬ y ≤ v} at this; rw [hIy] at this
        rcases this with hua | hub | huc; exact (ha (hua ▸ hu)).elim; exact (hb (hub ▸ hu)).elim; exact (hc (huc ▸ hu)).elim
      · intro hu; exact hu.elim
  have hdist : K0 ∉ ({Ka, Kab, Kac, Kabc} : Finset (IdealOf Iy)) ∧
      Ka ∉ ({Kab, Kac, Kabc} : Finset (IdealOf Iy)) ∧
      Kab ∉ ({Kac, Kabc} : Finset (IdealOf Iy)) ∧ Kac ≠ Kabc := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(ideal_ne_of_mem (Set.mem_singleton a) (Set.notMem_empty a)).symm,
        (ideal_ne_of_mem (Set.mem_insert a {b}) (Set.notMem_empty a)).symm,
        (ideal_ne_of_mem (Set.mem_insert a {c}) (Set.notMem_empty a)).symm,
        (ideal_ne_of_mem (Set.mem_insert a {b, c}) (Set.notMem_empty a)).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_singleton b)) (fun (h : b ∈ ({a} : Set P)) => hne_ab h.symm)).symm,
        (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_singleton c)) (fun (h : c ∈ ({a} : Set P)) => hne_ac h.symm)).symm,
        (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_insert b {c})) (fun (h : b ∈ ({a} : Set P)) => hne_ab h.symm)).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_singleton b))
          (by rintro (h | h); exact hne_ab h.symm; exact hne_bc h),
        (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))
          (by rintro (h | h); exact hne_ac h.symm; exact hne_bc h.symm)).symm⟩
    · exact (ideal_ne_of_mem (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
        (by rintro (h | h); exact hne_ab h.symm; exact hne_bc h)).symm
  have he0 : extCount (↥K0.1) = 1 := extCount_eq_one_of_total (fun x => x.2.elim)
  have hea : extCount (↥Ka.1) = 1 := extCount_eq_one_of_total (fun x y => by
    left; exact ((Set.mem_singleton_iff.mp x.2).trans (Set.mem_singleton_iff.mp y.2).symm).le)
  have heab : extCount (↥Kab.1) = 1 := extCount_eq_one_of_total (fun x y => by
    rcases x.2 with hx | hx <;> rcases y.2 with hy' | hy'
    · left; change x.1 ≤ y.1; rw [hx, hy']
    · left; change x.1 ≤ y.1; rw [hx, hy']; exact hab.le
    · right; change y.1 ≤ x.1; rw [hx, hy']; exact hab.le
    · left; change x.1 ≤ y.1; rw [hx, hy'])
  have heac : extCount (↥Kac.1) = 1 := extCount_eq_one_of_total (fun x y => by
    rcases x.2 with hx | hx <;> rcases y.2 with hy' | hy'
    · left; change x.1 ≤ y.1; rw [hx, hy']
    · left; change x.1 ≤ y.1; rw [hx, hy']; exact hac.le
    · right; change y.1 ≤ x.1; rw [hx, hy']; exact hac.le
    · left; change x.1 ≤ y.1; rw [hx, hy'])
  have heabc : extCount (↥Kabc.1) = 2 := by
    let a' : ↥Kabc.1 := ⟨a, Set.mem_insert a {b, c}⟩
    have ha'_min : ∀ z : ↥Kabc.1, ¬ z < a' := fun z hz => ha_min z.1 hz
    have hunion : LinExt (↥Kabc.1) = {σ ∈ LinExt (↥Kabc.1) | σ a' = 1} := by
      ext σ; change σ ∈ LinExt (↥Kabc.1) ↔ (σ ∈ LinExt (↥Kabc.1) ∧ σ a' = 1)
      rw [iff_self_and]; intro hσ
      have hcard : Nat.card (↥Kabc.1) = 3 := by
        rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp [hne_ab, hne_ac]),
          Set.ncard_pair hne_bc]
      have h1 : 1 ∈ Set.range σ := by rw [hσ, hcard]; exact ⟨le_rfl, by omega⟩
      obtain ⟨z, hz⟩ := h1
      rcases z.2 with hza | hzb | hzc
      · have : z = a' := Subtype.ext hza; exact this ▸ hz
      · have hlt : a' < z := by change a < z.1; exact hzb ▸ hab
        have := linExt_strictMono hσ hlt; have := (linExt_mem_Icc hσ a').1; omega
      · have hlt : a' < z := by change a < z.1; exact hzc ▸ hac
        have := linExt_strictMono hσ hlt; have := (linExt_mem_Icc hσ a').1; omega
    have heq : extCount (↥Kabc.1) = extCount (↥(({a'} : Set (↥Kabc.1))ᶜ : Set (↥Kabc.1))) := by
      change (LinExt (↥Kabc.1)).ncard = _
      rw [hunion, min_first_extCount ha'_min]
    rw [heq]
    let b' : ↥(({a'} : Set (↥Kabc.1))ᶜ : Set (↥Kabc.1)) :=
      ⟨⟨b, Set.mem_insert_of_mem a (Set.mem_insert b {c})⟩, fun h => hne_ab (congrArg Subtype.val h).symm⟩
    let c' : ↥(({a'} : Set (↥Kabc.1))ᶜ : Set (↥Kabc.1)) :=
      ⟨⟨c, Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c))⟩,
        fun h => hne_ac (congrArg Subtype.val h).symm⟩
    exact extCount_antichain2 (a := b') (b := c') hbc hcb (by
      ext x; simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      rcases x.1.2 with hxa | hxb | hxc
      · exact (x.2 (Subtype.ext hxa)).elim
      · left; exact Subtype.ext (Subtype.ext hxb)
      · right; exact Subtype.ext (Subtype.ext hxc))
  let N0 := idealWeight y ∅
  let Na := idealWeight y {a}
  let Nab := idealWeight y {a, b}
  let Nac := idealWeight y {a, c}
  let Nabc := idealWeight y {a, b, c}
  have hS : extCount P = N0 + Na + Nab + Nac + 2 * Nabc := by
    rw [extCount_eq_sum_ideals hy, huniv]
    rw [Finset.sum_insert hdist.1, Finset.sum_insert hdist.2.1, Finset.sum_insert hdist.2.2.1,
      Finset.sum_pair hdist.2.2.2, he0, hea, heab, heac, heabc]
    dsimp only [K0, Ka, Kab, Kac, Kabc, N0, Na, Nab, Nac, Nabc]; omega
  have hpa : pairCount a y = Na + Nab + Nac + 2 * Nabc := by
    rw [pairCount_incomp_min_eq_sum hy, huniv]
    have hfilt : ({K0, Ka, Kab, Kac, Kabc} : Finset (IdealOf Iy)).filter (fun K => a ∈ K.1) =
        {Ka, Kab, Kac, Kabc} := by
      ext K; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, ha⟩
        · exact ha.elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), Set.mem_singleton a⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Set.mem_insert a {b}⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Set.mem_insert a {c}⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), Set.mem_insert a {b, c}⟩
    rw [hfilt, Finset.sum_insert hdist.2.1, Finset.sum_insert hdist.2.2.1,
      Finset.sum_pair hdist.2.2.2, hea, heab, heac, heabc]
    dsimp only [Ka, Kab, Kac, Kabc, Na, Nab, Nac, Nabc]; omega
  -- Decompose pairCount b c across the 5 ideals of Iy!
  let Q0 := ↥((∅ ∪ {y} : Set P)ᶜ : Set P)
  let Qa := ↥(({a} ∪ {y} : Set P)ᶜ : Set P)
  have hb0 : b ∉ (∅ ∪ {y} : Set P) := by simp; exact fun h => hbIy.1 (h ▸ le_rfl)
  have hc0 : c ∉ (∅ ∪ {y} : Set P) := by simp; exact fun h => hcIy.1 (h ▸ le_rfl)
  have hba' : b ∉ ({a} ∪ {y} : Set P) := by rintro (h | h); exact hne_ab h.symm; exact hbIy.1 (h ▸ le_rfl)
  have hca' : c ∉ ({a} ∪ {y} : Set P) := by rintro (h | h); exact hne_ac h.symm; exact hcIy.1 (h ▸ le_rfl)
  let X0 := pairCount (⟨b, hb0⟩ : Q0) ⟨c, hc0⟩
  let X1 := pairCount (⟨b, hba'⟩ : Qa) ⟨c, hca'⟩
  -- Compute pairCount b c = X0 + X1 + Nab + Nabc
  have hpbc : pairCount b c = X0 + X1 + Nab + Nabc := by
    let e := minIdealDecompEquiv hy
    -- Partition {σ ∈ LinExt P | σ b < σ c} by (e σ).1 ∈ {K0, Ka, Kab, Kac, Kabc}
    let fbc (K : IdealOf Iy) : Set (LinExt (↥K.1) × LinExt (↥((K.1 ∪ {y})ᶜ : Set P))) :=
      {p | (minIdealDecompInvFun hy ⟨K, p⟩).1 b < (minIdealDecompInvFun hy ⟨K, p⟩).1 c}
    have : ∀ K : IdealOf Iy, Fintype (LinExt (↥K.1)) := fun K => (linExt_finite _).fintype
    have : ∀ K : IdealOf Iy, Fintype (LinExt (↥((K.1 ∪ {y})ᶜ : Set P))) :=
      fun K => (linExt_finite _).fintype
    have : Fintype (LinExt P) := (linExt_finite P).fintype
    have e_sub : {σ ∈ LinExt P | σ b < σ c} ≃
        {q : Σ K : IdealOf Iy, LinExt (↥K.1) × LinExt (↥((K.1 ∪ {y})ᶜ : Set P)) // q.2 ∈ fbc q.1} := {
      toFun := fun ⟨σ, hσ, hlt⟩ => ⟨e ⟨σ, hσ⟩, by
        change (e.symm (e ⟨σ, hσ⟩)).1 b < (e.symm (e ⟨σ, hσ⟩)).1 c
        rw [e.symm_apply_apply]; exact hlt⟩
      invFun := fun ⟨q, hq⟩ => ⟨(e.symm q).1, (e.symm q).2, hq⟩
      left_inv := fun ⟨σ, hσ, _⟩ => by
        apply Subtype.ext
        change (e.symm (e ⟨σ, hσ⟩)).1 = σ
        exact congrArg Subtype.val (e.symm_apply_apply ⟨σ, hσ⟩)
      right_inv := fun ⟨q, _⟩ => by
        apply Subtype.ext
        exact e.apply_symm_apply q
    }
    have hsum_bc : pairCount b c = ∑ K : IdealOf Iy, (fbc K).ncard := by
      unfold pairCount
      rw [← Nat.card_coe_set_eq, Nat.card_congr e_sub, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun K _ => ?_)
      have : Fintype (↥(fbc K)) := Fintype.ofFinite _
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hsum_bc, huniv]
    rw [Finset.sum_insert hdist.1, Finset.sum_insert hdist.2.1, Finset.sum_insert hdist.2.2.1,
      Finset.sum_pair hdist.2.2.2]
    have hf0 : (fbc K0).ncard = X0 := by
      have hset : fbc K0 = Set.univ ×ˢ {σ₂ : LinExt Q0 | σ₂.1 ⟨b, hb0⟩ < σ₂.1 ⟨c, hc0⟩} := by
        ext ⟨σ₁, σ₂⟩
        change ((minIdealDecompInvFun hy ⟨K0, σ₁, σ₂⟩).1 b < (minIdealDecompInvFun hy ⟨K0, σ₁, σ₂⟩).1 c) ↔
          (σ₁ ∈ Set.univ ∧ σ₂.1 ⟨b, hb0⟩ < σ₂.1 ⟨c, hc0⟩)
        rw [minIdealDecompInvFun_apply_not_mem hy K0 σ₁ σ₂ hb0,
          minIdealDecompInvFun_apply_not_mem hy K0 σ₁ σ₂ hc0]
        simp only [Set.mem_univ, true_and]
        exact Nat.add_lt_add_iff_left
      rw [hset, Set.ncard_prod, Set.ncard_univ, Nat.card_coe_set_eq]
      change extCount (↥K0.1) * _ = X0
      rw [he0, one_mul]
      dsimp only [X0, pairCount]
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      refine Nat.card_congr ?_
      exact {
        toFun := fun ⟨⟨σ, hσ⟩, hlt⟩ => ⟨σ, hσ, hlt⟩
        invFun := fun ⟨σ, hσ, hlt⟩ => ⟨⟨σ, hσ⟩, hlt⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl
      }
    have hfa : (fbc Ka).ncard = X1 := by
      have hset : fbc Ka = Set.univ ×ˢ {σ₂ : LinExt Qa | σ₂.1 ⟨b, hba'⟩ < σ₂.1 ⟨c, hca'⟩} := by
        ext ⟨σ₁, σ₂⟩
        change ((minIdealDecompInvFun hy ⟨Ka, σ₁, σ₂⟩).1 b < (minIdealDecompInvFun hy ⟨Ka, σ₁, σ₂⟩).1 c) ↔
          (σ₁ ∈ Set.univ ∧ σ₂.1 ⟨b, hba'⟩ < σ₂.1 ⟨c, hca'⟩)
        rw [minIdealDecompInvFun_apply_not_mem hy Ka σ₁ σ₂ hba',
          minIdealDecompInvFun_apply_not_mem hy Ka σ₁ σ₂ hca']
        simp only [Set.mem_univ, true_and]
        exact Nat.add_lt_add_iff_left
      rw [hset, Set.ncard_prod, Set.ncard_univ, Nat.card_coe_set_eq]
      change extCount (↥Ka.1) * _ = X1
      rw [hea, one_mul]
      dsimp only [X1, pairCount]
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      refine Nat.card_congr ?_
      exact {
        toFun := fun ⟨⟨σ, hσ⟩, hlt⟩ => ⟨σ, hσ, hlt⟩
        invFun := fun ⟨σ, hσ, hlt⟩ => ⟨⟨σ, hσ⟩, hlt⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl
      }
    have hfab : (fbc Kab).ncard = Nab := by
      have hb_in : b ∈ Kab.1 := Set.mem_insert_of_mem a (Set.mem_singleton b)
      have hc_out : c ∉ Kab.1 ∪ {y} := by
        rintro ((h | h) | h); exact hne_ac h.symm; exact hne_bc h.symm; exact hcIy.1 (h ▸ le_rfl)
      have hset : fbc Kab = Set.univ := by
        ext ⟨σ₁, σ₂⟩
        change ((minIdealDecompInvFun hy ⟨Kab, σ₁, σ₂⟩).1 b < (minIdealDecompInvFun hy ⟨Kab, σ₁, σ₂⟩).1 c) ↔ True
        rw [iff_true, minIdealDecompInvFun_apply_mem hy Kab σ₁ σ₂ hb_in,
          minIdealDecompInvFun_apply_not_mem hy Kab σ₁ σ₂ hc_out]
        have h1 := (linExt_mem_Icc σ₁.2 ⟨b, hb_in⟩).2
        have h2 := (linExt_mem_Icc σ₂.2 ⟨c, hc_out⟩).1
        have hle : Nat.card (↥Kab.1) ≤ Nat.card (↥(Kab.1 ∪ {y} : Set P)) := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
          exact Set.ncard_le_ncard Set.subset_union_left (Set.toFinite _)
        omega
      rw [hset, Set.ncard_univ, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      change extCount (↥Kab.1) * Nab = Nab
      rw [heab, one_mul]
    have hfac : (fbc Kac).ncard = 0 := by
      have hc_in : c ∈ Kac.1 := Set.mem_insert_of_mem a (Set.mem_singleton c)
      have hb_out : b ∉ Kac.1 ∪ {y} := by
        rintro ((h | h) | h); exact hne_ab h.symm; exact hne_bc h; exact hbIy.1 (h ▸ le_rfl)
      have hset : fbc Kac = ∅ := by
        ext ⟨σ₁, σ₂⟩
        change ((minIdealDecompInvFun hy ⟨Kac, σ₁, σ₂⟩).1 b < (minIdealDecompInvFun hy ⟨Kac, σ₁, σ₂⟩).1 c) ↔ False
        rw [iff_false, not_lt, minIdealDecompInvFun_apply_mem hy Kac σ₁ σ₂ hc_in,
          minIdealDecompInvFun_apply_not_mem hy Kac σ₁ σ₂ hb_out]
        have h1 := (linExt_mem_Icc σ₁.2 ⟨c, hc_in⟩).2
        have h2 := (linExt_mem_Icc σ₂.2 ⟨b, hb_out⟩).1
        have hle : Nat.card (↥Kac.1) ≤ Nat.card (↥(Kac.1 ∪ {y} : Set P)) := by
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
          exact Set.ncard_le_ncard Set.subset_union_left (Set.toFinite _)
        omega
      rw [hset, Set.ncard_empty]
    have hfabc : (fbc Kabc).ncard = Nabc := by
      have hb_in : b ∈ Kabc.1 := Set.mem_insert_of_mem a (Set.mem_insert b {c})
      have hc_in : c ∈ Kabc.1 := Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c))
      have hset : fbc Kabc =
          {σ₁ : LinExt (↥Kabc.1) | σ₁.1 ⟨b, hb_in⟩ < σ₁.1 ⟨c, hc_in⟩} ×ˢ Set.univ := by
        ext ⟨σ₁, σ₂⟩
        change ((minIdealDecompInvFun hy ⟨Kabc, σ₁, σ₂⟩).1 b < (minIdealDecompInvFun hy ⟨Kabc, σ₁, σ₂⟩).1 c) ↔
          (σ₁.1 ⟨b, hb_in⟩ < σ₁.1 ⟨c, hc_in⟩ ∧ σ₂ ∈ Set.univ)
        rw [minIdealDecompInvFun_apply_mem hy Kabc σ₁ σ₂ hb_in,
          minIdealDecompInvFun_apply_mem hy Kabc σ₁ σ₂ hc_in]
        simp only [Set.mem_univ, and_true]
      rw [hset, Set.ncard_prod, Set.ncard_univ, Nat.card_coe_set_eq]
      -- In Kabc (a < b, a < c, b ∥ c), exactly 1 of the 2 linear extensions has b < c!
      have hp1 : ({σ₁ : LinExt (↥Kabc.1) | σ₁.1 ⟨b, hb_in⟩ < σ₁.1 ⟨c, hc_in⟩}).ncard = 1 := by
        have h1 : pairCount (⟨b, hb_in⟩ : ↥Kabc.1) ⟨c, hc_in⟩ = 1 := by
          let aK : ↥Kabc.1 := ⟨a, Set.mem_insert a {b, c}⟩
          let bK : ↥Kabc.1 := ⟨b, hb_in⟩
          let cK : ↥Kabc.1 := ⟨c, hc_in⟩
          have hbcK : bK ≠ cK := fun h => hne_bc (congrArg Subtype.val h)
          have habK : aK ≠ bK := fun h => hne_ab (congrArg Subtype.val h)
          have hacK : aK ≠ cK := fun h => hne_ac (congrArg Subtype.val h)
          let swFun : ↥Kabc.1 → ↥Kabc.1 :=
            fun x => if x = bK then cK else if x = cK then bK else x
          have hswa : swFun aK = aK := by
            dsimp only [swFun]; rw [if_neg habK, if_neg hacK]
          have hswb : swFun bK = cK := by
            dsimp only [swFun]; rw [if_pos rfl]
          have hswc : swFun cK = bK := by
            dsimp only [swFun]; rw [if_neg hbcK.symm, if_pos rfl]
          have hinv : ∀ x : ↥Kabc.1, swFun (swFun x) = x := by
            intro x
            rcases x.2 with h | h | h
            · have hx : x = aK := Subtype.ext h; rw [hx, hswa, hswa]
            · have hx : x = bK := Subtype.ext h; rw [hx, hswb, hswc]
            · have hx : x = cK := Subtype.ext h; rw [hx, hswc, hswb]
          let sw : ↥Kabc.1 ≃o ↥Kabc.1 := {
            toFun := swFun
            invFun := swFun
            left_inv := hinv
            right_inv := hinv
            map_rel_iff' := by
              intro x z
              change swFun x ≤ swFun z ↔ x ≤ z
              have hx_cases : x = aK ∨ x = bK ∨ x = cK := by
                rcases x.2 with h | h | h
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr (Or.inl (Subtype.ext h))
                · exact Or.inr (Or.inr (Subtype.ext h))
              have hz_cases : z = aK ∨ z = bK ∨ z = cK := by
                rcases z.2 with h | h | h
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr (Or.inl (Subtype.ext h))
                · exact Or.inr (Or.inr (Subtype.ext h))
              rcases hx_cases with rfl | rfl | rfl <;> rcases hz_cases with rfl | rfl | rfl
              · rw [hswa]
              · rw [hswa, hswb]; exact iff_of_true hac.le hab.le
              · rw [hswa, hswc]; exact iff_of_true hab.le hac.le
              · rw [hswb, hswa]; exact iff_of_false (not_le_of_gt hac) (not_le_of_gt hab)
              · rw [hswb]; exact iff_of_true le_rfl le_rfl
              · rw [hswb, hswc]; exact iff_of_false hcb hbc
              · rw [hswc, hswa]; exact iff_of_false (not_le_of_gt hab) (not_le_of_gt hac)
              · rw [hswc, hswb]; exact iff_of_false hbc hcb
              · rw [hswc]; exact iff_of_true le_rfl le_rfl
          }
          have hsym := pairCount_of_orderIso sw bK cK
          change pairCount bK cK = pairCount (swFun bK) (swFun cK) at hsym
          rw [hswb, hswc] at hsym
          have hsum := pairCount_add_pairCount hbcK
          rw [heabc] at hsum
          change pairCount bK cK = 1
          omega
        rw [← h1]
        dsimp only [pairCount]
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        refine Nat.card_congr ?_
        exact {
          toFun := fun ⟨⟨σ, hσ⟩, hlt⟩ => ⟨σ, hσ, hlt⟩
          invFun := fun ⟨σ, hσ, hlt⟩ => ⟨⟨σ, hσ⟩, hlt⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl
        }
      rw [hp1, one_mul]
      rfl
    rw [hf0, hfa, hfab, hfac, hfabc]
    omega
  -- Monotonicity + 3-thin insertion bounds!
  have hN0 : Na ≤ N0 := by
    have h := idealWeight_mono_one hy ∅ (Set.notMem_empty y) isLowerSet_empty
      (by simp; exact fun h => haIy.1 (h ▸ le_rfl)) (fun w hw => (ha_min w hw).elim)
    rw [Set.empty_union] at h; exact h
  have hNa : Nab + Nac ≤ Na := by
    have h := idealWeight_mono_two hy {a} (fun h => haIy.1 (h ▸ le_rfl))
      Ka.2.2 hne_bc (by rintro (h | h); exact hne_ab h.symm; exact hbIy.1 (h ▸ le_rfl))
      (by rintro (h | h); exact hne_ac h.symm; exact hcIy.1 (h ▸ le_rfl))
      (fun w hw => hb_below w hw) (fun w hw => hc_below w hw)
    rw [union_singleton_pair a b, union_singleton_pair a c] at h; exact h
  have hNac : Nabc ≤ Nac := by
    have h := idealWeight_mono_one hy {a, c}
      (by rintro (h | h); exact haIy.1 (h ▸ le_rfl); exact hcIy.1 (h ▸ le_rfl))
      Kac.2.2 (by rintro ((h | h) | h); exact hne_ab h.symm; exact hne_bc h; exact hbIy.1 (h ▸ le_rfl))
      (fun w hw => Set.mem_insert_iff.mpr (Or.inl (hb_below w hw)))
    rw [union_pair_singleton_mid a b c] at h; exact h
  -- 3-thin insertion bounds: Na ≤ 3 * Nac (y ∥ c outside Qa) and Nab ≤ 2 * Nabc (y, b ∥ c outside Qab)
  have hNa_ins : Na ≤ 3 * Nac := by
    have h := idealWeight_le_insert (y := y) (z := c) (k := 3) {a} (hthin c)
      hca' (fun w hw => hc_below w hw) {y} (by intro u hu; exact Or.inr hu)
      (by intro u hu; rw [Set.mem_singleton_iff.mp hu]; exact hcIy)
    rw [Set.ncard_singleton, union_singleton_pair a c] at h
    exact h
  have hNab_ins : Nab ≤ 2 * Nabc := by
    have hby : b ≠ y := fun h => hbIy.1 (h ▸ le_rfl)
    have h := idealWeight_le_insert (y := y) (z := c) (k := 3) {a, b} (hthin c)
      (by rintro ((h | h) | h); exact hne_ac h.symm; exact hne_bc h.symm; exact hcIy.1 (h ▸ le_rfl))
      (fun w hw => Set.mem_insert_iff.mpr (Or.inl (hc_below w hw))) {b, y}
      (by rintro u (hub | huy)
          · rw [hub]; exact Or.inl (Set.mem_insert_of_mem a (Set.mem_singleton b))
          · rw [huy]; exact Or.inr rfl)
      (by rintro u (hub | huy)
          · rw [hub]; exact ⟨hcb, hbc⟩
          · rw [huy]; exact hcIy)
    rw [Set.ncard_pair hby, union_pair_singleton a b c] at h
    exact h
  -- X1 ≤ Na - Nac (since c is minimal in Qa and extensions starting with c have c < b)
  have hX1_le : X1 + Nac ≤ Na := by
    let bQ : Qa := ⟨b, hba'⟩
    let cQ : Qa := ⟨c, hca'⟩
    have hcQ_min : ∀ w : Qa, ¬ w < cQ := fun w hw => w.2 (Or.inl (hc_below w.1 hw))
    have h1 := min_pairCount_ge_compl hcQ_min (show bQ ≠ cQ from fun h => hne_bc (congrArg Subtype.val h))
    have h2 := pairCount_add_pairCount (show bQ ≠ cQ from fun h => hne_bc (congrArg Subtype.val h))
    have heq : extCount (↥(({cQ} : Set Qa)ᶜ : Set Qa)) = Nac := by
      dsimp only [Nac, idealWeight]
      have e : ↥(({cQ} : Set Qa)ᶜ : Set Qa) ≃o ↥(({a, c} ∪ {y} : Set P)ᶜ : Set P) := {
        toFun := fun x => ⟨x.1.1, by
          rintro ((hxa | hxc) | hxy)
          · exact x.1.2 (Or.inl hxa)
          · exact x.2 (Subtype.ext hxc)
          · exact x.1.2 (Or.inr hxy)⟩
        invFun := fun x => ⟨⟨x.1, by rintro (hxa | hxy); exact x.2 (Or.inl (Or.inl hxa)); exact x.2 (Or.inr hxy)⟩,
          fun h => x.2 (Or.inl (Or.inr (congrArg Subtype.val h)))⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_rel_iff' := Iff.rfl
      }
      exact extCount_of_orderIso e
    rw [heq] at h1
    change X1 + pairCount cQ bQ = Na at h2
    omega
  -- N0 - X0 ≥ Na - X1 (via first-element restriction at a in Q0!)
  have hX0_le : X0 + Na ≤ N0 + X1 := by
    have ha0 : a ∉ (∅ ∪ {y} : Set P) := by simp; exact fun h => haIy.1 (h ▸ le_rfl)
    let a0 : Q0 := ⟨a, ha0⟩
    let b0 : Q0 := ⟨b, hb0⟩
    let c0 : Q0 := ⟨c, hc0⟩
    have ha0_min : ∀ w : Q0, ¬ w < a0 := fun w hw => ha_min w.1 hw
    have hcb_le := min_first_pairCount_le ha0_min
      (show c0 ≠ a0 from fun h => hne_ac (congrArg Subtype.val h).symm)
      (show b0 ≠ a0 from fun h => hne_ab (congrArg Subtype.val h).symm)
    let e : ↥(({a0} : Set Q0)ᶜ : Set Q0) ≃o Qa := {
      toFun := fun x => ⟨x.1.1, by
        rintro (hxa | hxy); exact x.2 (Subtype.ext hxa); exact x.1.2 (Or.inr hxy)⟩
      invFun := fun x => ⟨⟨x.1, by rintro (h | hxy); exact h.elim; exact x.2 (Or.inr hxy)⟩,
        fun h => x.2 (Or.inl (congrArg Subtype.val h))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_rel_iff' := Iff.rfl
    }
    have hpc_eq : pairCount (⟨c0, show c0 ≠ a0 from fun h => hne_ac (congrArg Subtype.val h).symm⟩ :
          ↥(({a0} : Set Q0)ᶜ : Set Q0))
        ⟨b0, show b0 ≠ a0 from fun h => hne_ab (congrArg Subtype.val h).symm⟩ =
        pairCount (⟨c, hca'⟩ : Qa) ⟨b, hba'⟩ :=
      pairCount_of_orderIso e
        ⟨c0, show c0 ≠ a0 from fun h => hne_ac (congrArg Subtype.val h).symm⟩
        ⟨b0, show b0 ≠ a0 from fun h => hne_ab (congrArg Subtype.val h).symm⟩
    rw [hpc_eq] at hcb_le
    have hs0 := pairCount_add_pairCount (show b0 ≠ c0 from fun h => hne_bc (congrArg Subtype.val h))
    have hsa := pairCount_add_pairCount (show (⟨b, hba'⟩ : Qa) ≠ ⟨c, hca'⟩ from fun h => hne_bc (congrArg Subtype.val h))
    change X0 + pairCount c0 b0 = N0 at hs0
    change X1 + pairCount (⟨c, hca'⟩ : Qa) ⟨b, hba'⟩ = Na at hsa
    omega
  omega

private lemma three_thin_balanced {P : Type*} [Finite P] [PartialOrder P]
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hind : ∀ I : Set P, I.Nonempty → I ≠ Set.univ → IsLowerSet I → ∃ a ∈ I, ∃ b ∉ I, ¬ a ≤ b)
    (hthin : ∀ x : P, Set.ncard {z : P | ¬ x ≤ z ∧ ¬ z ≤ x} ≤ 3) :
    HasBalancedPair P := by
  by_contra hno
  have : Nonempty P := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; exact hnt ⟨fun a => hempty.elim a⟩
  obtain ⟨x₁, hx₁_min, hx₁_gt⟩ := exists_canonical_min hno
  obtain ⟨y, hy_min, hxy, hyx⟩ := exists_incomp_min hnt hind x₁ hx₁_min
  let Iy : Set P := {u : P | ¬ u ≤ y ∧ ¬ y ≤ u}
  have hx₁_Iy : x₁ ∈ Iy := ⟨hxy, hyx⟩
  have hx₁_ne : y ≠ x₁ := fun h => hxy (h ▸ le_rfl)
  have hgt_x1 : 2 * extCount P < 3 * pairCount x₁ y := hx₁_gt y hx₁_ne
  by_cases hch : ∀ a b : P, a ∈ Iy → b ∈ Iy → a ≤ b ∨ b ≤ a
  · exact hno (chain_ideal_balanced hy_min hx₁_Iy hgt_x1 hch)
  push Not at hch
  obtain ⟨u, v, huIy, hvIy, huv, hvu⟩ := hch
  have huv_ne : u ≠ v := fun h => huv (h ▸ le_rfl)
  have hcard_le : Iy.ncard ≤ 3 := by
    have hsym : Iy = {z : P | ¬ y ≤ z ∧ ¬ z ≤ y} := by ext z; simp [Iy, and_comm]
    rw [hsym]; exact hthin y
  have hsub2 : ({u, v} : Set P) ⊆ Iy := by rintro z (rfl | rfl); exact huIy; exact hvIy
  have hcard_ge2 : 2 ≤ Iy.ncard := by
    rw [← Set.ncard_pair huv_ne]
    exact Set.ncard_le_ncard hsub2 (Set.toFinite Iy)
  have hcard_cases : Iy.ncard = 2 ∨ Iy.ncard = 3 := by omega
  rcases hcard_cases with h2 | h3
  · have hIy_eq : Iy = {u, v} :=
      (Set.eq_of_subset_of_ncard_le hsub2 (by rw [h2, Set.ncard_pair huv_ne]) (Set.toFinite Iy)).symm
    have hx₁_uv : x₁ = u ∨ x₁ = v := by
      have : x₁ ∈ ({u, v} : Set P) := hIy_eq ▸ hx₁_Iy
      exact this
    rcases hx₁_uv with hx1 | hx1
    · exact antichain2_ideal_balanced hy_min hIy_eq huv hvu (hx1 ▸ hgt_x1)
    · have hIy_eq' : Iy = {v, u} := by rw [hIy_eq]; ext z; simp [or_comm]
      exact antichain2_ideal_balanced hy_min hIy_eq' hvu huv (hx1 ▸ hgt_x1)
  · -- Iy has 3 elements: {u, v, w} with u ∥ v
    have hdiff_ne : (Iy \ {u, v}).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]
      have hnc : (Iy \ {u, v}).ncard + ({u, v} : Set P).ncard = Iy.ncard := by
        rw [← Set.ncard_union_eq Set.disjoint_sdiff_left (Set.toFinite _) (Set.toFinite _),
          Set.sdiff_union_of_subset hsub2]
      rw [Set.ncard_pair huv_ne, h3] at hnc
      omega
    obtain ⟨w, hwIy, hwnuv⟩ := hdiff_ne
    have hwu : w ≠ u := fun h => hwnuv (Or.inl h)
    have hwv : w ≠ v := fun h => hwnuv (Or.inr h)
    have hsub3 : ({u, v, w} : Set P) ⊆ Iy := by
      rintro z (rfl | rfl | rfl); exact huIy; exact hvIy; exact hwIy
    have hIy_eq : Iy = {u, v, w} := by
      have hc3 : ({u, v, w} : Set P).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [huv_ne, hwu.symm]), Set.ncard_pair hwv.symm]
      exact (Set.eq_of_subset_of_ncard_le hsub3 (by rw [h3, hc3]) (Set.toFinite Iy)).symm
    have hx₁_uvw : x₁ = u ∨ x₁ = v ∨ x₁ = w := by
      have : x₁ ∈ ({u, v, w} : Set P) := hIy_eq ▸ hx₁_Iy
      exact this
    -- Classify comparisons between w and {u, v}
    by_cases hwu_le : w ≤ u
    · have hwu_lt : w < u := lt_of_le_of_ne hwu_le hwu
      by_cases hwv_le : w ≤ v
      · -- V: w < u, w < v, u ∥ v
        have hwv_lt : w < v := lt_of_le_of_ne hwv_le hwv
        have hIy' : Iy = {w, u, v} := by rw [hIy_eq]; ext z; simp [or_left_comm, or_comm]
        have hx₁_w : x₁ = w := by
          rcases hx₁_uvw with hx1 | hx1 | hx1
          · exact (hx₁_min w (hx1 ▸ hwu_lt)).elim
          · exact (hx₁_min w (hx1 ▸ hwv_lt)).elim
          · exact hx1
        exact vee_three_thin_balanced hy_min hno hthin hIy' hwu_lt hwv_lt huv hvu (hx₁_w ▸ hgt_x1)
      · -- 2+1: w < u, v ∥ w, v ∥ u (note v ≤ w impossible since then v ≤ u)
        have hvw_nle : ¬ v ≤ w := fun h => hvu (h.trans hwu_le)
        have hIy' : Iy = {w, u, v} := by rw [hIy_eq]; ext z; simp [or_left_comm, or_comm]
        have hgt' : 2 * extCount P < 3 * pairCount w y ∨ 2 * extCount P < 3 * pairCount v y := by
          rcases hx₁_uvw with hx1 | hx1 | hx1
          · exact (hx₁_min w (hx1 ▸ hwu_lt)).elim
          · exact Or.inr (hx1 ▸ hgt_x1)
          · exact Or.inl (hx1 ▸ hgt_x1)
        exact twoPlusOne_ideal_balanced hy_min hno hIy' hwu_lt hwv_le hvw_nle huv hvu hgt'
    · by_cases huw_le : u ≤ w
      · have huw_lt : u < w := lt_of_le_of_ne huw_le hwu.symm
        by_cases hvw_le : v ≤ w
        · -- Lambda: u < w, v < w, u ∥ v
          have hvw_lt : v < w := lt_of_le_of_ne hvw_le hwv.symm
          rcases hx₁_uvw with hx1 | hx1 | hx1
          · exact lambda_ideal_balanced hy_min hIy_eq huv hvu huw_lt hvw_lt (hx1 ▸ hgt_x1)
          · have hIy' : Iy = {v, u, w} := by rw [hIy_eq]; ext z; simp [or_left_comm]
            exact lambda_ideal_balanced hy_min hIy' hvu huv hvw_lt huw_lt (hx1 ▸ hgt_x1)
          · exact (hx₁_min u (hx1 ▸ huw_lt)).elim
        · -- 2+1: u < w, v ∥ u, v ∥ w (note w ≤ v impossible since then u ≤ v)
          have hwv_nle : ¬ w ≤ v := fun h => huv (huw_le.trans h)
          have hIy' : Iy = {u, w, v} := by rw [hIy_eq]; ext z; simp [or_comm]
          have hgt' : 2 * extCount P < 3 * pairCount u y ∨ 2 * extCount P < 3 * pairCount v y := by
            rcases hx₁_uvw with hx1 | hx1 | hx1
            · exact Or.inl (hx1 ▸ hgt_x1)
            · exact Or.inr (hx1 ▸ hgt_x1)
            · exact (hx₁_min u (hx1 ▸ huw_lt)).elim
          exact twoPlusOne_ideal_balanced hy_min hno hIy' huw_lt huv hvu hwv_nle hvw_le hgt'
      · -- w ∥ u; now classify w vs v
        by_cases hwv_le : w ≤ v
        · -- 2+1: w < v, u ∥ w, u ∥ v
          have hwv_lt : w < v := lt_of_le_of_ne hwv_le hwv
          have hIy' : Iy = {w, v, u} := by rw [hIy_eq]; ext z; simp [or_left_comm, or_comm]
          have hgt' : 2 * extCount P < 3 * pairCount w y ∨ 2 * extCount P < 3 * pairCount u y := by
            rcases hx₁_uvw with hx1 | hx1 | hx1
            · exact Or.inr (hx1 ▸ hgt_x1)
            · exact (hx₁_min w (hx1 ▸ hwv_lt)).elim
            · exact Or.inl (hx1 ▸ hgt_x1)
          exact twoPlusOne_ideal_balanced hy_min hno hIy' hwv_lt hwu_le huw_le hvu huv hgt'
        · by_cases hvw_le : v ≤ w
          · -- 2+1: v < w, u ∥ v, u ∥ w
            have hvw_lt : v < w := lt_of_le_of_ne hvw_le hwv.symm
            have hIy' : Iy = {v, w, u} := by rw [hIy_eq]; ext z; simp [or_left_comm, or_comm]
            have hgt' : 2 * extCount P < 3 * pairCount v y ∨ 2 * extCount P < 3 * pairCount u y := by
              rcases hx₁_uvw with hx1 | hx1 | hx1
              · exact Or.inr (hx1 ▸ hgt_x1)
              · exact Or.inl (hx1 ▸ hgt_x1)
              · exact (hx₁_min v (hx1 ▸ hvw_lt)).elim
            exact twoPlusOne_ideal_balanced hy_min hno hIy' hvw_lt hvu huv hwu_le huw_le hgt'
          · -- antichain_3: u, v, w pairwise incomparable
            rcases hx₁_uvw with hx1 | hx1 | hx1
            · exact antichain3_ideal_balanced hy_min hIy_eq huv hvu huw_le hwu_le hvw_le hwv_le (hx1 ▸ hgt_x1)
            · have hIy' : Iy = {v, u, w} := by rw [hIy_eq]; ext z; simp [or_left_comm]
              exact antichain3_ideal_balanced hy_min hIy' hvu huv hvw_le hwv_le huw_le hwu_le (hx1 ▸ hgt_x1)
            · have hIy' : Iy = {w, u, v} := by rw [hIy_eq]; ext z; simp [or_left_comm, or_comm]
              exact antichain3_ideal_balanced hy_min hIy' hwu_le huw_le hwv_le hvw_le huv hvu (hx1 ▸ hgt_x1)

private lemma indecomp_min_ge_two {P : Type*} [Finite P] [PartialOrder P]
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hind : ∀ I : Set P, I.Nonempty → I ≠ Set.univ → IsLowerSet I → ∃ a ∈ I, ∃ b ∉ I, ¬ a ≤ b) :
    2 ≤ Set.ncard {x : P | ∀ y : P, ¬ y < x} := by
  have : Nonempty P := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; exact hnt ⟨fun a => hempty.elim a⟩
  obtain ⟨m₁, hm₁⟩ := (Set.toFinite (Set.univ : Set P)).exists_minimal Set.univ_nonempty
  have hm₁' : ∀ y : P, ¬ y < m₁ := fun y hy => not_lt_of_ge (hm₁.2 (Set.mem_univ y) hy.le) hy
  obtain ⟨m₂, hm₂, hm12, _⟩ := exists_incomp_min hnt hind m₁ hm₁'
  have hne : m₁ ≠ m₂ := fun h => hm12 (h ▸ le_rfl)
  rw [← Set.ncard_pair hne]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro x (rfl | rfl); exact hm₁'; exact hm₂

private lemma indecomp_dual {P : Type*} [PartialOrder P]
    (hind : ∀ I : Set P, I.Nonempty → I ≠ Set.univ → IsLowerSet I → ∃ a ∈ I, ∃ b ∉ I, ¬ a ≤ b) :
    ∀ I : Set Pᵒᵈ, I.Nonempty → I ≠ Set.univ → IsLowerSet I → ∃ a ∈ I, ∃ b ∉ I, ¬ a ≤ b := by
  intro I hIne hInu hIlow
  let J : Set P := {x : P | OrderDual.toDual x ∉ I}
  have hJne : J.Nonempty := by
    obtain ⟨q, hq⟩ := Set.nonempty_compl.mpr hInu
    exact ⟨OrderDual.ofDual q, hq⟩
  have hJnu : J ≠ Set.univ := by
    obtain ⟨q, hq⟩ := hIne
    intro heq
    have : OrderDual.ofDual q ∈ J := heq ▸ Set.mem_univ _
    exact this hq
  have hJlow : IsLowerSet J := by
    intro a b hab hb ha
    exact hb (hIlow hab ha)
  obtain ⟨x, hxJ, y, hyJ, hxy⟩ := hind J hJne hJnu hJlow
  have hyI : OrderDual.toDual y ∈ I := not_not.mp hyJ
  have hxI : OrderDual.toDual x ∉ I := hxJ
  exact ⟨OrderDual.toDual y, hyI, OrderDual.toDual x, hxI, hxy⟩

private lemma ncard_incomp_dual {P : Type*} [PartialOrder P] (x : Pᵒᵈ) :
    Set.ncard {y : Pᵒᵈ | ¬ x ≤ y ∧ ¬ y ≤ x} =
      Set.ncard {y : P | ¬ OrderDual.ofDual x ≤ y ∧ ¬ y ≤ OrderDual.ofDual x} := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ?_
  exact {
    toFun := fun ⟨y, h1, h2⟩ => ⟨OrderDual.ofDual y, h2, h1⟩
    invFun := fun ⟨y, h1, h2⟩ => ⟨OrderDual.toDual y, h2, h1⟩
    left_inv := fun ⟨_, _, _⟩ => rfl
    right_inv := fun ⟨_, _, _⟩ => rfl
  }

private lemma ncard_min_dual {P : Type*} [PartialOrder P] :
    Set.ncard {x : Pᵒᵈ | ∀ y : Pᵒᵈ, ¬ y < x} = Set.ncard {x : P | ∀ y : P, ¬ x < y} := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ?_
  exact {
    toFun := fun ⟨x, hx⟩ => ⟨OrderDual.ofDual x, fun y hy => hx (OrderDual.toDual y) hy⟩
    invFun := fun ⟨x, hx⟩ => ⟨OrderDual.toDual x, fun y hy => hx (OrderDual.ofDual y) hy⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

/- ### Part 7: Reduction hypotheses and assembly -/

/-- Two-minimal-element 6-thin core: every ordinally indecomposable finite 6-thin poset of width
at least 3 that is not 3-thin and has exactly 2 minimal elements admits a 1/3-2/3 balanced pair.
By order duality this also covers the case of exactly 2 maximal elements. -/
def H1 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P],
    (∀ I : Set P, I.Nonempty → I ≠ Set.univ → IsLowerSet I →
      ∃ a ∈ I, ∃ b ∉ I, ¬ a ≤ b) →
    (∃ a b c : P,
      ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b) →
    (∃ x : P, 4 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}) →
    (∀ x : P, Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6) →
    (Set.ncard {x : P | ∀ y : P, ¬ y < x} = 2) →
    ∀ (total_ext : Set <| OrderHom P ℕ),
      (∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) →
      ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
        ∈ Set.Icc (1/3) (2/3)

/-- Multi-extremal 6-thin core: every ordinally indecomposable finite 6-thin poset of width at
least 3 that is not 3-thin and has at least 3 minimal elements and at least 3 maximal elements
admits a 1/3-2/3 balanced pair. -/
def H2 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P],
    (∀ I : Set P, I.Nonempty → I ≠ Set.univ → IsLowerSet I →
      ∃ a ∈ I, ∃ b ∉ I, ¬ a ≤ b) →
    (∃ a b c : P,
      ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b) →
    (∃ x : P, 4 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x}) →
    (∀ x : P, Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6) →
    (3 ≤ Set.ncard {x : P | ∀ y : P, ¬ y < x}) →
    (3 ≤ Set.ncard {x : P | ∀ y : P, ¬ x < y}) →
    ∀ (total_ext : Set <| OrderHom P ℕ),
      (∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) →
      ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
        ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1.H2 := by
  intro h1 h2 P hfin hpo hnt hthin total_ext total_ext_def
  rw [← hasBalancedPair_iff_rat (extCount_pos P) total_ext total_ext_def]
  refine reduce_to_indecomposable (k := 6) ?_ P hnt hthin
  intro Q hfinQ hpoQ hntQ hthinQ hindQ
  by_cases hw2 : ∀ a b c : Q, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b
  · exact width_le_two_balanced hntQ hindQ hw2
  by_cases ht3 : ∀ x : Q, Set.ncard {y : Q | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 3
  · exact three_thin_balanced hntQ hindQ ht3
  push Not at hw2 ht3
  obtain ⟨a, b, c, hab, hba, hac, hca, hbc, hcb⟩ := hw2
  obtain ⟨x0, hx0⟩ := ht3
  have hw3 : ∃ a b c : Q, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b :=
    ⟨a, b, c, hab, hba, hac, hca, hbc, hcb⟩
  have hnt3 : ∃ x : Q, 4 ≤ Set.ncard {y : Q | ¬ x ≤ y ∧ ¬ y ≤ x} := ⟨x0, by omega⟩
  have hmin2 : 2 ≤ Set.ncard {x : Q | ∀ y : Q, ¬ y < x} := indecomp_min_ge_two hntQ hindQ
  have hntQd : ¬ Std.Total (α := Qᵒᵈ) (· ≤ ·) := fun ht =>
    hntQ ⟨fun u v => (ht.total (OrderDual.toDual v) (OrderDual.toDual u))⟩
  have hindQd := indecomp_dual hindQ
  have hmax2 : 2 ≤ Set.ncard {x : Q | ∀ y : Q, ¬ x < y} := by
    rw [← ncard_min_dual]
    exact indecomp_min_ge_two hntQd hindQd
  by_cases hmin_eq : Set.ncard {x : Q | ∀ y : Q, ¬ y < x} = 2
  · exact (hasBalancedPair_iff_rat (extCount_pos Q) (LinExt Q) (fun _ => Iff.rfl)).mpr
      (h1 Q hindQ hw3 hnt3 hthinQ hmin_eq (LinExt Q) (fun _ => Iff.rfl))
  by_cases hmax_eq : Set.ncard {x : Q | ∀ y : Q, ¬ x < y} = 2
  · apply hasBalancedPair_of_dual
    have hw3d : ∃ a b c : Qᵒᵈ, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b :=
      ⟨OrderDual.toDual a, OrderDual.toDual b, OrderDual.toDual c,
        hba, hab, hca, hac, hcb, hbc⟩
    have h4 : 4 ≤ Set.ncard {y : Q | ¬ x0 ≤ y ∧ ¬ y ≤ x0} := by omega
    have hnt3d : ∃ x : Qᵒᵈ, 4 ≤ Set.ncard {y : Qᵒᵈ | ¬ x ≤ y ∧ ¬ y ≤ x} :=
      ⟨OrderDual.toDual x0, by rw [ncard_incomp_dual]; exact h4⟩
    have hthinQd : ∀ x : Qᵒᵈ, Set.ncard {y : Qᵒᵈ | ¬ x ≤ y ∧ ¬ y ≤ x} ≤ 6 :=
      fun x => by rw [ncard_incomp_dual]; exact hthinQ (OrderDual.ofDual x)
    have hmin_eqd : Set.ncard {x : Qᵒᵈ | ∀ y : Qᵒᵈ, ¬ y < x} = 2 := by
      rw [ncard_min_dual]; exact hmax_eq
    exact (hasBalancedPair_iff_rat (extCount_pos Qᵒᵈ) (LinExt Qᵒᵈ) (fun _ => Iff.rfl)).mpr
      (h1 Qᵒᵈ hindQd hw3d hnt3d hthinQd hmin_eqd (LinExt Qᵒᵈ) (fun _ => Iff.rfl))
  exact (hasBalancedPair_iff_rat (extCount_pos Q) (LinExt Q) (fun _ => Iff.rfl)).mpr
    (h2 Q hindQ hw3 hnt3 hthinQ (by omega) (by omega) (LinExt Q) (fun _ => Iff.rfl))

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H2_R1
