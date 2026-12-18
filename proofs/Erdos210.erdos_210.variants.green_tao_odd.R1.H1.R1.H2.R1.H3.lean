import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1_H2_R1

-- Proof of Erdos210.erdos_210.variants.green_tao_odd.R1.H1.R1.H2.R1.H3.
-- Strategy: degree-1 polynomials define affine lines in R^2. If no line carries
-- at least (n - 1)/2 points, either at most two distinct lines cover all but K
-- points (giving Theta(n^2) ordinary lines directly), or three pairwise distinct
-- lines reduce in all four relative positions (3 parallel, 2 parallel + 1 transversal,
-- 3 concurrent, or a triangle via Menelaus) to a multiplicative relation
-- u(p) * v(q) = w(r) in R \ {0}, where an inductive peel-chain bound gives
-- quadratic ordinary lines.

namespace OMA.Erdos210H3Proof

open Finset EuclideanGeometry MvPolynomial
open scoped Classical

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h hn => hn h))]
  congr 1; ext x; by_cases h : p x <;> simp [h]

-- Section 1: Inductive peel-chain lower bound for strictly monotone binary ops.

private lemma peel_chain_miss {X Y Z : Finset ℝ} (f : ℝ → ℝ → ℝ)
    (hL : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y, x₁ < x₂ → f x₁ y < f x₂ y)
    (hR : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ < y₂ → f x y₁ < f x y₂)
    (q : ℕ) (hqX : q ≤ X.card) (hqY : q ≤ Y.card)
    (hqZ : 2 * q + Z.card ≤ X.card + Y.card) :
    q * (X.card + Y.card - Z.card - q) ≤
      ((X ×ˢ Y).filter (fun p => f p.1 p.2 ∉ Z)).card := by
  induction q generalizing X Y with
  | zero => simp
  | succ q ih =>
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    let x₀ := X.min' hXne
    let y₁ := Y.max' hYne
    have hx₀ : x₀ ∈ X := Finset.min'_mem X hXne
    have hy₁ : y₁ ∈ Y := Finset.max'_mem Y hYne
    let X' := X.erase x₀
    let Y' := Y.erase y₁
    have hX'card : X'.card = X.card - 1 := Finset.card_erase_of_mem hx₀
    have hY'card : Y'.card = Y.card - 1 := Finset.card_erase_of_mem hy₁
    let P₁ : Finset (ℝ × ℝ) := Y.image (fun y => (x₀, y))
    let P₂ : Finset (ℝ × ℝ) := X'.image (fun x => (x, y₁))
    let P : Finset (ℝ × ℝ) := P₁ ∪ P₂
    have hPdisj : Disjoint P₁ P₂ := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hp₂
      have hxx : x = x₀ := (Prod.mk.inj heq).1
      exact (Finset.mem_erase.mp hx).1 hxx
    have hPcard : P.card = X.card + Y.card - 1 := by
      rw [Finset.card_union_of_disjoint hPdisj]
      have h1 : P₁.card = Y.card :=
        Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
      have h2 : P₂.card = X'.card :=
        Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
      rw [h1, h2, hX'card]
      omega
    have hPsub : P ⊆ X ×ˢ Y := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp₁
        exact Finset.mem_product.mpr ⟨hx₀, hy⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp₂
        exact Finset.mem_product.mpr ⟨Finset.mem_of_mem_erase hx, hy₁⟩
    have hPinj : Set.InjOn (fun p : ℝ × ℝ => f p.1 p.2) (P : Set (ℝ × ℝ)) := by
      intro p hp r hr hfr
      rcases Finset.mem_union.mp hp with hp₁ | hp₂ <;>
        rcases Finset.mem_union.mp hr with hr₁ | hr₂
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hr₁
        rcases lt_trichotomy y y' with hlt | rfl | hgt
        · exact ((hR x₀ hx₀ y hy y' hy' hlt).ne hfr).elim
        · rfl
        · exact ((hR x₀ hx₀ y' hy' y hy hgt).ne hfr.symm).elim
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr₂
        have hxmem : x ∈ X := Finset.mem_of_mem_erase hx
        have hxgt : x₀ < x := lt_of_le_of_ne (Finset.min'_le X x hxmem) (Ne.symm (Finset.mem_erase.mp hx).1)
        have hyle : y ≤ y₁ := Finset.le_max' Y y hy
        have hstep1 : f x₀ y ≤ f x₀ y₁ := by
          rcases eq_or_lt_of_le hyle with rfl | hlt
          · exact le_rfl
          · exact (hR x₀ hx₀ y hy y₁ hy₁ hlt).le
        have hstep2 : f x₀ y₁ < f x y₁ := hL x₀ hx₀ x hxmem y₁ hy₁ hxgt
        exact ((lt_of_le_of_lt hstep1 hstep2).ne hfr).elim
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp₂
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr₁
        have hxmem : x ∈ X := Finset.mem_of_mem_erase hx
        have hxgt : x₀ < x := lt_of_le_of_ne (Finset.min'_le X x hxmem) (Ne.symm (Finset.mem_erase.mp hx).1)
        have hyle : y ≤ y₁ := Finset.le_max' Y y hy
        have hstep1 : f x₀ y ≤ f x₀ y₁ := by
          rcases eq_or_lt_of_le hyle with rfl | hlt
          · exact le_rfl
          · exact (hR x₀ hx₀ y hy y₁ hy₁ hlt).le
        have hstep2 : f x₀ y₁ < f x y₁ := hL x₀ hx₀ x hxmem y₁ hy₁ hxgt
        exact ((lt_of_le_of_lt hstep1 hstep2).ne hfr.symm).elim
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp₂
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hr₂
        have hxmem : x ∈ X := Finset.mem_of_mem_erase hx
        have hx'mem : x' ∈ X := Finset.mem_of_mem_erase hx'
        rcases lt_trichotomy x x' with hlt | rfl | hgt
        · exact ((hL x hxmem x' hx'mem y₁ hy₁ hlt).ne hfr).elim
        · rfl
        · exact ((hL x' hx'mem x hxmem y₁ hy₁ hgt).ne hfr.symm).elim
    have hPhit : (P.filter (fun p => f p.1 p.2 ∈ Z)).card ≤ Z.card := by
      have himg : (P.filter (fun p => f p.1 p.2 ∈ Z)).image (fun p => f p.1 p.2) ⊆ Z := by
        intro z hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hp).2
      have hcardEq : ((P.filter (fun p => f p.1 p.2 ∈ Z)).image (fun p => f p.1 p.2)).card =
          (P.filter (fun p => f p.1 p.2 ∈ Z)).card := by
        apply Finset.card_image_of_injOn
        intro p hp r hr hfr
        exact hPinj (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr).1 hfr
      rw [← hcardEq]
      exact Finset.card_le_card himg
    have hPsplit : (P.filter (fun p => f p.1 p.2 ∈ Z)).card +
        (P.filter (fun p => f p.1 p.2 ∉ Z)).card = P.card := by
      convert card_filter_add_not P (fun p => f p.1 p.2 ∈ Z)
    have hPmiss : X.card + Y.card - 1 - Z.card ≤ (P.filter (fun p => f p.1 p.2 ∉ Z)).card := by
      omega
    have hRecDisj : Disjoint P (X' ×ˢ Y') := by
      rw [Finset.disjoint_left]
      intro p hp hrec
      obtain ⟨hx', hy'⟩ := Finset.mem_product.mp hrec
      rcases Finset.mem_union.mp hp with hp₁ | hp₂
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp₁
        exact (Finset.mem_erase.mp hx').1 rfl
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp₂
        exact (Finset.mem_erase.mp hy').1 rfl
    have hRecSub : X' ×ˢ Y' ⊆ X ×ˢ Y :=
      Finset.product_subset_product (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hIH := ih (X := X') (Y := Y')
      (fun x₁ hx₁ x₂ hx₂ y hy hlt =>
        hL x₁ (Finset.mem_of_mem_erase hx₁) x₂ (Finset.mem_of_mem_erase hx₂) y (Finset.mem_of_mem_erase hy) hlt)
      (fun x hx y₁ hy₁ y₂ hy₂ hlt =>
        hR x (Finset.mem_of_mem_erase hx) y₁ (Finset.mem_of_mem_erase hy₁) y₂ (Finset.mem_of_mem_erase hy₂) hlt)
      (by rw [hX'card]; omega) (by rw [hY'card]; omega) (by rw [hX'card, hY'card]; omega)
    have hUnion : (P.filter (fun p => f p.1 p.2 ∉ Z)).card +
        ((X' ×ˢ Y').filter (fun p => f p.1 p.2 ∉ Z)).card ≤
        ((X ×ˢ Y).filter (fun p => f p.1 p.2 ∉ Z)).card := by
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_union.mp hp with hp₁ | hp₂
        · exact Finset.mem_filter.mpr ⟨hPsub (Finset.mem_filter.mp hp₁).1, (Finset.mem_filter.mp hp₁).2⟩
        · exact Finset.mem_filter.mpr ⟨hRecSub (Finset.mem_filter.mp hp₂).1, (Finset.mem_filter.mp hp₂).2⟩
      · exact Finset.disjoint_left.mpr fun p hp₁ hp₂ =>
          Finset.disjoint_left.mp hRecDisj (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1
    have hAlg : (q + 1) * (X.card + Y.card - Z.card - (q + 1)) =
        (X.card + Y.card - 1 - Z.card) + q * (X'.card + Y'.card - Z.card - q) := by
      rw [hX'card, hY'card]
      have h1 : X.card + Y.card - 1 - Z.card = X.card + Y.card - Z.card - 1 := by omega
      have h2 : X.card - 1 + (Y.card - 1) - Z.card - q = X.card + Y.card - Z.card - q - 2 := by omega
      rw [h1, h2]
      set S := X.card + Y.card - Z.card
      have hS : 2 * (q + 1) ≤ S := by omega
      have h3 : S - (q + 1) = (S - q - 2) + 1 := by omega
      have h4 : S - 1 = (S - q - 2) + q + 1 := by omega
      rw [h3, h4]
      ring
    omega

private lemma mul_miss_pos {X Y Z : Finset ℝ}
    (hX : ∀ x ∈ X, 0 < x) (hY : ∀ y ∈ Y, 0 < y)
    (q : ℕ) (hqX : q ≤ X.card) (hqY : q ≤ Y.card)
    (hqZ : 2 * q + Z.card ≤ X.card + Y.card) :
    q * (X.card + Y.card - Z.card - q) ≤
      ((X ×ˢ Y).filter (fun p => p.1 * p.2 ∉ Z)).card :=
  peel_chain_miss (fun x y => x * y)
    (fun _ _ _ _ y hy hlt => mul_lt_mul_of_pos_right hlt (hY y hy))
    (fun x hx _ _ _ _ hlt => mul_lt_mul_of_pos_left hlt (hX x hx))
    q hqX hqY hqZ

-- Section 2: Signed multiplicative miss bound on R \ {0}.

private noncomputable def posPart (S : Finset ℝ) : Finset ℝ := S.filter (fun x => 0 < x)
private noncomputable def negPart (S : Finset ℝ) : Finset ℝ := (S.filter (fun x => x < 0)).image Neg.neg

private lemma posPart_pos {S : Finset ℝ} {x : ℝ} (hx : x ∈ posPart S) : 0 < x :=
  (Finset.mem_filter.mp hx).2

private lemma negPart_pos {S : Finset ℝ} {x : ℝ} (hx : x ∈ negPart S) : 0 < x := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  linarith [(Finset.mem_filter.mp hy).2]

private lemma card_pos_add_neg {S : Finset ℝ} (h0 : (0 : ℝ) ∉ S) :
    (posPart S).card + (negPart S).card = S.card := by
  have hneg : (negPart S).card = (S.filter (fun x => x < 0)).card :=
    Finset.card_image_of_injective _ neg_injective
  rw [hneg, posPart]
  have heq : S.filter (fun x => x < 0) = S.filter (fun x => ¬ (0 < x)) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hlt⟩; exact ⟨hx, by linarith⟩
    · rintro ⟨hx, hle⟩
      refine ⟨hx, lt_of_le_of_ne (not_lt.mp hle) ?_⟩
      intro hz; exact h0 (hz ▸ hx)
  rw [heq]
  exact card_filter_add_not S (fun x => 0 < x)

private noncomputable def signPart (s : Bool) (S : Finset ℝ) : Finset ℝ :=
  if s then posPart S else negPart S

private def signVal (s : Bool) (x : ℝ) : ℝ :=
  if s then x else -x

private lemma signPart_pos (s : Bool) {S : Finset ℝ} {x : ℝ} (hx : x ∈ signPart s S) : 0 < x := by
  cases s with
  | true => exact posPart_pos hx
  | false => exact negPart_pos hx

private lemma signVal_mem_iff (s : Bool) {S : Finset ℝ} {x : ℝ} (hxpos : 0 < x) :
    signVal s x ∈ S ↔ x ∈ signPart s S := by
  cases s with
  | true =>
    simp only [signVal, signPart, ↓reduceIte, posPart, Finset.mem_filter, hxpos, and_true]
  | false =>
    simp only [signVal, signPart, Bool.false_eq_true, ↓reduceIte, negPart, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · intro hmem
      exact ⟨-x, ⟨hmem, by linarith⟩, neg_neg x⟩
    · rintro ⟨y, ⟨hy, _⟩, rfl⟩
      simpa using hy

private lemma signVal_mul (s₁ s₂ : Bool) (x y : ℝ) :
    signVal s₁ x * signVal s₂ y = signVal (s₁ == s₂) (x * y) := by
  cases s₁ <;> cases s₂ <;> simp [signVal]

private lemma mul_miss_sign_block (A B C : Finset ℝ) (s₁ s₂ : Bool)
    (q : ℕ) (hqA : q ≤ (signPart s₁ A).card) (hqB : q ≤ (signPart s₂ B).card)
    (hqC : 2 * q + (signPart (s₁ == s₂) C).card ≤ (signPart s₁ A).card + (signPart s₂ B).card) :
    q * ((signPart s₁ A).card + (signPart s₂ B).card - (signPart (s₁ == s₂) C).card - q) ≤
      ((A ×ˢ B).filter (fun p => p.1 * p.2 ∉ C)).card := by
  have hblock := mul_miss_pos (fun _ h => signPart_pos s₁ h) (fun _ h => signPart_pos s₂ h)
    q hqA hqB hqC
  refine hblock.trans ?_
  let emb : ℝ × ℝ → ℝ × ℝ := fun p => (signVal s₁ p.1, signVal s₂ p.2)
  have hinj : Function.Injective emb := by
    intro p₁ p₂ h
    have h1 : signVal s₁ p₁.1 = signVal s₁ p₂.1 := (Prod.mk.inj h).1
    have h2 : signVal s₂ p₁.2 = signVal s₂ p₂.2 := (Prod.mk.inj h).2
    have e1 : p₁.1 = p₂.1 := by cases s₁ <;> simp [signVal] at h1 <;> exact h1
    have e2 : p₁.2 = p₂.2 := by cases s₂ <;> simp [signVal] at h2 <;> exact h2
    exact Prod.ext e1 e2
  rw [← Finset.card_image_of_injective _ hinj]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hmem, hnotC⟩ := Finset.mem_filter.mp hxy
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
  have hxpos : 0 < x := signPart_pos s₁ hx
  have hypos : 0 < y := signPart_pos s₂ hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨(signVal_mem_iff s₁ hxpos).mpr hx, (signVal_mem_iff s₂ hypos).mpr hy⟩, ?_⟩
  dsimp only [emb]
  rw [signVal_mul s₁ s₂ x y, signVal_mem_iff (s₁ == s₂) (mul_pos hxpos hypos)]
  exact hnotC

private lemma mul_miss_ordered {A B C : Finset ℝ}
    (hA0 : (0 : ℝ) ∉ A) (hB0 : (0 : ℝ) ∉ B) (hC0 : (0 : ℝ) ∉ C)
    (hCB : C.card ≤ B.card) (hBA : B.card ≤ A.card)
    (hbal : 24 * A.card ≤ 13 * (A.card + B.card + C.card)) :
    ((A.card + B.card + C.card) / 48) * ((A.card + B.card + C.card) / 48) ≤
      ((A ×ˢ B).filter (fun p => p.1 * p.2 ∉ C)).card := by
  set M := A.card + B.card + C.card
  set q := M / 48
  have hqM : 48 * q ≤ M := Nat.mul_div_le M 48
  have hAcard : (signPart true A).card + (signPart false A).card = A.card := card_pos_add_neg hA0
  have hBcard : (signPart true B).card + (signPart false B).card = B.card := card_pos_add_neg hB0
  have hCcard : (signPart true C).card + (signPart false C).card = C.card := card_pos_add_neg hC0
  let sA : Bool := decide ((signPart false A).card ≤ (signPart true A).card)
  let sB : Bool := decide ((signPart false B).card ≤ (signPart true B).card)
  have hx : A.card ≤ 2 * (signPart sA A).card := by
    dsimp only [sA]; by_cases h : (signPart false A).card ≤ (signPart true A).card <;> simp [h] <;> omega
  have hy : B.card ≤ 2 * (signPart sB B).card := by
    dsimp only [sB]; by_cases h : (signPart false B).card ≤ (signPart true B).card <;> simp [h] <;> omega
  have hBtot : (signPart sB B).card + (signPart (!sB) B).card = B.card := by
    cases sB <;> simp <;> omega
  have hCtot : (signPart (sA == sB) C).card + (signPart (sA == !sB) C).card = C.card := by
    cases sA <;> cases sB <;> simp <;> omega
  have hqX : q ≤ (signPart sA A).card := by omega
  have hqY : q ≤ (signPart sB B).card := by omega
  by_cases hcase : 2 * q + (signPart (sA == sB) C).card ≤
      (signPart sA A).card + (signPart sB B).card
  · have h1 := mul_miss_sign_block A B C sA sB q hqX hqY hcase
    have h2 : q ≤ (signPart sA A).card + (signPart sB B).card - (signPart (sA == sB) C).card - q := by
      omega
    exact (Nat.mul_le_mul_left q h2).trans h1
  · have hqY' : q ≤ (signPart (!sB) B).card := by omega
    have hcase' : 2 * q + (signPart (sA == !sB) C).card ≤
        (signPart sA A).card + (signPart (!sB) B).card := by omega
    have h1 := mul_miss_sign_block A B C sA (!sB) q hqX hqY' hcase'
    have h2 : q ≤ (signPart sA A).card + (signPart (!sB) B).card - (signPart (sA == !sB) C).card - q := by
      omega
    exact (Nat.mul_le_mul_left q h2).trans h1

private lemma mul_miss_inv_left {A B C : Finset ℝ}
    (_hA0 : (0 : ℝ) ∉ A) (_hB0 : (0 : ℝ) ∉ B) (_hC0 : (0 : ℝ) ∉ C) :
    ((A.image Inv.inv ×ˢ C).filter (fun p => p.1 * p.2 ∉ B)).card =
      ((A ×ˢ C).filter (fun p => p.1⁻¹ * p.2 ∉ B)).card := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p => (p.1⁻¹, p.2)
  have hinj : Function.Injective g := fun p₁ p₂ h =>
    Prod.ext (inv_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  symm
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext ⟨x, z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, g]
  constructor
  · rintro ⟨⟨a, z'⟩, ⟨⟨ha, hz⟩, hnot⟩, hmk⟩
    rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
    exact ⟨⟨⟨a, ha, rfl⟩, hz⟩, hnot⟩
  · rintro ⟨⟨⟨a, ha, rfl⟩, hz⟩, hnot⟩
    exact ⟨(a, z), ⟨⟨ha, hz⟩, hnot⟩, rfl⟩

private lemma mul_miss_symmetric {A B C : Finset ℝ}
    (hA0 : (0 : ℝ) ∉ A) (hB0 : (0 : ℝ) ∉ B) (hC0 : (0 : ℝ) ∉ C)
    (hA : 24 * A.card ≤ 13 * (A.card + B.card + C.card))
    (hB : 24 * B.card ≤ 13 * (A.card + B.card + C.card))
    (hC : 24 * C.card ≤ 13 * (A.card + B.card + C.card)) :
    let q := (A.card + B.card + C.card) / 48
    q * q ≤ ((A ×ˢ B).filter (fun p => p.1 * p.2 ∉ C)).card ∨
    q * q ≤ ((A ×ˢ C).filter (fun p => p.1⁻¹ * p.2 ∉ B)).card ∨
    q * q ≤ ((B ×ˢ C).filter (fun p => p.1⁻¹ * p.2 ∉ A)).card := by
  intro q
  have hABswap : ((B ×ˢ A).filter (fun p => p.1 * p.2 ∉ C)).card =
      ((A ×ˢ B).filter (fun p => p.1 * p.2 ∉ C)).card := by
    rw [← Finset.card_image_of_injective _ Prod.swap_injective]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨b', a'⟩, ⟨⟨hb, ha⟩, hnot⟩, hsw⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      exact ⟨⟨ha, hb⟩, by rwa [mul_comm]⟩
    · rintro ⟨⟨ha, hb⟩, hnot⟩
      exact ⟨(b, a), ⟨⟨hb, ha⟩, by rwa [mul_comm]⟩, rfl⟩
  have hinv0 (S : Finset ℝ) (hS : (0 : ℝ) ∉ S) : (0 : ℝ) ∉ S.image Inv.inv := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
    exact hS ((inv_eq_zero.mp hx0) ▸ hx)
  have hinvCard (S : Finset ℝ) : (S.image Inv.inv).card = S.card :=
    Finset.card_image_of_injective _ inv_injective
  have hACswap : ((C ×ˢ A.image Inv.inv).filter (fun p => p.1 * p.2 ∉ B)).card =
      ((A ×ˢ C).filter (fun p => p.1⁻¹ * p.2 ∉ B)).card := by
    rw [← mul_miss_inv_left hA0 hB0 hC0]
    rw [← Finset.card_image_of_injective _ Prod.swap_injective]
    congr 1
    ext ⟨a, c⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨c', a'⟩, ⟨⟨hc, ha⟩, hnot⟩, hsw⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      exact ⟨⟨ha, hc⟩, by rwa [mul_comm]⟩
    · rintro ⟨⟨ha, hc⟩, hnot⟩
      exact ⟨(c, a), ⟨⟨hc, ha⟩, by rwa [mul_comm]⟩, rfl⟩
  have hBCswap : ((C ×ˢ B.image Inv.inv).filter (fun p => p.1 * p.2 ∉ A)).card =
      ((B ×ˢ C).filter (fun p => p.1⁻¹ * p.2 ∉ A)).card := by
    rw [← mul_miss_inv_left hB0 hA0 hC0]
    rw [← Finset.card_image_of_injective _ Prod.swap_injective]
    congr 1
    ext ⟨b, c⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨c', b'⟩, ⟨⟨hc, hb⟩, hnot⟩, hsw⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      exact ⟨⟨hb, hc⟩, by rwa [mul_comm]⟩
    · rintro ⟨⟨hb, hc⟩, hnot⟩
      exact ⟨(c, b), ⟨⟨hc, hb⟩, by rwa [mul_comm]⟩, rfl⟩
  by_cases h1 : C.card ≤ B.card ∧ C.card ≤ A.card
  · left
    by_cases hBA : B.card ≤ A.card
    · exact mul_miss_ordered hA0 hB0 hC0 h1.1 hBA hA
    · rw [← hABswap]
      have h := mul_miss_ordered hB0 hA0 hC0 h1.2 (le_of_not_ge hBA)
        (by rw [show B.card + A.card + C.card = A.card + B.card + C.card by omega]; exact hB)
      simpa [show B.card + A.card + C.card = A.card + B.card + C.card by omega, q] using h
  · by_cases h2 : B.card ≤ A.card ∧ B.card ≤ C.card
    · right; left
      by_cases hCA : C.card ≤ A.card
      · rw [← mul_miss_inv_left hA0 hB0 hC0]
        have h := mul_miss_ordered (hinv0 A hA0) hC0 hB0 h2.2
          (by rw [hinvCard]; exact hCA)
          (by rw [hinvCard, show A.card + C.card + B.card = A.card + B.card + C.card by omega]; exact hA)
        simpa [hinvCard, show A.card + C.card + B.card = A.card + B.card + C.card by omega, q] using h
      · rw [← hACswap]
        have h := mul_miss_ordered hC0 (hinv0 A hA0) hB0
          (by rw [hinvCard]; exact h2.1)
          (by rw [hinvCard]; exact le_of_not_ge hCA)
          (by rw [hinvCard, show C.card + A.card + B.card = A.card + B.card + C.card by omega]; exact hC)
        simpa [hinvCard, show C.card + A.card + B.card = A.card + B.card + C.card by omega, q] using h
    · right; right
      have hA_le_B : A.card ≤ B.card := by omega
      have hA_le_C : A.card ≤ C.card := by omega
      by_cases hCB : C.card ≤ B.card
      · rw [← mul_miss_inv_left hB0 hA0 hC0]
        have h := mul_miss_ordered (hinv0 B hB0) hC0 hA0 hA_le_C
          (by rw [hinvCard]; exact hCB)
          (by rw [hinvCard, show B.card + C.card + A.card = A.card + B.card + C.card by omega]; exact hB)
        simpa [hinvCard, show B.card + C.card + A.card = A.card + B.card + C.card by omega, q] using h
      · rw [← hBCswap]
        have h := mul_miss_ordered hC0 (hinv0 B hB0) hA0
          (by rw [hinvCard]; exact hA_le_B)
          (by rw [hinvCard]; exact le_of_not_ge hCB)
          (by rw [hinvCard, show C.card + B.card + A.card = A.card + B.card + C.card by omega]; exact hC)
        simpa [hinvCard, show C.card + B.card + A.card = A.card + B.card + C.card by omega, q] using h

-- Section 3: Planar geometry helpers (cross product, Line2, degree-1 polynomials).

private def cross (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private def dot2 (u v : ℝ²) : ℝ := u 0 * v 0 + u 1 * v 1

private structure Line2 where
  p : ℝ²
  d : ℝ²
  hd : d ≠ 0

private def Line2.mem (L : Line2) (x : ℝ²) : Prop :=
  ∃ t : ℝ, x = L.p + t • L.d

private lemma eq_of_coords_eq {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma dot2_self_pos {u : ℝ²} (hu : u ≠ 0) : 0 < dot2 u u := by
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (eq_of_coords_eq h.1 h.2)
  unfold dot2
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u 0)]

private lemma mem_line_iff_cross {p q r : ℝ²} (hpq : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔ cross (q - p) (r - p) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    unfold cross
    simp only [AffineMap.lineMap_apply_module', PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · intro h
    unfold cross at h
    simp only [PiLp.sub_apply] at h
    by_cases hx : q 0 - p 0 = 0
    · have hy : q 1 - p 1 ≠ 0 := by
        intro hy0
        exact hpq (eq_of_coords_eq (by linarith) (by linarith))
      refine ⟨(r 1 - p 1) / (q 1 - p 1), eq_of_coords_eq ?_ ?_⟩
      · simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        have hxr : r 0 - p 0 = 0 := by
          rw [hx, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
          exact h.resolve_left hy
        rw [hx, mul_zero, zero_add]
        linarith
      · simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hy]
        ring
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), eq_of_coords_eq ?_ ?_⟩
      · simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hx]
        ring
      · simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        have hmul : ((r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1) * (q 0 - p 0) =
            r 1 * (q 0 - p 0) := by
          have : (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) * (q 0 - p 0) =
              (r 0 - p 0) * (q 1 - p 1) := by
            rw [mul_right_comm, div_mul_cancel₀ _ hx]
          linarith
        exact mul_right_cancel₀ hx hmul

private lemma Line2.mem_iff_cross (L : Line2) (x : ℝ²) :
    L.mem x ↔ cross L.d (x - L.p) = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    unfold cross
    simp only [add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro h
    have hne : L.p ≠ L.p + L.d := by
      intro heq
      apply L.hd
      have : L.p + 0 = L.p + L.d := by simpa using heq
      exact (add_left_cancel this).symm
    have hmem : x ∈ line[ℝ, L.p, L.p + L.d] := by
      rw [mem_line_iff_cross hne]
      simpa using h
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    refine ⟨t, eq_of_coords_eq ?_ ?_⟩
    · have h0 := congrArg (fun v : ℝ² => v 0) ht.symm
      simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul] at h0 ⊢
      linarith
    · have h1 := congrArg (fun v : ℝ² => v 1) ht.symm
      simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul] at h1 ⊢
      linarith

private lemma Line2.mem_iff_affineSpan (L : Line2) (x : ℝ²) :
    L.mem x ↔ x ∈ line[ℝ, L.p, L.p + L.d] := by
  have hne : L.p ≠ L.p + L.d := by
    intro heq
    apply L.hd
    have : L.p + 0 = L.p + L.d := by simpa using heq
    exact (add_left_cancel this).symm
  rw [L.mem_iff_cross, mem_line_iff_cross hne]
  simp

private lemma Line2.inter_line_unique (L : Line2) {p₁ p₂ q : ℝ²}
    (hp₁ : L.mem p₁) (hp₂ : L.mem p₂) (hq : ¬ L.mem q)
    (hcol : p₂ ∈ line[ℝ, p₁, q]) : p₁ = p₂ := by
  by_contra hne
  have hpq : p₁ ≠ q := fun e => hq (e ▸ hp₁)
  have hc := (mem_line_iff_cross hpq).mp hcol
  obtain ⟨t₁, rfl⟩ := hp₁
  obtain ⟨t₂, rfl⟩ := hp₂
  have ht : t₂ - t₁ ≠ 0 := by
    intro h0
    have : t₁ = t₂ := by linarith
    exact hne (by rw [this])
  apply hq
  rw [L.mem_iff_cross]
  unfold cross at hc ⊢
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc ⊢
  have hfac : (t₂ - t₁) * (L.d 0 * (q 1 - L.p 1) - L.d 1 * (q 0 - L.p 0)) = 0 := by linarith
  exact (mul_eq_zero.mp hfac).resolve_left ht

private lemma Line2.same_iff (L₁ L₂ : Line2) :
    (∀ x, L₁.mem x ↔ L₂.mem x) ↔ cross L₁.d L₂.d = 0 ∧ L₁.mem L₂.p := by
  constructor
  · intro heq
    have hp2 : L₁.mem L₂.p := (heq L₂.p).mpr ⟨0, by simp⟩
    have hp2d : L₁.mem (L₂.p + L₂.d) := (heq (L₂.p + L₂.d)).mpr ⟨1, by simp⟩
    obtain ⟨t₁, ht₁⟩ := hp2
    obtain ⟨t₂, ht₂⟩ := hp2d
    refine ⟨?_, ⟨t₁, ht₁⟩⟩
    have hd2 : L₂.d = (t₂ - t₁) • L₁.d := eq_of_coords_eq
      (by
        have h0 := congrArg (fun v : ℝ² => v 0) ht₁
        have h0' := congrArg (fun v : ℝ² => v 0) ht₂
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h0' ⊢
        linarith)
      (by
        have h1 := congrArg (fun v : ℝ² => v 1) ht₁
        have h1' := congrArg (fun v : ℝ² => v 1) ht₂
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h1' ⊢
        linarith)
    rw [hd2]
    unfold cross
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨hc, ⟨t₀, ht₀⟩⟩ x
    have hnz1 : L₁.d 0 ≠ 0 ∨ L₁.d 1 ≠ 0 := by
      by_contra h; push Not at h; exact L₁.hd (eq_of_coords_eq h.1 h.2)
    have hnz2 : L₂.d 0 ≠ 0 ∨ L₂.d 1 ≠ 0 := by
      by_contra h; push Not at h; exact L₂.hd (eq_of_coords_eq h.1 h.2)
    have hα : ∃ α : ℝ, α ≠ 0 ∧ L₂.d = α • L₁.d := by
      unfold cross at hc
      rcases hnz1 with h0 | h1
      · refine ⟨L₂.d 0 / L₁.d 0, ?_, eq_of_coords_eq ?_ ?_⟩
        · intro hdiv
          have h20 : L₂.d 0 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right h0
          have h21 : L₂.d 1 = 0 := by
            rw [h20, mul_zero, sub_zero] at hc
            exact (mul_eq_zero.mp hc).resolve_left h0
          exact L₂.hd (eq_of_coords_eq h20 h21)
        · simp [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
        · simp only [PiLp.smul_apply, smul_eq_mul]
          apply mul_right_cancel₀ h0
          rw [mul_right_comm, div_mul_cancel₀ _ h0]
          linarith
      · refine ⟨L₂.d 1 / L₁.d 1, ?_, eq_of_coords_eq ?_ ?_⟩
        · intro hdiv
          have h21 : L₂.d 1 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right h1
          have h20 : L₂.d 0 = 0 := by
            rw [h21, mul_zero, zero_sub, neg_eq_zero] at hc
            exact (mul_eq_zero.mp hc).resolve_left h1
          exact L₂.hd (eq_of_coords_eq h20 h21)
        · simp only [PiLp.smul_apply, smul_eq_mul]
          apply mul_right_cancel₀ h1
          rw [mul_right_comm, div_mul_cancel₀ _ h1]
          linarith
        · simp [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h1]
    obtain ⟨α, hαne, hαeq⟩ := hα
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(t - t₀) / α, eq_of_coords_eq ?_ ?_⟩
      · have h0 := congrArg (fun v : ℝ² => v 0) ht₀
        have hd0 := congrArg (fun v : ℝ² => v 0) hαeq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 hd0 ⊢
        rw [hd0, ← mul_assoc, div_mul_cancel₀ _ hαne]
        linarith
      · have h1 := congrArg (fun v : ℝ² => v 1) ht₀
        have hd1 := congrArg (fun v : ℝ² => v 1) hαeq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 hd1 ⊢
        rw [hd1, ← mul_assoc, div_mul_cancel₀ _ hαne]
        linarith
    · rintro ⟨t, rfl⟩
      refine ⟨t₀ + t * α, eq_of_coords_eq ?_ ?_⟩
      · have h0 := congrArg (fun v : ℝ² => v 0) ht₀
        have hd0 := congrArg (fun v : ℝ² => v 0) hαeq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 hd0 ⊢
        rw [h0, hd0]; ring
      · have h1 := congrArg (fun v : ℝ² => v 1) ht₀
        have hd1 := congrArg (fun v : ℝ² => v 1) hαeq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 hd1 ⊢
        rw [h1, hd1]; ring

private lemma Line2.inter_card_le_one {L₁ L₂ : Line2} (hne : ¬ ∀ x, L₁.mem x ↔ L₂.mem x)
    (s : Finset ℝ²) : (s.filter (fun x => L₁.mem x ∧ L₂.mem x)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hy1, hy2⟩ := Finset.mem_filter.mp hy
  by_contra hxy
  apply hne
  have h1 : ∀ z, L₁.mem z ↔ z ∈ line[ℝ, x, y] := by
    intro z
    rw [L₁.mem_iff_affineSpan]
    have hx' : x ∈ line[ℝ, L₁.p, L₁.p + L₁.d] := (L₁.mem_iff_affineSpan x).mp hx1
    have hy' : y ∈ line[ℝ, L₁.p, L₁.p + L₁.d] := (L₁.mem_iff_affineSpan y).mp hy1
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hx' hy' hxy]
  have h2 : ∀ z, L₂.mem z ↔ z ∈ line[ℝ, x, y] := by
    intro z
    rw [L₂.mem_iff_affineSpan]
    have hx' : x ∈ line[ℝ, L₂.p, L₂.p + L₂.d] := (L₂.mem_iff_affineSpan x).mp hx2
    have hy' : y ∈ line[ℝ, L₂.p, L₂.p + L₂.d] := (L₂.mem_iff_affineSpan y).mp hy2
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hx' hy' hxy]
  exact fun z => (h1 z).trans (h2 z).symm

private lemma Line2.exists_inter {L₁ L₂ : Line2} (hc : cross L₁.d L₂.d ≠ 0) :
    ∃ O : ℝ², L₁.mem O ∧ L₂.mem O := by
  let t₁ := cross (L₂.p - L₁.p) L₂.d / cross L₁.d L₂.d
  let t₂ := cross (L₂.p - L₁.p) L₁.d / cross L₁.d L₂.d
  refine ⟨L₁.p + t₁ • L₁.d, ⟨t₁, rfl⟩, ⟨t₂, eq_of_coords_eq ?_ ?_⟩⟩
  · apply mul_right_cancel₀ hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₁, t₂, add_mul]
    rw [mul_right_comm _ (L₁.d 0), div_mul_cancel₀ _ hc,
        mul_right_comm _ (L₂.d 0), div_mul_cancel₀ _ hc]
    unfold cross; simp only [PiLp.sub_apply]; ring
  · apply mul_right_cancel₀ hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₁, t₂, add_mul]
    rw [mul_right_comm _ (L₁.d 1), div_mul_cancel₀ _ hc,
        mul_right_comm _ (L₂.d 1), div_mul_cancel₀ _ hc]
    unfold cross; simp only [PiLp.sub_apply]; ring

private lemma line2_of_totalDegree_one (P : MvPolynomial (Fin 2) ℝ) (hdeg : P.totalDegree = 1) :
    ∃ L : Line2, ∀ x : ℝ², MvPolynomial.eval (fun i => x i) P = 0 ↔ L.mem x := by
  let m0 : Fin 2 →₀ ℕ := 0
  let m1 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m2 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let c := MvPolynomial.coeff m0 P
  let a := MvPolynomial.coeff m1 P
  let b := MvPolynomial.coeff m2 P
  have hsupp : ∀ m ∈ P.support, m = m0 ∨ m = m1 ∨ m = m2 := by
    intro m hm
    have hle : m.sum (fun _ e => e) ≤ 1 := by
      rw [← hdeg]
      exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
    have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rw [hsum] at hle
    have hcases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; ext i; fin_cases i <;> simp [m0, h0, h1]
    · right; left; ext i; fin_cases i <;> simp [m1, h0, h1]
    · right; right; ext i; fin_cases i <;> simp [m2, h0, h1]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : P.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      apply Nat.le_zero.mp
      apply Finset.sup_le
      intro m hm
      rcases hsupp m hm with rfl | rfl | rfl
      · simp [m0]
      · exact (MvPolynomial.mem_support_iff.mp hm h.1).elim
      · exact (MvPolynomial.mem_support_iff.mp hm h.2).elim
    omega
  have heval (x : ℝ²) : MvPolynomial.eval (fun i => x i) P = a * x 0 + b * x 1 + c := by
    rw [MvPolynomial.eval_eq']
    have hsub : P.support ⊆ ({m0, m1, m2} : Finset (Fin 2 →₀ ℕ)) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hsupp m hm
    rw [Finset.sum_subset hsub]
    · have h01 : m0 ≠ m1 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [m0, m1] at this
      have h02 : m0 ≠ m2 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [m0, m2] at this
      have h12 : m1 ≠ m2 := fun h => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [m1, m2] at this
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp only [Fin.prod_univ_two, m0, m1, m2, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
        mul_one, Finsupp.single_eq_same, pow_one, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), one_mul]
      change c + (a * x 0 + b * x 1) = a * x 0 + b * x 1 + c
      ring
    · intro m _ hnm
      have hcm : MvPolynomial.coeff m P = 0 := Classical.not_not.mp (mt MvPolynomial.mem_support_iff.mpr hnm)
      rw [hcm, zero_mul]
  let nrm := a ^ 2 + b ^ 2
  have hnrm : 0 < nrm := by
    rcases hab with ha | hb
    · dsimp only [nrm]; nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · dsimp only [nrm]; nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  let p₀ : ℝ² := !₂[-c * a / nrm, -c * b / nrm]
  let d₀ : ℝ² := !₂[-b, a]
  have hd₀ : d₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : ℝ² => v 0) h
    have h1 := congrArg (fun v : ℝ² => v 1) h
    simp [d₀] at h0 h1
    exact hab.elim (fun ha => ha h1) (fun hb => hb h0)
  refine ⟨⟨p₀, d₀, hd₀⟩, fun x => ?_⟩
  rw [heval x, Line2.mem_iff_cross]
  unfold cross
  simp only [PiLp.sub_apply, p₀, d₀, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hident : (-b) * (x 1 - -c * b / nrm) - a * (x 0 - -c * a / nrm) =
      -(a * x 0 + b * x 1 + c) := by
    have hnrm0 : nrm ≠ 0 := hnrm.ne'
    dsimp only [nrm] at hnrm0 ⊢
    field_simp [hnrm0]
    ring
  rw [hident, neg_eq_zero]

-- Section 4: Counting ordinary lines from pairs between two distinct lines.

private lemma ordinary_from_good_pairs {s X Y E : Finset ℝ²} {L₁ L₂ : Line2}
    (hXs : X ⊆ s) (hYs : Y ⊆ s)
    (hX : ∀ p ∈ X, L₁.mem p ∧ ¬ L₂.mem p)
    (hY : ∀ q ∈ Y, L₂.mem q ∧ ¬ L₁.mem q)
    (hE : ∀ e ∈ E, ¬ L₁.mem e ∧ ¬ L₂.mem e)
    (P : Finset (ℝ² × ℝ²)) (hPsub : P ⊆ X ×ˢ Y)
    (hP : ∀ pq ∈ P, ∀ r ∈ s, r ∈ line[ℝ, pq.1, pq.2] → r = pq.1 ∨ r = pq.2 ∨ r ∈ E) :
    P.card ≤ (ordinaryLines s).card + X.card * E.card := by
  let Pgood := P.filter (fun pq => ∀ e ∈ E, e ∉ line[ℝ, pq.1, pq.2])
  let Pbad := P.filter (fun pq => ∃ e ∈ E, e ∈ line[ℝ, pq.1, pq.2])
  have hsplit : Pgood.card + Pbad.card = P.card := by
    have hneg : Pbad = P.filter (fun pq => ¬ ∀ e ∈ E, e ∉ line[ℝ, pq.1, pq.2]) := by
      ext pq; simp [Pbad]
    rw [hneg]
    dsimp only [Pgood]
    convert card_filter_add_not P (fun pq => ∀ e ∈ E, e ∉ line[ℝ, pq.1, pq.2])
  have hgood : Pgood.card ≤ (ordinaryLines s).card := by
    let sec : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun pq => line[ℝ, pq.1, pq.2]
    have hinj : Set.InjOn sec (Pgood : Set (ℝ² × ℝ²)) := by
      intro pq₁ h₁ pq₂ h₂ heq
      have h1mem := hPsub (Finset.mem_filter.mp h₁).1
      have h2mem := hPsub (Finset.mem_filter.mp h₂).1
      obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp h1mem
      obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp h2mem
      have hp2on : pq₂.1 ∈ line[ℝ, pq₁.1, pq₁.2] := by
        change pq₂.1 ∈ sec pq₁
        rw [heq]
        exact left_mem_affineSpan_pair ℝ _ _
      have hq2on : pq₂.2 ∈ line[ℝ, pq₁.1, pq₁.2] := by
        change pq₂.2 ∈ sec pq₁
        rw [heq]
        exact right_mem_affineSpan_pair ℝ _ _
      have e1 : pq₁.1 = pq₂.1 :=
        L₁.inter_line_unique (hX _ hp1).1 (hX _ hp2).1 (hY _ hq1).2 hp2on
      have hq2on' : pq₂.2 ∈ line[ℝ, pq₁.2, pq₁.1] := by
        rwa [AffineSubspace.affineSpan_pair_comm]
      have e2 : pq₁.2 = pq₂.2 :=
        L₂.inter_line_unique (hY _ hq1).1 (hY _ hq2).1 (hX _ hp1).2 hq2on'
      exact Prod.ext e1 e2
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro l hl
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hpqP, hnoE⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp (hPsub hpqP)
    have hne : pq.1 ≠ pq.2 := fun e => (hY _ hq).2 (e ▸ (hX _ hp).1)
    apply mem_ordinaryLines.mpr
    refine ⟨⟨pq.1, hXs hp, pq.2, hYs hq, hne, rfl⟩, Finset.card_eq_two.mpr ⟨pq.1, pq.2, hne, ?_⟩⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hrs, hrl⟩
      rcases hP pq hpqP r hrs hrl with rfl | rfl | hrE
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hnoE r hrE hrl).elim
    · rintro (rfl | rfl)
      · exact ⟨hXs hp, left_mem_affineSpan_pair ℝ _ _⟩
      · exact ⟨hYs hq, right_mem_affineSpan_pair ℝ _ _⟩
  have hbad : Pbad.card ≤ X.card * E.card := by
    rw [← Finset.card_product X E]
    have hchoose : ∀ pq ∈ Pbad, ∃ e ∈ E, e ∈ line[ℝ, pq.1, pq.2] :=
      fun pq hpq => (Finset.mem_filter.mp hpq).2
    let witness : ℝ² × ℝ² → ℝ² := fun pq =>
      if h : pq ∈ Pbad then Classical.choose (hchoose pq h) else 0
    let mapBad : ℝ² × ℝ² → ℝ² × ℝ² := fun pq => (pq.1, witness pq)
    have hmemBad : ∀ pq ∈ Pbad, witness pq ∈ E ∧ witness pq ∈ line[ℝ, pq.1, pq.2] := by
      intro pq hpq
      simp only [witness, dif_pos hpq]
      exact Classical.choose_spec (hchoose pq hpq)
    have hinj : Set.InjOn mapBad (Pbad : Set (ℝ² × ℝ²)) := by
      intro pq₁ h₁ pq₂ h₂ heq
      have ep : pq₁.1 = pq₂.1 := (Prod.mk.inj heq).1
      have ee : witness pq₁ = witness pq₂ := (Prod.mk.inj heq).2
      set e := witness pq₁
      obtain ⟨heE, he1⟩ := hmemBad pq₁ h₁
      obtain ⟨_, he2⟩ := hmemBad pq₂ h₂
      rw [← ee, ← ep] at he2
      obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp (hPsub (Finset.mem_filter.mp h₁).1)
      obtain ⟨_, hq2⟩ := Finset.mem_product.mp (hPsub (Finset.mem_filter.mp h₂).1)
      have hne1 : pq₁.1 ≠ e := fun h => (hE e heE).1 (h ▸ (hX _ hp1).1)
      have hline1 : line[ℝ, pq₁.1, pq₁.2] = line[ℝ, pq₁.1, e] :=
        (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) he1 hne1).symm
      have hline2 : line[ℝ, pq₁.1, pq₂.2] = line[ℝ, pq₁.1, e] :=
        (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) he2 hne1).symm
      have hq2on : pq₂.2 ∈ line[ℝ, pq₁.2, pq₁.1] := by
        rw [AffineSubspace.affineSpan_pair_comm, hline1, ← hline2]
        exact right_mem_affineSpan_pair ℝ _ _
      have eq2 : pq₁.2 = pq₂.2 :=
        L₂.inter_line_unique (hY _ hq1).1 (hY _ hq2).1 (hX _ hp1).2 hq2on
      exact Prod.ext ep eq2
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro pe hpe
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hpe
    obtain ⟨hp, _⟩ := Finset.mem_product.mp (hPsub (Finset.mem_filter.mp hpq).1)
    exact Finset.mem_product.mpr ⟨hp, (hmemBad pq hpq).1⟩
  omega

-- Section 5: Unified multiplicative model for three pairwise distinct lines.

private lemma parallel_coords_collinear {d x₁ x₂ x₃ : ℝ²} (hd : d ≠ 0)
    (hc : cross (x₂ - x₁) (x₃ - x₁) = 0) :
    (cross x₂ d - cross x₃ d) * dot2 x₁ d +
    (cross x₃ d - cross x₁ d) * dot2 x₂ d +
    (cross x₁ d - cross x₂ d) * dot2 x₃ d = 0 := by
  have hnorm : dot2 d d ≠ 0 := (dot2_self_pos hd).ne'
  unfold cross at hc ⊢
  unfold dot2 at hnorm ⊢
  simp only [PiLp.sub_apply] at hc
  have hmul : ((x₂ 0 * d 1 - x₂ 1 * d 0 - (x₃ 0 * d 1 - x₃ 1 * d 0)) * (x₁ 0 * d 0 + x₁ 1 * d 1) +
      (x₃ 0 * d 1 - x₃ 1 * d 0 - (x₁ 0 * d 1 - x₁ 1 * d 0)) * (x₂ 0 * d 0 + x₂ 1 * d 1) +
      (x₁ 0 * d 1 - x₁ 1 * d 0 - (x₂ 0 * d 1 - x₂ 1 * d 0)) * (x₃ 0 * d 0 + x₃ 1 * d 1)) =
      -((d 0 * d 0 + d 1 * d 1) *
        ((x₂ 0 - x₁ 0) * (x₃ 1 - x₁ 1) - (x₂ 1 - x₁ 1) * (x₃ 0 - x₁ 0))) := by
    ring
  rw [hmul, hc, mul_zero, neg_zero]

private lemma eq_of_cross_dot_eq {d x y : ℝ²} (hd : d ≠ 0)
    (hc : cross x d = cross y d) (hdot : dot2 x d = dot2 y d) : x = y := by
  have hnorm : dot2 d d ≠ 0 := (dot2_self_pos hd).ne'
  unfold cross at hc
  unfold dot2 at hdot hnorm
  apply eq_of_coords_eq
  · apply mul_right_cancel₀ hnorm
    have h1 : x 0 * (d 0 * d 0 + d 1 * d 1) - y 0 * (d 0 * d 0 + d 1 * d 1) =
        d 0 * ((x 0 * d 0 + x 1 * d 1) - (y 0 * d 0 + y 1 * d 1)) +
        d 1 * ((x 0 * d 1 - x 1 * d 0) - (y 0 * d 1 - y 1 * d 0)) := by ring
    rw [hdot, hc] at h1; linarith
  · apply mul_right_cancel₀ hnorm
    have h2 : x 1 * (d 0 * d 0 + d 1 * d 1) - y 1 * (d 0 * d 0 + d 1 * d 1) =
        d 1 * ((x 0 * d 0 + x 1 * d 1) - (y 0 * d 0 + y 1 * d 1)) -
        d 0 * ((x 0 * d 1 - x 1 * d 0) - (y 0 * d 1 - y 1 * d 0)) := by ring
    rw [hdot, hc] at h2; linarith

private lemma line_coord_unique {O e x : ℝ²} (he : e ≠ 0) (t : ℝ) (hx : x = O + t • e) :
    t = dot2 (x - O) e / dot2 e e := by
  have hpos : dot2 e e ≠ 0 := (dot2_self_pos he).ne'
  rw [hx, add_sub_cancel_left, eq_div_iff hpos]
  unfold dot2
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma basis_decomp {e₁ e₂ v : ℝ²} (hc : cross e₁ e₂ ≠ 0) :
    v = (cross v e₂ / cross e₁ e₂) • e₁ + (cross e₁ v / cross e₁ e₂) • e₂ := by
  apply eq_of_coords_eq
  · apply mul_right_cancel₀ hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul]
    rw [mul_right_comm _ (e₁ 0), div_mul_cancel₀ _ hc,
        mul_right_comm _ (e₂ 0), div_mul_cancel₀ _ hc]
    unfold cross; ring
  · apply mul_right_cancel₀ hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul]
    rw [mul_right_comm _ (e₁ 1), div_mul_cancel₀ _ hc,
        mul_right_comm _ (e₂ 1), div_mul_cancel₀ _ hc]
    unfold cross; ring

private lemma two_parallel_mul_model {L₁ L₂ L₃ : Line2}
    (h12 : ¬ ∀ x, L₁.mem x ↔ L₂.mem x)
    (_h13 : ¬ ∀ x, L₁.mem x ↔ L₃.mem x)
    (_h23 : ¬ ∀ x, L₂.mem x ↔ L₃.mem x)
    (hc12 : cross L₁.d L₂.d = 0) (hc31 : cross L₃.d L₁.d ≠ 0) :
    ∃ (u v w : ℝ² → ℝ),
      (∀ x, L₁.mem x ∧ ¬ L₂.mem x ∧ ¬ L₃.mem x → u x ≠ 0) ∧
      (∀ x, L₂.mem x ∧ ¬ L₁.mem x ∧ ¬ L₃.mem x → v x ≠ 0) ∧
      (∀ x, L₃.mem x ∧ ¬ L₁.mem x ∧ ¬ L₂.mem x → w x ≠ 0) ∧
      Set.InjOn u {x | L₁.mem x ∧ ¬ L₂.mem x ∧ ¬ L₃.mem x} ∧
      Set.InjOn v {x | L₂.mem x ∧ ¬ L₁.mem x ∧ ¬ L₃.mem x} ∧
      Set.InjOn w {x | L₃.mem x ∧ ¬ L₁.mem x ∧ ¬ L₂.mem x} ∧
      ∀ p q r, (L₁.mem p ∧ ¬ L₂.mem p ∧ ¬ L₃.mem p) →
               (L₂.mem q ∧ ¬ L₁.mem q ∧ ¬ L₃.mem q) →
               (L₃.mem r ∧ ¬ L₁.mem r ∧ ¬ L₂.mem r) →
               r ∈ line[ℝ, p, q] → u p * v q = w r := by
  have hc13 : cross L₁.d L₃.d ≠ 0 := by
    intro h; apply hc31; unfold cross at h ⊢; linarith
  have hc23 : cross L₂.d L₃.d ≠ 0 := by
    intro h
    apply hc13
    have hnorm := (dot2_self_pos L₂.hd).ne'
    unfold cross at hc12 h ⊢
    unfold dot2 at hnorm
    apply mul_right_cancel₀ hnorm
    have hident : (L₁.d 0 * L₃.d 1 - L₁.d 1 * L₃.d 0) * (L₂.d 0 * L₂.d 0 + L₂.d 1 * L₂.d 1) =
        (L₁.d 0 * L₂.d 0 + L₁.d 1 * L₂.d 1) * (L₂.d 0 * L₃.d 1 - L₂.d 1 * L₃.d 0) +
        (L₁.d 0 * L₂.d 1 - L₁.d 1 * L₂.d 0) * (L₂.d 0 * L₃.d 0 + L₂.d 1 * L₃.d 1) := by ring
    rw [hident, h, hc12]; ring
  obtain ⟨O₁, hO1_1, hO1_3⟩ := Line2.exists_inter hc13
  obtain ⟨O₂, hO2_2, hO2_3⟩ := Line2.exists_inter hc23
  have hO12 : O₁ ≠ O₂ := by
    intro heq
    apply h12
    rw [Line2.same_iff]
    refine ⟨hc12, ?_⟩
    obtain ⟨t₁, ht₁⟩ := hO1_1
    obtain ⟨t₂, ht₂⟩ := hO2_2
    rw [heq] at ht₁
    have hL2p : L₂.p = O₂ - t₂ • L₂.d := by rw [ht₂]; abel
    have hsub : cross L₁.d (L₂.p - L₁.p) = 0 := by
      have : L₂.p - L₁.p = t₁ • L₁.d - t₂ • L₂.d := by rw [hL2p, ht₁]; abel
      rw [this]
      unfold cross at hc12 ⊢
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hfac : L₁.d 0 * (t₁ * L₁.d 1 - t₂ * L₂.d 1) - L₁.d 1 * (t₁ * L₁.d 0 - t₂ * L₂.d 0) =
          -t₂ * (L₁.d 0 * L₂.d 1 - L₁.d 1 * L₂.d 0) := by ring
      rw [hfac, hc12]; ring
    exact (L₁.mem_iff_cross L₂.p).mpr hsub
  let e₁ := O₂ - O₁
  let e₂ := L₁.d
  have he1_cross : cross e₁ e₂ ≠ 0 := by
    obtain ⟨s₁, hs₁⟩ := hO1_3
    obtain ⟨s₂, hs₂⟩ := hO2_3
    have hs : s₂ - s₁ ≠ 0 := by
      intro h0
      have : s₁ = s₂ := by linarith
      exact hO12 (by rw [hs₁, hs₂, this])
    have he1eq : e₁ = (s₂ - s₁) • L₃.d := by
      dsimp only [e₁]; rw [hs₁, hs₂]; ext i; simp [PiLp.sub_apply, PiLp.smul_apply]; ring
    rw [he1eq]
    intro h0
    unfold cross at h0 hc31
    simp only [PiLp.smul_apply, smul_eq_mul] at h0
    have : (s₂ - s₁) * (L₃.d 0 * L₁.d 1 - L₃.d 1 * L₁.d 0) = 0 := by linarith
    exact (mul_eq_zero.mp this).elim hs hc31
  let a : ℝ² → ℝ := fun p => cross e₁ (p - O₁) / cross e₁ e₂
  let b : ℝ² → ℝ := fun q => cross e₁ (q - O₂) / cross e₁ e₂
  let c : ℝ² → ℝ := fun r => cross (r - O₁) e₂ / cross e₁ e₂
  have hp_eq : ∀ p, L₁.mem p → p = O₁ + a p • e₂ := by
    intro p hp
    have h1 : cross (p - O₁) e₂ = 0 := by
      obtain ⟨t, rfl⟩ := hp; obtain ⟨t₀, rfl⟩ := hO1_1
      unfold cross; simp [e₂, PiLp.sub_apply, PiLp.smul_apply]; ring
    have hdec := basis_decomp (v := p - O₁) he1_cross
    rw [h1, zero_div, zero_smul, zero_add] at hdec
    calc p = O₁ + (p - O₁) := by abel
      _ = O₁ + a p • e₂ := by rw [← hdec]
  have hq_eq : ∀ q, L₂.mem q → q = O₂ + b q • e₂ := by
    intro q hq
    have h1 : cross (q - O₂) e₂ = 0 := by
      obtain ⟨t, rfl⟩ := hq; obtain ⟨t₀, rfl⟩ := hO2_2
      unfold cross at hc12 ⊢
      simp only [e₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hfac : (L₂.p 0 + t * L₂.d 0 - (L₂.p 0 + t₀ * L₂.d 0)) * L₁.d 1 -
          (L₂.p 1 + t * L₂.d 1 - (L₂.p 1 + t₀ * L₂.d 1)) * L₁.d 0 =
          -(t - t₀) * (L₁.d 0 * L₂.d 1 - L₁.d 1 * L₂.d 0) := by ring
      rw [hfac, hc12]; ring
    have hdec := basis_decomp (v := q - O₂) he1_cross
    rw [h1, zero_div, zero_smul, zero_add] at hdec
    calc q = O₂ + (q - O₂) := by abel
      _ = O₂ + b q • e₂ := by rw [← hdec]
  have hr_eq : ∀ r, L₃.mem r → r = O₁ + c r • e₁ := by
    intro r hr
    have h1 : cross e₁ (r - O₁) = 0 := by
      obtain ⟨s, rfl⟩ := hr; obtain ⟨s₁, hs₁⟩ := hO1_3; obtain ⟨s₂, hs₂⟩ := hO2_3
      dsimp only [e₁]; rw [hs₁, hs₂]
      unfold cross; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdec := basis_decomp (v := r - O₁) he1_cross
    rw [h1, zero_div, zero_smul, add_zero] at hdec
    calc r = O₁ + (r - O₁) := by abel
      _ = O₁ + c r • e₁ := by rw [← hdec]
  have ha_ne : ∀ p, L₁.mem p ∧ ¬ L₂.mem p ∧ ¬ L₃.mem p → a p ≠ 0 := by
    rintro p ⟨hp1, _, hp3⟩ h0
    have heq := hp_eq p hp1
    rw [h0, zero_smul, add_zero] at heq
    exact hp3 (heq ▸ hO1_3)
  have hb_ne : ∀ q, L₂.mem q ∧ ¬ L₁.mem q ∧ ¬ L₃.mem q → b q ≠ 0 := by
    rintro q ⟨hq2, _, hq3⟩ h0
    have heq := hq_eq q hq2
    rw [h0, zero_smul, add_zero] at heq
    exact hq3 (heq ▸ hO2_3)
  have hc_ne : ∀ r, L₃.mem r ∧ ¬ L₁.mem r ∧ ¬ L₂.mem r → c r ≠ 0 ∧ c r ≠ 1 := by
    rintro r ⟨hr3, hr1, hr2⟩
    have heq := hr_eq r hr3
    constructor
    · intro h0
      rw [h0, zero_smul, add_zero] at heq
      exact hr1 (heq ▸ hO1_1)
    · intro h1
      rw [h1, one_smul] at heq
      have hrO2 : r = O₂ := by rw [heq]; dsimp only [e₁]; abel
      exact hr2 (hrO2 ▸ hO2_2)
  refine ⟨a, fun q => (b q)⁻¹, fun r => c r / (c r - 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ha_ne
  · intro q hq; exact inv_ne_zero (hb_ne q hq)
  · intro r hr
    obtain ⟨h0, h1⟩ := hc_ne r hr
    exact div_ne_zero h0 (sub_ne_zero.mpr h1)
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [hp_eq p₁ hp₁.1, hp_eq p₂ hp₂.1, heq]
  · intro q₁ hq₁ q₂ hq₂ heq
    have hb : b q₁ = b q₂ := inv_injective heq
    rw [hq_eq q₁ hq₁.1, hq_eq q₂ hq₂.1, hb]
  · intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨_, h1⟩ := hc_ne r₁ hr₁
    obtain ⟨_, h2⟩ := hc_ne r₂ hr₂
    have hsub1 : c r₁ - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hsub2 : c r₂ - 1 ≠ 0 := sub_ne_zero.mpr h2
    have hmul : c r₁ * (c r₂ - 1) = c r₂ * (c r₁ - 1) := by
      have := congrArg (fun x => x * (c r₁ - 1) * (c r₂ - 1)) heq
      field_simp [hsub1, hsub2] at this
      linarith
    have hceq : c r₁ = c r₂ := by linarith
    rw [hr_eq r₁ hr₁.1, hr_eq r₂ hr₂.1, hceq]
  · intro p q r hp hq hr hcol
    have hpq : p ≠ q := fun e => hq.2.1 (e ▸ hp.1)
    have hcr := (mem_line_iff_cross hpq).mp hcol
    have hpe := hp_eq p hp.1
    have hqe := hq_eq q hq.1
    have hre := hr_eq r hr.1
    have hqp : q - p = e₁ + (b q - a p) • e₂ := by
      conv_lhs => rw [hpe, hqe]
      dsimp only [e₁]; ext i; simp [PiLp.sub_apply, PiLp.smul_apply]; ring
    have hrp : r - p = c r • e₁ - a p • e₂ := by
      conv_lhs => rw [hpe, hre]
      ext i; simp [PiLp.sub_apply, PiLp.smul_apply]
    rw [hqp, hrp] at hcr
    have hfac : (a p * (c r - 1) - b q * c r) * cross e₁ e₂ = 0 := by
      unfold cross at hcr ⊢
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcr
      linarith
    have hrel : a p * (c r - 1) = b q * c r := by
      linarith [(mul_eq_zero.mp hfac).resolve_right he1_cross]
    have hb0 : b q ≠ 0 := hb_ne q hq
    have hc1 : c r - 1 ≠ 0 := sub_ne_zero.mpr (hc_ne r hr).2
    field_simp [hb0, hc1]
    linarith

private lemma three_lines_mul_model {L₁ L₂ L₃ : Line2}
    (h12 : ¬ ∀ x, L₁.mem x ↔ L₂.mem x)
    (h13 : ¬ ∀ x, L₁.mem x ↔ L₃.mem x)
    (h23 : ¬ ∀ x, L₂.mem x ↔ L₃.mem x) :
    ∃ (u v w : ℝ² → ℝ),
      (∀ x, L₁.mem x ∧ ¬ L₂.mem x ∧ ¬ L₃.mem x → u x ≠ 0) ∧
      (∀ x, L₂.mem x ∧ ¬ L₁.mem x ∧ ¬ L₃.mem x → v x ≠ 0) ∧
      (∀ x, L₃.mem x ∧ ¬ L₁.mem x ∧ ¬ L₂.mem x → w x ≠ 0) ∧
      Set.InjOn u {x | L₁.mem x ∧ ¬ L₂.mem x ∧ ¬ L₃.mem x} ∧
      Set.InjOn v {x | L₂.mem x ∧ ¬ L₁.mem x ∧ ¬ L₃.mem x} ∧
      Set.InjOn w {x | L₃.mem x ∧ ¬ L₁.mem x ∧ ¬ L₂.mem x} ∧
      ∀ p q r, (L₁.mem p ∧ ¬ L₂.mem p ∧ ¬ L₃.mem p) →
               (L₂.mem q ∧ ¬ L₁.mem q ∧ ¬ L₃.mem q) →
               (L₃.mem r ∧ ¬ L₁.mem r ∧ ¬ L₂.mem r) →
               r ∈ line[ℝ, p, q] → u p * v q = w r := by
  by_cases hc12 : cross L₁.d L₂.d = 0
  · by_cases hc31 : cross L₃.d L₁.d = 0
    · -- Subcase 1: All three lines are parallel.
      let γ₁ := cross L₁.p L₁.d
      let γ₂ := cross L₂.p L₁.d
      let γ₃ := cross L₃.p L₁.d
      have hcr1 : ∀ x, L₁.mem x → cross x L₁.d = γ₁ := by
        rintro x ⟨t, rfl⟩; dsimp only [γ₁]; unfold cross
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hcr2 : ∀ x, L₂.mem x → cross x L₁.d = γ₂ := by
        rintro x ⟨t, rfl⟩; dsimp only [γ₂]; unfold cross at hc12 ⊢
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hfac : (L₂.p 0 + t * L₂.d 0) * L₁.d 1 - (L₂.p 1 + t * L₂.d 1) * L₁.d 0 -
            (L₂.p 0 * L₁.d 1 - L₂.p 1 * L₁.d 0) =
            -t * (L₁.d 0 * L₂.d 1 - L₁.d 1 * L₂.d 0) := by ring
        rw [hc12] at hfac; linarith
      have hcr3 : ∀ x, L₃.mem x → cross x L₁.d = γ₃ := by
        rintro x ⟨t, rfl⟩; dsimp only [γ₃]; unfold cross at hc31 ⊢
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hfac : (L₃.p 0 + t * L₃.d 0) * L₁.d 1 - (L₃.p 1 + t * L₃.d 1) * L₁.d 0 -
            (L₃.p 0 * L₁.d 1 - L₃.p 1 * L₁.d 0) =
            t * (L₃.d 0 * L₁.d 1 - L₃.d 1 * L₁.d 0) := by ring
        rw [hc31] at hfac; linarith
      have hg12 : γ₁ ≠ γ₂ := by
        intro heq; apply h12; rw [Line2.same_iff]; refine ⟨hc12, ?_⟩
        rw [L₁.mem_iff_cross]; dsimp only [γ₁, γ₂] at heq; unfold cross at heq ⊢
        simp only [PiLp.sub_apply]; linarith
      have hg13 : γ₁ ≠ γ₃ := by
        intro heq; apply h13; rw [Line2.same_iff]; refine ⟨?_, ?_⟩
        · unfold cross at hc31 ⊢; linarith
        · rw [L₁.mem_iff_cross]; dsimp only [γ₁, γ₃] at heq; unfold cross at heq ⊢
          simp only [PiLp.sub_apply]; linarith
      have hg23 : γ₂ ≠ γ₃ := by
        intro heq; apply h23; rw [Line2.same_iff]
        have hnorm := (dot2_self_pos L₁.hd).ne'
        have hc23 : cross L₂.d L₃.d = 0 := by
          unfold cross at hc12 hc31 ⊢; unfold dot2 at hnorm
          apply mul_right_cancel₀ hnorm
          have : (L₂.d 0 * L₃.d 1 - L₂.d 1 * L₃.d 0) * (L₁.d 0 * L₁.d 0 + L₁.d 1 * L₁.d 1) =
              -((L₁.d 0 * L₂.d 1 - L₁.d 1 * L₂.d 0) * (L₁.d 0 * L₃.d 0 + L₁.d 1 * L₃.d 1) +
                (L₃.d 0 * L₁.d 1 - L₃.d 1 * L₁.d 0) * (L₁.d 0 * L₂.d 0 + L₁.d 1 * L₂.d 1)) := by ring
          rw [this, hc12, hc31]; ring
        refine ⟨hc23, ?_⟩
        rw [L₂.mem_iff_cross]
        dsimp only [γ₂, γ₃] at heq
        unfold cross at hc12 heq ⊢; unfold dot2 at hnorm
        apply mul_right_cancel₀ hnorm
        simp only [PiLp.sub_apply]
        have : (L₂.d 0 * (L₃.p 1 - L₂.p 1) - L₂.d 1 * (L₃.p 0 - L₂.p 0)) *
            (L₁.d 0 * L₁.d 0 + L₁.d 1 * L₁.d 1) =
            (L₁.d 0 * L₂.d 0 + L₁.d 1 * L₂.d 1) *
              ((L₂.p 0 * L₁.d 1 - L₂.p 1 * L₁.d 0) - (L₃.p 0 * L₁.d 1 - L₃.p 1 * L₁.d 0)) -
            (L₁.d 0 * L₂.d 1 - L₁.d 1 * L₂.d 0) *
              (L₁.d 0 * (L₃.p 0 - L₂.p 0) + L₁.d 1 * (L₃.p 1 - L₂.p 1)) := by ring
        rw [this, hc12, heq]; ring
      refine ⟨fun p => Real.exp ((γ₂ - γ₃) * dot2 p L₁.d),
              fun q => Real.exp ((γ₃ - γ₁) * dot2 q L₁.d),
              fun r => Real.exp (-((γ₁ - γ₂) * dot2 r L₁.d)),
              fun _ _ => (Real.exp_pos _).ne',
              fun _ _ => (Real.exp_pos _).ne',
              fun _ _ => (Real.exp_pos _).ne', ?_, ?_, ?_, ?_⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hmul := Real.exp_injective heq
        have hdot := mul_left_cancel₀ (sub_ne_zero.mpr hg23) hmul
        exact eq_of_cross_dot_eq L₁.hd ((hcr1 p₁ hp₁.1).trans (hcr1 p₂ hp₂.1).symm) hdot
      · intro q₁ hq₁ q₂ hq₂ heq
        have hmul := Real.exp_injective heq
        have hdot := mul_left_cancel₀ (sub_ne_zero.mpr hg13.symm) hmul
        exact eq_of_cross_dot_eq L₁.hd ((hcr2 q₁ hq₁.1).trans (hcr2 q₂ hq₂.1).symm) hdot
      · intro r₁ hr₁ r₂ hr₂ heq
        have hmul := neg_inj.mp (Real.exp_injective heq)
        have hdot := mul_left_cancel₀ (sub_ne_zero.mpr hg12) hmul
        exact eq_of_cross_dot_eq L₁.hd ((hcr3 r₁ hr₁.1).trans (hcr3 r₂ hr₂.1).symm) hdot
      · intro p q r hp hq hr hcol
        have hpq : p ≠ q := fun e => hq.2.1 (e ▸ hp.1)
        have hcr := parallel_coords_collinear L₁.hd ((mem_line_iff_cross hpq).mp hcol)
        rw [hcr1 p hp.1, hcr2 q hq.1, hcr3 r hr.1] at hcr
        rw [← Real.exp_add]
        congr 1
        linarith
    · -- Subcase 2a: L1 || L2, L3 transversal.
      exact two_parallel_mul_model h12 h13 h23 hc12 hc31
  · by_cases hc23 : cross L₂.d L₃.d = 0
    · -- Subcase 2b: L2 || L3, L1 transversal.
      have h32 : ¬ ∀ x, L₃.mem x ↔ L₂.mem x := fun h => h23 (fun x => (h x).symm)
      have h21 : ¬ ∀ x, L₂.mem x ↔ L₁.mem x := fun h => h12 (fun x => (h x).symm)
      have h31 : ¬ ∀ x, L₃.mem x ↔ L₁.mem x := fun h => h13 (fun x => (h x).symm)
      obtain ⟨u', v', w', hu0, hv0, hw0, hui, hvi, hwi, hrel⟩ :=
        two_parallel_mul_model h23 h21 h31 hc23 (by intro h; exact hc12 (by unfold cross at h ⊢; linarith))
      refine ⟨fun p => (w' p)⁻¹, u', fun r => (v' r)⁻¹, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; exact inv_ne_zero (hw0 p ⟨hp.1, hp.2.1, hp.2.2⟩)
      · intro q hq; exact hu0 q ⟨hq.1, hq.2.2, hq.2.1⟩
      · intro r hr; exact inv_ne_zero (hv0 r ⟨hr.1, hr.2.2, hr.2.1⟩)
      · intro p₁ hp₁ p₂ hp₂ heq
        exact hwi ⟨hp₁.1, hp₁.2.1, hp₁.2.2⟩ ⟨hp₂.1, hp₂.2.1, hp₂.2.2⟩ (inv_injective heq)
      · intro q₁ hq₁ q₂ hq₂ heq
        exact hui ⟨hq₁.1, hq₁.2.2, hq₁.2.1⟩ ⟨hq₂.1, hq₂.2.2, hq₂.2.1⟩ heq
      · intro r₁ hr₁ r₂ hr₂ heq
        exact hvi ⟨hr₁.1, hr₁.2.2, hr₁.2.1⟩ ⟨hr₂.1, hr₂.2.2, hr₂.2.1⟩ (inv_injective heq)
      · intro p q r hp hq hr hcol
        have hpq : p ≠ q := fun e => hq.2.1 (e ▸ hp.1)
        have hqr : q ≠ r := fun e => hr.2.2 (e ▸ hq.1)
        have hp_on : p ∈ line[ℝ, q, r] := by
          rw [mem_line_iff_cross hqr]
          have h := (mem_line_iff_cross hpq).mp hcol
          unfold cross at h ⊢
          simp only [PiLp.sub_apply] at h ⊢
          linarith
        have heq := hrel q r p ⟨hq.1, hq.2.2, hq.2.1⟩ ⟨hr.1, hr.2.2, hr.2.1⟩ ⟨hp.1, hp.2.1, hp.2.2⟩ hp_on
        have hvne := hv0 r ⟨hr.1, hr.2.2, hr.2.1⟩
        have hwne := hw0 p ⟨hp.1, hp.2.1, hp.2.2⟩
        field_simp [hvne, hwne]
        linarith
    · by_cases hc31 : cross L₃.d L₁.d = 0
      · -- Subcase 2c: L3 || L1, L2 transversal.
        have h31 : ¬ ∀ x, L₃.mem x ↔ L₁.mem x := fun h => h13 (fun x => (h x).symm)
        have h32 : ¬ ∀ x, L₃.mem x ↔ L₂.mem x := fun h => h23 (fun x => (h x).symm)
        obtain ⟨u', v', w', hu0, hv0, hw0, hui, hvi, hwi, hrel⟩ :=
          two_parallel_mul_model h31 h32 h12 hc31 hc23
        refine ⟨v', fun q => (w' q)⁻¹, fun r => (u' r)⁻¹, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp; exact hv0 p ⟨hp.1, hp.2.2, hp.2.1⟩
        · intro q hq; exact inv_ne_zero (hw0 q ⟨hq.1, hq.2.2, hq.2.1⟩)
        · intro r hr; exact inv_ne_zero (hu0 r ⟨hr.1, hr.2.1, hr.2.2⟩)
        · intro p₁ hp₁ p₂ hp₂ heq
          exact hvi ⟨hp₁.1, hp₁.2.2, hp₁.2.1⟩ ⟨hp₂.1, hp₂.2.2, hp₂.2.1⟩ heq
        · intro q₁ hq₁ q₂ hq₂ heq
          exact hwi ⟨hq₁.1, hq₁.2.2, hq₁.2.1⟩ ⟨hq₂.1, hq₂.2.2, hq₂.2.1⟩ (inv_injective heq)
        · intro r₁ hr₁ r₂ hr₂ heq
          exact hui ⟨hr₁.1, hr₁.2.1, hr₁.2.2⟩ ⟨hr₂.1, hr₂.2.1, hr₂.2.2⟩ (inv_injective heq)
        · intro p q r hp hq hr hcol
          have hpq : p ≠ q := fun e => hq.2.1 (e ▸ hp.1)
          have hrp : r ≠ p := fun e => hp.2.2 (e ▸ hr.1)
          have hq_on : q ∈ line[ℝ, r, p] := by
            rw [mem_line_iff_cross hrp]
            have h := (mem_line_iff_cross hpq).mp hcol
            unfold cross at h ⊢
            simp only [PiLp.sub_apply] at h ⊢
            linarith
          have heq := hrel r p q ⟨hr.1, hr.2.1, hr.2.2⟩ ⟨hp.1, hp.2.2, hp.2.1⟩ ⟨hq.1, hq.2.2, hq.2.1⟩ hq_on
          have hune := hu0 r ⟨hr.1, hr.2.1, hr.2.2⟩
          have hwne := hw0 q ⟨hq.1, hq.2.2, hq.2.1⟩
          field_simp [hune, hwne]
          linarith
      · -- Subcase 3 & 4: No two lines are parallel.
        obtain ⟨P12, hP12_1, hP12_2⟩ := Line2.exists_inter hc12
        obtain ⟨P23, hP23_2, hP23_3⟩ := Line2.exists_inter hc23
        obtain ⟨P31, hP31_3, hP31_1⟩ := Line2.exists_inter hc31
        by_cases hconc : P12 = P23
        · -- Subcase 3: Concurrent at O = P12.
          let O := P12
          have hO1 : L₁.mem O := hP12_1
          have hO2 : L₂.mem O := hP12_2
          have hO3 : L₃.mem O := by dsimp only [O]; rw [hconc]; exact hP23_3
          let t1 : ℝ² → ℝ := fun p => dot2 (p - O) L₁.d / dot2 L₁.d L₁.d
          let t2 : ℝ² → ℝ := fun q => dot2 (q - O) L₂.d / dot2 L₂.d L₂.d
          let t3 : ℝ² → ℝ := fun r => dot2 (r - O) L₃.d / dot2 L₃.d L₃.d
          have hp_eq : ∀ p, L₁.mem p → p = O + t1 p • L₁.d := by
            intro p hp
            obtain ⟨s, rfl⟩ := hp; obtain ⟨s₀, hs₀⟩ := hO1
            have hrel : L₁.p + s • L₁.d = O + (s - s₀) • L₁.d := by
              rw [hs₀]; ext i; simp [PiLp.add_apply, PiLp.smul_apply]; ring
            have hcoord : s - s₀ = t1 (L₁.p + s • L₁.d) := line_coord_unique L₁.hd (s - s₀) hrel
            exact hrel.trans (by rw [hcoord])
          have hq_eq : ∀ q, L₂.mem q → q = O + t2 q • L₂.d := by
            intro q hq
            obtain ⟨s, rfl⟩ := hq; obtain ⟨s₀, hs₀⟩ := hO2
            have hrel : L₂.p + s • L₂.d = O + (s - s₀) • L₂.d := by
              rw [hs₀]; ext i; simp [PiLp.add_apply, PiLp.smul_apply]; ring
            have hcoord : s - s₀ = t2 (L₂.p + s • L₂.d) := line_coord_unique L₂.hd (s - s₀) hrel
            exact hrel.trans (by rw [hcoord])
          have hr_eq : ∀ r, L₃.mem r → r = O + t3 r • L₃.d := by
            intro r hr
            obtain ⟨s, rfl⟩ := hr; obtain ⟨s₀, hs₀⟩ := hO3
            have hrel : L₃.p + s • L₃.d = O + (s - s₀) • L₃.d := by
              rw [hs₀]; ext i; simp [PiLp.add_apply, PiLp.smul_apply]; ring
            have hcoord : s - s₀ = t3 (L₃.p + s • L₃.d) := line_coord_unique L₃.hd (s - s₀) hrel
            exact hrel.trans (by rw [hcoord])
          have ht1_ne : ∀ p, L₁.mem p ∧ ¬ L₂.mem p ∧ ¬ L₃.mem p → t1 p ≠ 0 := by
            rintro p ⟨hp1, hp2, _⟩ h0
            have := hp_eq p hp1; rw [h0, zero_smul, add_zero] at this
            exact hp2 (this ▸ hO2)
          have ht2_ne : ∀ q, L₂.mem q ∧ ¬ L₁.mem q ∧ ¬ L₃.mem q → t2 q ≠ 0 := by
            rintro q ⟨hq2, hq1, _⟩ h0
            have := hq_eq q hq2; rw [h0, zero_smul, add_zero] at this
            exact hq1 (this ▸ hO1)
          have ht3_ne : ∀ r, L₃.mem r ∧ ¬ L₁.mem r ∧ ¬ L₂.mem r → t3 r ≠ 0 := by
            rintro r ⟨hr3, hr1, _⟩ h0
            have := hr_eq r hr3; rw [h0, zero_smul, add_zero] at this
            exact hr1 (this ▸ hO1)
          refine ⟨fun p => Real.exp (cross L₂.d L₃.d / t1 p),
                  fun q => Real.exp (cross L₃.d L₁.d / t2 q),
                  fun r => Real.exp (-(cross L₁.d L₂.d / t3 r)),
                  fun _ _ => (Real.exp_pos _).ne',
                  fun _ _ => (Real.exp_pos _).ne',
                  fun _ _ => (Real.exp_pos _).ne', ?_, ?_, ?_, ?_⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have hd := Real.exp_injective heq
            have h1 := ht1_ne p₁ hp₁
            have h2 := ht1_ne p₂ hp₂
            have ht : t1 p₁ = t1 p₂ := by
              field_simp [h1, h2, hc23] at hd
              exact hd.symm
            rw [hp_eq p₁ hp₁.1, hp_eq p₂ hp₂.1, ht]
          · intro q₁ hq₁ q₂ hq₂ heq
            have hd := Real.exp_injective heq
            have h1 := ht2_ne q₁ hq₁
            have h2 := ht2_ne q₂ hq₂
            have ht : t2 q₁ = t2 q₂ := by
              field_simp [h1, h2, hc31] at hd
              exact hd.symm
            rw [hq_eq q₁ hq₁.1, hq_eq q₂ hq₂.1, ht]
          · intro r₁ hr₁ r₂ hr₂ heq
            have hd := neg_inj.mp (Real.exp_injective heq)
            have h1 := ht3_ne r₁ hr₁
            have h2 := ht3_ne r₂ hr₂
            have ht : t3 r₁ = t3 r₂ := by
              field_simp [h1, h2, hc12] at hd
              exact hd.symm
            rw [hr_eq r₁ hr₁.1, hr_eq r₂ hr₂.1, ht]
          · intro p q r hp hq hr hcol
            have hpq : p ≠ q := fun e => hq.2.1 (e ▸ hp.1)
            have hcr := (mem_line_iff_cross hpq).mp hcol
            rw [hp_eq p hp.1, hq_eq q hq.1, hr_eq r hr.1] at hcr
            have hsum : t2 q * t3 r * cross L₂.d L₃.d + t3 r * t1 p * cross L₃.d L₁.d +
                t1 p * t2 q * cross L₁.d L₂.d = 0 := by
              unfold cross at hcr ⊢
              simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcr
              linarith
            have h1 := ht1_ne p hp; have h2 := ht2_ne q hq; have h3 := ht3_ne r hr
            rw [← Real.exp_add]
            congr 1
            field_simp [h1, h2, h3]
            linarith
        · -- Subcase 4: Triangle with vertices P12, P23, P31.
          have hP31_ne_12 : P31 ≠ P12 := by
            intro heq
            have h1 : P12 ∈ ({P12, P23} : Finset ℝ²).filter (fun x => L₂.mem x ∧ L₃.mem x) :=
              Finset.mem_filter.mpr ⟨by simp, hP12_2, heq ▸ hP31_3⟩
            have h2 : P23 ∈ ({P12, P23} : Finset ℝ²).filter (fun x => L₂.mem x ∧ L₃.mem x) :=
              Finset.mem_filter.mpr ⟨by simp, hP23_2, hP23_3⟩
            exact hconc (Finset.card_le_one.mp (Line2.inter_card_le_one h23 {P12, P23}) P12 h1 P23 h2)
          let e₁ := P23 - P12
          let e₂ := P31 - P12
          have he12_cross : cross e₁ e₂ ≠ 0 := by
            obtain ⟨s₁, hs₁⟩ := hP12_2; obtain ⟨s₂, hs₂⟩ := hP23_2
            obtain ⟨r₁, hr₁⟩ := hP12_1; obtain ⟨r₂, hr₂⟩ := hP31_1
            have hs : s₂ - s₁ ≠ 0 := fun h0 => hconc (by rw [hs₁, hs₂, show s₁ = s₂ by linarith])
            have hr : r₂ - r₁ ≠ 0 := fun h0 => hP31_ne_12 (by rw [hr₁, hr₂, show r₁ = r₂ by linarith])
            have he1 : e₁ = (s₂ - s₁) • L₂.d := by
              dsimp only [e₁]; rw [hs₁, hs₂]; ext i; simp [PiLp.sub_apply, PiLp.smul_apply]; ring
            have he2 : e₂ = (r₂ - r₁) • L₁.d := by
              dsimp only [e₂]; rw [hr₁, hr₂]; ext i; simp [PiLp.sub_apply, PiLp.smul_apply]; ring
            rw [he1, he2]
            intro h0
            unfold cross at h0 hc12
            simp only [PiLp.smul_apply, smul_eq_mul] at h0
            have hfac : (s₂ - s₁) * (r₂ - r₁) * (L₁.d 0 * L₂.d 1 - L₁.d 1 * L₂.d 0) = 0 := by linarith
            rcases mul_eq_zero.mp hfac with hmul | hcr
            · exact (mul_eq_zero.mp hmul).elim hs hr
            · exact hc12 hcr
          let a : ℝ² → ℝ := fun p => cross e₁ (p - P12) / cross e₁ e₂
          let b : ℝ² → ℝ := fun q => cross (q - P12) e₂ / cross e₁ e₂
          let c : ℝ² → ℝ := fun r => cross (r - P12) e₂ / cross e₁ e₂
          have hp_eq : ∀ p, L₁.mem p → p = P12 + a p • e₂ := by
            intro p hp
            have h1 : cross (p - P12) e₂ = 0 := by
              obtain ⟨t, rfl⟩ := hp; obtain ⟨r₁, hr₁⟩ := hP12_1; obtain ⟨r₂, hr₂⟩ := hP31_1
              dsimp only [e₂]; rw [hr₁, hr₂]
              unfold cross; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            have hdec := basis_decomp (v := p - P12) he12_cross
            rw [h1, zero_div, zero_smul, zero_add] at hdec
            calc p = P12 + (p - P12) := by abel
              _ = P12 + a p • e₂ := by rw [← hdec]
          have hq_eq : ∀ q, L₂.mem q → q = P12 + b q • e₁ := by
            intro q hq
            have h1 : cross e₁ (q - P12) = 0 := by
              obtain ⟨t, rfl⟩ := hq; obtain ⟨s₁, hs₁⟩ := hP12_2; obtain ⟨s₂, hs₂⟩ := hP23_2
              dsimp only [e₁]; rw [hs₁, hs₂]
              unfold cross; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            have hdec := basis_decomp (v := q - P12) he12_cross
            rw [h1, zero_div, zero_smul, add_zero] at hdec
            calc q = P12 + (q - P12) := by abel
              _ = P12 + b q • e₁ := by rw [← hdec]
          have hr_eq : ∀ r, L₃.mem r → r = P12 + c r • e₁ + (1 - c r) • e₂ := by
            intro r hr
            have h3 : cross (P23 - P31) (r - P31) = 0 := by
              obtain ⟨t, rfl⟩ := hr; obtain ⟨t₁, ht₁⟩ := hP23_3; obtain ⟨t₂, ht₂⟩ := hP31_3
              rw [ht₁, ht₂]
              unfold cross; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            have hdec := basis_decomp (v := r - P12) he12_cross
            set u₁ := cross (r - P12) e₂ / cross e₁ e₂
            set u₂ := cross e₁ (r - P12) / cross e₁ e₂
            have hr' : r - P31 = u₁ • e₁ + (u₂ - 1) • e₂ := by
              have h1 : r - P31 = (r - P12) - e₂ := by dsimp only [e₂]; abel
              rw [h1, hdec]
              ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
            have hdiff : P23 - P31 = e₁ - e₂ := by dsimp only [e₁, e₂]; abel
            rw [hdiff, hr'] at h3
            have hsum : (u₁ + u₂ - 1) * cross e₁ e₂ = 0 := by
              unfold cross at h3 ⊢
              simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h3
              linarith
            have hu2 : u₂ = 1 - u₁ := by linarith [(mul_eq_zero.mp hsum).resolve_right he12_cross]
            have : r = P12 + (r - P12) := by abel
            calc r = P12 + (r - P12) := this
              _ = P12 + (u₁ • e₁ + u₂ • e₂) := by rw [hdec]
              _ = P12 + c r • e₁ + (1 - c r) • e₂ := by
                rw [hu2]
                ext i; simp [c, u₁, PiLp.add_apply, PiLp.smul_apply]; ring
          have ha_ne : ∀ p, L₁.mem p ∧ ¬ L₂.mem p ∧ ¬ L₃.mem p → a p ≠ 0 ∧ a p ≠ 1 := by
            rintro p ⟨hp1, hp2, hp3⟩
            have heq := hp_eq p hp1
            constructor
            · intro h0; rw [h0, zero_smul, add_zero] at heq; exact hp2 (heq ▸ hP12_2)
            · intro h1; rw [h1, one_smul] at heq
              have : p = P31 := by rw [heq]; dsimp only [e₂]; abel
              exact hp3 (this ▸ hP31_3)
          have hb_ne : ∀ q, L₂.mem q ∧ ¬ L₁.mem q ∧ ¬ L₃.mem q → b q ≠ 0 ∧ b q ≠ 1 := by
            rintro q ⟨hq2, hq1, hq3⟩
            have heq := hq_eq q hq2
            constructor
            · intro h0; rw [h0, zero_smul, add_zero] at heq; exact hq1 (heq ▸ hP12_1)
            · intro h1; rw [h1, one_smul] at heq
              have : q = P23 := by rw [heq]; dsimp only [e₁]; abel
              exact hq3 (this ▸ hP23_3)
          have hc_ne : ∀ r, L₃.mem r ∧ ¬ L₁.mem r ∧ ¬ L₂.mem r → c r ≠ 0 ∧ c r ≠ 1 := by
            rintro r ⟨hr3, hr1, hr2⟩
            have heq := hr_eq r hr3
            constructor
            · intro h0
              have : r = P31 := by rw [heq, h0]; dsimp only [e₂]; ext i; simp
              exact hr1 (this ▸ hP31_1)
            · intro h1
              have : r = P23 := by rw [heq, h1]; dsimp only [e₁]; ext i; simp
              exact hr2 (this ▸ hP23_2)
          refine ⟨fun p => a p / (1 - a p),
                  fun q => (1 - b q) / b q,
                  fun r => (c r - 1) / c r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro p hp; obtain ⟨h0, h1⟩ := ha_ne p hp
            exact div_ne_zero h0 (sub_ne_zero.mpr h1.symm)
          · intro q hq; obtain ⟨h0, h1⟩ := hb_ne q hq
            exact div_ne_zero (sub_ne_zero.mpr h1.symm) h0
          · intro r hr; obtain ⟨h0, h1⟩ := hc_ne r hr
            exact div_ne_zero (sub_ne_zero.mpr h1) h0
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 : 1 - a p₁ ≠ 0 := sub_ne_zero.mpr (ha_ne p₁ hp₁).2.symm
            have h2 : 1 - a p₂ ≠ 0 := sub_ne_zero.mpr (ha_ne p₂ hp₂).2.symm
            have hmul : a p₁ * (1 - a p₂) = a p₂ * (1 - a p₁) := by
              have := congrArg (fun x => x * (1 - a p₁) * (1 - a p₂)) heq
              field_simp [h1, h2] at this; linarith
            have haeq : a p₁ = a p₂ := by linarith
            rw [hp_eq p₁ hp₁.1, hp_eq p₂ hp₂.1, haeq]
          · intro q₁ hq₁ q₂ hq₂ heq
            have h1 : b q₁ ≠ 0 := (hb_ne q₁ hq₁).1
            have h2 : b q₂ ≠ 0 := (hb_ne q₂ hq₂).1
            have hmul : (1 - b q₁) * b q₂ = (1 - b q₂) * b q₁ := by
              have := congrArg (fun x => x * b q₁ * b q₂) heq
              field_simp [h1, h2] at this; linarith
            have hbeq : b q₁ = b q₂ := by linarith
            rw [hq_eq q₁ hq₁.1, hq_eq q₂ hq₂.1, hbeq]
          · intro r₁ hr₁ r₂ hr₂ heq
            have h1 : c r₁ ≠ 0 := (hc_ne r₁ hr₁).1
            have h2 : c r₂ ≠ 0 := (hc_ne r₂ hr₂).1
            have hmul : (c r₁ - 1) * c r₂ = (c r₂ - 1) * c r₁ := by
              have := congrArg (fun x => x * c r₁ * c r₂) heq
              field_simp [h1, h2] at this; linarith
            have hceq : c r₁ = c r₂ := by linarith
            rw [hr_eq r₁ hr₁.1, hr_eq r₂ hr₂.1, hceq]
          · intro p q r hp hq hr hcol
            have hpq : p ≠ q := fun e => hq.2.1 (e ▸ hp.1)
            have hcr := (mem_line_iff_cross hpq).mp hcol
            have hqp : q - p = b q • e₁ - a p • e₂ := by
              conv_lhs => rw [hp_eq p hp.1, hq_eq q hq.1]
              ext i; simp [PiLp.sub_apply, PiLp.smul_apply]
            have hrp : r - p = c r • e₁ + (1 - c r - a p) • e₂ := by
              conv_lhs => rw [hp_eq p hp.1, hr_eq r hr.1]
              ext i; simp [PiLp.sub_apply, PiLp.smul_apply]; ring
            rw [hqp, hrp] at hcr
            have hfac : (b q * (1 - c r - a p) + a p * c r) * cross e₁ e₂ = 0 := by
              unfold cross at hcr ⊢
              simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcr
              linarith
            have hrel : b q * (1 - c r - a p) + a p * c r = 0 :=
              (mul_eq_zero.mp hfac).resolve_right he12_cross
            have h1 : 1 - a p ≠ 0 := sub_ne_zero.mpr (ha_ne p hp).2.symm
            have h2 : b q ≠ 0 := (hb_ne q hq).1
            have h3 : c r ≠ 0 := (hc_ne r hr).1
            field_simp [h1, h2, h3]
            linarith

-- Section 6: Pullback of multiplicative misses to ordinary lines on three lines.

private lemma pullback_miss_card {X Y : Finset ℝ²} {C : Finset ℝ}
    {f : ℝ² → ℝ} {g : ℝ² → ℝ} {op : ℝ → ℝ → ℝ}
    (hf : Set.InjOn f (X : Set ℝ²)) (hg : Set.InjOn g (Y : Set ℝ²)) :
    (((X.image f ×ˢ Y.image g).filter (fun p => op p.1 p.2 ∉ C)).card) =
      ((X ×ˢ Y).filter (fun pq => op (f pq.1) (g pq.2) ∉ C)).card := by
  let fg : ℝ² × ℝ² → ℝ × ℝ := fun pq => (f pq.1, g pq.2)
  have hinj : Set.InjOn fg (((X ×ˢ Y).filter (fun pq => op (f pq.1) (g pq.2) ∉ C)) : Set (ℝ² × ℝ²)) := by
    intro a ha b hb heq
    have ha' := Finset.mem_product.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_product.mp (Finset.mem_filter.mp hb).1
    exact Prod.ext (hf ha'.1 hb'.1 (Prod.mk.inj heq).1) (hg ha'.2 hb'.2 (Prod.mk.inj heq).2)
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, fg, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩, hnot⟩
    exact ⟨(p, q), ⟨⟨hp, hq⟩, hnot⟩, rfl, rfl⟩
  · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, hnot⟩, rfl, rfl⟩
    exact ⟨⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩, hnot⟩

private lemma exists_off_line {s : Finset ℝ²} (hcol : ¬ Collinear ℝ (s : Set ℝ²)) (L : Line2) :
    ∃ p ∈ s, p ∉ line[ℝ, L.p, L.p + L.d] := by
  by_contra h
  push Not at h
  apply hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨L.p, L.d, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := (L.mem_iff_affineSpan x).mpr (h x hx)
  exact ⟨t, by rw [vadd_eq_add, add_comm, ht]⟩

private lemma two_lines_contradiction {s : Finset ℝ²} {K : ℕ} {L₁ L₂ : Line2}
    (h12 : ¬ ∀ x, L₁.mem x ↔ L₂.mem x)
    (hn : 10000 * (K + 4) ≤ s.card)
    (hord : (ordinaryLines s).card ≤ s.card)
    (hcov : (s.filter (fun x => ¬ L₁.mem x ∧ ¬ L₂.mem x)).card ≤ K)
    (hb1 : 2 * (s.filter (fun x => L₁.mem x)).card + 1 < s.card)
    (hb2 : 2 * (s.filter (fun x => L₂.mem x)).card + 1 < s.card) : False := by
  let A := s.filter (fun x => L₁.mem x ∧ ¬ L₂.mem x)
  let B := s.filter (fun x => L₂.mem x ∧ ¬ L₁.mem x)
  let E := s.filter (fun x => ¬ L₁.mem x ∧ ¬ L₂.mem x)
  let I := s.filter (fun x => L₁.mem x ∧ L₂.mem x)
  have hI : I.card ≤ 1 := Line2.inter_card_le_one h12 s
  have hE : E.card ≤ K := hcov
  have hpart : s.card ≤ A.card + B.card + E.card + I.card := by
    have hsub : s ⊆ (A ∪ B) ∪ (E ∪ I) := by
      intro x hx
      simp only [Finset.mem_union, A, B, E, I, Finset.mem_filter]
      by_cases h1 : L₁.mem x <;> by_cases h2 : L₂.mem x <;> simp [hx, h1, h2]
    calc s.card ≤ ((A ∪ B) ∪ (E ∪ I)).card := Finset.card_le_card hsub
      _ ≤ (A ∪ B).card + (E ∪ I).card := Finset.card_union_le _ _
      _ ≤ (A.card + B.card) + (E.card + I.card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ = A.card + B.card + E.card + I.card := by omega
  have hA_le : A.card ≤ (s.filter (fun x => L₁.mem x)).card :=
    Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  have hB_le : B.card ≤ (s.filter (fun x => L₂.mem x)).card :=
    Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  have hbound := ordinary_from_good_pairs (s := s) (X := A) (Y := B) (E := E) (L₁ := L₁) (L₂ := L₂)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun e he => (Finset.mem_filter.mp he).2)
    (A ×ˢ B) le_rfl (by
      intro pq hpq r hrs hrl
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      by_cases hr1 : L₁.mem r
      · left; exact (L₁.inter_line_unique hp'.1 hr1 hq'.2 hrl).symm
      · by_cases hr2 : L₂.mem r
        · right; left
          have hrl' : r ∈ line[ℝ, pq.2, pq.1] := by rwa [AffineSubspace.affineSpan_pair_comm]
          exact (L₂.inter_line_unique hq'.1 hr2 hp'.2 hrl').symm
        · right; right; exact Finset.mem_filter.mpr ⟨hrs, hr1, hr2⟩)
  rw [Finset.card_product] at hbound
  have hA_le_s : A.card ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hAE : A.card * E.card ≤ A.card * K := Nat.mul_le_mul_left A.card hcov
  have hAB_le : A.card * B.card ≤ s.card + A.card * K := by omega
  have hB_gt : K + 3 ≤ B.card := by omega
  have h1 : A.card * (K + 3) ≤ A.card * B.card := Nat.mul_le_mul_left A.card hB_gt
  have h2 : s.card < 3 * A.card := by omega
  have h3 : A.card * (K + 3) = A.card * K + 3 * A.card := by ring
  omega

private lemma three_lines_contradiction {s : Finset ℝ²} {K : ℕ} {L₁ L₂ L₃ : Line2}
    (h12 : ¬ ∀ x, L₁.mem x ↔ L₂.mem x)
    (h13 : ¬ ∀ x, L₁.mem x ↔ L₃.mem x)
    (h23 : ¬ ∀ x, L₂.mem x ↔ L₃.mem x)
    (hn : 10000 * (K + 4) ≤ s.card)
    (hord : (ordinaryLines s).card ≤ s.card)
    (hcov : (s.filter (fun x => ¬ L₁.mem x ∧ ¬ L₂.mem x ∧ ¬ L₃.mem x)).card ≤ K)
    (hb1 : 2 * (s.filter (fun x => L₁.mem x)).card + 1 < s.card)
    (hb2 : 2 * (s.filter (fun x => L₂.mem x)).card + 1 < s.card)
    (hb3 : 2 * (s.filter (fun x => L₃.mem x)).card + 1 < s.card) : False := by
  let A := s.filter (fun x => L₁.mem x ∧ ¬ L₂.mem x ∧ ¬ L₃.mem x)
  let B := s.filter (fun x => L₂.mem x ∧ ¬ L₁.mem x ∧ ¬ L₃.mem x)
  let C := s.filter (fun x => L₃.mem x ∧ ¬ L₁.mem x ∧ ¬ L₂.mem x)
  let E := s.filter (fun x => ¬ L₁.mem x ∧ ¬ L₂.mem x ∧ ¬ L₃.mem x)
  let I12 := s.filter (fun x => L₁.mem x ∧ L₂.mem x)
  let I13 := s.filter (fun x => L₁.mem x ∧ L₃.mem x)
  let I23 := s.filter (fun x => L₂.mem x ∧ L₃.mem x)
  have hI12 : I12.card ≤ 1 := Line2.inter_card_le_one h12 s
  have hI13 : I13.card ≤ 1 := Line2.inter_card_le_one h13 s
  have hI23 : I23.card ≤ 1 := Line2.inter_card_le_one h23 s
  have hE : E.card ≤ K := hcov
  have hpart : s.card ≤ A.card + B.card + C.card + E.card + I12.card + I13.card + I23.card := by
    have hsub : s ⊆ ((A ∪ B) ∪ (C ∪ E)) ∪ ((I12 ∪ I13) ∪ I23) := by
      intro x hx
      simp only [Finset.mem_union, A, B, C, E, I12, I13, I23, Finset.mem_filter]
      by_cases h1 : L₁.mem x <;> by_cases h2 : L₂.mem x <;> by_cases h3 : L₃.mem x <;>
        simp [hx, h1, h2, h3]
    calc s.card ≤ (((A ∪ B) ∪ (C ∪ E)) ∪ ((I12 ∪ I13) ∪ I23)).card := Finset.card_le_card hsub
      _ ≤ ((A ∪ B) ∪ (C ∪ E)).card + ((I12 ∪ I13) ∪ I23).card := Finset.card_union_le _ _
      _ ≤ ((A ∪ B).card + (C ∪ E).card) + ((I12 ∪ I13).card + I23.card) :=
          Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ ≤ ((A.card + B.card) + (C.card + E.card)) + ((I12.card + I13.card) + I23.card) :=
          Nat.add_le_add (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ = _ := by omega
  have hA_le : A.card ≤ (s.filter (fun x => L₁.mem x)).card :=
    Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  have hB_le : B.card ≤ (s.filter (fun x => L₂.mem x)).card :=
    Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  have hC_le : C.card ≤ (s.filter (fun x => L₃.mem x)).card :=
    Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
  obtain ⟨u, v, w, hu0, hv0, hw0, hui, hvi, hwi, hrel⟩ := three_lines_mul_model h12 h13 h23
  have huiA : Set.InjOn u (A : Set ℝ²) := fun x hx y hy h =>
    hui (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
  have hviB : Set.InjOn v (B : Set ℝ²) := fun x hx y hy h =>
    hvi (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
  have hwiC : Set.InjOn w (C : Set ℝ²) := fun x hx y hy h =>
    hwi (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h
  let uA := A.image u
  let vB := B.image v
  let wC := C.image w
  have huAc : uA.card = A.card := Finset.card_image_of_injOn huiA
  have hvBc : vB.card = B.card := Finset.card_image_of_injOn hviB
  have hwCc : wC.card = C.card := Finset.card_image_of_injOn hwiC
  have huA0 : (0 : ℝ) ∉ uA := by
    intro h; obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
    exact hu0 x (Finset.mem_filter.mp hx).2 hx0
  have hvB0 : (0 : ℝ) ∉ vB := by
    intro h; obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
    exact hv0 x (Finset.mem_filter.mp hx).2 hx0
  have hwC0 : (0 : ℝ) ∉ wC := by
    intro h; obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
    exact hw0 x (Finset.mem_filter.mp hx).2 hx0
  set M := A.card + B.card + C.card
  set q := M / 48
  have hM_lo : s.card ≤ M + K + 3 := by omega
  have hA_bal : 24 * uA.card ≤ 13 * (uA.card + vB.card + wC.card) := by rw [huAc, hvBc, hwCc]; omega
  have hB_bal : 24 * vB.card ≤ 13 * (uA.card + vB.card + wC.card) := by rw [huAc, hvBc, hwCc]; omega
  have hC_bal : 24 * wC.card ≤ 13 * (uA.card + vB.card + wC.card) := by rw [huAc, hvBc, hwCc]; omega
  have hsym := mul_miss_symmetric huA0 hvB0 hwC0 hA_bal hB_bal hC_bal
  rw [huAc, hvBc, hwCc] at hsym
  have hq_contra : q * q ≤ s.card + s.card * K → False := by
    intro hle
    have hq_lo : 48 * q + 48 > M := by omega
    have hq_big : 50 * (K + 2) ≤ q := by omega
    have hq_s : s.card ≤ 50 * q := by omega
    have h1 : q * (50 * (K + 2)) ≤ q * q := Nat.mul_le_mul_left q hq_big
    have h2 : s.card + s.card * K = s.card * (K + 1) := by ring
    have h3 : s.card * (K + 1) ≤ (50 * q) * (K + 1) := Nat.mul_le_mul_right (K + 1) hq_s
    have h4 : (50 * q) * (K + 1) + 50 * q = q * (50 * (K + 2)) := by ring
    have hqpos : 0 < q := by omega
    omega
  rcases hsym with hAB | hAC | hBC
  · dsimp only [uA, vB] at hAB
    rw [pullback_miss_card (op := fun x y => x * y) huiA hviB] at hAB
    let P := (A ×ˢ B).filter (fun pq => u pq.1 * v pq.2 ∉ wC)
    have hbound := ordinary_from_good_pairs (s := s) (X := A) (Y := B) (E := E) (L₁ := L₁) (L₂ := L₂)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun p hp => ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2.1⟩)
      (fun q hq => ⟨(Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2.1⟩)
      (fun e he => ⟨(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2.1⟩)
      P (Finset.filter_subset _ _) (by
        intro pq hpq r hrs hrl
        obtain ⟨hpqAB, hnot⟩ := Finset.mem_filter.mp hpq
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqAB
        have hp' := (Finset.mem_filter.mp hp).2
        have hq' := (Finset.mem_filter.mp hq).2
        by_cases hr1 : L₁.mem r
        · left; exact (L₁.inter_line_unique hp'.1 hr1 hq'.2.1 hrl).symm
        · by_cases hr2 : L₂.mem r
          · right; left
            have hrl' : r ∈ line[ℝ, pq.2, pq.1] := by rwa [AffineSubspace.affineSpan_pair_comm]
            exact (L₂.inter_line_unique hq'.1 hr2 hp'.2.1 hrl').symm
          · by_cases hr3 : L₃.mem r
            · have hrC : r ∈ C := Finset.mem_filter.mpr ⟨hrs, hr3, hr1, hr2⟩
              have heq := hrel pq.1 pq.2 r hp' hq' ⟨hr3, hr1, hr2⟩ hrl
              exact (hnot (Finset.mem_image.mpr ⟨r, hrC, heq.symm⟩)).elim
            · right; right; exact Finset.mem_filter.mpr ⟨hrs, hr1, hr2, hr3⟩)
    have hAE : A.card * E.card ≤ s.card * K :=
      Nat.mul_le_mul (Finset.card_le_card (Finset.filter_subset _ _)) hcov
    exact hq_contra (le_trans hAB (le_trans hbound (Nat.add_le_add hord hAE)))
  · dsimp only [uA, wC] at hAC
    rw [pullback_miss_card (op := fun x y => x⁻¹ * y) huiA hwiC] at hAC
    let P := (A ×ˢ C).filter (fun pr => (u pr.1)⁻¹ * w pr.2 ∉ vB)
    have hbound := ordinary_from_good_pairs (s := s) (X := A) (Y := C) (E := E) (L₁ := L₁) (L₂ := L₃)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun p hp => ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2.2⟩)
      (fun r hr => ⟨(Finset.mem_filter.mp hr).2.1, (Finset.mem_filter.mp hr).2.2.1⟩)
      (fun e he => ⟨(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2.2⟩)
      P (Finset.filter_subset _ _) (by
        intro pr hpr q hqs hql
        obtain ⟨hprAC, hnot⟩ := Finset.mem_filter.mp hpr
        obtain ⟨hp, hr⟩ := Finset.mem_product.mp hprAC
        have hp' := (Finset.mem_filter.mp hp).2
        have hr' := (Finset.mem_filter.mp hr).2
        by_cases hq1 : L₁.mem q
        · left; exact (L₁.inter_line_unique hp'.1 hq1 hr'.2.1 hql).symm
        · by_cases hq3 : L₃.mem q
          · right; left
            have hql' : q ∈ line[ℝ, pr.2, pr.1] := by rwa [AffineSubspace.affineSpan_pair_comm]
            exact (L₃.inter_line_unique hr'.1 hq3 hp'.2.2 hql').symm
          · by_cases hq2 : L₂.mem q
            · have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hqs, hq2, hq1, hq3⟩
              have hpr_ne : pr.1 ≠ pr.2 := fun e => hr'.2.1 (e ▸ hp'.1)
              have hpq_ne : pr.1 ≠ q := fun e => hq1 (e ▸ hp'.1)
              have hr_on : pr.2 ∈ line[ℝ, pr.1, q] := by
                rw [mem_line_iff_cross hpq_ne]
                have hc := (mem_line_iff_cross hpr_ne).mp hql
                unfold cross at hc ⊢; simp only [PiLp.sub_apply] at hc ⊢; linarith
              have heq := hrel pr.1 q pr.2 hp' ⟨hq2, hq1, hq3⟩ hr' hr_on
              have hu_ne : u pr.1 ≠ 0 := hu0 pr.1 hp'
              have hv_eq : (u pr.1)⁻¹ * w pr.2 = v q := by
                rw [← heq, ← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
              exact (hnot (Finset.mem_image.mpr ⟨q, hqB, hv_eq.symm⟩)).elim
            · right; right; exact Finset.mem_filter.mpr ⟨hqs, hq1, hq2, hq3⟩)
    have hAE : A.card * E.card ≤ s.card * K :=
      Nat.mul_le_mul (Finset.card_le_card (Finset.filter_subset _ _)) hcov
    exact hq_contra (le_trans hAC (le_trans hbound (Nat.add_le_add hord hAE)))
  · dsimp only [vB, wC] at hBC
    rw [pullback_miss_card (op := fun x y => x⁻¹ * y) hviB hwiC] at hBC
    let P := (B ×ˢ C).filter (fun qr => (v qr.1)⁻¹ * w qr.2 ∉ uA)
    have hbound := ordinary_from_good_pairs (s := s) (X := B) (Y := C) (E := E) (L₁ := L₂) (L₂ := L₃)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun q hq => ⟨(Finset.mem_filter.mp hq).2.1, (Finset.mem_filter.mp hq).2.2.2⟩)
      (fun r hr => ⟨(Finset.mem_filter.mp hr).2.1, (Finset.mem_filter.mp hr).2.2.2⟩)
      (fun e he => ⟨(Finset.mem_filter.mp he).2.2.1, (Finset.mem_filter.mp he).2.2.2⟩)
      P (Finset.filter_subset _ _) (by
        intro qr hqr p hps hpl
        obtain ⟨hqrBC, hnot⟩ := Finset.mem_filter.mp hqr
        obtain ⟨hq, hr⟩ := Finset.mem_product.mp hqrBC
        have hq' := (Finset.mem_filter.mp hq).2
        have hr' := (Finset.mem_filter.mp hr).2
        by_cases hp2 : L₂.mem p
        · left; exact (L₂.inter_line_unique hq'.1 hp2 hr'.2.2 hpl).symm
        · by_cases hp3 : L₃.mem p
          · right; left
            have hpl' : p ∈ line[ℝ, qr.2, qr.1] := by rwa [AffineSubspace.affineSpan_pair_comm]
            exact (L₃.inter_line_unique hr'.1 hp3 hq'.2.2 hpl').symm
          · by_cases hp1 : L₁.mem p
            · have hpA : p ∈ A := Finset.mem_filter.mpr ⟨hps, hp1, hp2, hp3⟩
              have hqr_ne : qr.1 ≠ qr.2 := fun e => hr'.2.2 (e ▸ hq'.1)
              have hpq_ne : p ≠ qr.1 := fun e => hp2 (e ▸ hq'.1)
              have hr_on : qr.2 ∈ line[ℝ, p, qr.1] := by
                rw [mem_line_iff_cross hpq_ne]
                have hc := (mem_line_iff_cross hqr_ne).mp hpl
                unfold cross at hc ⊢; simp only [PiLp.sub_apply] at hc ⊢; linarith
              have heq := hrel p qr.1 qr.2 ⟨hp1, hp2, hp3⟩ hq' hr' hr_on
              have hv_ne : v qr.1 ≠ 0 := hv0 qr.1 hq'
              have hu_eq : (v qr.1)⁻¹ * w qr.2 = u p := by
                rw [← heq, mul_comm (u p) (v qr.1), ← mul_assoc, inv_mul_cancel₀ hv_ne, one_mul]
              exact (hnot (Finset.mem_image.mpr ⟨p, hpA, hu_eq.symm⟩)).elim
            · right; right; exact Finset.mem_filter.mpr ⟨hps, hp1, hp2, hp3⟩)
    have hBE : B.card * E.card ≤ s.card * K :=
      Nat.mul_le_mul (Finset.card_le_card (Finset.filter_subset _ _)) hcov
    exact hq_contra (le_trans hBC (le_trans hbound (Nat.add_le_add hord hBE)))

end OMA.Erdos210H3Proof

theorem OMA.solution :
    OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1_H2_R1.H3 := by
  classical
  intro K
  refine ⟨0, 10000 * (K + 4), ?_⟩
  rintro s hn hcol hord ⟨P, Q, R, hP, hQ, hR, hcov⟩
  have hord' : (EuclideanGeometry.ordinaryLines s).card ≤ s.card := by omega
  obtain ⟨L₁, hL₁⟩ := OMA.Erdos210H3Proof.line2_of_totalDegree_one P hP
  obtain ⟨L₂, hL₂⟩ := OMA.Erdos210H3Proof.line2_of_totalDegree_one Q hQ
  obtain ⟨L₃, hL₃⟩ := OMA.Erdos210H3Proof.line2_of_totalDegree_one R hR
  have hcovL : (s.filter (fun x => ¬ L₁.mem x ∧ ¬ L₂.mem x ∧ ¬ L₃.mem x)).card ≤ K := by
    have heq : s.filter (fun x => ¬ L₁.mem x ∧ ¬ L₂.mem x ∧ ¬ L₃.mem x) =
        s.filter (fun x => MvPolynomial.eval (fun i => x i) (P * (Q * R)) ≠ 0) := by
      ext x
      simp only [Finset.mem_filter, map_mul, mul_ne_zero_iff, ← hL₁ x, ← hL₂ x, ← hL₃ x]
    rwa [heq]
  have goal_of_line (L : OMA.Erdos210H3Proof.Line2)
      (hL : s.card ≤ 2 * (s.filter (fun x => L.mem x)).card + 1) :
      ∃ a b : EuclideanSpace ℝ (Fin 2), ∃ p ∈ s, p ∉ line[ℝ, a, b] ∧
        s.card ≤ 2 * (s.filter (· ∈ line[ℝ, a, b])).card + 1 := by
    obtain ⟨p, hp, hpnot⟩ := OMA.Erdos210H3Proof.exists_off_line hcol L
    refine ⟨L.p, L.p + L.d, p, hp, hpnot, ?_⟩
    have hfilt : s.filter (· ∈ line[ℝ, L.p, L.p + L.d]) = s.filter (fun x => L.mem x) := by
      ext x; simp [L.mem_iff_affineSpan]
    rwa [hfilt]
  by_cases hb1 : s.card ≤ 2 * (s.filter (fun x => L₁.mem x)).card + 1
  · exact goal_of_line L₁ hb1
  by_cases hb2 : s.card ≤ 2 * (s.filter (fun x => L₂.mem x)).card + 1
  · exact goal_of_line L₂ hb2
  by_cases hb3 : s.card ≤ 2 * (s.filter (fun x => L₃.mem x)).card + 1
  · exact goal_of_line L₃ hb3
  push Not at hb1 hb2 hb3
  exfalso
  by_cases h12 : ∀ x, L₁.mem x ↔ L₂.mem x
  · by_cases h13 : ∀ x, L₁.mem x ↔ L₃.mem x
    · have hsub : s ⊆ s.filter (fun x => L₁.mem x) ∪
          s.filter (fun x => ¬ L₁.mem x ∧ ¬ L₂.mem x ∧ ¬ L₃.mem x) := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : L₁.mem x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h, fun h2 => h ((h12 x).mpr h2), fun h3 => h ((h13 x).mpr h3)⟩
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    · have hcov2 : (s.filter (fun x => ¬ L₁.mem x ∧ ¬ L₃.mem x)).card ≤ K := by
        refine (Finset.card_le_card ?_).trans hcovL
        intro x hx
        obtain ⟨hxs, hn1, hn3⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxs, hn1, fun h2 => hn1 ((h12 x).mpr h2), hn3⟩
      exact OMA.Erdos210H3Proof.two_lines_contradiction h13 hn hord' hcov2 hb1 hb3
  · by_cases h13 : ∀ x, L₁.mem x ↔ L₃.mem x
    · have hcov2 : (s.filter (fun x => ¬ L₁.mem x ∧ ¬ L₂.mem x)).card ≤ K := by
        refine (Finset.card_le_card ?_).trans hcovL
        intro x hx
        obtain ⟨hxs, hn1, hn2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxs, hn1, hn2, fun h3 => hn1 ((h13 x).mpr h3)⟩
      exact OMA.Erdos210H3Proof.two_lines_contradiction h12 hn hord' hcov2 hb1 hb2
    · by_cases h23 : ∀ x, L₂.mem x ↔ L₃.mem x
      · have hcov2 : (s.filter (fun x => ¬ L₁.mem x ∧ ¬ L₂.mem x)).card ≤ K := by
          refine (Finset.card_le_card ?_).trans hcovL
          intro x hx
          obtain ⟨hxs, hn1, hn2⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxs, hn1, hn2, fun h3 => hn2 ((h23 x).mpr h3)⟩
        exact OMA.Erdos210H3Proof.two_lines_contradiction h12 hn hord' hcov2 hb1 hb2
      · exact OMA.Erdos210H3Proof.three_lines_contradiction h12 h13 h23 hn hord' hcovL hb1 hb2 hb3
