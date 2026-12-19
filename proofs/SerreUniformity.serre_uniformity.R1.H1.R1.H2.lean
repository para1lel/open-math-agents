import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H1_R1
import Mathlib

-- Proof of SerreUniformity.serre_uniformity.R1.H1.R1.H2
-- Credit: @para1lel
-- Direct proof that for every elliptic curve E over Q, the group E(AlgebraicClosure Q) is divisible.

namespace OMA.P_SerreUniformity_R1_H1_R1_H2

open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate Classical

private theorem baseChange_isElliptic {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve R) [W.IsElliptic] : (W.baseChange S).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  exact W.isUnit_Δ.map (algebraMap R S)

private theorem baseChange_isShortNF {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve R) [W.IsShortNF] : (W.baseChange S).IsShortNF := by
  constructor <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, a₂_of_isShortNF]

/- ### Section 1: Elementary Abelian Group Lemmas -/

private theorem addSubgroup_eq_top_of_finite_compl {A : Type*} [AddCommGroup A] [Infinite A]
    (H : AddSubgroup A) (hfin : (H : Set A)ᶜ.Finite) : H = ⊤ := by
  have hH_inf : (H : Set A).Infinite := by
    have huniv : (Set.univ : Set A).Infinite := Set.infinite_univ
    have hdiff : ((Set.univ : Set A) \ (H : Set A)ᶜ).Infinite := huniv.sdiff hfin
    simpa [Set.sdiff_compl] using hdiff
  rw [AddSubgroup.eq_top_iff']
  intro a
  have himg_inf : ((fun h => a + h) '' (H : Set A)).Infinite :=
    hH_inf.image (fun _ _ _ _ h => add_left_cancel h)
  have hnot_sub : ¬ ((fun h => a + h) '' (H : Set A) ⊆ (H : Set A)ᶜ) :=
    fun hsub => himg_inf (hfin.subset hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨y, ⟨h, hh, rfl⟩, hy⟩ := hnot_sub
  rw [Set.mem_compl_iff, not_not] at hy
  have hsub : (a + h) - h ∈ H := H.sub_mem hy hh
  simpa using hsub

private theorem six_nsmul_eq_zero_of_subset_finset_three {A : Type*} [AddCommGroup A]
    (H : AddSubgroup A) (S : Finset A) (hS : S.card ≤ 3) (hsub : ∀ x ∈ H, x ∈ S) :
    ∀ x ∈ H, (6 : ℕ) • x = 0 := by
  intro x hx
  let f : Fin 4 → A := fun i => i.val • x
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin 4)) S := by
    intro i _
    exact hsub (i.val • x) (H.nsmul_mem hx i.val)
  have hcard : S.card < (Finset.univ : Finset (Fin 4)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _, j, _, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hmul : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → k • x = 0 → (6 : ℕ) • x = 0 := by
    intro k hk1 hk3 hkx
    have hdiv : k ∣ 6 := by interval_cases k <;> decide
    obtain ⟨m, hm⟩ := hdiv
    rw [hm, mul_nsmul, hkx, smul_zero]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hsub0 : (j.val - i.val) • x = 0 := by
      have : j.val • x = (j.val - i.val) • x + i.val • x := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt)]
      have h' : i.val • x = j.val • x := heq
      rw [this] at h'
      exact add_eq_right.mp h'.symm
    exact hmul (j.val - i.val) (by omega) (by omega) hsub0
  · have hsub0 : (i.val - j.val) • x = 0 := by
      have : i.val • x = (i.val - j.val) • x + j.val • x := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hgt)]
      have h' : i.val • x = j.val • x := heq
      rw [this] at h'
      exact add_eq_right.mp h'
    exact hmul (i.val - j.val) (by omega) (by omega) hsub0

private theorem divisibleBy_int_of_nat_surj {A : Type*} [AddCommGroup A]
    (h : ∀ n : ℕ, 0 < n → ∀ x : A, ∃ y : A, n • y = x) : Nonempty (DivisibleBy A ℤ) := by
  classical
  have hex : ∀ (n : ℤ), n ≠ 0 → ∀ x : A, ∃ y : A, n • y = x := by
    intro n hn x
    have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    rcases Int.natAbs_eq n with hEq | hEq
    · obtain ⟨y, hy⟩ := h n.natAbs hpos x
      refine ⟨y, ?_⟩
      rw [hEq, natCast_zsmul, hy]
    · obtain ⟨y, hy⟩ := h n.natAbs hpos (-x)
      refine ⟨y, ?_⟩
      rw [hEq, neg_zsmul, natCast_zsmul, hy, neg_neg]
  refine ⟨{
    div := fun a n => if hn : n = 0 then 0 else Classical.choose (hex n hn a)
    div_zero := fun a => by simp
    div_cancel := fun {n} a hn => by
      simp only [dif_neg hn]
      exact Classical.choose_spec (hex n hn a)
  }⟩

private theorem divisibleBy_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (h : Nonempty (DivisibleBy A ℤ)) : Nonempty (DivisibleBy B ℤ) := by
  obtain ⟨d⟩ := h
  refine ⟨{
    div := fun b n => e (d.div (e.symm b) n)
    div_zero := fun b => by simp [d.div_zero]
    div_cancel := fun {n} b hn => by
      rw [← map_zsmul, d.div_cancel (e.symm b) hn, e.apply_symm_apply]
  }⟩

/- ### Section 2: Unit-Scale Variable Change Group Isomorphism -/

private theorem unitShift_equation {F : Type*} [Field F] (W : WeierstrassCurve F) (r s t : F)
    (x y : F) :
    (VariableChange.mk 1 r s t • W).toAffine.Equation x y ↔
      W.toAffine.Equation (x + r) (y + s * x + t) := by
  rw [Affine.equation_iff, Affine.equation_iff]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
  constructor <;> intro h <;> linear_combination h

private theorem unitShift_negY {F : Type*} [Field F] (W : WeierstrassCurve F) (r s t : F)
    (x y : F) :
    (VariableChange.mk 1 r s t • W).toAffine.negY x y + s * x + t =
      W.toAffine.negY (x + r) (y + s * x + t) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃,
    inv_one, Units.val_one, one_pow, one_mul]
  ring

private theorem unitShift_slope {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (r s t : F) (x₁ x₂ y₁ y₂ : F)
    (h₁ : (VariableChange.mk 1 r s t • W).toAffine.Equation x₁ y₁)
    (h₂ : (VariableChange.mk 1 r s t • W).toAffine.Equation x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = (VariableChange.mk 1 r s t • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (x₁ + r) (x₂ + r) (y₁ + s * x₁ + t) (y₂ + s * x₂ + t) =
      (VariableChange.mk 1 r s t • W).toAffine.slope x₁ x₂ y₁ y₂ + s := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (VariableChange.mk 1 r s t • W).toAffine.negY x₂ y₂ :=
      fun h => hxy ⟨hx, h⟩
    have hy_eq : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    subst hy_eq
    have hy' : y₁ + s * x₁ + t ≠ W.toAffine.negY (x₁ + r) (y₁ + s * x₁ + t) := by
      rw [← unitShift_negY W r s t x₁ y₁]
      intro h
      apply hy
      linear_combination h
    rw [Affine.slope, if_pos rfl, if_neg hy', Affine.slope, if_pos rfl, if_neg hy]
    have hden : (y₁ + s * x₁ + t) - W.toAffine.negY (x₁ + r) (y₁ + s * x₁ + t) =
        y₁ - (VariableChange.mk 1 r s t • W).toAffine.negY x₁ y₁ := by
      rw [← unitShift_negY W r s t x₁ y₁]
      ring
    have hden_ne : y₁ - (VariableChange.mk 1 r s t • W).toAffine.negY x₁ y₁ ≠ 0 :=
      sub_ne_zero.mpr hy
    rw [hden]
    simp only [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul] at hden_ne ⊢
    change (3 * (x₁ + r) ^ 2 + 2 * W.a₂ * (x₁ + r) + W.a₄ - W.a₁ * (y₁ + s * x₁ + t)) /
        (y₁ - (-y₁ - (W.a₁ + 2 * s) * x₁ - (W.a₃ + r * W.a₁ + 2 * t))) =
      (3 * x₁ ^ 2 + 2 * (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) * x₁ +
        (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t) -
        (W.a₁ + 2 * s) * y₁) /
        (y₁ - (-y₁ - (W.a₁ + 2 * s) * x₁ - (W.a₃ + r * W.a₁ + 2 * t))) + s
    rw [← sub_eq_iff_eq_add', div_sub_div_same, div_eq_iff hden_ne]
    ring
  · have hx' : x₁ + r ≠ x₂ + r := fun h => hx (add_right_cancel h)
    rw [Affine.slope, if_neg hx', Affine.slope, if_neg hx]
    have hsub : (x₁ + r) - (x₂ + r) = x₁ - x₂ := by ring
    have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [hsub]
    field_simp [hne]
    ring

private theorem unitShift_addX {F : Type*} [Field F] (W : WeierstrassCurve F) (r s t : F)
    (x₁ x₂ ℓ : F) :
    W.toAffine.addX (x₁ + r) (x₂ + r) (ℓ + s) =
      (VariableChange.mk 1 r s t • W).toAffine.addX x₁ x₂ ℓ + r := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂,
    inv_one, Units.val_one, one_pow, one_mul]
  ring

private theorem unitShift_addY {F : Type*} [Field F] (W : WeierstrassCurve F) (r s t : F)
    (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY (x₁ + r) (x₂ + r) (y₁ + s * x₁ + t) (ℓ + s) =
      (VariableChange.mk 1 r s t • W).toAffine.addY x₁ x₂ y₁ ℓ +
        s * (VariableChange.mk 1 r s t • W).toAffine.addX x₁ x₂ ℓ + t := by
  rw [Affine.addY, Affine.negAddY, Affine.negY, Affine.addY, Affine.negAddY, Affine.negY,
    unitShift_addX]
  simp only [variableChange_a₁, variableChange_a₃,
    inv_one, Units.val_one, one_pow, one_mul]
  ring

private noncomputable def unitShiftAddEquiv {F : Type*} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] (r s t : F) :
    (VariableChange.mk 1 r s t • W).toAffine.Point ≃+ W.toAffine.Point := by
  classical
  let C : VariableChange F := ⟨1, r, s, t⟩
  let W' : WeierstrassCurve F := C • W
  have hns : ∀ x y, W'.toAffine.Nonsingular x y ↔ W.toAffine.Nonsingular (x + r) (y + s * x + t) := by
    intro x y
    rw [← Affine.equation_iff_nonsingular, ← Affine.equation_iff_nonsingular]
    exact unitShift_equation W r s t x y
  let toFun : W'.toAffine.Point → W.toAffine.Point
    | 0 => 0
    | .some x y h => .some (x + r) (y + s * x + t) ((hns x y).mp h)
  let invFun : W.toAffine.Point → W'.toAffine.Point
    | 0 => 0
    | .some x y h => .some (x - r) (y - s * (x - r) - t)
        ((hns (x - r) (y - s * (x - r) - t)).mpr (by
          convert h using 1 <;> ring))
  refine {
    toFun := toFun
    invFun := invFun
    left_inv := fun P => by
      cases P with
      | zero => rfl
      | some x y h =>
        simp only [toFun, invFun, Affine.Point.some.injEq]
        constructor <;> ring
    right_inv := fun P => by
      cases P with
      | zero => rfl
      | some x y h =>
        simp only [toFun, invFun, Affine.Point.some.injEq]
        constructor <;> ring
    map_add' := fun P Q => by
      cases P with
      | zero =>
        change toFun (0 + Q) = 0 + toFun Q
        rw [zero_add, zero_add]
      | some x₁ y₁ h₁ =>
        cases Q with
        | zero =>
          change toFun (Affine.Point.some x₁ y₁ h₁ + 0) = toFun (Affine.Point.some x₁ y₁ h₁) + 0
          rw [add_zero, add_zero]
        | some x₂ y₂ h₂ =>
          by_cases hxy : x₁ = x₂ ∧ y₁ = W'.toAffine.negY x₂ y₂
          · have hxy' : x₁ + r = x₂ + r ∧
                y₁ + s * x₁ + t = W.toAffine.negY (x₂ + r) (y₂ + s * x₂ + t) := by
              refine ⟨by rw [hxy.1], ?_⟩
              rw [← unitShift_negY W r s t x₂ y₂, hxy.1, hxy.2]
            rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
            change toFun 0 = Affine.Point.some (x₁ + r) (y₁ + s * x₁ + t) _ +
              Affine.Point.some (x₂ + r) (y₂ + s * x₂ + t) _
            rw [Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
          · have hxy' : ¬ (x₁ + r = x₂ + r ∧
                y₁ + s * x₁ + t = W.toAffine.negY (x₂ + r) (y₂ + s * x₂ + t)) := by
              rintro ⟨hx, hy⟩
              apply hxy
              have hx' : x₁ = x₂ := add_right_cancel hx
              refine ⟨hx', ?_⟩
              rw [← unitShift_negY W r s t x₂ y₂, hx'] at hy
              linear_combination hy
            rw [Affine.Point.add_some hxy]
            change Affine.Point.some _ _ _ =
              Affine.Point.some (x₁ + r) (y₁ + s * x₁ + t) _ +
                Affine.Point.some (x₂ + r) (y₂ + s * x₂ + t) _
            rw [Affine.Point.add_some hxy', Affine.Point.some.injEq]
            rw [unitShift_slope W r s t x₁ x₂ y₁ y₂ h₁.1 h₂.1 hxy]
            exact ⟨(unitShift_addX W r s t x₁ x₂ _).symm, (unitShift_addY W r s t x₁ x₂ y₁ _).symm⟩
  }

private theorem baseChange_unitShift {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve R) (r s t : R) :
    (VariableChange.mk 1 r s t • W).baseChange S =
      VariableChange.mk 1 (algebraMap R S r) (algebraMap R S s) (algebraMap R S t) •
        (W.baseChange S) := by
  cases W
  simp only [baseChange, WeierstrassCurve.map, variableChange_def, inv_one, Units.val_one,
    one_pow, one_mul, map_add, map_sub, map_mul, map_pow, map_ofNat]

private theorem toShortNF_u_eq_one (E : WeierstrassCurve ℚ) : E.toShortNF.u = 1 := by
  change (1 : ℚˣ) * 1 = 1
  exact mul_one 1

/- ### Section 3: Non-Bounded-Exponent via Real Formal Group -/

private theorem short_negY {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsShortNF]
    (x y : F) : W.toAffine.negY x y = -y := by
  simp [Affine.negY]

private theorem short_equation_iff {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsShortNF]
    (x y : F) : W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ := by
  rw [Affine.equation_iff]
  simp only [a₁_of_isCharNeTwoNF, a₂_of_isShortNF, a₃_of_isCharNeTwoNF, zero_mul, add_zero]

private theorem short_slope_pos (W : WeierstrassCurve ℝ) [W.IsShortNF]
    {x₁ x₂ y₁ y₂ : ℝ} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) ∧
    W.toAffine.slope x₁ x₂ y₁ y₂ = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) / (y₁ + y₂) := by
  rw [short_equation_iff] at h₁ h₂
  have hneg : W.toAffine.negY x₂ y₂ = -y₂ := short_negY W x₂ y₂
  have hne_neg : y₁ ≠ W.toAffine.negY x₂ y₂ := by rw [hneg]; linarith
  refine ⟨fun h => hne_neg h.2, ?_⟩
  by_cases hx : x₁ = x₂
  · subst hx
    have hy_eq : y₁ = y₂ := by
      have : (y₁ - y₂) * (y₁ + y₂) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> linarith
    subst hy_eq
    rw [Affine.slope, if_pos rfl, if_neg hne_neg, hneg]
    simp only [a₁_of_isCharNeTwoNF, a₂_of_isShortNF]
    have hden : y₁ + y₁ ≠ 0 := by linarith
    have hden' : y₁ - -y₁ = y₁ + y₁ := by ring
    rw [hden']
    field_simp [hden]
    ring
  · rw [Affine.slope, if_neg hx]
    have h1 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have h2 : y₁ + y₂ ≠ 0 := by linarith
    field_simp [h1, h2]
    nlinarith

private theorem short_addX_eq {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsShortNF]
    (x₁ x₂ ℓ : F) : W.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp only [Affine.addX, a₁_of_isCharNeTwoNF, a₂_of_isShortNF]
  ring

private theorem short_addY_eq {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsShortNF]
    (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY x₁ x₂ y₁ ℓ = -y₁ - ℓ * (W.toAffine.addX x₁ x₂ ℓ - x₁) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
  ring

private theorem ideal_slope_eq {u₁ u₂ : ℝ} (h₁ : 0 < u₁) (h₂ : 0 < u₂) :
    (u₁ ^ 4 + u₁ ^ 2 * u₂ ^ 2 + u₂ ^ 4) / (u₁ ^ 3 + u₂ ^ 3) =
      (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) / (u₁ + u₂) := by
  have hd1 : u₁ ^ 3 + u₂ ^ 3 ≠ 0 := by positivity
  have hd2 : u₁ + u₂ ≠ 0 := by positivity
  field_simp [hd1, hd2]
  ring

private theorem ideal_addX_eq {u₁ u₂ : ℝ} (h₁ : 0 < u₁) (h₂ : 0 < u₂) :
    ((u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) / (u₁ + u₂)) ^ 2 - u₁ ^ 2 - u₂ ^ 2 =
      (u₁ * u₂ / (u₁ + u₂)) ^ 2 := by
  have hd : u₁ + u₂ ≠ 0 := by positivity
  field_simp [hd]
  ring

private theorem ideal_addY_eq {u₁ u₂ : ℝ} (h₁ : 0 < u₁) (h₂ : 0 < u₂) :
    -u₁ ^ 3 - ((u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) / (u₁ + u₂)) * ((u₁ * u₂ / (u₁ + u₂)) ^ 2 - u₁ ^ 2) =
      (u₁ * u₂ / (u₁ + u₂)) ^ 3 := by
  have hd : u₁ + u₂ ≠ 0 := by positivity
  field_simp [hd]
  ring

private theorem y_approx_cube {a b u y M : ℝ}
    (hM : 1 + |a| + |b| ≤ M) (hu : 10 * M ≤ u) (hy : 0 < y)
    (heq : y ^ 2 = u ^ 6 + a * u ^ 2 + b) :
    |y - u ^ 3| ≤ M / u := by
  have hM1 : 1 ≤ M := by
    have := abs_nonneg a; have := abs_nonneg b; linarith
  have hu10 : 10 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have ha : |a| ≤ M := by have := abs_nonneg b; linarith
  have hb : |b| ≤ M := by have := abs_nonneg a; linarith
  have hab : |a * u ^ 2 + b| ≤ M * u ^ 2 := by
    have hu2_ge1 : 1 ≤ u ^ 2 := by nlinarith only [hu10]
    have hb_nn : 0 ≤ |b| := abs_nonneg b
    calc |a * u ^ 2 + b| ≤ |a * u ^ 2| + |b| := abs_add_le _ _
      _ = |a| * u ^ 2 + |b| := by rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      _ ≤ |a| * u ^ 2 + |b| * u ^ 2 := by nlinarith only [hu2_ge1, hb_nn]
      _ = (|a| + |b|) * u ^ 2 := by ring
      _ ≤ M * u ^ 2 := by nlinarith only [hM, sq_nonneg u]
  have hdiff : |y ^ 2 - u ^ 6| ≤ M * u ^ 2 := by
    have : y ^ 2 - u ^ 6 = a * u ^ 2 + b := by linarith
    rw [this]
    exact hab
  have hfac : (y - u ^ 3) * (y + u ^ 3) = y ^ 2 - u ^ 6 := by ring
  have hsum_pos : u ^ 3 < y + u ^ 3 := by linarith
  have hsum_abs : |y - u ^ 3| * (y + u ^ 3) = |y ^ 2 - u ^ 6| := by
    rw [← abs_of_pos (by positivity : 0 < y + u ^ 3), ← abs_mul, hfac]
  have hmul : |y - u ^ 3| * u ^ 3 ≤ M * u ^ 2 := by
    calc |y - u ^ 3| * u ^ 3 ≤ |y - u ^ 3| * (y + u ^ 3) := by
          exact mul_le_mul_of_nonneg_left (le_of_lt hsum_pos) (abs_nonneg _)
      _ = |y ^ 2 - u ^ 6| := hsum_abs
      _ ≤ M * u ^ 2 := hdiff
  rw [le_div_iff₀ hu_pos]
  have hmul' : (|y - u ^ 3| * u) * u ^ 2 ≤ M * u ^ 2 := by linarith only [hmul]
  exact le_of_mul_le_mul_right hmul' (sq_pos_of_pos hu_pos)

private theorem real_formal_group_step (W : WeierstrassCurve ℝ) [W.IsShortNF] [W.IsElliptic]
    {m : ℕ} (hm : 1 ≤ m) {M U : ℝ} (hM : 1 + |W.a₄| + |W.a₆| ≤ M)
    (hU : 1000 * M * (m : ℝ) ^ 3 ≤ U)
    {x₁ y₁ x₂ y₂ : ℝ} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂)
    (hu₁_lo : U / (2 * (m : ℝ)) ≤ Real.sqrt x₁) (hu₁_hi : Real.sqrt x₁ ≤ 2 * U)
    (hu₂_lo : U / (2 * (m : ℝ)) ≤ Real.sqrt x₂) (hu₂_hi : Real.sqrt x₂ ≤ 2 * U) :
    let ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
    let x₃ := W.toAffine.addX x₁ x₂ ℓ
    let y₃ := W.toAffine.addY x₁ x₂ y₁ ℓ
    ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) ∧
    0 < x₃ ∧ 0 < y₃ ∧
    |1 / Real.sqrt x₃ - (1 / Real.sqrt x₁ + 1 / Real.sqrt x₂)| ≤ 1 / (4 * (m : ℝ) * U) := by
  intro ℓ x₃ y₃
  have hM1 : 1 ≤ M := by
    have := abs_nonneg W.a₄; have := abs_nonneg W.a₆; linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hU_ge : 1000 * M ≤ U := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
    nlinarith
  have hU_pos : 0 < U := by linarith
  set u₁ := Real.sqrt x₁
  set u₂ := Real.sqrt x₂
  set B := U / (2 * (m : ℝ))
  have hB_ge : 500 * M * (m : ℝ) ^ 2 ≤ B := by
    dsimp [B]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith
  have hB_ge10 : 10 * M ≤ B := by
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    nlinarith
  have hB_pos : 0 < B := by positivity
  have hu₁_pos : 0 < u₁ := by linarith
  have hu₂_pos : 0 < u₂ := by linarith
  have hx₁_sq : u₁ ^ 2 = x₁ := Real.sq_sqrt (le_of_lt hx₁)
  have hx₂_sq : u₂ ^ 2 = x₂ := Real.sq_sqrt (le_of_lt hx₂)
  have heq₁ : y₁ ^ 2 = u₁ ^ 6 + W.a₄ * u₁ ^ 2 + W.a₆ := by
    rw [short_equation_iff] at h₁
    rw [h₁, ← hx₁_sq]; ring
  have heq₂ : y₂ ^ 2 = u₂ ^ 6 + W.a₄ * u₂ ^ 2 + W.a₆ := by
    rw [short_equation_iff] at h₂
    rw [h₂, ← hx₂_sq]; ring
  have hy₁_err : |y₁ - u₁ ^ 3| ≤ M / u₁ := y_approx_cube hM (by linarith) hy₁ heq₁
  have hy₂_err : |y₂ - u₂ ^ 3| ≤ M / u₂ := y_approx_cube hM (by linarith) hy₂ heq₂
  have hy₁_errB : |y₁ - u₁ ^ 3| ≤ M / B :=
    le_trans hy₁_err (div_le_div_of_nonneg_left (by linarith) hB_pos hu₁_lo)
  have hy₂_errB : |y₂ - u₂ ^ 3| ≤ M / B :=
    le_trans hy₂_err (div_le_div_of_nonneg_left (by linarith) hB_pos hu₂_lo)
  obtain ⟨hnot_neg, hslope⟩ := short_slope_pos W h₁ h₂ hy₁ hy₂
  set u₃ := u₁ * u₂ / (u₁ + u₂)
  have hu₃_pos : 0 < u₃ := by positivity
  have hu₃_ge : B / 2 ≤ u₃ := by
    dsimp [u₃]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < u₁ + u₂)]
    nlinarith only [hu₁_lo, hu₂_lo, hB_pos]
  have hu₃_le : u₃ ≤ 2 * U := by
    dsimp [u₃]
    rw [div_le_iff₀ (by positivity : 0 < u₁ + u₂)]
    nlinarith only [hu₁_hi, hu₂_hi, hu₁_pos, hu₂_pos]
  set ℓ₀ := (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) / (u₁ + u₂)
  have hℓ₀_pos : 0 < ℓ₀ := by positivity
  have hℓ₀_le : ℓ₀ ≤ 3 * U := by
    dsimp [ℓ₀]
    rw [div_le_iff₀ (by positivity : 0 < u₁ + u₂)]
    nlinarith only [hu₁_hi, hu₂_hi, hu₁_pos, hu₂_pos]
  have hD_pos : 0 < u₁ ^ 3 + u₂ ^ 3 := by positivity
  have hD_ge : 2 * B ^ 3 ≤ u₁ ^ 3 + u₂ ^ 3 := by
    have h1 : B ^ 3 ≤ u₁ ^ 3 := pow_le_pow_left₀ (le_of_lt hB_pos) hu₁_lo 3
    have h2 : B ^ 3 ≤ u₂ ^ 3 := pow_le_pow_left₀ (le_of_lt hB_pos) hu₂_lo 3
    linarith only [h1, h2]
  have hΔD : |(y₁ + y₂) - (u₁ ^ 3 + u₂ ^ 3)| ≤ 2 * M / B := by
    have : (y₁ + y₂) - (u₁ ^ 3 + u₂ ^ 3) = (y₁ - u₁ ^ 3) + (y₂ - u₂ ^ 3) := by ring
    rw [this]
    calc |(y₁ - u₁ ^ 3) + (y₂ - u₂ ^ 3)| ≤ |y₁ - u₁ ^ 3| + |y₂ - u₂ ^ 3| := abs_add_le _ _
      _ ≤ M / B + M / B := add_le_add hy₁_errB hy₂_errB
      _ = 2 * M / B := by ring
  have hMB_le : 2 * M / B ≤ B ^ 3 := by
    rw [div_le_iff₀ hB_pos]
    have hB1 : 1 ≤ B := by linarith only [hB_ge10, hM1]
    have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ hB1
    have h2M : 2 * M ≤ B := by linarith only [hB_ge10, hM1]
    calc 2 * M ≤ B := h2M
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * B ^ 3 := mul_le_mul_of_nonneg_left hB3 (le_of_lt hB_pos)
      _ = B ^ 3 * B := by ring
  have hy_sum_ge : B ^ 3 ≤ y₁ + y₂ := by
    have hlo : -(2 * M / B) ≤ (y₁ + y₂) - (u₁ ^ 3 + u₂ ^ 3) := (abs_le.mp hΔD).1
    linarith only [hlo, hD_ge, hMB_le]
  have hℓ_sub : ℓ - ℓ₀ = (W.a₄ - ℓ₀ * ((y₁ + y₂) - (u₁ ^ 3 + u₂ ^ 3))) / (y₁ + y₂) := by
    have hℓ_eq : ℓ = (u₁ ^ 4 + u₁ ^ 2 * u₂ ^ 2 + u₂ ^ 4 + W.a₄) / (y₁ + y₂) := by
      dsimp [ℓ]; rw [hslope, ← hx₁_sq, ← hx₂_sq]; ring
    have hℓ₀_eq : ℓ₀ = (u₁ ^ 4 + u₁ ^ 2 * u₂ ^ 2 + u₂ ^ 4) / (u₁ ^ 3 + u₂ ^ 3) :=
      (ideal_slope_eq hu₁_pos hu₂_pos).symm
    have hys_ne : y₁ + y₂ ≠ 0 := by positivity
    have hD_ne : u₁ ^ 3 + u₂ ^ 3 ≠ 0 := by positivity
    rw [hℓ_eq]
    have hnum : u₁ ^ 4 + u₁ ^ 2 * u₂ ^ 2 + u₂ ^ 4 = ℓ₀ * (u₁ ^ 3 + u₂ ^ 3) := by
      rw [hℓ₀_eq, div_mul_cancel₀ _ hD_ne]
    rw [hnum]
    field_simp [hys_ne]
    ring
  have hℓ_err : |ℓ - ℓ₀| ≤ 7 * M * U / B ^ 4 := by
    rw [hℓ_sub, abs_div, abs_of_pos (by positivity : 0 < y₁ + y₂)]
    have ha4 : |W.a₄| ≤ M := by have := abs_nonneg W.a₆; linarith only [hM, this]
    have hnum_le : |W.a₄ - ℓ₀ * ((y₁ + y₂) - (u₁ ^ 3 + u₂ ^ 3))| ≤ 7 * M * U / B := by
      calc |W.a₄ - ℓ₀ * ((y₁ + y₂) - (u₁ ^ 3 + u₂ ^ 3))|
          ≤ |W.a₄| + |ℓ₀ * ((y₁ + y₂) - (u₁ ^ 3 + u₂ ^ 3))| := abs_sub _ _
        _ = |W.a₄| + ℓ₀ * |(y₁ + y₂) - (u₁ ^ 3 + u₂ ^ 3)| := by
            rw [abs_mul, abs_of_pos hℓ₀_pos]
        _ ≤ M + (3 * U) * (2 * M / B) := by
            gcongr
        _ ≤ M * (U / B) + 6 * M * U / B := by
            have hUB : 1 ≤ U / B := by
              rw [one_le_div hB_pos]
              dsimp [B]
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
              nlinarith only [hm1, hU_pos]
            have : M ≤ M * (U / B) := by nlinarith only [hUB, hM1]
            have h6 : (3 * U) * (2 * M / B) = 6 * M * U / B := by ring
            linarith only [this, h6]
        _ = 7 * M * U / B := by ring
    calc |W.a₄ - ℓ₀ * ((y₁ + y₂) - (u₁ ^ 3 + u₂ ^ 3))| / (y₁ + y₂)
        ≤ (7 * M * U / B) / B ^ 3 := by
          exact div_le_div₀ (by positivity) hnum_le (by positivity) hy_sum_ge
      _ = 7 * M * U / B ^ 4 := by ring
  have hℓ_err_le_U : |ℓ - ℓ₀| ≤ U := by
    refine le_trans hℓ_err ?_
    rw [div_le_iff₀ (by positivity : 0 < B ^ 4)]
    have hB1 : 1 ≤ B := by linarith only [hB_ge10, hM1]
    have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ hB1
    have h7M : 7 * M ≤ B := by linarith only [hB_ge10, hM1]
    have h7MB : 7 * M ≤ B ^ 4 := by
      calc 7 * M ≤ B := h7M
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * B ^ 3 := mul_le_mul_of_nonneg_left hB3 (le_of_lt hB_pos)
        _ = B ^ 4 := by ring
    calc 7 * M * U ≤ B ^ 4 * U := mul_le_mul_of_nonneg_right h7MB (le_of_lt hU_pos)
      _ = U * B ^ 4 := by ring
  have hℓ_add_le : |ℓ + ℓ₀| ≤ 7 * U := by
    have : ℓ + ℓ₀ = (ℓ - ℓ₀) + 2 * ℓ₀ := by ring
    rw [this]
    calc |(ℓ - ℓ₀) + 2 * ℓ₀| ≤ |ℓ - ℓ₀| + |2 * ℓ₀| := abs_add_le _ _
      _ = |ℓ - ℓ₀| + 2 * ℓ₀ := by rw [abs_of_pos (show 0 < 2 * ℓ₀ by positivity)]
      _ ≤ U + 2 * (3 * U) := by linarith only [hℓ_err_le_U, hℓ₀_le]
      _ = 7 * U := by ring
  have hx₃_sub : x₃ - u₃ ^ 2 = (ℓ - ℓ₀) * (ℓ + ℓ₀) := by
    change W.toAffine.addX x₁ x₂ ℓ - u₃ ^ 2 = (ℓ - ℓ₀) * (ℓ + ℓ₀)
    rw [short_addX_eq, ← hx₁_sq, ← hx₂_sq]
    have hi := ideal_addX_eq hu₁_pos hu₂_pos
    change ℓ ^ 2 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2 = (ℓ - ℓ₀) * (ℓ + ℓ₀)
    have : u₃ ^ 2 = ℓ₀ ^ 2 - u₁ ^ 2 - u₂ ^ 2 := hi.symm
    rw [this]
    ring
  have hx₃_err : |x₃ - u₃ ^ 2| ≤ 49 * M * U ^ 2 / B ^ 4 := by
    rw [hx₃_sub, abs_mul]
    calc |ℓ - ℓ₀| * |ℓ + ℓ₀| ≤ (7 * M * U / B ^ 4) * (7 * U) := by
          exact mul_le_mul hℓ_err hℓ_add_le (abs_nonneg _) (by positivity)
      _ = 49 * M * U ^ 2 / B ^ 4 := by ring
  have hU_eq_2mB : U = 2 * (m : ℝ) * B := by
    dsimp [B]; field_simp [hm_pos.ne']
  have hx₃_err_B : |x₃ - u₃ ^ 2| ≤ 196 * M * (m : ℝ) ^ 2 / B ^ 2 := by
    refine le_trans hx₃_err ?_
    rw [hU_eq_2mB]
    have hB_ne : B ≠ 0 := hB_pos.ne'
    have : 49 * M * (2 * (m : ℝ) * B) ^ 2 / B ^ 4 = 196 * M * (m : ℝ) ^ 2 / B ^ 2 := by
      field_simp [hB_ne]; ring
    linarith only [this]
  have hsmall_ratio : 196 * M * (m : ℝ) ^ 2 / B ^ 2 ≤ B ^ 2 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    set T := M * (m : ℝ) ^ 2
    have hT1 : 1 ≤ T := by
      have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
      exact one_le_mul_of_one_le_of_one_le hM1 hm2
    have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT1
    have hB4 : (500 * T) ^ 4 ≤ B ^ 4 := by
      have h500 : 500 * T ≤ B := by dsimp [T]; linarith only [hB_ge]
      exact pow_le_pow_left₀ (by positivity) h500 4
    calc 196 * M * (m : ℝ) ^ 2 * 8 = 1568 * T := by dsimp [T]; ring
      _ ≤ 500 ^ 4 * T := by linarith only [hT1]
      _ = 500 ^ 4 * T * 1 := (mul_one _).symm
      _ ≤ 500 ^ 4 * T * T ^ 3 := mul_le_mul_of_nonneg_left hT3 (by positivity)
      _ = (500 * T) ^ 4 := by ring
      _ ≤ B ^ 4 := hB4
      _ = B ^ 2 * B ^ 2 := by ring
  have hu₃_sq_ge : B ^ 2 / 4 ≤ u₃ ^ 2 := by
    have : (B / 2) ^ 2 ≤ u₃ ^ 2 := pow_le_pow_left₀ (by positivity) hu₃_ge 2
    linarith only [this]
  have hx₃_ge : u₃ ^ 2 / 2 ≤ x₃ := by
    have hlo := (abs_le.mp hx₃_err_B).1
    linarith only [hlo, hsmall_ratio, hu₃_sq_ge]
  have hx₃_pos : 0 < x₃ := by
    have hu3_sq_pos : 0 < u₃ ^ 2 / 2 := by positivity
    linarith only [hx₃_ge, hu3_sq_pos]
  have hy₃_sub : y₃ - u₃ ^ 3 =
      -(y₁ - u₁ ^ 3) - (ℓ - ℓ₀) * (x₃ - u₁ ^ 2) - ℓ₀ * (x₃ - u₃ ^ 2) := by
    change W.toAffine.addY x₁ x₂ y₁ ℓ - u₃ ^ 3 =
      -(y₁ - u₁ ^ 3) - (ℓ - ℓ₀) * (x₃ - u₁ ^ 2) - ℓ₀ * (x₃ - u₃ ^ 2)
    rw [short_addY_eq]
    change -y₁ - ℓ * (x₃ - x₁) - u₃ ^ 3 =
      -(y₁ - u₁ ^ 3) - (ℓ - ℓ₀) * (x₃ - u₁ ^ 2) - ℓ₀ * (x₃ - u₃ ^ 2)
    rw [← hx₁_sq]
    have hi := ideal_addY_eq hu₁_pos hu₂_pos
    have : u₃ ^ 3 = -u₁ ^ 3 - ℓ₀ * (u₃ ^ 2 - u₁ ^ 2) := hi.symm
    rw [this]
    ring
  have hx₃_le : x₃ ≤ 5 * U ^ 2 := by
    have hhi := (abs_le.mp hx₃_err_B).2
    have hu₃_sq_le : u₃ ^ 2 ≤ 4 * U ^ 2 := by nlinarith only [hu₃_le, hu₃_pos]
    have hB2_le : B ^ 2 ≤ U ^ 2 := by
      have hBU : B ≤ U := by nlinarith only [hU_eq_2mB, hm1, hB_pos]
      nlinarith only [hBU, hB_pos]
    linarith only [hhi, hsmall_ratio, hu₃_sq_le, hB2_le, sq_nonneg U]
  have hx₃_sub_u₁_abs : |x₃ - u₁ ^ 2| ≤ 5 * U ^ 2 := by
    rw [abs_le]
    have hu1_sq : u₁ ^ 2 ≤ 4 * U ^ 2 := by nlinarith only [hu₁_hi, hu₁_pos]
    have hu1_nn : 0 ≤ u₁ ^ 2 := sq_nonneg u₁
    constructor <;> linarith only [hx₃_pos, hx₃_le, hu1_sq, hu1_nn]
  have hy₃_err : |y₃ - u₃ ^ 3| ≤ M / B + 35 * M * U ^ 3 / B ^ 4 + 147 * M * U ^ 3 / B ^ 4 := by
    rw [hy₃_sub]
    have h1 : |-(y₁ - u₁ ^ 3) - (ℓ - ℓ₀) * (x₃ - u₁ ^ 2) - ℓ₀ * (x₃ - u₃ ^ 2)|
        ≤ |y₁ - u₁ ^ 3| + |ℓ - ℓ₀| * |x₃ - u₁ ^ 2| + ℓ₀ * |x₃ - u₃ ^ 2| := by
      have ha := abs_sub (-(y₁ - u₁ ^ 3) - (ℓ - ℓ₀) * (x₃ - u₁ ^ 2)) (ℓ₀ * (x₃ - u₃ ^ 2))
      have hb := abs_sub (-(y₁ - u₁ ^ 3)) ((ℓ - ℓ₀) * (x₃ - u₁ ^ 2))
      rw [abs_mul, abs_of_pos hℓ₀_pos] at ha
      rw [abs_neg, abs_mul] at hb
      linarith only [ha, hb]
    have h2 : |ℓ - ℓ₀| * |x₃ - u₁ ^ 2| ≤ 35 * M * U ^ 3 / B ^ 4 := by
      calc |ℓ - ℓ₀| * |x₃ - u₁ ^ 2| ≤ (7 * M * U / B ^ 4) * (5 * U ^ 2) :=
            mul_le_mul hℓ_err hx₃_sub_u₁_abs (abs_nonneg _) (by positivity)
        _ = 35 * M * U ^ 3 / B ^ 4 := by ring
    have h3 : ℓ₀ * |x₃ - u₃ ^ 2| ≤ 147 * M * U ^ 3 / B ^ 4 := by
      calc ℓ₀ * |x₃ - u₃ ^ 2| ≤ (3 * U) * (49 * M * U ^ 2 / B ^ 4) :=
            mul_le_mul hℓ₀_le hx₃_err (abs_nonneg _) (by positivity)
        _ = 147 * M * U ^ 3 / B ^ 4 := by ring
    linarith only [h1, h2, h3, hy₁_errB]
  have hy₃_err_B : |y₃ - u₃ ^ 3| ≤ 1500 * M * (m : ℝ) ^ 3 / B := by
    refine le_trans hy₃_err ?_
    rw [hU_eq_2mB]
    have hB_ne : B ≠ 0 := hB_pos.ne'
    have hrew : M / B + 35 * M * (2 * (m : ℝ) * B) ^ 3 / B ^ 4 +
        147 * M * (2 * (m : ℝ) * B) ^ 3 / B ^ 4 =
        (1 + 1456 * (m : ℝ) ^ 3) * M / B := by
      field_simp [hB_ne]; ring
    rw [hrew]
    have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
    have hcoef : 1 + 1456 * (m : ℝ) ^ 3 ≤ 1500 * (m : ℝ) ^ 3 := by linarith only [hm3]
    calc (1 + 1456 * (m : ℝ) ^ 3) * M / B
        ≤ (1500 * (m : ℝ) ^ 3) * M / B := by
          gcongr
      _ = 1500 * M * (m : ℝ) ^ 3 / B := by ring
  have hy₃_pos : 0 < y₃ := by
    have hu₃_cube : B ^ 3 / 8 ≤ u₃ ^ 3 := by
      have : (B / 2) ^ 3 ≤ u₃ ^ 3 := pow_le_pow_left₀ (by positivity) hu₃_ge 3
      linarith only [this]
    have hcmp : 1500 * M * (m : ℝ) ^ 3 / B < B ^ 3 / 8 := by
      rw [div_lt_div_iff₀ hB_pos (by norm_num : (0 : ℝ) < 8)]
      have hB4 : (500 * M * (m : ℝ) ^ 2) ^ 4 ≤ B ^ 4 :=
        pow_le_pow_left₀ (by positivity) hB_ge 4
      have hm5 : (1 : ℝ) ≤ (m : ℝ) ^ 5 := one_le_pow₀ hm1
      have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
      have hMm : M * (m : ℝ) ^ 3 ≤ M ^ 4 * (m : ℝ) ^ 8 := by
        have h1 : 1 ≤ M ^ 3 * (m : ℝ) ^ 5 := one_le_mul_of_one_le_of_one_le hM3 hm5
        calc M * (m : ℝ) ^ 3 = M * (m : ℝ) ^ 3 * 1 := (mul_one _).symm
          _ ≤ M * (m : ℝ) ^ 3 * (M ^ 3 * (m : ℝ) ^ 5) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = M ^ 4 * (m : ℝ) ^ 8 := by ring
      have hconst : 1500 * M * (m : ℝ) ^ 3 * 8 < (500 * M * (m : ℝ) ^ 2) ^ 4 := by
        have hpos : 0 < M * (m : ℝ) ^ 3 := by positivity
        calc 1500 * M * (m : ℝ) ^ 3 * 8 = 12000 * (M * (m : ℝ) ^ 3) := by ring
          _ < 500 ^ 4 * (M * (m : ℝ) ^ 3) := by linarith only [hpos]
          _ ≤ 500 ^ 4 * (M ^ 4 * (m : ℝ) ^ 8) := by linarith only [hMm]
          _ = (500 * M * (m : ℝ) ^ 2) ^ 4 := by ring
      calc 1500 * M * (m : ℝ) ^ 3 * 8 < (500 * M * (m : ℝ) ^ 2) ^ 4 := hconst
        _ ≤ B ^ 4 := hB4
        _ = B ^ 3 * B := by ring
    have hlo := (abs_le.mp hy₃_err_B).1
    linarith only [hlo, hu₃_cube, hcmp]
  have hinv_u₃ : 1 / u₁ + 1 / u₂ = 1 / u₃ := by
    dsimp [u₃]
    field_simp [hu₁_pos.ne', hu₂_pos.ne', (by positivity : u₁ + u₂ ≠ 0)]
    ring
  have hinv_err : |1 / Real.sqrt x₃ - (1 / u₁ + 1 / u₂)| ≤ 1 / (4 * (m : ℝ) * U) := by
    rw [hinv_u₃]
    set s₃ := Real.sqrt x₃
    have hs₃_pos : 0 < s₃ := Real.sqrt_pos.mpr hx₃_pos
    have hs₃_sq : s₃ ^ 2 = x₃ := Real.sq_sqrt (le_of_lt hx₃_pos)
    have hs₃_ge : u₃ / 2 ≤ s₃ := by
      have : (u₃ / 2) ^ 2 ≤ s₃ ^ 2 := by rw [hs₃_sq]; linarith only [hx₃_ge, sq_nonneg u₃]
      nlinarith only [this, hu₃_pos, hs₃_pos]
    have hdiff_inv : 1 / s₃ - 1 / u₃ = -(x₃ - u₃ ^ 2) / (s₃ * u₃ * (s₃ + u₃)) := by
      have hne : s₃ * u₃ * (s₃ + u₃) ≠ 0 := by positivity
      field_simp [hs₃_pos.ne', hu₃_pos.ne', hne]
      rw [← hs₃_sq]
      ring
    rw [hdiff_inv, abs_div, abs_neg, abs_of_pos (by positivity : 0 < s₃ * u₃ * (s₃ + u₃))]
    have hden_ge : B ^ 3 / 16 ≤ s₃ * u₃ * (s₃ + u₃) := by
      have h1 : B / 4 ≤ s₃ := by linarith only [hs₃_ge, hu₃_ge]
      have h2 : B / 2 ≤ u₃ := hu₃_ge
      have h3 : B / 2 ≤ s₃ + u₃ := by linarith only [hs₃_pos, hu₃_ge]
      have : (B / 4) * (B / 2) * (B / 2) ≤ s₃ * u₃ * (s₃ + u₃) := by
        exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (by positivity) (by positivity)
      linarith only [this]
    calc |x₃ - u₃ ^ 2| / (s₃ * u₃ * (s₃ + u₃))
        ≤ (196 * M * (m : ℝ) ^ 2 / B ^ 2) / (B ^ 3 / 16) :=
          div_le_div₀ (by positivity) hx₃_err_B (by positivity) hden_ge
      _ = 3136 * M * (m : ℝ) ^ 2 / B ^ 5 := by ring
      _ ≤ 1 / (4 * (m : ℝ) * U) := by
          rw [hU_eq_2mB, div_le_div_iff₀ (by positivity) (by positivity)]
          have hB4 : (500 * M * (m : ℝ) ^ 2) ^ 4 ≤ B ^ 4 :=
            pow_le_pow_left₀ (by positivity) hB_ge 4
          have h1 : 3136 * M * (m : ℝ) ^ 2 * (4 * (m : ℝ) * (2 * (m : ℝ) * B)) =
              25088 * M * (m : ℝ) ^ 4 * B := by ring
          rw [h1, one_mul]
          have hMm : 25088 * M * (m : ℝ) ^ 4 ≤ (500 * M * (m : ℝ) ^ 2) ^ 4 := by
            have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
            have hm4 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ hm1
            have h1' : 1 ≤ M ^ 3 * (m : ℝ) ^ 4 := one_le_mul_of_one_le_of_one_le hM3 hm4
            have hle : M * (m : ℝ) ^ 4 ≤ M ^ 4 * (m : ℝ) ^ 8 := by
              calc M * (m : ℝ) ^ 4 = M * (m : ℝ) ^ 4 * 1 := (mul_one _).symm
                _ ≤ M * (m : ℝ) ^ 4 * (M ^ 3 * (m : ℝ) ^ 4) :=
                  mul_le_mul_of_nonneg_left h1' (by positivity)
                _ = M ^ 4 * (m : ℝ) ^ 8 := by ring
            have hnn : 0 ≤ M * (m : ℝ) ^ 4 := by positivity
            calc 25088 * M * (m : ℝ) ^ 4 = 25088 * (M * (m : ℝ) ^ 4) := by ring
              _ ≤ 500 ^ 4 * (M * (m : ℝ) ^ 4) := by linarith only [hnn]
              _ ≤ 500 ^ 4 * (M ^ 4 * (m : ℝ) ^ 8) := by linarith only [hle]
              _ = (500 * M * (m : ℝ) ^ 2) ^ 4 := by ring
          calc 25088 * M * (m : ℝ) ^ 4 * B ≤ B ^ 4 * B :=
                mul_le_mul_of_nonneg_right (le_trans hMm hB4) (le_of_lt hB_pos)
            _ = B ^ 5 := by ring
  exact ⟨hnot_neg, hx₃_pos, hy₃_pos, hinv_err⟩

private theorem exists_real_nsmul_ne_zero (W : WeierstrassCurve ℚ) [W.IsShortNF] [W.IsElliptic]
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ (R : ℕ) (y₀ : ℝ) (hns : (W.baseChange ℝ).toAffine.Nonsingular (R : ℝ) y₀),
      0 < y₀ ∧
      m • (Affine.Point.some (R : ℝ) y₀ hns : (W.baseChange ℝ).toAffine.Point) ≠ 0 := by
  let WR : WeierstrassCurve ℝ := W.baseChange ℝ
  have : WR.IsShortNF := baseChange_isShortNF W
  have : WR.IsElliptic := baseChange_isElliptic W
  let M : ℝ := 1 + |WR.a₄| + |WR.a₆|
  have hM1 : 1 ≤ M := by have := abs_nonneg WR.a₄; have := abs_nonneg WR.a₆; linarith
  obtain ⟨r, hr⟩ := exists_nat_gt (1000 * M * (m : ℝ) ^ 3 + 1)
  let R : ℕ := r ^ 2
  let U : ℝ := (r : ℝ)
  have hU_ge : 1000 * M * (m : ℝ) ^ 3 ≤ U := by linarith
  have hU_pos : 0 < U := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
    nlinarith
  have hR_eq : (R : ℝ) = U ^ 2 := by dsimp [R, U]; push_cast; ring
  have hD_pos : 0 < (R : ℝ) ^ 3 + WR.a₄ * (R : ℝ) + WR.a₆ := by
    rw [hR_eq]
    have ha : |WR.a₄| ≤ M := by have := abs_nonneg WR.a₆; dsimp [M]; linarith
    have hb : |WR.a₆| ≤ M := by have := abs_nonneg WR.a₄; dsimp [M]; linarith
    have hU10 : 10 * M ≤ U := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
      nlinarith
    have h1 : -(M * U ^ 2) ≤ WR.a₄ * U ^ 2 := by
      have := (abs_le.mp ha).1; nlinarith [sq_nonneg U]
    have h2 : -M ≤ WR.a₆ := (abs_le.mp hb).1
    have hU1 : 1 ≤ U := by linarith only [hU10, hM1]
    have hU2 : 1 ≤ U ^ 2 := one_le_pow₀ hU1
    have hU3 : 1 ≤ U ^ 3 := one_le_pow₀ hU1
    have hU4 : 2 * M < U ^ 4 := by
      calc 2 * M < U := by linarith only [hU10, hM1]
        _ = U * 1 := (mul_one U).symm
        _ ≤ U * U ^ 3 := mul_le_mul_of_nonneg_left hU3 (le_of_lt hU_pos)
        _ = U ^ 4 := by ring
    have hU6 : 2 * M * U ^ 2 < (U ^ 2) ^ 3 := by
      calc 2 * M * U ^ 2 < U ^ 4 * U ^ 2 := mul_lt_mul_of_pos_right hU4 (sq_pos_of_pos hU_pos)
        _ = (U ^ 2) ^ 3 := by ring
    have hMle : M ≤ M * U ^ 2 := by
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * U ^ 2 := mul_le_mul_of_nonneg_left hU2 (by linarith only [hM1])
    linarith only [h1, h2, hU6, hMle]
  let y₀ : ℝ := Real.sqrt ((R : ℝ) ^ 3 + WR.a₄ * (R : ℝ) + WR.a₆)
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr hD_pos
  have heq₀ : WR.toAffine.Equation (R : ℝ) y₀ := by
    rw [short_equation_iff]
    exact Real.sq_sqrt (le_of_lt hD_pos)
  have hns₀ : WR.toAffine.Nonsingular (R : ℝ) y₀ := Affine.equation_iff_nonsingular.mp heq₀
  let Q : WR.toAffine.Point := Affine.Point.some (R : ℝ) y₀ hns₀
  have hinv : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∃ x y hns, k • Q = Affine.Point.some x y hns ∧
        0 < x ∧ 0 < y ∧
        |1 / Real.sqrt x - (k : ℝ) / U| ≤ ((k - 1 : ℕ) : ℝ) / (4 * (m : ℝ) * U) := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨(R : ℝ), y₀, hns₀, by simp [Q], by rw [hR_eq]; positivity, hy₀_pos, ?_⟩
        rw [hR_eq, Real.sqrt_sq (le_of_lt hU_pos)]
        simp
      · obtain ⟨xk, yk, hnsk, hkeq, hxk, hyk, hkerr⟩ := ih (by omega) (by omega)
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hk_le_m : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
        have hk_ge_1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have herr_le : ((k - 1 : ℕ) : ℝ) / (4 * (m : ℝ) * U) ≤ 1 / (4 * U) := by
          have : ((k - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ m)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hinv_lo : 1 / (2 * U) ≤ 1 / Real.sqrt xk := by
          have h1 := (abs_le.mp hkerr).1
          have h2 : (1 : ℝ) / U ≤ (k : ℝ) / U := div_le_div_of_nonneg_right hk_ge_1 (le_of_lt hU_pos)
          have h3 : 1 / (2 * U) + 1 / (4 * U) ≤ 1 / U := by
            field_simp [hU_pos.ne']
            linarith
          linarith only [h1, h2, herr_le, h3]
        have hinv_hi : 1 / Real.sqrt xk ≤ 2 * (m : ℝ) / U := by
          have h1 := (abs_le.mp hkerr).2
          have h2 : (k : ℝ) / U ≤ (m : ℝ) / U := div_le_div_of_nonneg_right hk_le_m (le_of_lt hU_pos)
          have h3 : 1 / (4 * U) ≤ (m : ℝ) / U := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          have h4 : 2 * (m : ℝ) / U = (m : ℝ) / U + (m : ℝ) / U := by ring
          linarith only [h1, h2, h3, herr_le, h4]
        have hsk_pos : 0 < Real.sqrt xk := Real.sqrt_pos.mpr hxk
        have huk_lo : U / (2 * (m : ℝ)) ≤ Real.sqrt xk := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_div_iff₀ hsk_pos hU_pos] at hinv_hi
          linarith
        have huk_hi : Real.sqrt xk ≤ 2 * U := by
          rw [div_le_div_iff₀ (by positivity) hsk_pos] at hinv_lo
          linarith
        have hu₂_eq : Real.sqrt (R : ℝ) = U := by rw [hR_eq, Real.sqrt_sq (le_of_lt hU_pos)]
        have hu₂_lo : U / (2 * (m : ℝ)) ≤ Real.sqrt (R : ℝ) := by
          rw [hu₂_eq, div_le_iff₀ (by positivity)]; nlinarith
        have hu₂_hi : Real.sqrt (R : ℝ) ≤ 2 * U := by rw [hu₂_eq]; linarith
        have hstep := real_formal_group_step WR hm (le_refl M) hU_ge
          (Affine.equation_iff_nonsingular.mpr hnsk) heq₀
          hxk hyk (by rw [hR_eq]; positivity) hy₀_pos huk_lo huk_hi hu₂_lo hu₂_hi
        obtain ⟨hnot_neg, hx_next, hy_next, hstep_err⟩ := hstep
        refine ⟨WR.toAffine.addX xk (R : ℝ) (WR.toAffine.slope xk (R : ℝ) yk y₀),
          WR.toAffine.addY xk (R : ℝ) yk (WR.toAffine.slope xk (R : ℝ) yk y₀),
          Affine.nonsingular_add hnsk hns₀ hnot_neg, ?_, hx_next, hy_next, ?_⟩
        · rw [add_nsmul, one_nsmul, hkeq]
          exact Affine.Point.add_some hnot_neg
        · rw [hu₂_eq] at hstep_err
          have htri : |1 / Real.sqrt (WR.toAffine.addX xk (R : ℝ) (WR.toAffine.slope xk (R : ℝ) yk y₀)) -
              ((k + 1 : ℕ) : ℝ) / U| ≤
              |1 / Real.sqrt (WR.toAffine.addX xk (R : ℝ) (WR.toAffine.slope xk (R : ℝ) yk y₀)) -
                (1 / Real.sqrt xk + 1 / U)| +
              |1 / Real.sqrt xk - (k : ℝ) / U| := by
            have heq : 1 / Real.sqrt (WR.toAffine.addX xk (R : ℝ) (WR.toAffine.slope xk (R : ℝ) yk y₀)) -
                ((k + 1 : ℕ) : ℝ) / U =
                (1 / Real.sqrt (WR.toAffine.addX xk (R : ℝ) (WR.toAffine.slope xk (R : ℝ) yk y₀)) -
                  (1 / Real.sqrt xk + 1 / U)) +
                (1 / Real.sqrt xk - (k : ℝ) / U) := by push_cast; ring
            rw [heq]
            exact abs_add_le _ _
          have hadd : 1 / (4 * (m : ℝ) * U) + ((k - 1 : ℕ) : ℝ) / (4 * (m : ℝ) * U) =
              ((k : ℕ) : ℝ) / (4 * (m : ℝ) * U) := by
            have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k)
            rw [← add_div, add_comm, hk_cast]
          simpa [Nat.add_sub_cancel] using le_trans htri (by linarith)
  obtain ⟨xm, ym, hnsm, hmeq, _, _, _⟩ := hinv m hm le_rfl
  refine ⟨R, y₀, hns₀, hy₀_pos, ?_⟩
  rw [hmeq]
  exact Affine.Point.some_ne_zero _

private theorem exists_algClosure_nsmul_ne_zero (W : WeierstrassCurve ℚ)
    [W.IsShortNF] [W.IsElliptic] (m : ℕ) (hm : 1 ≤ m) :
    ∃ Q : (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point, m • Q ≠ 0 := by
  obtain ⟨R, y₀, hnsR, _, hneR⟩ := exists_real_nsmul_ne_zero W m hm
  let F₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ ({y₀} : Set ℝ)
  have hy₀_mem : y₀ ∈ F₀ := IntermediateField.subset_adjoin ℚ {y₀} (Set.mem_singleton y₀)
  let y_F₀ : F₀ := ⟨y₀, hy₀_mem⟩
  have : (W.baseChange ℝ).IsShortNF := baseChange_isShortNF W
  have : (W.baseChange ℝ).IsElliptic := baseChange_isElliptic W
  have : (W.baseChange F₀).IsElliptic := baseChange_isElliptic W
  have : (W.baseChange (AlgebraicClosure ℚ)).IsElliptic := baseChange_isElliptic W
  have heqR : (W.baseChange ℝ).toAffine.Equation (R : ℝ) y₀ :=
    Affine.equation_iff_nonsingular.mpr hnsR
  rw [short_equation_iff] at heqR
  have hy₀_int : IsIntegral ℚ y₀ := by
    refine ⟨X ^ 2 - C ((R : ℚ) ^ 3 + W.a₄ * (R : ℚ) + W.a₆), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        map_add, map_add, map_pow, map_mul, map_natCast]
      have h1 : (W.baseChange ℝ).a₄ = algebraMap ℚ ℝ W.a₄ := rfl
      have h2 : (W.baseChange ℝ).a₆ = algebraMap ℚ ℝ W.a₆ := rfl
      rw [h1, h2] at heqR
      linarith
  have : Algebra.IsAlgebraic ℚ F₀ := by
    have : FiniteDimensional ℚ F₀ := IntermediateField.adjoin.finiteDimensional hy₀_int
    exact Algebra.IsAlgebraic.of_finite ℚ F₀
  have heqF₀ : (W.baseChange F₀).toAffine.Equation (R : F₀) y_F₀ := by
    have hinj : Function.Injective (F₀.val : F₀ →+* ℝ) := Subtype.val_injective
    have hmap : (W.baseChange F₀).toAffine.Equation (R : F₀) y_F₀ ↔
        (W.baseChange ℝ).toAffine.Equation (F₀.val (R : F₀)) (F₀.val y_F₀) :=
      (W.toAffine.baseChange_equation (f := F₀.val) hinj (R : F₀) y_F₀).symm
    rw [hmap]
    simpa [y_F₀, short_equation_iff] using heqR
  have hnsF₀ : (W.baseChange F₀).toAffine.Nonsingular (R : F₀) y_F₀ :=
    Affine.equation_iff_nonsingular.mp heqF₀
  let Q₀ : (W.baseChange F₀).toAffine.Point := Affine.Point.some (R : F₀) y_F₀ hnsF₀
  have hQ₀_ne : m • Q₀ ≠ 0 := by
    intro h0
    have hmap0 : Affine.Point.map (W' := W.toAffine) F₀.val (m • Q₀) = 0 := by
      rw [h0, map_zero]
    rw [map_nsmul] at hmap0
    have hmapQ : Affine.Point.map (W' := W.toAffine) F₀.val Q₀ =
        Affine.Point.some (R : ℝ) y₀ hnsR := by
      simp [Q₀, y_F₀, Affine.Point.map_some]
    rw [hmapQ] at hmap0
    exact hneR hmap0
  let ι : F₀ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  refine ⟨Affine.Point.map (W' := W.toAffine) ι Q₀, ?_⟩
  rw [← map_nsmul]
  intro h0
  exact hQ₀_ne (Affine.Point.map_injective ι (by rwa [map_zero]))

/- ### Section 4: Generic Point and Coordinate-Ring Involution -/

private theorem short_polynomial_eq {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsShortNF] :
    W.toAffine.polynomial = Y ^ 2 - C (X ^ 3 + C W.a₄ * X + C W.a₆) := by
  simp only [Affine.polynomial, a₁_of_isCharNeTwoNF, a₂_of_isShortNF, a₃_of_isCharNeTwoNF,
    map_zero, zero_mul, add_zero]

private theorem short_mk_Y_sq {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsShortNF] :
    (Affine.CoordinateRing.mk W.toAffine Y) ^ 2 =
      Affine.CoordinateRing.mk W.toAffine (C (X ^ 3 + C W.a₄ * X + C W.a₆)) := by
  have h1 : Affine.CoordinateRing.mk W.toAffine (Y ^ 2 - C (X ^ 3 + C W.a₄ * X + C W.a₆)) = 0 :=
    (congrArg (Affine.CoordinateRing.mk W.toAffine) (short_polynomial_eq W)).symm.trans
      AdjoinRoot.mk_self
  rw [map_sub, map_pow, sub_eq_zero] at h1
  exact h1

private theorem coordInvolution_eval {K : Type*} [Field K] (W : WeierstrassCurve K)
    [W.IsShortNF] :
    eval₂ (AdjoinRoot.of W.toAffine.polynomial)
      (-AdjoinRoot.root W.toAffine.polynomial) W.toAffine.polynomial = 0 := by
  have h1 : eval₂ (AdjoinRoot.of W.toAffine.polynomial)
      (-AdjoinRoot.root W.toAffine.polynomial)
      (Y ^ 2 - C (X ^ 3 + C W.a₄ * X + C W.a₆)) = 0 := by
    rw [eval₂_sub, eval₂_pow, eval₂_X, neg_sq, eval₂_C]
    have h := short_mk_Y_sq W
    change (Affine.CoordinateRing.mk W.toAffine Y) ^ 2 -
      Affine.CoordinateRing.mk W.toAffine (C (X ^ 3 + C W.a₄ * X + C W.a₆)) = 0
    rw [h, sub_self]
  exact (congrArg (eval₂ (AdjoinRoot.of W.toAffine.polynomial)
    (-AdjoinRoot.root W.toAffine.polynomial)) (short_polynomial_eq W)).trans h1

private noncomputable def coordInvolution {K : Type*} [Field K] (W : WeierstrassCurve K)
    [W.IsShortNF] : W.toAffine.CoordinateRing ≃+* W.toAffine.CoordinateRing := by
  let f : W.toAffine.CoordinateRing →+* W.toAffine.CoordinateRing :=
    AdjoinRoot.lift (AdjoinRoot.of W.toAffine.polynomial)
      (-AdjoinRoot.root W.toAffine.polynomial) (coordInvolution_eval W)
  have hinv : ∀ z, f (f z) = z := by
    intro z
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial n a =>
        simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
        have hC : f (AdjoinRoot.mk W.toAffine.polynomial (C a)) =
            AdjoinRoot.mk W.toAffine.polynomial (C a) := by
          rw [AdjoinRoot.mk_C]
          exact AdjoinRoot.lift_of (coordInvolution_eval W)
        have hX : f (AdjoinRoot.mk W.toAffine.polynomial X) =
            -AdjoinRoot.mk W.toAffine.polynomial X := AdjoinRoot.lift_root (coordInvolution_eval W)
        simp only [hC, hX, map_neg, neg_neg]
  exact {
    toFun := f
    invFun := f
    left_inv := hinv
    right_inv := hinv
    map_mul' := f.map_mul
    map_add' := f.map_add
  }

private theorem coordInvolution_C {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsShortNF]
    (p : K[X]) :
    coordInvolution W (Affine.CoordinateRing.mk W.toAffine (C p)) =
      Affine.CoordinateRing.mk W.toAffine (C p) := by
  change AdjoinRoot.lift (AdjoinRoot.of W.toAffine.polynomial)
      (-AdjoinRoot.root W.toAffine.polynomial) (coordInvolution_eval W)
      (AdjoinRoot.mk W.toAffine.polynomial (C p)) =
    AdjoinRoot.mk W.toAffine.polynomial (C p)
  rw [AdjoinRoot.mk_C]
  exact AdjoinRoot.lift_of (coordInvolution_eval W)

private theorem coordInvolution_Y {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsShortNF] :
    coordInvolution W (Affine.CoordinateRing.mk W.toAffine Y) =
      -Affine.CoordinateRing.mk W.toAffine Y := by
  change AdjoinRoot.lift (AdjoinRoot.of W.toAffine.polynomial)
      (-AdjoinRoot.root W.toAffine.polynomial) (coordInvolution_eval W)
      (AdjoinRoot.root W.toAffine.polynomial) =
    -AdjoinRoot.root W.toAffine.polynomial
  exact AdjoinRoot.lift_root (coordInvolution_eval W)

private theorem coordInvolution_smul {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsShortNF]
    (p : K[X]) (z : W.toAffine.CoordinateRing) :
    coordInvolution W (p • z) = p • coordInvolution W z := by
  rw [Affine.CoordinateRing.smul, Affine.CoordinateRing.smul, map_mul, coordInvolution_C]

private theorem coordRing_decomp {K : Type*} [Field K] (W : WeierstrassCurve K)
    (α : W.toAffine.CoordinateRing) :
    ∃ p q : K[X], α = p • (1 : W.toAffine.CoordinateRing) +
      q • Affine.CoordinateRing.mk W.toAffine Y := by
  let b := Affine.CoordinateRing.basis W.toAffine
  refine ⟨b.repr α 0, b.repr α 1, ?_⟩
  have h := (b.sum_repr α).symm
  rw [Fin.sum_univ_two, Affine.CoordinateRing.basis_zero, Affine.CoordinateRing.basis_one] at h
  exact h

private theorem coordRing_C_eq_zero_iff {K : Type*} [Field K] (W : WeierstrassCurve K) (p : K[X]) :
    Affine.CoordinateRing.mk W.toAffine (C p) = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h1 : p • (1 : W.toAffine.CoordinateRing) +
        (0 : K[X]) • Affine.CoordinateRing.mk W.toAffine Y = 0 := by
      rw [zero_smul, add_zero, Affine.CoordinateRing.smul, mul_one]
      exact h
    exact (Affine.CoordinateRing.smul_basis_eq_zero h1).1
  · rintro rfl; simp

private noncomputable def funcInvolution {K : Type*} [Field K] (W : WeierstrassCurve K)
    [W.IsShortNF] : W.toAffine.FunctionField ≃ₐ[K] W.toAffine.FunctionField := by
  let e : W.toAffine.FunctionField ≃+* W.toAffine.FunctionField :=
    IsFractionRing.ringEquivOfRingEquiv (K := W.toAffine.FunctionField)
      (L := W.toAffine.FunctionField) (coordInvolution W)
  refine AlgEquiv.ofRingEquiv (f := e) ?_
  intro c
  have h1 : algebraMap K W.toAffine.FunctionField c =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (Affine.CoordinateRing.mk W.toAffine (C (C c))) := rfl
  rw [h1]
  change e (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (Affine.CoordinateRing.mk W.toAffine (C (C c)))) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, coordInvolution_C]

private theorem funcInvolution_algebraMap {K : Type*} [Field K] (W : WeierstrassCurve K)
    [W.IsShortNF] (α : W.toAffine.CoordinateRing) :
    funcInvolution W (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField α) =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (coordInvolution W α) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (coordInvolution W) α

private theorem exists_poly_div_of_tau_fixed {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsShortNF] {u : W.toAffine.FunctionField}
    (hu : funcInvolution W u = u) :
    ∃ p d : K[X], d ≠ 0 ∧
      u = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (Affine.CoordinateRing.mk W.toAffine (C p)) /
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (Affine.CoordinateRing.mk W.toAffine (C d)) := by
  let L := W.toAffine.FunctionField
  let R := W.toAffine.CoordinateRing
  let ι : R →+* L := algebraMap R L
  have hι_inj : Function.Injective ι := IsFractionRing.injective R L
  obtain ⟨α, β, hβ_mem, hu_eq⟩ := IsFractionRing.div_surjective (A := R) u
  have hβ0 : β ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hβ_mem
  let τ := coordInvolution W
  have hτβ0 : τ β ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr hβ0
  obtain ⟨r, s, hβ_dec⟩ := coordRing_decomp W β
  let fpoly : K[X] := X ^ 3 + C W.a₄ * X + C W.a₆
  let d : K[X] := r ^ 2 - s ^ 2 * fpoly
  have hβ_norm : β * τ β = Affine.CoordinateRing.mk W.toAffine (C d) := by
    rw [hβ_dec, map_add, coordInvolution_smul, coordInvolution_smul, map_one, coordInvolution_Y,
      smul_neg]
    simp only [Affine.CoordinateRing.smul, mul_one]
    have hY2 : Affine.CoordinateRing.mk W.toAffine Y ^ 2 =
        Affine.CoordinateRing.mk W.toAffine (C fpoly) := short_mk_Y_sq W
    have hcalc : (Affine.CoordinateRing.mk W.toAffine (C r) +
        Affine.CoordinateRing.mk W.toAffine (C s) * Affine.CoordinateRing.mk W.toAffine Y) *
        (Affine.CoordinateRing.mk W.toAffine (C r) +
        -(Affine.CoordinateRing.mk W.toAffine (C s) * Affine.CoordinateRing.mk W.toAffine Y)) =
        Affine.CoordinateRing.mk W.toAffine (C r) ^ 2 -
        Affine.CoordinateRing.mk W.toAffine (C s) ^ 2 *
          Affine.CoordinateRing.mk W.toAffine Y ^ 2 := by ring
    rw [hcalc, hY2]
    simp only [d, map_sub, map_mul, map_pow]
  have hd0 : d ≠ 0 := by
    intro hd
    have h0 : β * τ β = 0 := by rw [hβ_norm, hd, map_zero, map_zero]
    rcases mul_eq_zero.mp h0 with h | h
    · exact hβ0 h
    · exact hτβ0 h
  let α' := α * τ β
  have hu_eq' : u = ι α' / ι (Affine.CoordinateRing.mk W.toAffine (C d)) := by
    rw [← hu_eq, ← hβ_norm, map_mul, map_mul]
    have hne : ι (τ β) ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hτβ0
    exact (mul_div_mul_right (ι α) (ι β) hne).symm
  have hτα' : τ α' = α' := by
    have h1 := hu
    rw [hu_eq', map_div₀, funcInvolution_algebraMap, funcInvolution_algebraMap,
      coordInvolution_C] at h1
    have hd_ne : ι (Affine.CoordinateRing.mk W.toAffine (C d)) ≠ 0 := by
      rw [← hβ_norm, map_mul]
      exact mul_ne_zero ((map_ne_zero_iff ι hι_inj).mpr hβ0) ((map_ne_zero_iff ι hι_inj).mpr hτβ0)
    have h2 : ι (τ α') = ι α' := (div_left_inj' hd_ne).mp h1
    exact hι_inj h2
  obtain ⟨p, q, hα'_dec⟩ := coordRing_decomp W α'
  have hq0 : q = 0 := by
    have hsub : τ α' - α' = 0 := sub_eq_zero.mpr hτα'
    rw [hα'_dec, map_add, coordInvolution_smul, coordInvolution_smul, map_one,
      coordInvolution_Y, smul_neg] at hsub
    have h2 : (0 : K[X]) • (1 : R) + (-2 * q) • Affine.CoordinateRing.mk W.toAffine Y = 0 := by
      have : (p • (1 : R) + -(q • Affine.CoordinateRing.mk W.toAffine Y)) -
          (p • (1 : R) + q • Affine.CoordinateRing.mk W.toAffine Y) =
          (0 : K[X]) • (1 : R) + (-2 * q) • Affine.CoordinateRing.mk W.toAffine Y := by
        module
      rw [← this]
      exact hsub
    have h2q : -2 * q = 0 := (Affine.CoordinateRing.smul_basis_eq_zero h2).2
    have hne2 : (-2 : K[X]) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval (0 : K)) h
      norm_num at this
    exact (mul_eq_zero.mp h2q).resolve_left hne2
  refine ⟨p, d, hd0, ?_⟩
  rw [hu_eq', hα'_dec, hq0, zero_smul, add_zero, Affine.CoordinateRing.smul, mul_one]

private theorem exists_coprime_factor {K : Type*} [Field K] (p₀ d₀ : K[X]) (hd₀ : d₀ ≠ 0) :
    ∃ g P Q : K[X], g ≠ 0 ∧ Q ≠ 0 ∧ p₀ = g * P ∧ d₀ = g * Q ∧ IsCoprime P Q := by
  let g : K[X] := EuclideanDomain.gcd p₀ d₀
  have hg_ne : g ≠ 0 := by
    intro hg0
    exact hd₀ ((EuclideanDomain.gcd_eq_zero_iff (a := p₀) (b := d₀)).mp hg0).2
  obtain ⟨P, hP_eq⟩ := EuclideanDomain.gcd_dvd_left p₀ d₀
  obtain ⟨Q, hQ_eq⟩ := EuclideanDomain.gcd_dvd_right p₀ d₀
  have hQ_ne : Q ≠ 0 := by
    intro hQ0; rw [hQ0, mul_zero] at hQ_eq; exact hd₀ hQ_eq
  have hcop : IsCoprime P Q := by
    refine ⟨EuclideanDomain.gcdA p₀ d₀, EuclideanDomain.gcdB p₀ d₀, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA p₀ d₀ * P + EuclideanDomain.gcdB p₀ d₀ * Q)
        = (g * P) * EuclideanDomain.gcdA p₀ d₀ + (g * Q) * EuclideanDomain.gcdB p₀ d₀ := by ring
      _ = p₀ * EuclideanDomain.gcdA p₀ d₀ + d₀ * EuclideanDomain.gcdB p₀ d₀ := by rw [← hP_eq, ← hQ_eq]
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab p₀ d₀).symm
      _ = g * 1 := (mul_one g).symm
  exact ⟨g, P, Q, hg_ne, hQ_ne, hP_eq, hQ_eq, hcop⟩

private theorem exists_coprime_poly_div_of_tau_fixed {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsShortNF] {u : W.toAffine.FunctionField}
    (hu : funcInvolution W u = u) :
    ∃ P Q : K[X], Q ≠ 0 ∧ IsCoprime P Q ∧
      u = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (Affine.CoordinateRing.mk W.toAffine (C P)) /
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (Affine.CoordinateRing.mk W.toAffine (C Q)) := by
  obtain ⟨p₀, d₀, hd₀_ne, hu_pd⟩ := exists_poly_div_of_tau_fixed W hu
  obtain ⟨g, P, Q, hg_ne, hQ_ne, hP_eq, hQ_eq, hcop⟩ := exists_coprime_factor p₀ d₀ hd₀_ne
  refine ⟨P, Q, hQ_ne, hcop, ?_⟩
  let ι := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
  have hgL_ne : ι (Affine.CoordinateRing.mk W.toAffine (C g)) ≠ 0 := by
    have hinj : Function.Injective ι := IsFractionRing.injective _ _
    intro h
    have h0 : Affine.CoordinateRing.mk W.toAffine (C g) = 0 := hinj (by rw [h, map_zero])
    exact hg_ne ((coordRing_C_eq_zero_iff W g).mp h0)
  have h1 : ι (Affine.CoordinateRing.mk W.toAffine (C p₀)) =
      ι (Affine.CoordinateRing.mk W.toAffine (C g)) *
      ι (Affine.CoordinateRing.mk W.toAffine (C P)) := by
    rw [hP_eq, map_mul, map_mul, map_mul]
  have h2 : ι (Affine.CoordinateRing.mk W.toAffine (C d₀)) =
      ι (Affine.CoordinateRing.mk W.toAffine (C g)) *
      ι (Affine.CoordinateRing.mk W.toAffine (C Q)) := by
    rw [hQ_eq, map_mul, map_mul, map_mul]
  change u = ι _ / ι _
  change u = ι _ / ι _ at hu_pd
  rw [hu_pd, h1, h2]
  exact mul_div_mul_left _ _ hgL_ne

private noncomputable def genericPoint {K : Type*} [Field K] (W : WeierstrassCurve K)
    [W.IsShortNF] [W.IsElliptic] :
    (W.baseChange W.toAffine.FunctionField).toAffine.Point := by
  let L := W.toAffine.FunctionField
  let R := W.toAffine.CoordinateRing
  let ι : R →+* L := algebraMap R L
  let xG : L := ι (Affine.CoordinateRing.mk W.toAffine (C X))
  let yG : L := ι (Affine.CoordinateRing.mk W.toAffine Y)
  have : (W.baseChange L).IsShortNF := baseChange_isShortNF W
  have : (W.baseChange L).IsElliptic := baseChange_isElliptic W
  have heq : (W.baseChange L).toAffine.Equation xG yG := by
    rw [short_equation_iff]
    change (ι (Affine.CoordinateRing.mk W.toAffine Y)) ^ 2 =
      (ι (Affine.CoordinateRing.mk W.toAffine (C X))) ^ 3 +
        (W.baseChange L).a₄ * ι (Affine.CoordinateRing.mk W.toAffine (C X)) +
        (W.baseChange L).a₆
    rw [← map_pow, short_mk_Y_sq W]
    have ha4 : (W.baseChange L).a₄ = ι (Affine.CoordinateRing.mk W.toAffine (C (C W.a₄))) := rfl
    have ha6 : (W.baseChange L).a₆ = ι (Affine.CoordinateRing.mk W.toAffine (C (C W.a₆))) := rfl
    rw [ha4, ha6]
    simp only [map_add, map_mul, map_pow]
  exact Affine.Point.some xG yG (Affine.equation_iff_nonsingular.mp heq)

private theorem genericPoint_eq {K : Type*} [Field K] (W : WeierstrassCurve K)
    [W.IsShortNF] [W.IsElliptic] :
    ∃ h : (W.baseChange W.toAffine.FunctionField).toAffine.Nonsingular
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (Affine.CoordinateRing.mk W.toAffine (C X)))
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (Affine.CoordinateRing.mk W.toAffine Y)),
      genericPoint W = Affine.Point.some _ _ h :=
  ⟨_, rfl⟩

private theorem funcInvolution_map_genericPoint {K : Type*} [Field K] (W : WeierstrassCurve K)
    [W.IsShortNF] [W.IsElliptic] :
    Affine.Point.map (W' := W.toAffine) (funcInvolution W).toAlgHom (genericPoint W) =
      -genericPoint W := by
  have : (W.baseChange W.toAffine.FunctionField).IsShortNF := baseChange_isShortNF W
  obtain ⟨hG, hG_eq⟩ := genericPoint_eq W
  rw [hG_eq, Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq]
  refine ⟨?_, ?_⟩
  · change funcInvolution W _ = _
    rw [funcInvolution_algebraMap, coordInvolution_C]
  · change funcInvolution W _ = _
    rw [funcInvolution_algebraMap, coordInvolution_Y, map_neg, short_negY]

/- ### Section 5: Finite-Pole Specialization from Generic Point to `W(K)` -/

private noncomputable def coordEval {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsShortNF]
    (x₀ y₀ : K) (h₀ : W.toAffine.Equation x₀ y₀) : W.toAffine.CoordinateRing →+* K :=
  AdjoinRoot.lift (Polynomial.evalRingHom x₀) y₀ (by
    rw [short_polynomial_eq, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    simp only [Polynomial.coe_evalRingHom, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [short_equation_iff] at h₀
    exact sub_eq_zero.mpr h₀)

private theorem coordEval_C {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsShortNF]
    (x₀ y₀ : K) (h₀ : W.toAffine.Equation x₀ y₀) (p : K[X]) :
    coordEval W x₀ y₀ h₀ (Affine.CoordinateRing.mk W.toAffine (C p)) = p.eval x₀ := by
  change AdjoinRoot.lift (Polynomial.evalRingHom x₀) y₀ _ (AdjoinRoot.mk W.toAffine.polynomial (C p)) = _
  rw [AdjoinRoot.mk_C]
  exact AdjoinRoot.lift_of _

private theorem coordEval_Y {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsShortNF]
    (x₀ y₀ : K) (h₀ : W.toAffine.Equation x₀ y₀) :
    coordEval W x₀ y₀ h₀ (Affine.CoordinateRing.mk W.toAffine Y) = y₀ := by
  change AdjoinRoot.lift (Polynomial.evalRingHom x₀) y₀ _ (AdjoinRoot.root W.toAffine.polynomial) = _
  exact AdjoinRoot.lift_root _

private theorem coordEval_of {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsShortNF]
    (x₀ y₀ : K) (h₀ : W.toAffine.Equation x₀ y₀) (p : K[X]) :
    coordEval W x₀ y₀ h₀ (AdjoinRoot.of W.toAffine.polynomial p) = p.eval x₀ :=
  AdjoinRoot.lift_of _

private theorem coordEval_root {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsShortNF]
    (x₀ y₀ : K) (h₀ : W.toAffine.Equation x₀ y₀) :
    coordEval W x₀ y₀ h₀ (AdjoinRoot.root W.toAffine.polynomial) = y₀ :=
  AdjoinRoot.lift_root _

private theorem finite_zeros_coordRing {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsShortNF]
    (α : W.toAffine.CoordinateRing) (hα : α ≠ 0) :
    ∃ S : Finset K, ∀ (x₀ y₀ : K) (h₀ : W.toAffine.Equation x₀ y₀),
      x₀ ∉ S → coordEval W x₀ y₀ h₀ α ≠ 0 := by
  obtain ⟨p, q, hα_eq⟩ := coordRing_decomp W α
  let fpoly : K[X] := X ^ 3 + C W.a₄ * X + C W.a₆
  let N : K[X] := p ^ 2 - q ^ 2 * fpoly
  have hf_deg : fpoly.natDegree = 3 := by
    dsimp [fpoly]
    compute_degree!
  have hf_ne : fpoly ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hf_deg
    omega
  have hN_ne : N ≠ 0 := by
    intro hN0
    have heq : p ^ 2 = q ^ 2 * fpoly := sub_eq_zero.mp hN0
    by_cases hq : q = 0
    · rw [hq, zero_pow (by decide : 2 ≠ 0), zero_mul] at heq
      have hp : p = 0 := eq_zero_of_pow_eq_zero heq
      exact hα (by rw [hα_eq, hp, hq]; simp)
    · have hp : p ≠ 0 := by
        intro hp0
        rw [hp0, zero_pow (by decide : 2 ≠ 0)] at heq
        exact mul_ne_zero (pow_ne_zero 2 hq) hf_ne heq.symm
      have hdeg := congrArg Polynomial.natDegree heq
      rw [natDegree_pow, natDegree_mul (pow_ne_zero 2 hq) hf_ne, natDegree_pow, hf_deg] at hdeg
      omega
  refine ⟨N.roots.toFinset, ?_⟩
  intro x₀ y₀ h₀ hxS hev
  apply hxS
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hN_ne, Polynomial.IsRoot]
  have hev' : p.eval x₀ + q.eval x₀ * y₀ = 0 := by
    rw [hα_eq, map_add, Affine.CoordinateRing.smul, Affine.CoordinateRing.smul,
      mul_one, map_mul, coordEval_C, coordEval_C, coordEval_Y] at hev
    exact hev
  have hy_eq : y₀ ^ 2 = fpoly.eval x₀ := by
    rw [short_equation_iff] at h₀
    dsimp [fpoly]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    exact h₀
  dsimp [N]
  simp only [eval_sub, eval_mul, eval_pow]
  rw [← hy_eq]
  have hp_eq : p.eval x₀ = -(q.eval x₀ * y₀) := eq_neg_of_add_eq_zero_left hev'
  rw [hp_eq]
  ring

private theorem coordEval_div_eq {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsShortNF]
    {α₁ β₁ α₂ β₂ : W.toAffine.CoordinateRing}
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (heq : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField α₁ /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField β₁ =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField α₂ /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField β₂)
    {x₀ y₀ : K} (h₀ : W.toAffine.Equation x₀ y₀)
    (he₁ : coordEval W x₀ y₀ h₀ β₁ ≠ 0) (he₂ : coordEval W x₀ y₀ h₀ β₂ ≠ 0) :
    coordEval W x₀ y₀ h₀ α₁ / coordEval W x₀ y₀ h₀ β₁ =
      coordEval W x₀ y₀ h₀ α₂ / coordEval W x₀ y₀ h₀ β₂ := by
  let ι := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have h1 : ι β₁ ≠ 0 := (map_ne_zero_iff ι hinj).mpr hβ₁
  have h2 : ι β₂ ≠ 0 := (map_ne_zero_iff ι hinj).mpr hβ₂
  have hcross_L : ι (α₁ * β₂) = ι (α₂ * β₁) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff h1 h2).mp heq
  have hcross : α₁ * β₂ = α₂ * β₁ := hinj hcross_L
  have hcross_K := congrArg (coordEval W x₀ y₀ h₀) hcross
  rw [map_mul, map_mul] at hcross_K
  exact (div_eq_div_iff he₁ he₂).mpr hcross_K

private theorem spec_nsmul {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic] :
    ∀ k : ℕ, 1 ≤ k →
      (∀ j : ℕ, 1 ≤ j → j ≤ k → j • genericPoint W ≠ 0) →
      ∀ (u v : W.toAffine.FunctionField)
        (huv : (W.baseChange W.toAffine.FunctionField).toAffine.Nonsingular u v),
        k • genericPoint W = Affine.Point.some u v huv →
        ∀ (α β γ δ : W.toAffine.CoordinateRing),
          β ≠ 0 → δ ≠ 0 →
          u = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField α /
              algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField β →
          v = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField γ /
              algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField δ →
          ∃ Bad : Finset K, ∀ (x₀ y₀ : K) (h₀ : W.toAffine.Nonsingular x₀ y₀),
            x₀ ∉ Bad →
            ∃ (_ : coordEval W x₀ y₀ (Affine.equation_iff_nonsingular.mpr h₀) β ≠ 0)
              (_ : coordEval W x₀ y₀ (Affine.equation_iff_nonsingular.mpr h₀) δ ≠ 0)
              (hns : W.toAffine.Nonsingular
                (coordEval W x₀ y₀ (Affine.equation_iff_nonsingular.mpr h₀) α /
                  coordEval W x₀ y₀ (Affine.equation_iff_nonsingular.mpr h₀) β)
                (coordEval W x₀ y₀ (Affine.equation_iff_nonsingular.mpr h₀) γ /
                  coordEval W x₀ y₀ (Affine.equation_iff_nonsingular.mpr h₀) δ)),
              k • (Affine.Point.some x₀ y₀ h₀ : W.toAffine.Point) =
                Affine.Point.some _ _ hns := by
  let L := W.toAffine.FunctionField
  let R := W.toAffine.CoordinateRing
  let ι : R →+* L := algebraMap R L
  have hι_inj : Function.Injective ι := IsFractionRing.injective R L
  have : (W.baseChange L).IsShortNF := baseChange_isShortNF W
  have : (W.baseChange L).IsElliptic := baseChange_isElliptic W
  intro k hk1
  induction k with
  | zero => omega
  | succ k ih =>
    intro hne_all u v huv hk_eq α β γ δ hβ0 hδ0 hu_eq hv_eq
    by_cases hk0 : k = 0
    · subst hk0
      rw [one_nsmul] at hk_eq
      obtain ⟨Sβ, hSβ⟩ := finite_zeros_coordRing W β hβ0
      obtain ⟨Sδ, hSδ⟩ := finite_zeros_coordRing W δ hδ0
      refine ⟨Sβ ∪ Sδ, ?_⟩
      intro x₀ y₀ h₀ hxBad
      have hxβ : x₀ ∉ Sβ := fun h => hxBad (Finset.mem_union_left _ h)
      have hxδ : x₀ ∉ Sδ := fun h => hxBad (Finset.mem_union_right _ h)
      have heq₀ := Affine.equation_iff_nonsingular.mpr h₀
      have heβ : coordEval W x₀ y₀ heq₀ β ≠ 0 := hSβ x₀ y₀ heq₀ hxβ
      have heδ : coordEval W x₀ y₀ heq₀ δ ≠ 0 := hSδ x₀ y₀ heq₀ hxδ
      obtain ⟨hG, hG_eq⟩ := genericPoint_eq W
      rw [hG_eq, Affine.Point.some.injEq] at hk_eq
      have hx_eval : coordEval W x₀ y₀ heq₀ α / coordEval W x₀ y₀ heq₀ β = x₀ := by
        have h1 : ι (Affine.CoordinateRing.mk W.toAffine (C X)) / ι 1 = ι α / ι β := by
          rw [map_one, div_one, ← hu_eq, hk_eq.1]
        have h2 := coordEval_div_eq W (one_ne_zero : (1 : R) ≠ 0) hβ0 h1 heq₀ (by simp) heβ
        rw [coordEval_C, eval_X, map_one, div_one] at h2
        exact h2.symm
      have hy_eval : coordEval W x₀ y₀ heq₀ γ / coordEval W x₀ y₀ heq₀ δ = y₀ := by
        have h1 : ι (Affine.CoordinateRing.mk W.toAffine Y) / ι 1 = ι γ / ι δ := by
          rw [map_one, div_one, ← hv_eq, hk_eq.2]
        have h2 := coordEval_div_eq W (one_ne_zero : (1 : R) ≠ 0) hδ0 h1 heq₀ (by simp) heδ
        rw [coordEval_Y, map_one, div_one] at h2
        exact h2.symm
      refine ⟨heβ, heδ, ?_, ?_⟩
      · rwa [hx_eval, hy_eval]
      · rw [one_nsmul, Affine.Point.some.injEq]
        exact ⟨hx_eval.symm, hy_eval.symm⟩
    · have hk_ge1 : 1 ≤ k := by omega
      have hne_prev : ∀ j, 1 ≤ j → j ≤ k → j • genericPoint W ≠ 0 :=
        fun j hj1 hjk => hne_all j hj1 (by omega)
      have hk_ne0 : k • genericPoint W ≠ 0 := hne_prev k hk_ge1 le_rfl
      cases hkG : k • genericPoint W with
      | zero => exact (hk_ne0 hkG).elim
      | some uk vk hukvk =>
        obtain ⟨αk, βk, hβk_mem, huk_eq⟩ := IsFractionRing.div_surjective (A := R) uk
        obtain ⟨γk, δk, hδk_mem, hvk_eq⟩ := IsFractionRing.div_surjective (A := R) vk
        change ι αk / ι βk = uk at huk_eq
        change ι γk / ι δk = vk at hvk_eq
        have hβk0 : βk ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hβk_mem
        have hδk0 : δk ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hδk_mem
        obtain ⟨Bad_k, hBad_k⟩ := ih hk_ge1 hne_prev uk vk hukvk hkG αk βk γk δk
          hβk0 hδk0 huk_eq.symm hvk_eq.symm
        obtain ⟨Sβ, hSβ⟩ := finite_zeros_coordRing W β hβ0
        obtain ⟨Sδ, hSδ⟩ := finite_zeros_coordRing W δ hδ0
        let xG : L := ι (Affine.CoordinateRing.mk W.toAffine (C X))
        let yG : L := ι (Affine.CoordinateRing.mk W.toAffine Y)
        obtain ⟨hG, hG_eq⟩ := genericPoint_eq W
        have hsucc_eq : Affine.Point.some uk vk hukvk + genericPoint W =
            Affine.Point.some u v huv := by
          rw [← hkG, ← hk_eq, add_nsmul, one_nsmul]
        have hnot_neg_G : ¬ (uk = xG ∧ vk = (W.baseChange L).toAffine.negY xG yG) := by
          intro hneg
          have h0 : Affine.Point.some uk vk hukvk + genericPoint W = 0 := by
            rw [hG_eq]
            exact Affine.Point.add_of_Y_eq hneg.1 hneg.2
          rw [hsucc_eq] at h0
          exact Affine.Point.some_ne_zero _ h0
        have hadd_G : u = (W.baseChange L).toAffine.addX uk xG
            ((W.baseChange L).toAffine.slope uk xG vk yG) ∧
            v = (W.baseChange L).toAffine.addY uk xG vk
              ((W.baseChange L).toAffine.slope uk xG vk yG) := by
          rw [hG_eq, Affine.Point.add_some hnot_neg_G, Affine.Point.some.injEq] at hsucc_eq
          exact ⟨hsucc_eq.1.symm, hsucc_eq.2.symm⟩
        by_cases hux : uk = xG
        · have hv_eq_yG : vk = yG := by
            have h1 := Affine.equation_iff_nonsingular.mpr hukvk
            have h2 : (W.baseChange L).toAffine.Equation xG yG :=
              Affine.equation_iff_nonsingular.mpr hG
            exact Affine.Y_eq_of_Y_ne h1 h2 hux (fun h => hnot_neg_G ⟨hux, h⟩)
          have hk1_eq : k = 1 := by
            by_contra hk_ne1
            have hk_sub : (k - 1) • genericPoint W = 0 := by
              have hGG : k • genericPoint W = genericPoint W := by
                rw [hkG, hG_eq, Affine.Point.some.injEq]; exact ⟨hux, hv_eq_yG⟩
              have : k • genericPoint W = (k - 1) • genericPoint W + genericPoint W := by
                rw [show (k - 1) • genericPoint W + genericPoint W =
                    ((k - 1) + 1) • genericPoint W by rw [add_nsmul, one_nsmul],
                  Nat.sub_add_cancel hk_ge1]
              rw [this] at hGG
              exact add_eq_right.mp hGG
            exact hne_prev (k - 1) (by omega) (by omega) hk_sub
          subst hk1_eq
          let twoY : R := 2 * Affine.CoordinateRing.mk W.toAffine Y
          have htwoY0 : twoY ≠ 0 := by
            intro h
            have h2 : (0 : K[X]) • (1 : R) + (2 : K[X]) • Affine.CoordinateRing.mk W.toAffine Y = 0 := by
              rw [zero_smul, zero_add, Affine.CoordinateRing.smul, map_ofNat, map_ofNat]
              exact h
            have h20 : (2 : K[X]) = 0 := (Affine.CoordinateRing.smul_basis_eq_zero h2).2
            have := congrArg (Polynomial.eval (0 : K)) h20
            norm_num at this
          obtain ⟨S2y, hS2y⟩ := finite_zeros_coordRing W twoY htwoY0
          let num_l : R := 3 * Affine.CoordinateRing.mk W.toAffine (C X) ^ 2 +
            Affine.CoordinateRing.mk W.toAffine (C (C W.a₄))
          let num_x : R := num_l ^ 2 - 2 * Affine.CoordinateRing.mk W.toAffine (C X) * twoY ^ 2
          let den_x : R := twoY ^ 2
          let num_y : R := -Affine.CoordinateRing.mk W.toAffine Y * twoY ^ 3 -
            num_l * (num_x - Affine.CoordinateRing.mk W.toAffine (C X) * twoY ^ 2)
          let den_y : R := twoY ^ 3
          have hden_x0 : den_x ≠ 0 := pow_ne_zero 2 htwoY0
          have hden_y0 : den_y ≠ 0 := pow_ne_zero 3 htwoY0
          have hslope_G : (W.baseChange L).toAffine.slope uk xG vk yG = ι num_l / ι twoY := by
            rw [hux, hv_eq_yG, Affine.slope, if_pos rfl,
              if_neg (fun h => hnot_neg_G ⟨hux, by rwa [hv_eq_yG]⟩), short_negY]
            simp only [a₁_of_isCharNeTwoNF, a₂_of_isShortNF,
              zero_mul, sub_zero, sub_neg_eq_add]
            have ha4 : (W.baseChange L).a₄ = ι (Affine.CoordinateRing.mk W.toAffine (C (C W.a₄))) := rfl
            rw [ha4]
            dsimp [num_l, twoY, xG, yG]
            simp only [map_add, map_mul, map_pow, map_ofNat, mul_zero, zero_mul, add_zero]
            rw [← two_mul]
          have hu_rat : ι num_x / ι den_x = ι α / ι β := by
            rw [← hu_eq, hadd_G.1, short_addX_eq, hslope_G, hux]
            have h2y : ι twoY ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr htwoY0
            dsimp [num_x, den_x]
            simp only [map_sub, map_mul, map_pow, map_ofNat]
            change (ι num_l ^ 2 - 2 * xG * ι twoY ^ 2) / ι twoY ^ 2 = (ι num_l / ι twoY) ^ 2 - xG - xG
            rw [div_pow, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 h2y)]
            ring
          have hv_rat : ι num_y / ι den_y = ι γ / ι δ := by
            rw [← hv_eq, hadd_G.2, short_addY_eq, hslope_G, short_addX_eq, hux, hv_eq_yG]
            have h2y : ι twoY ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr htwoY0
            dsimp [num_y, den_y, num_x]
            simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat]
            change (-yG * ι twoY ^ 3 - ι num_l * (ι num_l ^ 2 - 2 * xG * ι twoY ^ 2 - xG * ι twoY ^ 2)) /
                ι twoY ^ 3 =
              -yG - ι num_l / ι twoY * ((ι num_l / ι twoY) ^ 2 - xG - xG - xG)
            rw [div_eq_iff (pow_ne_zero 3 h2y), div_pow]
            calc -yG * ι twoY ^ 3 - ι num_l * (ι num_l ^ 2 - 2 * xG * ι twoY ^ 2 - xG * ι twoY ^ 2)
                = -yG * ι twoY ^ 3 - (ι num_l / ι twoY * ι twoY) *
                    ((ι num_l ^ 2 / ι twoY ^ 2 * ι twoY ^ 2) - 3 * xG * ι twoY ^ 2) := by
                    rw [div_mul_cancel₀ _ h2y, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)]; ring
              _ = (-yG - ι num_l / ι twoY * (ι num_l ^ 2 / ι twoY ^ 2 - xG - xG - xG)) * ι twoY ^ 3 := by
                    ring
          refine ⟨S2y ∪ Sβ ∪ Sδ, ?_⟩
          intro x₀ y₀ h₀ hxBad
          have heq₀ := Affine.equation_iff_nonsingular.mpr h₀
          have h2y₀ : 2 * y₀ ≠ 0 := by
            have h := hS2y x₀ y₀ heq₀ (fun h => hxBad (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
            simpa [twoY, map_mul, map_ofNat, coordEval_root] using h
          have hy₀ : y₀ ≠ 0 := right_ne_zero_of_mul h2y₀
          have heβ : coordEval W x₀ y₀ heq₀ β ≠ 0 :=
            hSβ x₀ y₀ heq₀ (fun h => hxBad (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          have heδ : coordEval W x₀ y₀ heq₀ δ ≠ 0 :=
            hSδ x₀ y₀ heq₀ (fun h => hxBad (Finset.mem_union_right _ h))
          have hnot_neg_Q : ¬ (x₀ = x₀ ∧ y₀ = W.toAffine.negY x₀ y₀) := by
            rw [short_negY]
            rintro ⟨_, hy⟩
            apply h2y₀
            linear_combination hy
          have he_twoY : coordEval W x₀ y₀ heq₀ twoY = 2 * y₀ := by
            simp [twoY, map_ofNat, coordEval_root]
          have he_numl : coordEval W x₀ y₀ heq₀ num_l = 3 * x₀ ^ 2 + W.a₄ := by
            simp [num_l, map_ofNat, coordEval_of]
          have hslope_Q : W.toAffine.slope x₀ x₀ y₀ y₀ =
              coordEval W x₀ y₀ heq₀ num_l / coordEval W x₀ y₀ heq₀ twoY := by
            rw [Affine.slope, if_pos rfl, if_neg (fun h => hnot_neg_Q ⟨rfl, h⟩), short_negY,
              he_numl, he_twoY]
            simp only [a₁_of_isCharNeTwoNF, a₂_of_isShortNF, mul_zero, zero_mul, add_zero,
              sub_zero, sub_neg_eq_add]
            rw [← two_mul]
          have hx_eq : W.toAffine.addX x₀ x₀ (W.toAffine.slope x₀ x₀ y₀ y₀) =
              coordEval W x₀ y₀ heq₀ α / coordEval W x₀ y₀ heq₀ β := by
            have h1 := coordEval_div_eq W hden_x0 hβ0 hu_rat heq₀
              (by rw [map_pow, he_twoY]; exact pow_ne_zero 2 h2y₀) heβ
            rw [← h1, short_addX_eq, hslope_Q]
            dsimp [num_x, den_x]
            simp only [map_sub, map_mul, map_pow, map_ofNat, coordEval_of, eval_X, he_twoY]
            field_simp [h2y₀, hy₀]
            ring
          have hy_eq : W.toAffine.addY x₀ x₀ y₀ (W.toAffine.slope x₀ x₀ y₀ y₀) =
              coordEval W x₀ y₀ heq₀ γ / coordEval W x₀ y₀ heq₀ δ := by
            have h1 := coordEval_div_eq W hden_y0 hδ0 hv_rat heq₀
              (by rw [map_pow, he_twoY]; exact pow_ne_zero 3 h2y₀) heδ
            rw [← h1, short_addY_eq, hslope_Q, short_addX_eq]
            dsimp [num_y, den_y, num_x]
            simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat, coordEval_of, coordEval_root,
              eval_X, he_twoY]
            field_simp [h2y₀, hy₀]
            ring
          refine ⟨heβ, heδ, ?_, ?_⟩
          · rw [← hx_eq, ← hy_eq]
            exact Affine.nonsingular_add h₀ h₀ hnot_neg_Q
          · rw [show (1 + 1 : ℕ) • (Affine.Point.some x₀ y₀ h₀ : W.toAffine.Point) =
              Affine.Point.some x₀ y₀ h₀ + Affine.Point.some x₀ y₀ h₀ by
                rw [add_nsmul, one_nsmul]]
            rw [Affine.Point.add_some hnot_neg_Q, Affine.Point.some.injEq]
            exact ⟨hx_eq, hy_eq⟩
        · -- Secant case: uk ≠ xG!
          let diffX : R := αk - Affine.CoordinateRing.mk W.toAffine (C X) * βk
          have hdiffX0 : diffX ≠ 0 := by
            intro h0
            apply hux
            rw [← huk_eq]
            have h1 : ι αk = xG * ι βk := by
              have := congrArg ι (sub_eq_zero.mp h0)
              simpa [xG, map_mul] using this
            rw [h1, mul_div_cancel_right₀ _ ((map_ne_zero_iff ι hι_inj).mpr hβk0)]
          obtain ⟨Sdiff, hSdiff⟩ := finite_zeros_coordRing W diffX hdiffX0
          let num_l : R := (γk - Affine.CoordinateRing.mk W.toAffine Y * δk) * βk
          let den_l : R := diffX * δk
          have hden_l0 : den_l ≠ 0 := mul_ne_zero hdiffX0 hδk0
          let num_x : R := num_l ^ 2 * βk - (αk + Affine.CoordinateRing.mk W.toAffine (C X) * βk) * den_l ^ 2
          let den_x : R := den_l ^ 2 * βk
          have hden_x0 : den_x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hden_l0) hβk0
          let num_y : R := -γk * den_l ^ 3 * βk -
            num_l * δk * (num_x - αk * den_l ^ 2)
          let den_y : R := den_l ^ 3 * βk * δk
          have hden_y0 : den_y ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hden_l0) hβk0) hδk0
          have hslope_G : (W.baseChange L).toAffine.slope uk xG vk yG = ι num_l / ι den_l := by
            rw [Affine.slope, if_neg hux, ← huk_eq, ← hvk_eq]
            have h1 : ι βk ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hβk0
            have h2 : ι δk ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hδk0
            have h3 : ι diffX ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hdiffX0
            have hdiff_ne : ι αk / ι βk - xG ≠ 0 := by
              rw [huk_eq]; exact sub_ne_zero.mpr hux
            have h3' : ι αk - xG * ι βk ≠ 0 := by
              simpa [diffX, xG, map_sub, map_mul] using h3
            dsimp [num_l, den_l, diffX]
            simp only [map_sub, map_mul]
            change (ι γk / ι δk - yG) / (ι αk / ι βk - xG) =
              ((ι γk - yG * ι δk) * ι βk) / ((ι αk - xG * ι βk) * ι δk)
            rw [div_eq_div_iff hdiff_ne (mul_ne_zero h3' h2)]
            calc (ι γk / ι δk - yG) * ((ι αk - xG * ι βk) * ι δk)
                = (ι γk / ι δk * ι δk - yG * ι δk) * (ι αk - xG * ι βk) := by ring
              _ = (ι γk - yG * ι δk) * (ι αk - xG * ι βk) := by rw [div_mul_cancel₀ _ h2]
              _ = (ι γk - yG * ι δk) * (ι αk / ι βk * ι βk - xG * ι βk) := by
                    rw [div_mul_cancel₀ _ h1]
              _ = (ι γk - yG * ι δk) * ι βk * (ι αk / ι βk - xG) := by ring
          have hu_rat : ι num_x / ι den_x = ι α / ι β := by
            rw [← hu_eq, hadd_G.1, short_addX_eq, hslope_G, ← huk_eq]
            have h1 : ι βk ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hβk0
            have h2 : ι den_l ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hden_l0
            dsimp [num_x, den_x]
            simp only [map_sub, map_add, map_mul, map_pow]
            change (ι num_l ^ 2 * ι βk - (ι αk + xG * ι βk) * ι den_l ^ 2) / (ι den_l ^ 2 * ι βk) =
              (ι num_l / ι den_l) ^ 2 - ι αk / ι βk - xG
            rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 h2) h1), div_pow]
            calc ι num_l ^ 2 * ι βk - (ι αk + xG * ι βk) * ι den_l ^ 2
                = (ι num_l ^ 2 / ι den_l ^ 2 * ι den_l ^ 2) * ι βk -
                    (ι αk / ι βk * ι βk) * ι den_l ^ 2 - xG * (ι den_l ^ 2 * ι βk) := by
                    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h2), div_mul_cancel₀ _ h1]; ring
              _ = (ι num_l ^ 2 / ι den_l ^ 2 - ι αk / ι βk - xG) * (ι den_l ^ 2 * ι βk) := by ring
          have hv_rat : ι num_y / ι den_y = ι γ / ι δ := by
            rw [← hv_eq, hadd_G.2, short_addY_eq, hslope_G, short_addX_eq, ← huk_eq, ← hvk_eq]
            have h1 : ι βk ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hβk0
            have h2 : ι δk ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hδk0
            have h3 : ι den_l ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hden_l0
            dsimp [num_y, den_y, num_x]
            simp only [map_sub, map_add, map_neg, map_mul, map_pow]
            change (-ι γk * ι den_l ^ 3 * ι βk -
                  ι num_l * ι δk * (ι num_l ^ 2 * ι βk - (ι αk + xG * ι βk) * ι den_l ^ 2 -
                    ι αk * ι den_l ^ 2)) / (ι den_l ^ 3 * ι βk * ι δk) =
              -(ι γk / ι δk) - ι num_l / ι den_l *
                ((ι num_l / ι den_l) ^ 2 - ι αk / ι βk - xG - ι αk / ι βk)
            rw [div_eq_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h3) h1) h2), div_pow]
            calc -ι γk * ι den_l ^ 3 * ι βk -
                    ι num_l * ι δk * (ι num_l ^ 2 * ι βk - (ι αk + xG * ι βk) * ι den_l ^ 2 -
                      ι αk * ι den_l ^ 2)
                = -(ι γk / ι δk * ι δk) * ι den_l ^ 3 * ι βk -
                    (ι num_l / ι den_l * ι den_l) * ι δk *
                      ((ι num_l ^ 2 / ι den_l ^ 2 * ι den_l ^ 2) * ι βk -
                        2 * (ι αk / ι βk * ι βk) * ι den_l ^ 2 - xG * ι βk * ι den_l ^ 2) := by
                    rw [div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h3,
                      div_mul_cancel₀ _ (pow_ne_zero 2 h3), div_mul_cancel₀ _ h1]
                    ring
              _ = (-(ι γk / ι δk) - ι num_l / ι den_l *
                    (ι num_l ^ 2 / ι den_l ^ 2 - ι αk / ι βk - xG - ι αk / ι βk)) *
                    (ι den_l ^ 3 * ι βk * ι δk) := by ring
          refine ⟨Bad_k ∪ Sdiff ∪ Sβ ∪ Sδ, ?_⟩
          intro x₀ y₀ h₀ hxBad
          have heq₀ := Affine.equation_iff_nonsingular.mpr h₀
          obtain ⟨heβk, heδk, hnsk, hkQ_eq⟩ := hBad_k x₀ y₀ h₀
            (fun h => hxBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
          have hediff : coordEval W x₀ y₀ heq₀ diffX ≠ 0 :=
            hSdiff x₀ y₀ heq₀ (fun h => hxBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
          have heβ : coordEval W x₀ y₀ heq₀ β ≠ 0 :=
            hSβ x₀ y₀ heq₀ (fun h => hxBad (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          have heδ : coordEval W x₀ y₀ heq₀ δ ≠ 0 :=
            hSδ x₀ y₀ heq₀ (fun h => hxBad (Finset.mem_union_right _ h))
          let xk := coordEval W x₀ y₀ heq₀ αk / coordEval W x₀ y₀ heq₀ βk
          let yk := coordEval W x₀ y₀ heq₀ γk / coordEval W x₀ y₀ heq₀ δk
          have hxk_ne : xk ≠ x₀ := by
            intro h
            apply hediff
            dsimp [diffX]
            simp only [map_sub, map_mul, coordEval_of, eval_X]
            dsimp [xk] at h
            have h1 := (div_eq_iff heβk).mp h
            exact sub_eq_zero.mpr h1
          have hnot_neg_Q : ¬ (xk = x₀ ∧ yk = W.toAffine.negY x₀ y₀) := fun h => hxk_ne h.1
          have heden_l : coordEval W x₀ y₀ heq₀ den_l ≠ 0 := by
            dsimp [den_l]; rw [map_mul]; exact mul_ne_zero hediff heδk
          have hslope_Q : W.toAffine.slope xk x₀ yk y₀ =
              coordEval W x₀ y₀ heq₀ num_l / coordEval W x₀ y₀ heq₀ den_l := by
            rw [Affine.slope, if_neg hxk_ne]
            have hsub_ne : xk - x₀ ≠ 0 := sub_ne_zero.mpr hxk_ne
            dsimp [xk, yk, num_l, den_l, diffX] at hsub_ne hediff ⊢
            simp only [map_sub, map_mul, coordEval_of, coordEval_root, eval_X] at hediff ⊢
            field_simp [heβk, heδk, hediff, hsub_ne]
          have hx_eq : W.toAffine.addX xk x₀ (W.toAffine.slope xk x₀ yk y₀) =
              coordEval W x₀ y₀ heq₀ α / coordEval W x₀ y₀ heq₀ β := by
            have h1 := coordEval_div_eq W hden_x0 hβ0 hu_rat heq₀
              (by dsimp [den_x]; rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero 2 heden_l) heβk) heβ
            rw [← h1, short_addX_eq, hslope_Q]
            dsimp [xk, num_x, den_x]
            simp only [map_sub, map_add, map_mul, map_pow, coordEval_of, eval_X]
            field_simp [heβk, heden_l]
            ring
          have hy_eq : W.toAffine.addY xk x₀ yk (W.toAffine.slope xk x₀ yk y₀) =
              coordEval W x₀ y₀ heq₀ γ / coordEval W x₀ y₀ heq₀ δ := by
            have h1 := coordEval_div_eq W hden_y0 hδ0 hv_rat heq₀
              (by dsimp [den_y]; simp only [map_mul, map_pow]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 heden_l) heβk) heδk) heδ
            rw [← h1, short_addY_eq, hslope_Q, short_addX_eq]
            dsimp [xk, yk, num_y, den_y, num_x]
            simp only [map_sub, map_add, map_neg, map_mul, map_pow, coordEval_of, eval_X]
            field_simp [heβk, heδk, heden_l]
            ring
          refine ⟨heβ, heδ, ?_, ?_⟩
          · rw [← hx_eq, ← hy_eq]
            exact Affine.nonsingular_add hnsk h₀ hnot_neg_Q
          · rw [add_nsmul, one_nsmul, hkQ_eq, Affine.Point.add_some hnot_neg_Q,
              Affine.Point.some.injEq]
            exact ⟨hx_eq, hy_eq⟩

/- ### Section 6: Cofinite Image and Final Assembly -/

private theorem exists_y_of_algClosed {K : Type*} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic] (x : K) :
    ∃ y : K, W.toAffine.Nonsingular x y := by
  let q : K[X] := X ^ 2 - C (x ^ 3 + W.a₄ * x + W.a₆)
  have hdeg : q.degree ≠ 0 := by
    have hnd : q.natDegree = 2 := by dsimp [q]; compute_degree!
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hnd]; omega)), hnd]
    decide
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨y, Affine.equation_iff_nonsingular.mp ?_⟩
  rw [short_equation_iff]
  rw [Polynomial.IsRoot] at hy
  dsimp [q] at hy
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hy
  exact sub_eq_zero.mp hy

private theorem infinite_point_of_algClosed {K : Type*} [Field K] [IsAlgClosed K] [Infinite K]
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic] :
    Infinite W.toAffine.Point := by
  let f : K → W.toAffine.Point := fun x =>
    Affine.Point.some x (Classical.choose (exists_y_of_algClosed W x))
      (Classical.choose_spec (exists_y_of_algClosed W x))
  have hinj : Function.Injective f := by
    intro x₁ x₂ h
    injection h with hx _
  exact Infinite.of_injective f hinj

private theorem finite_points_over_finset {K : Type*} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K) [W.IsShortNF] [W.IsElliptic] (S : Finset K) :
    {P : W.toAffine.Point | P = 0 ∨ ∃ x y h, P = Affine.Point.some x y h ∧ x ∈ S}.Finite := by
  classical
  let pick : K → W.toAffine.Point := fun x =>
    Affine.Point.some x (Classical.choose (exists_y_of_algClosed W x))
      (Classical.choose_spec (exists_y_of_algClosed W x))
  let T : Finset W.toAffine.Point :=
    {0} ∪ S.image pick ∪ S.image (fun x => -pick x)
  refine (T.finite_toSet).subset ?_
  intro P hP
  simp only [Finset.mem_coe, T, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
  rcases hP with rfl | ⟨x, y, h, rfl, hxS⟩
  · left; left; rfl
  · have hpair := (Affine.Point.X_eq_iff (h₁ := h)
        (h₂ := Classical.choose_spec (exists_y_of_algClosed W x))).mp rfl
    rcases hpair with heq | hneg
    · left; right; exact ⟨x, hxS, heq.symm⟩
    · right; exact ⟨x, hxS, by rw [← hneg]⟩

private theorem nsmul_generic_ne_zero (W : WeierstrassCurve ℚ) [W.IsShortNF] [W.IsElliptic]
    [(W.baseChange (AlgebraicClosure ℚ)).IsShortNF]
    [(W.baseChange (AlgebraicClosure ℚ)).IsElliptic] :
    ∀ n : ℕ, 1 ≤ n →
      n • genericPoint (W.baseChange (AlgebraicClosure ℚ)) ≠ 0 := by
  let K := AlgebraicClosure ℚ
  let WK := W.baseChange K
  have : Infinite WK.toAffine.Point := infinite_point_of_algClosed WK
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h0
    by_cases hn1 : n = 1
    · subst hn1
      rw [one_nsmul] at h0
      exact Affine.Point.some_ne_zero _ h0
    · have hn2 : 2 ≤ n := by omega
      have hprev : ∀ j, 1 ≤ j → j ≤ n - 1 → j • genericPoint WK ≠ 0 :=
        fun j hj1 hjle => ih j (by omega) hj1
      have hnm1_eq : (n - 1) • genericPoint WK = -genericPoint WK := by
        have hsum : (n - 1) • genericPoint WK + genericPoint WK = 0 := by
          rw [show (n - 1) • genericPoint WK + genericPoint WK =
              ((n - 1) + 1) • genericPoint WK by rw [add_nsmul, one_nsmul],
            Nat.sub_add_cancel (by omega), h0]
        exact eq_neg_of_add_eq_zero_left hsum
      let L := WK.toAffine.FunctionField
      let R := WK.toAffine.CoordinateRing
      let ι : R →+* L := algebraMap R L
      have : (WK.baseChange L).IsShortNF := baseChange_isShortNF WK
      have : (WK.baseChange L).IsElliptic := baseChange_isElliptic WK
      have hneg_ns : (WK.baseChange L).toAffine.Nonsingular
          (ι (Affine.CoordinateRing.mk WK.toAffine (C X)))
          (-ι (Affine.CoordinateRing.mk WK.toAffine Y)) := by
        apply Affine.equation_iff_nonsingular.mp
        rw [short_equation_iff, neg_sq]
        change (ι (Affine.CoordinateRing.mk WK.toAffine Y)) ^ 2 =
          (ι (Affine.CoordinateRing.mk WK.toAffine (C X))) ^ 3 +
          (WK.baseChange L).a₄ * ι (Affine.CoordinateRing.mk WK.toAffine (C X)) +
          (WK.baseChange L).a₆
        rw [← map_pow, short_mk_Y_sq WK]
        have ha4 : (WK.baseChange L).a₄ = ι (Affine.CoordinateRing.mk WK.toAffine (C (C WK.a₄))) := rfl
        have ha6 : (WK.baseChange L).a₆ = ι (Affine.CoordinateRing.mk WK.toAffine (C (C WK.a₆))) := rfl
        rw [ha4, ha6]; simp only [map_add, map_mul, map_pow]
      have hneg_some : -genericPoint WK =
          Affine.Point.some (ι (Affine.CoordinateRing.mk WK.toAffine (C X)))
            (-ι (Affine.CoordinateRing.mk WK.toAffine Y)) hneg_ns := by
        obtain ⟨hG, hG_eq⟩ := genericPoint_eq WK
        rw [hG_eq, Affine.Point.neg_some, Affine.Point.some.injEq]
        exact ⟨rfl, short_negY _ _ _⟩
      rw [hneg_some] at hnm1_eq
      obtain ⟨Bad, hBad⟩ := spec_nsmul WK (n - 1) (by omega) hprev _ _ _ hnm1_eq
        (Affine.CoordinateRing.mk WK.toAffine (C X)) 1
        (-Affine.CoordinateRing.mk WK.toAffine Y) 1
        (one_ne_zero : (1 : R) ≠ 0) (one_ne_zero : (1 : R) ≠ 0)
        (by simp [ι, R, L]) (by simp [ι, R, L])
      let Hker : AddSubgroup WK.toAffine.Point := (nsmulAddMonoidHom n).ker
      have hfin_compl : (Hker : Set WK.toAffine.Point)ᶜ.Finite := by
        refine (finite_points_over_finset WK Bad).subset ?_
        intro P hP
        rw [Set.mem_compl_iff] at hP
        cases P with
        | zero => exact Or.inl rfl
        | some x₀ y₀ h₀ =>
          right
          refine ⟨x₀, y₀, h₀, rfl, ?_⟩
          by_contra hxBad
          obtain ⟨_, _, _, hspec⟩ := hBad x₀ y₀ h₀ hxBad
          apply hP
          change n • (Affine.Point.some x₀ y₀ h₀ : WK.toAffine.Point) = 0
          have heq_neg : (n - 1) • (Affine.Point.some x₀ y₀ h₀ : WK.toAffine.Point) =
              -Affine.Point.some x₀ y₀ h₀ := by
            rw [hspec, Affine.Point.neg_some, Affine.Point.some.injEq]
            rw [coordEval_C, map_neg, coordEval_Y, map_one, div_one, div_one, eval_X, short_negY]
            exact ⟨rfl, rfl⟩
          rw [show n = (n - 1) + 1 by omega, add_nsmul, one_nsmul, heq_neg, neg_add_cancel]
      have htop : Hker = ⊤ := addSubgroup_eq_top_of_finite_compl Hker hfin_compl
      obtain ⟨Q, hQ⟩ := exists_algClosure_nsmul_ne_zero W n hn
      have hmem : Q ∈ Hker := by rw [htop]; trivial
      exact hQ hmem

private theorem nsmul_surj_short (W : WeierstrassCurve ℚ) [W.IsShortNF] [W.IsElliptic]
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ P : (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point, ∃ Q, n • Q = P := by
  let K := AlgebraicClosure ℚ
  let WK := W.baseChange K
  have : WK.IsShortNF := baseChange_isShortNF W
  have : WK.IsElliptic := baseChange_isElliptic W
  have : Infinite WK.toAffine.Point := infinite_point_of_algClosed WK
  let L := WK.toAffine.FunctionField
  let R := WK.toAffine.CoordinateRing
  let ι : R →+* L := algebraMap R L
  have : (WK.baseChange L).IsShortNF := baseChange_isShortNF WK
  have : (WK.baseChange L).IsElliptic := baseChange_isElliptic WK
  have hne_all : ∀ j, 1 ≤ j → j ≤ n → j • genericPoint WK ≠ 0 :=
    fun j hj1 _ => nsmul_generic_ne_zero W j hj1
  have hn_ne0 : n • genericPoint WK ≠ 0 := hne_all n hn le_rfl
  cases hnG : n • genericPoint WK with
  | zero => exact (hn_ne0 hnG).elim
  | some u_n v_n huv_n =>
    have htau_u : funcInvolution WK u_n = u_n := by
      have hmap := Affine.Point.map (W' := WK.toAffine) (funcInvolution WK).toAlgHom
        (n • genericPoint WK)
      have h1 : Affine.Point.map (W' := WK.toAffine) (funcInvolution WK).toAlgHom
          (n • genericPoint WK) = -(n • genericPoint WK) := by
        rw [map_nsmul, funcInvolution_map_genericPoint, smul_neg]
      rw [hnG, Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq] at h1
      exact h1.1
    obtain ⟨P, Q, hQ_ne, hcop, hu_PQ⟩ := exists_coprime_poly_div_of_tau_fixed WK htau_u
    obtain ⟨γ_n, δ_n, hδ_mem, hv_eq⟩ := IsFractionRing.div_surjective (A := R) v_n
    have hδ_ne : δ_n ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hδ_mem
    have hCQ_ne : Affine.CoordinateRing.mk WK.toAffine (C Q) ≠ 0 := fun h =>
      hQ_ne ((coordRing_C_eq_zero_iff WK Q).mp h)
    obtain ⟨Bad, hBad⟩ := spec_nsmul WK n hn hne_all u_n v_n huv_n hnG
      (Affine.CoordinateRing.mk WK.toAffine (C P))
      (Affine.CoordinateRing.mk WK.toAffine (C Q))
      γ_n δ_n hCQ_ne hδ_ne hu_PQ hv_eq.symm
    -- Step A: Prove P / Q is non-constant!
    have hnonconst : ¬ ∃ c : K, P = C c * Q := by
      rintro ⟨c, hPc⟩
      obtain ⟨yc, hyc⟩ := exists_y_of_algClosed WK c
      let Pc : WK.toAffine.Point := Affine.Point.some c yc hyc
      let BadPts : Set WK.toAffine.Point :=
        {pt | pt = 0 ∨ ∃ x y h, pt = Affine.Point.some x y h ∧ x ∈ Bad}
      have hBadPts_fin : BadPts.Finite := finite_points_over_finset WK Bad
      have houtside : ∀ pt : WK.toAffine.Point, pt ∉ BadPts →
          n • pt = Pc ∨ n • pt = -Pc := by
        intro pt hpt
        cases pt with
        | zero => exact (hpt (Or.inl rfl)).elim
        | some x₀ y₀ h₀ =>
          have hxBad : x₀ ∉ Bad := fun hx => hpt (Or.inr ⟨x₀, y₀, h₀, rfl, hx⟩)
          obtain ⟨hQ0, _, hns, hspec⟩ := hBad x₀ y₀ h₀ hxBad
          rw [coordEval_C] at hQ0
          have hx_c : coordEval WK x₀ y₀ (Affine.equation_iff_nonsingular.mpr h₀)
              (Affine.CoordinateRing.mk WK.toAffine (C P)) /
              coordEval WK x₀ y₀ (Affine.equation_iff_nonsingular.mpr h₀)
              (Affine.CoordinateRing.mk WK.toAffine (C Q)) = c := by
            rw [coordEval_C, coordEval_C, hPc, eval_mul, eval_C, mul_div_cancel_right₀ _ hQ0]
          rw [hspec]
          exact Affine.Point.X_eq_iff.mp hx_c
      let Him : AddSubgroup WK.toAffine.Point := (nsmulAddMonoidHom n).range
      let S3 : Finset WK.toAffine.Point := {0, (2 : ℕ) • Pc, -((2 : ℕ) • Pc)}
      have hS3_card : S3.card ≤ 3 := by
        calc S3.card ≤ ({(2 : ℕ) • Pc, -((2 : ℕ) • Pc)} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({-((2 : ℕ) • Pc)} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
      have hHim_sub : ∀ x ∈ Him, x ∈ S3 := by
        rintro x ⟨pt, rfl⟩
        have hcomp_inf : BadPtsᶜ.Infinite := by
          rw [Set.compl_eq_univ_sdiff]
          exact Set.infinite_univ.sdiff hBadPts_fin
        have htrans_inf : ((fun q => pt + q) '' BadPtsᶜ).Infinite :=
          hcomp_inf.image (fun _ _ _ _ h => add_left_cancel h)
        have hnot : ¬ ((fun q => pt + q) '' BadPtsᶜ ⊆ BadPts) :=
          fun hsub => htrans_inf (hBadPts_fin.subset hsub)
        rw [Set.not_subset] at hnot
        obtain ⟨_, ⟨q, hq_out, rfl⟩, hpq_out⟩ := hnot
        have hq_case := houtside q hq_out
        have hpq_case := houtside (pt + q) hpq_out
        have hpt_eq : n • pt = n • (pt + q) - n • q := by
          rw [nsmul_add, add_sub_cancel_right]
        change n • pt ∈ S3
        rw [hpt_eq]
        simp only [S3, Finset.mem_insert, Finset.mem_singleton]
        rcases hpq_case with h1 | h1 <;> rcases hq_case with h2 | h2
        · left; rw [h1, h2, sub_self]
        · right; left; rw [h1, h2, sub_neg_eq_add, two_nsmul]
        · right; right; rw [h1, h2, two_nsmul, neg_add]; abel
        · left; rw [h1, h2, sub_self]
      have hall6 : ∀ pt : WK.toAffine.Point, (6 * n) • pt = 0 := by
        intro pt
        rw [mul_nsmul']
        exact six_nsmul_eq_zero_of_subset_finset_three Him S3 hS3_card hHim_sub (n • pt) ⟨pt, rfl⟩
      obtain ⟨Q₀, hQ₀⟩ := exists_algClosure_nsmul_ne_zero W (6 * n) (by omega)
      exact hQ₀ (hall6 Q₀)
    -- Step B: Deduce (range (n • ·))ᶜ is finite, hence range = ⊤!
    have hdeg_ge1 : 1 ≤ P.natDegree ∨ 1 ≤ Q.natDegree := by
      by_contra h
      push Not at h
      have hP0 : P.natDegree = 0 := by omega
      have hQ0 : Q.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, Polynomial.eq_C_of_natDegree_eq_zero hQ0] at hnonconst
      have hqc0 : Q.coeff 0 ≠ 0 := by
        intro hc
        apply hQ_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, hc, map_zero]
      apply hnonconst
      refine ⟨P.coeff 0 / Q.coeff 0, ?_⟩
      rw [← map_mul, div_mul_cancel₀ _ hqc0]
    let Bad_t : Finset K :=
      Bad.image (fun b => P.eval b / Q.eval b) ∪ {0, P.leadingCoeff / Q.leadingCoeff}
    let Hran : AddSubgroup WK.toAffine.Point := (nsmulAddMonoidHom n).range
    have hfin_compl : (Hran : Set WK.toAffine.Point)ᶜ.Finite := by
      refine (finite_points_over_finset WK Bad_t).subset ?_
      intro pt hpt
      rw [Set.mem_compl_iff] at hpt
      cases pt with
      | zero => exact Or.inl rfl
      | some t yt ht =>
        right
        refine ⟨t, yt, ht, rfl, ?_⟩
        by_contra htBad
        have ht0 : t ≠ 0 := fun h => htBad (Finset.mem_union_right _ (by simp [h]))
        have htlc : t ≠ P.leadingCoeff / Q.leadingCoeff :=
          fun h => htBad (Finset.mem_union_right _ (by simp [h]))
        let Ht : K[X] := P - C t * Q
        have hHt_deg : Ht.degree ≠ 0 := by
          have hnd : 1 ≤ Ht.natDegree := by
            rcases lt_trichotomy P.natDegree Q.natDegree with hlt | heq | hgt
            · have hQt : (C t * Q).natDegree = Q.natDegree := by
                rw [natDegree_C_mul ht0]
              have hdeg : Ht.natDegree = Q.natDegree := by
                dsimp [Ht]
                rw [natDegree_sub_eq_right_of_natDegree_lt (by omega), hQt]
              omega
            · have hP1 : 1 ≤ P.natDegree := by omega
              have hcoeff : Ht.coeff P.natDegree ≠ 0 := by
                dsimp [Ht]
                rw [coeff_sub, coeff_C_mul, ← leadingCoeff, heq, ← leadingCoeff]
                intro hsub0
                apply htlc
                have hQl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
                exact (eq_div_iff hQl).mpr (sub_eq_zero.mp hsub0).symm
              have hle : P.natDegree ≤ Ht.natDegree := le_natDegree_of_ne_zero hcoeff
              omega
            · have hQt : (C t * Q).natDegree = Q.natDegree := natDegree_C_mul ht0
              have hdeg : Ht.natDegree = P.natDegree := by
                dsimp [Ht]
                rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]
              omega
          rw [Polynomial.degree_eq_natDegree (ne_zero_of_natDegree_gt (n := 0) (by omega))]
          exact_mod_cast (by omega : Ht.natDegree ≠ 0)
        obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root Ht hHt_deg
        rw [Polynomial.IsRoot] at hx₀
        have hPQ_x₀ : P.eval x₀ = t * Q.eval x₀ := by
          dsimp [Ht] at hx₀
          simp only [eval_sub, eval_mul, eval_C] at hx₀
          exact sub_eq_zero.mp hx₀
        have hQx₀_ne : Q.eval x₀ ≠ 0 := by
          intro hQ0
          have hP0 : P.eval x₀ = 0 := by rw [hPQ_x₀, hQ0, mul_zero]
          obtain ⟨a, b, hab⟩ := hcop
          have h1 := congrArg (Polynomial.eval x₀) hab
          simp only [eval_add, eval_mul, eval_one, hP0, hQ0, mul_zero, add_zero] at h1
          exact zero_ne_one h1
        have hx₀_not_Bad : x₀ ∉ Bad := by
          intro hxB
          apply htBad
          apply Finset.mem_union_left
          rw [Finset.mem_image]
          refine ⟨x₀, hxB, ?_⟩
          rw [hPQ_x₀, mul_div_cancel_right₀ _ hQx₀_ne]
        obtain ⟨y₀, hy₀⟩ := exists_y_of_algClosed WK x₀
        obtain ⟨_, _, hns, hspec⟩ := hBad x₀ y₀ hy₀ hx₀_not_Bad
        have hx_eval : coordEval WK x₀ y₀ (Affine.equation_iff_nonsingular.mpr hy₀)
            (Affine.CoordinateRing.mk WK.toAffine (C P)) /
            coordEval WK x₀ y₀ (Affine.equation_iff_nonsingular.mpr hy₀)
            (Affine.CoordinateRing.mk WK.toAffine (C Q)) = t := by
          rw [coordEval_C, coordEval_C, hPQ_x₀, mul_div_cancel_right₀ _ hQx₀_ne]
        have hpair := (Affine.Point.X_eq_iff (h₁ := hns) (h₂ := ht)).mp hx_eval
        rw [← hspec] at hpair
        apply hpt
        rcases hpair with hEq | hNeg
        · exact ⟨Affine.Point.some x₀ y₀ hy₀, hEq⟩
        · refine ⟨-Affine.Point.some x₀ y₀ hy₀, ?_⟩
          rw [map_neg]
          change -(n • Affine.Point.some x₀ y₀ hy₀) = Affine.Point.some t yt ht
          rw [hNeg, neg_neg]
    have htop : Hran = ⊤ := addSubgroup_eq_top_of_finite_compl Hran hfin_compl
    intro P
    have hmem : P ∈ Hran := by rw [htop]; trivial
    exact hmem

end OMA.P_SerreUniformity_R1_H1_R1_H2

open scoped Classical in
theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_R1_H1_R1.H2 := by
  intro E _
  let C : WeierstrassCurve.VariableChange ℚ := E.toShortNF
  have hCu : C.u = 1 := OMA.P_SerreUniformity_R1_H1_R1_H2.toShortNF_u_eq_one E
  let W : WeierstrassCurve ℚ := C • E
  have : W.IsShortNF := E.toShortNF_spec
  have : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic :=
    OMA.P_SerreUniformity_R1_H1_R1_H2.baseChange_isElliptic E
  have hC_eq : C = WeierstrassCurve.VariableChange.mk 1 C.r C.s C.t := by
    cases hC : C with
    | mk u r s t =>
      rw [hC] at hCu
      simp only [WeierstrassCurve.VariableChange.mk.injEq, and_true]
      exact hCu
  have hdiv_W : Nonempty (DivisibleBy (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point ℤ) :=
    OMA.P_SerreUniformity_R1_H1_R1_H2.divisibleBy_int_of_nat_surj
      (OMA.P_SerreUniformity_R1_H1_R1_H2.nsmul_surj_short W)
  have hW_bc : W.baseChange (AlgebraicClosure ℚ) =
      WeierstrassCurve.VariableChange.mk 1
        (algebraMap ℚ (AlgebraicClosure ℚ) C.r)
        (algebraMap ℚ (AlgebraicClosure ℚ) C.s)
        (algebraMap ℚ (AlgebraicClosure ℚ) C.t) • (E.baseChange (AlgebraicClosure ℚ)) := by
    dsimp [W]
    rw [hC_eq, OMA.P_SerreUniformity_R1_H1_R1_H2.baseChange_unitShift]
  let e := OMA.P_SerreUniformity_R1_H1_R1_H2.unitShiftAddEquiv
    (E.baseChange (AlgebraicClosure ℚ))
    (algebraMap ℚ (AlgebraicClosure ℚ) C.r)
    (algebraMap ℚ (AlgebraicClosure ℚ) C.s)
    (algebraMap ℚ (AlgebraicClosure ℚ) C.t)
  rw [hW_bc] at hdiv_W
  exact OMA.P_SerreUniformity_R1_H1_R1_H2.divisibleBy_of_addEquiv e hdiv_W
