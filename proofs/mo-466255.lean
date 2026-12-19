import OMAStatements.S_mo_466255

-- Problem: Constructing a cyclic extension L with given local behavior of a global field K such that L is normal over a subfield F of K
-- Upstream: formal-conjectures statements/mo-466255.lean:0 (declaration OMA.S_mo_466255.main)
-- Credit: @para1lel

open scoped TensorProduct Polynomial Topology
open Polynomial OMA.S_mo_466255

namespace MO466255Disproof

noncomputable section

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def expZ (k : ℤ) : WithZero (Multiplicative ℤ) := WithZero.coe (Multiplicative.ofAdd k)

lemma expZ_zero : expZ 0 = 1 := rfl

lemma expZ_add (a b : ℤ) : expZ (a + b) = expZ a * expZ b := by
  change WithZero.coe (Multiplicative.ofAdd (a + b)) =
    WithZero.coe (Multiplicative.ofAdd a) * WithZero.coe (Multiplicative.ofAdd b)
  rw [← WithZero.coe_mul, ← ofAdd_add]

lemma expZ_le_iff (a b : ℤ) : expZ a ≤ expZ b ↔ a ≤ b := by
  change (WithZero.coe (Multiplicative.ofAdd a) : WithZero (Multiplicative ℤ)) ≤
    WithZero.coe (Multiplicative.ofAdd b) ↔ a ≤ b
  rw [WithZero.coe_le_coe]
  rfl

lemma expZ_lt_iff (a b : ℤ) : expZ a < expZ b ↔ a < b := by
  change (WithZero.coe (Multiplicative.ofAdd a) : WithZero (Multiplicative ℤ)) <
    WithZero.coe (Multiplicative.ofAdd b) ↔ a < b
  rw [WithZero.coe_lt_coe]
  rfl

lemma expZ_inj {a b : ℤ} : expZ a = expZ b ↔ a = b := by
  simp [expZ]

lemma expZ_pow (a : ℤ) (n : ℕ) : expZ a ^ n = expZ (n * a) := by
  induction n with
  | zero => simp [expZ_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← expZ_add]
    congr 1; push_cast; ring

lemma expZ_zpow (a : ℤ) (k : ℤ) : expZ a ^ k = expZ (k * a) := by
  dsimp [expZ]
  rw [← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 2

lemma expZ_ne_zero (a : ℤ) : expZ a ≠ 0 := WithZero.coe_ne_zero

lemma expZ_pos (a : ℤ) : (0 : WithZero (Multiplicative ℤ)) < expZ a := WithZero.zero_lt_coe _

lemma eq_expZ_of_ne_zero {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    ∃ k : ℤ, x = expZ k := by
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hx
  exact ⟨Multiplicative.toAdd g, hg.symm⟩

/- ============================================================================
   Section 1: The totally imaginary number field Q(i) and its (2+i)-adic valuation
   ============================================================================ -/

structure QGauss where
  re : ℚ
  im : ℚ
  deriving DecidableEq

namespace QGauss

lemma ext {x y : QGauss} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

instance : Zero QGauss := ⟨⟨0, 0⟩⟩
instance : One QGauss := ⟨⟨1, 0⟩⟩
instance : Add QGauss := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg QGauss := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub QGauss := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul QGauss := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

lemma zero_re : (0 : QGauss).re = 0 := rfl
lemma zero_im : (0 : QGauss).im = 0 := rfl
lemma one_re : (1 : QGauss).re = 1 := rfl
lemma one_im : (1 : QGauss).im = 0 := rfl
lemma add_re (x y : QGauss) : (x + y).re = x.re + y.re := rfl
lemma add_im (x y : QGauss) : (x + y).im = x.im + y.im := rfl
lemma neg_re (x : QGauss) : (-x).re = -x.re := rfl
lemma neg_im (x : QGauss) : (-x).im = -x.im := rfl
lemma sub_re (x y : QGauss) : (x - y).re = x.re - y.re := rfl
lemma sub_im (x y : QGauss) : (x - y).im = x.im - y.im := rfl
lemma mul_re (x y : QGauss) : (x * y).re = x.re * y.re - x.im * y.im := rfl
lemma mul_im (x y : QGauss) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing QGauss where
  add_assoc a b c := by apply QGauss.ext <;> simp [add_re, add_im, add_assoc]
  zero_add a := by apply QGauss.ext <;> simp [add_re, add_im, zero_re, zero_im]
  add_zero a := by apply QGauss.ext <;> simp [add_re, add_im, zero_re, zero_im]
  add_comm a b := by apply QGauss.ext <;> simp [add_re, add_im, add_comm]
  neg_add_cancel a := by apply QGauss.ext <;> simp [add_re, add_im, neg_re, neg_im, zero_re, zero_im]
  sub_eq_add_neg a b := by apply QGauss.ext <;> simp [sub_re, sub_im, add_re, add_im, neg_re, neg_im, sub_eq_add_neg]
  mul_assoc a b c := by apply QGauss.ext <;> simp [mul_re, mul_im] <;> ring
  one_mul a := by apply QGauss.ext <;> simp [mul_re, mul_im, one_re, one_im]
  mul_one a := by apply QGauss.ext <;> simp [mul_re, mul_im, one_re, one_im]
  left_distrib a b c := by apply QGauss.ext <;> simp [mul_re, mul_im, add_re, add_im] <;> ring
  right_distrib a b c := by apply QGauss.ext <;> simp [mul_re, mul_im, add_re, add_im] <;> ring
  mul_comm a b := by apply QGauss.ext <;> simp [mul_re, mul_im] <;> ring
  zero_mul a := by apply QGauss.ext <;> simp [mul_re, mul_im, zero_re, zero_im]
  mul_zero a := by apply QGauss.ext <;> simp [mul_re, mul_im, zero_re, zero_im]
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨(n : ℚ), 0⟩
  natCast_zero := by apply QGauss.ext <;> simp [zero_re, zero_im]
  natCast_succ n := by apply QGauss.ext <;> simp [add_re, add_im, one_re, one_im]
  intCast z := ⟨(z : ℚ), 0⟩
  intCast_ofNat n := by apply QGauss.ext <;> rfl
  intCast_negSucc n := by
    apply QGauss.ext
    · change (Int.negSucc n : ℚ) = -(((n + 1 : ℕ) : ℚ)); push_cast; ring
    · change (0 : ℚ) = -(0 : ℚ); simp

lemma norm_eq_zero_iff (x : QGauss) : x.re * x.re + x.im * x.im = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : 0 ≤ x.re * x.re := mul_self_nonneg x.re
    have h2 : 0 ≤ x.im * x.im := mul_self_nonneg x.im
    have hr : x.re * x.re = 0 := by linarith
    have hi : x.im * x.im = 0 := by linarith
    apply QGauss.ext
    · exact mul_self_eq_zero.mp hr
    · exact mul_self_eq_zero.mp hi
  · rintro rfl
    simp [zero_re, zero_im]

noncomputable instance : Field QGauss where
  inv x := ⟨x.re / (x.re * x.re + x.im * x.im), -x.im / (x.re * x.re + x.im * x.im)⟩
  exists_pair_ne := ⟨0, 1, fun h => by have := congrArg QGauss.re h; norm_num [zero_re, one_re] at this⟩
  mul_inv_cancel x hx := by
    have hne : x.re * x.re + x.im * x.im ≠ 0 := mt (norm_eq_zero_iff x).mp hx
    apply QGauss.ext
    · change x.re * (x.re / (x.re * x.re + x.im * x.im)) -
        x.im * (-x.im / (x.re * x.re + x.im * x.im)) = 1
      have hne' : x.re ^ 2 + x.im ^ 2 ≠ 0 := by simpa [sq] using hne
      field_simp [hne']
      ring
    · change x.re * (-x.im / (x.re * x.re + x.im * x.im)) +
        x.im * (x.re / (x.re * x.re + x.im * x.im)) = 0
      field_simp [hne]
      ring
  inv_zero := by
    apply QGauss.ext <;> simp [zero_re, zero_im]
  nnqsmul := _
  qsmul := _

instance : CharZero QGauss where
  cast_injective m n h := by
    have := congrArg QGauss.re h
    exact Nat.cast_injective this

def ratMap : ℚ →+* QGauss where
  toFun q := ⟨q, 0⟩
  map_one' := rfl
  map_mul' a b := by apply QGauss.ext <;> simp [mul_re, mul_im]
  map_zero' := rfl
  map_add' a b := by apply QGauss.ext <;> simp [add_re, add_im]

lemma ratMap_eq_algebraMap (q : ℚ) : algebraMap ℚ QGauss q = ⟨q, 0⟩ := by
  have h : algebraMap ℚ QGauss = ratMap := RingHom.ext_rat _ _
  rw [h]; rfl

lemma smul_def_rat (q : ℚ) (x : QGauss) : q • x = ⟨q * x.re, q * x.im⟩ := by
  rw [Algebra.smul_def, ratMap_eq_algebraMap]
  apply QGauss.ext <;> simp [mul_re, mul_im]

noncomputable def ratLinearEquiv : QGauss ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x i := if i = 0 then x.re else x.im
  invFun f := ⟨f 0, f 1⟩
  left_inv x := by apply QGauss.ext <;> simp
  right_inv f := by
    funext i
    fin_cases i <;> simp
  map_add' x y := by
    funext i
    fin_cases i <;> simp [add_re, add_im]
  map_smul' q x := by
    funext i
    fin_cases i <;> simp [smul_def_rat]

instance : FiniteDimensional ℚ QGauss :=
  Module.Finite.of_basis (Module.Basis.ofEquivFun ratLinearEquiv)

instance : NumberField QGauss where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

def I : QGauss := ⟨0, 1⟩

lemma I_sq : I * I = -1 := by
  apply QGauss.ext <;> simp [I, mul_re, mul_im, neg_re, neg_im, one_re, one_im]

lemma isEmpty_real_hom : IsEmpty (QGauss →+* ℝ) := by
  refine ⟨fun φ => ?_⟩
  have h1 : φ I * φ I = -1 := by
    rw [← map_mul, I_sq, map_neg, map_one]
  have h2 : 0 ≤ φ I * φ I := mul_self_nonneg (φ I)
  linarith

/- Gaussian integer ring embedding and (2+i)-adic valuation on QGauss -/

def qG : GaussianInt := ⟨2, 1⟩

def rho5Z : GaussianInt →+* ZMod 5 where
  toFun z := (z.re : ZMod 5) - 2 * (z.im : ZMod 5)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    change ((x.re + y.re : ℤ) : ZMod 5) - 2 * ((x.im + y.im : ℤ) : ZMod 5) = _
    push_cast
    ring
  map_mul' x y := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    have h5 : (5 : ZMod 5) = 0 := by decide
    linear_combination -(x.im : ZMod 5) * (y.im : ZMod 5) * h5

lemma rho5Z_qG : rho5Z qG = 0 := by
  change ((2 : ℤ) : ZMod 5) - 2 * ((1 : ℤ) : ZMod 5) = 0
  ring

lemma qG_mul_eq (w : GaussianInt) :
    (qG * w).re = 2 * w.re - w.im ∧ (qG * w).im = 2 * w.im + w.re := by
  constructor <;> (simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, qG]; ring)

def divQG (z : GaussianInt) : GaussianInt :=
  ⟨(2 * z.re + z.im) / 5, (2 * z.im - z.re) / 5⟩

lemma qG_mul_divQG {z : GaussianInt} (hz : rho5Z z = 0) : qG * divQG z = z := by
  have h0 : ((z.re - 2 * z.im : ℤ) : ZMod 5) = 0 := by
    simpa [rho5Z] using hz
  have hdvd0 : (5 : ℤ) ∣ (z.re - 2 * z.im) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0
  rcases hdvd0 with ⟨k, hk⟩
  have h1 : 2 * z.re + z.im = 5 * (2 * k + z.im) := by omega
  have h2 : 2 * z.im - z.re = 5 * (-k) := by omega
  have hq1 : (2 * z.re + z.im) / 5 = 2 * k + z.im := by omega
  have hq2 : (2 * z.im - z.re) / 5 = -k := by omega
  ext
  · rw [(qG_mul_eq _).1]
    change 2 * ((2 * z.re + z.im) / 5) - (2 * z.im - z.re) / 5 = z.re
    rw [hq1, hq2]
    omega
  · rw [(qG_mul_eq _).2]
    change 2 * ((2 * z.im - z.re) / 5) + (2 * z.re + z.im) / 5 = z.im
    rw [hq1, hq2]
    omega

lemma qG_dvd_iff (z : GaussianInt) : qG ∣ z ↔ rho5Z z = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [map_mul, rho5Z_qG, zero_mul]
  · intro hz
    exact ⟨divQG z, (qG_mul_divQG hz).symm⟩

lemma gnorm_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < z.re * z.re + z.im * z.im := by
  have h1 : 0 ≤ z.re * z.re := mul_self_nonneg z.re
  have h2 : 0 ≤ z.im * z.im := mul_self_nonneg z.im
  by_contra h
  have h0 : z.re * z.re + z.im * z.im = 0 := by omega
  have hr : z.re = 0 := mul_self_eq_zero.mp (by nlinarith)
  have hi : z.im = 0 := mul_self_eq_zero.mp (by nlinarith)
  apply hz
  ext <;> assumption

lemma gnorm_qG_mul (w : GaussianInt) :
    (qG * w).re * (qG * w).re + (qG * w).im * (qG * w).im =
      5 * (w.re * w.re + w.im * w.im) := by
  rw [(qG_mul_eq w).1, (qG_mul_eq w).2]
  ring

def gnormNat (z : GaussianInt) : ℕ := (z.re * z.re + z.im * z.im).natAbs

lemma gnormNat_divQG_lt {z : GaussianInt} (hz0 : z ≠ 0) (hz5 : rho5Z z = 0) :
    gnormNat (divQG z) < gnormNat z := by
  have hmul := gnorm_qG_mul (divQG z)
  rw [qG_mul_divQG hz5] at hmul
  have hpos := gnorm_pos hz0
  have hwpos : 0 < (divQG z).re * (divQG z).re + (divQG z).im * (divQG z).im := by omega
  dsimp [gnormNat]
  omega

def ordQ (z : GaussianInt) : ℕ :=
  if h : z ≠ 0 ∧ rho5Z z = 0 then
    1 + ordQ (divQG z)
  else 0
termination_by gnormNat z
decreasing_by exact gnormNat_divQG_lt h.1 h.2

lemma ordQ_eq_zero_of_rho5_ne {z : GaussianInt} (hz : rho5Z z ≠ 0) : ordQ z = 0 := by
  rw [ordQ, dif_neg]
  intro h
  exact hz h.2

lemma ordQ_qG_mul {w : GaussianInt} (hw : w ≠ 0) : ordQ (qG * w) = 1 + ordQ w := by
  have hne : qG * w ≠ 0 := by
    intro h
    have hm := gnorm_qG_mul w
    rw [h] at hm
    have hpos := gnorm_pos hw
    change 0 * 0 + 0 * 0 = _ at hm
    omega
  have h5 : rho5Z (qG * w) = 0 := by rw [map_mul, rho5Z_qG, zero_mul]
  have hdiv : divQG (qG * w) = w := by
    have h1 := qG_mul_divQG h5
    have hqne : qG ≠ 0 := by intro h; have := congrArg Zsqrtd.re h; norm_num [qG] at this
    exact mul_left_cancel₀ hqne h1
  conv_lhs => rw [ordQ]
  rw [dif_pos ⟨hne, h5⟩, hdiv]

lemma qG_pow_dvd_and_unit : ∀ (n : ℕ) (z : GaussianInt), z ≠ 0 → ordQ z = n →
    ∃ u : GaussianInt, rho5Z u ≠ 0 ∧ z = qG ^ n * u := by
  intro n
  induction n with
  | zero =>
    intro z hz h0
    have hne : rho5Z z ≠ 0 := by
      intro h5
      rw [ordQ, dif_pos ⟨hz, h5⟩] at h0
      omega
    exact ⟨z, hne, by simp⟩
  | succ k ih =>
    intro z hz hsk
    have h5 : rho5Z z = 0 := by
      by_contra hne
      rw [ordQ_eq_zero_of_rho5_ne hne] at hsk
      omega
    have hw_eq : qG * divQG z = z := qG_mul_divQG h5
    have hw0 : divQG z ≠ 0 := by
      intro h
      rw [h, mul_zero] at hw_eq
      exact hz hw_eq.symm
    have hordw : ordQ (divQG z) = k := by
      rw [← hw_eq, ordQ_qG_mul hw0] at hsk
      omega
    obtain ⟨u, hu, hzu⟩ := ih (divQG z) hw0 hordw
    refine ⟨u, hu, ?_⟩
    rw [← hw_eq, hzu, pow_succ', mul_assoc]

lemma ordQ_qG_pow_mul {u : GaussianInt} (hu : u ≠ 0) (k : ℕ) :
    ordQ (qG ^ k * u) = k + ordQ u := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hne : qG ^ m * u ≠ 0 := by
      intro h
      have hqne : qG ≠ 0 := by intro hq; have := congrArg Zsqrtd.re hq; norm_num [qG] at this
      exact mul_ne_zero (pow_ne_zero m hqne) hu h
    rw [pow_succ', mul_assoc, ordQ_qG_mul hne, ih]
    omega

lemma ordQ_mul {z₁ z₂ : GaussianInt} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) :
    ordQ (z₁ * z₂) = ordQ z₁ + ordQ z₂ := by
  obtain ⟨u₁, hu₁, hz₁⟩ := qG_pow_dvd_and_unit (ordQ z₁) z₁ h₁ rfl
  obtain ⟨u₂, hu₂, hz₂⟩ := qG_pow_dvd_and_unit (ordQ z₂) z₂ h₂ rfl
  have hu₁0 : u₁ ≠ 0 := fun h => hu₁ (by rw [h, map_zero])
  have hu₂0 : u₂ ≠ 0 := fun h => hu₂ (by rw [h, map_zero])
  have hu12 : rho5Z (u₁ * u₂) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hu₁ hu₂
  have hu120 : u₁ * u₂ ≠ 0 := mul_ne_zero hu₁0 hu₂0
  have heq2 : z₁ * z₂ = qG ^ (ordQ z₁ + ordQ z₂) * (u₁ * u₂) := by
    conv_lhs => rw [hz₁, hz₂]
    rw [pow_add]
    ring
  rw [heq2, ordQ_qG_pow_mul hu120, ordQ_eq_zero_of_rho5_ne hu12, add_zero]

lemma ordQ_add_ge {z₁ z₂ : GaussianInt} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) (h12 : z₁ + z₂ ≠ 0) :
    min (ordQ z₁) (ordQ z₂) ≤ ordQ (z₁ + z₂) := by
  obtain ⟨u₁, hu₁, hz₁⟩ := qG_pow_dvd_and_unit (ordQ z₁) z₁ h₁ rfl
  obtain ⟨u₂, hu₂, hz₂⟩ := qG_pow_dvd_and_unit (ordQ z₂) z₂ h₂ rfl
  set m := min (ordQ z₁) (ordQ z₂)
  have hm1 : m ≤ ordQ z₁ := min_le_left _ _
  have hm2 : m ≤ ordQ z₂ := min_le_right _ _
  have hsum : z₁ + z₂ = qG ^ m * (qG ^ (ordQ z₁ - m) * u₁ + qG ^ (ordQ z₂ - m) * u₂) := by
    conv_lhs => rw [hz₁, hz₂]
    rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm1,
      ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm2]
  have hw0 : qG ^ (ordQ z₁ - m) * u₁ + qG ^ (ordQ z₂ - m) * u₂ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsum
    exact h12 hsum
  rw [hsum, ordQ_qG_pow_mul hw0]
  omega

def embedZ : GaussianInt →+* QGauss where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_one' := by apply QGauss.ext <;> simp [one_re, one_im]
  map_zero' := by apply QGauss.ext <;> simp [zero_re, zero_im]
  map_add' x y := by apply QGauss.ext <;> simp [add_re, add_im]
  map_mul' x y := by
    apply QGauss.ext
    · simp only [Zsqrtd.re_mul, mul_re]; push_cast; ring
    · simp only [Zsqrtd.im_mul, mul_im]; push_cast; ring

lemma embedZ_injective : Function.Injective embedZ := by
  intro x y h
  have h1 : (x.re : ℚ) = (y.re : ℚ) := congrArg QGauss.re h
  have h2 : (x.im : ℚ) = (y.im : ℚ) := congrArg QGauss.im h
  ext
  · exact Int.cast_injective h1
  · exact Int.cast_injective h2

def numZ (x : QGauss) : GaussianInt :=
  ⟨x.re.num * (x.im.den : ℤ), x.im.num * (x.re.den : ℤ)⟩

def denZ (x : QGauss) : GaussianInt :=
  ⟨((x.re.den * x.im.den : ℕ) : ℤ), 0⟩

lemma denZ_ne_zero (x : QGauss) : denZ x ≠ 0 := by
  intro h
  have hr : ((x.re.den * x.im.den : ℕ) : ℤ) = 0 := congrArg Zsqrtd.re h
  have hpos : 0 < x.re.den * x.im.den := Nat.mul_pos x.re.pos x.im.pos
  omega

lemma embedZ_div_eq (x : QGauss) : embedZ (numZ x) / embedZ (denZ x) = x := by
  have hd_ne : embedZ (denZ x) ≠ 0 := by
    intro h
    exact denZ_ne_zero x (embedZ_injective (by simpa using h))
  rw [div_eq_iff hd_ne]
  have hre : (x.re.num : ℚ) = x.re * (x.re.den : ℚ) := (Rat.mul_den_eq_num x.re).symm
  have him : (x.im.num : ℚ) = x.im * (x.im.den : ℚ) := (Rat.mul_den_eq_num x.im).symm
  apply QGauss.ext
  · change ((x.re.num * (x.im.den : ℤ) : ℤ) : ℚ) =
      x.re * ((x.re.den * x.im.den : ℕ) : ℚ) - x.im * 0
    push_cast
    rw [hre]
    ring
  · change ((x.im.num * (x.re.den : ℤ) : ℤ) : ℚ) =
      x.re * 0 + x.im * ((x.re.den * x.im.den : ℕ) : ℚ)
    push_cast
    rw [him]
    ring

lemma numZ_ne_zero {x : QGauss} (hx : x ≠ 0) : numZ x ≠ 0 := by
  intro h
  have heq := embedZ_div_eq x
  rw [h, map_zero, zero_div] at heq
  exact hx heq.symm

def vq0Fun (x : QGauss) : WithZero (Multiplicative ℤ) :=
  if x = 0 then 0
  else expZ ((ordQ (denZ x) : ℤ) - (ordQ (numZ x) : ℤ))

lemma vq0Fun_eq_of_frac {x : QGauss} (hx : x ≠ 0) {z d : GaussianInt}
    (hd : d ≠ 0) (hxd : embedZ z / embedZ d = x) :
    vq0Fun x = expZ ((ordQ d : ℤ) - (ordQ z : ℤ)) := by
  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0, map_zero, zero_div] at hxd
    exact hx hxd.symm
  have h1 : embedZ (numZ x) * embedZ d = embedZ z * embedZ (denZ x) := by
    have hd1 : embedZ d ≠ 0 := fun h => hd (embedZ_injective (by simpa using h))
    have hd2 : embedZ (denZ x) ≠ 0 := fun h => denZ_ne_zero x (embedZ_injective (by simpa using h))
    have hdiv : embedZ (numZ x) / embedZ (denZ x) = embedZ z / embedZ d := by
      rw [embedZ_div_eq, hxd]
    field_simp [hd1, hd2] at hdiv
    rw [hdiv, mul_comm]
  have heqZ : numZ x * d = z * denZ x := embedZ_injective (by simpa [map_mul] using h1)
  have hord := congrArg ordQ heqZ
  rw [ordQ_mul (numZ_ne_zero hx) hd, ordQ_mul hz (denZ_ne_zero x)] at hord
  dsimp [vq0Fun]
  rw [if_neg hx]
  exact expZ_inj.mpr (by omega)

def vq0 : DiscreteValuation QGauss where
  toFun := vq0Fun
  map_zero' := by simp [vq0Fun]
  map_one' := by
    have h1 : (1 : QGauss) ≠ 0 := one_ne_zero
    rw [vq0Fun_eq_of_frac h1 (z := 1) (d := 1) one_ne_zero (by simp), sub_self, expZ_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · subst hx; simp [vq0Fun]
    by_cases hy : y = 0
    · subst hy; simp [vq0Fun]
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    have hfrac : embedZ (numZ x * numZ y) / embedZ (denZ x * denZ y) = x * y := by
      rw [map_mul, map_mul, mul_div_mul_comm, embedZ_div_eq, embedZ_div_eq]
    rw [vq0Fun_eq_of_frac hxy (mul_ne_zero (denZ_ne_zero x) (denZ_ne_zero y)) hfrac]
    rw [ordQ_mul (denZ_ne_zero x) (denZ_ne_zero y), ordQ_mul (numZ_ne_zero hx) (numZ_ne_zero hy)]
    dsimp [vq0Fun]
    rw [if_neg hx, if_neg hy, ← expZ_add]
    exact expZ_inj.mpr (by ring)
  map_add_le_max' x y := by
    by_cases hx : x = 0
    · subst hx; simp [vq0Fun]
    by_cases hy : y = 0
    · subst hy; simp [vq0Fun]
    by_cases hxy : x + y = 0
    · rw [hxy]; simp [vq0Fun]
    have hd_ne : denZ x * denZ y ≠ 0 := mul_ne_zero (denZ_ne_zero x) (denZ_ne_zero y)
    have hfrac : embedZ (numZ x * denZ y + numZ y * denZ x) / embedZ (denZ x * denZ y) = x + y := by
      have hd1 : embedZ (denZ x) ≠ 0 := fun h => denZ_ne_zero x (embedZ_injective (by simpa using h))
      have hd2 : embedZ (denZ y) ≠ 0 := fun h => denZ_ne_zero y (embedZ_injective (by simpa using h))
      rw [map_add, map_mul, map_mul, map_mul]
      conv_rhs => rw [← embedZ_div_eq x, ← embedZ_div_eq y]
      field_simp [hd1, hd2]
    have hnum_ne : numZ x * denZ y + numZ y * denZ x ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_div] at hfrac
      exact hxy hfrac.symm
    rw [vq0Fun_eq_of_frac hxy hd_ne hfrac]
    have hge := ordQ_add_ge (mul_ne_zero (numZ_ne_zero hx) (denZ_ne_zero y))
      (mul_ne_zero (numZ_ne_zero hy) (denZ_ne_zero x)) hnum_ne
    rw [ordQ_mul (numZ_ne_zero hx) (denZ_ne_zero y),
        ordQ_mul (numZ_ne_zero hy) (denZ_ne_zero x)] at hge
    rw [ordQ_mul (denZ_ne_zero x) (denZ_ne_zero y)]
    dsimp [vq0Fun]
    rw [if_neg hx, if_neg hy]
    refine le_max_iff.mpr ?_
    rcases le_total (ordQ (numZ x) + ordQ (denZ y)) (ordQ (numZ y) + ordQ (denZ x)) with hle | hle
    · left
      exact (expZ_le_iff _ _).mpr (by omega)
    · right
      exact (expZ_le_iff _ _).mpr (by omega)

def piQ : QGauss := embedZ qG

lemma vq0_embedZ {z : GaussianInt} (hz : z ≠ 0) :
    vq0 (embedZ z) = expZ (-(ordQ z : ℤ)) := by
  have hne : embedZ z ≠ 0 := fun h => hz (embedZ_injective (by simpa using h))
  have h1 : ordQ 1 = 0 := ordQ_eq_zero_of_rho5_ne (by decide : rho5Z 1 ≠ 0)
  have h := vq0Fun_eq_of_frac hne (z := z) (d := 1) one_ne_zero (by simp)
  rw [h1] at h
  change vq0Fun (embedZ z) = expZ (-(ordQ z : ℤ))
  rw [h]
  exact expZ_inj.mpr (by omega)

lemma vq0_piQ : vq0 piQ = expZ (-1) := by
  have hqne : qG ≠ 0 := by intro h; have := congrArg Zsqrtd.re h; norm_num [qG] at this
  have h1 : ordQ 1 = 0 := ordQ_eq_zero_of_rho5_ne (by decide : rho5Z 1 ≠ 0)
  have hord : ordQ qG = 1 := by
    have := ordQ_qG_mul (w := 1) one_ne_zero
    rw [mul_one, h1] at this
    exact this
  rw [piQ, vq0_embedZ hqne, hord]
  rfl

lemma intCast_re (n : ℤ) : (n : QGauss).re = (n : ℚ) := by
  cases n with
  | ofNat m => rfl
  | negSucc m => change (Int.negSucc m : ℚ) = _; rfl

lemma intCast_im (n : ℤ) : (n : QGauss).im = 0 := by
  cases n with
  | ofNat m => rfl
  | negSucc m => rfl

lemma vq0_intCast_le_one (n : ℤ) : vq0 (n : QGauss) ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  have heq : (n : QGauss) = embedZ ⟨n, 0⟩ := by
    apply QGauss.ext
    · rw [intCast_re]; rfl
    · rw [intCast_im]; rfl
  have hne : (⟨n, 0⟩ : GaussianInt) ≠ 0 := by
    intro h; exact hn (congrArg Zsqrtd.re h)
  rw [heq, vq0_embedZ hne, ← expZ_zero]
  exact (expZ_le_iff _ _).mpr (by omega)

lemma exists_coprime_frac_of_vq0_le_one {x : QGauss} (hx : vq0 x ≤ 1) :
    ∃ (z d : GaussianInt), rho5Z d ≠ 0 ∧ embedZ z / embedZ d = x := by
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨0, 1, by decide, by simp⟩
  have hle : (ordQ (denZ x) : ℤ) ≤ (ordQ (numZ x) : ℤ) := by
    have h1 : vq0Fun x ≤ expZ 0 := hx
    dsimp [vq0Fun] at h1
    rw [if_neg hx0] at h1
    have := (expZ_le_iff _ _).mp h1
    omega
  obtain ⟨u, hu, hz_eq⟩ := qG_pow_dvd_and_unit (ordQ (numZ x)) (numZ x) (numZ_ne_zero hx0) rfl
  obtain ⟨v, hv, hd_eq⟩ := qG_pow_dvd_and_unit (ordQ (denZ x)) (denZ x) (denZ_ne_zero x) rfl
  refine ⟨qG ^ (ordQ (numZ x) - ordQ (denZ x)) * u, v, hv, ?_⟩
  have hqne : embedZ qG ≠ 0 := by
    intro h
    have := embedZ_injective (by simpa using h : embedZ qG = embedZ 0)
    have := congrArg Zsqrtd.re this
    norm_num [qG] at this
  have hpowne : embedZ (qG ^ ordQ (denZ x)) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ hqne
  have hsplit : qG ^ ordQ (numZ x) * u =
      qG ^ ordQ (denZ x) * (qG ^ (ordQ (numZ x) - ordQ (denZ x)) * u) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
  calc embedZ (qG ^ (ordQ (numZ x) - ordQ (denZ x)) * u) / embedZ v
      = (embedZ (qG ^ ordQ (denZ x)) * embedZ (qG ^ (ordQ (numZ x) - ordQ (denZ x)) * u)) /
          (embedZ (qG ^ ordQ (denZ x)) * embedZ v) := (mul_div_mul_left _ _ hpowne).symm
    _ = embedZ (qG ^ ordQ (numZ x) * u) / embedZ (qG ^ ordQ (denZ x) * v) := by
          rw [← map_mul, ← map_mul, ← hsplit]
    _ = embedZ (numZ x) / embedZ (denZ x) := by rw [← hz_eq, ← hd_eq]
    _ = x := embedZ_div_eq x

noncomputable def res5QFun (x : QGauss) (hx : vq0 x ≤ 1) : ZMod 5 :=
  let p := Classical.choose (exists_coprime_frac_of_vq0_le_one hx)
  let h1 := Classical.choose_spec (exists_coprime_frac_of_vq0_le_one hx)
  let d := Classical.choose h1
  rho5Z p * (rho5Z d)⁻¹

lemma res5QFun_eq {x : QGauss} (hx : vq0 x ≤ 1) {z d : GaussianInt}
    (hd : rho5Z d ≠ 0) (hxd : embedZ z / embedZ d = x) :
    res5QFun x hx = rho5Z z * (rho5Z d)⁻¹ := by
  dsimp [res5QFun]
  set p := Classical.choose (exists_coprime_frac_of_vq0_le_one hx)
  set h1 := Classical.choose_spec (exists_coprime_frac_of_vq0_le_one hx)
  set d₀ := Classical.choose h1
  have hd₀ : rho5Z d₀ ≠ 0 := (Classical.choose_spec h1).1
  have hxd₀ : embedZ p / embedZ d₀ = x := (Classical.choose_spec h1).2
  have hd_ne : embedZ d ≠ 0 := fun h => hd (by rw [embedZ_injective (by simpa using h : embedZ d = embedZ 0), map_zero])
  have hd₀_ne : embedZ d₀ ≠ 0 := fun h => hd₀ (by rw [embedZ_injective (by simpa using h : embedZ d₀ = embedZ 0), map_zero])
  have hcross : embedZ (p * d) = embedZ (z * d₀) := by
    rw [map_mul, map_mul]
    have hdiv : embedZ p / embedZ d₀ = embedZ z / embedZ d := by rw [hxd₀, hxd]
    field_simp [hd_ne, hd₀_ne] at hdiv
    rw [hdiv, mul_comm]
  have hZ : p * d = z * d₀ := embedZ_injective hcross
  have h5 := congrArg rho5Z hZ
  rw [map_mul, map_mul] at h5
  have : rho5Z p * (rho5Z d₀)⁻¹ = rho5Z z * (rho5Z d)⁻¹ := by
    field_simp [hd, hd₀]
    rw [h5, mul_comm]
  exact this

noncomputable def res5Q : vq0.integer →+* ZMod 5 where
  toFun x := res5QFun x.1 x.2
  map_zero' := by
    exact (res5QFun_eq (x := 0) (by simp) (z := 0) (d := 1) (by decide) (by simp)).trans (by simp)
  map_one' := by
    exact (res5QFun_eq (x := 1) (by simp) (z := 1) (d := 1) (by decide) (by simp)).trans (by simp)
  map_add' x y := by
    obtain ⟨z₁, d₁, hd₁, hx⟩ := exists_coprime_frac_of_vq0_le_one x.2
    obtain ⟨z₂, d₂, hd₂, hy⟩ := exists_coprime_frac_of_vq0_le_one y.2
    have hd12 : rho5Z (d₁ * d₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hd₁ hd₂
    have h1ne : embedZ d₁ ≠ 0 := fun h => hd₁ (by rw [embedZ_injective (by simpa using h : embedZ d₁ = embedZ 0), map_zero])
    have h2ne : embedZ d₂ ≠ 0 := fun h => hd₂ (by rw [embedZ_injective (by simpa using h : embedZ d₂ = embedZ 0), map_zero])
    have hsum : embedZ (z₁ * d₂ + z₂ * d₁) / embedZ (d₁ * d₂) = x.1 + y.1 := by
      rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]
      field_simp [h1ne, h2ne]
    have hxy : vq0 (x.1 + y.1) ≤ 1 := (x + y).2
    change res5QFun (x.1 + y.1) hxy = res5QFun x.1 x.2 + res5QFun y.1 y.2
    rw [res5QFun_eq hxy hd12 hsum,
        res5QFun_eq x.2 hd₁ hx, res5QFun_eq y.2 hd₂ hy,
        map_add, map_mul, map_mul, map_mul]
    field_simp [hd₁, hd₂]
  map_mul' x y := by
    obtain ⟨z₁, d₁, hd₁, hx⟩ := exists_coprime_frac_of_vq0_le_one x.2
    obtain ⟨z₂, d₂, hd₂, hy⟩ := exists_coprime_frac_of_vq0_le_one y.2
    have hd12 : rho5Z (d₁ * d₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hd₁ hd₂
    have hmul : embedZ (z₁ * z₂) / embedZ (d₁ * d₂) = x.1 * y.1 := by
      rw [map_mul, map_mul, mul_div_mul_comm, hx, hy]
    have hxy : vq0 (x.1 * y.1) ≤ 1 := (x * y).2
    change res5QFun (x.1 * y.1) hxy = res5QFun x.1 x.2 * res5QFun y.1 y.2
    rw [res5QFun_eq hxy hd12 hmul,
        res5QFun_eq x.2 hd₁ hx, res5QFun_eq y.2 hd₂ hy,
        map_mul, map_mul]
    field_simp [hd₁, hd₂]

lemma res5Q_eq_zero_iff (x : vq0.integer) : res5Q x = 0 ↔ vq0 x.1 < 1 := by
  obtain ⟨z, d, hd, hxd⟩ := exists_coprime_frac_of_vq0_le_one x.2
  have hres : res5Q x = rho5Z z * (rho5Z d)⁻¹ := res5QFun_eq x.2 hd hxd
  rw [hres, mul_eq_zero]
  have hinv : (rho5Z d)⁻¹ ≠ 0 := inv_ne_zero hd
  simp only [hinv, or_false]
  by_cases hx0 : x.1 = 0
  · have hz0 : z = 0 := by
      have hdne : embedZ d ≠ 0 := fun h => hd (by rw [embedZ_injective (by simpa using h : embedZ d = embedZ 0), map_zero])
      rw [hx0, div_eq_zero_iff] at hxd
      rcases hxd with h | h
      · exact embedZ_injective (by simpa using h)
      · exact absurd h hdne
    simp [hx0, hz0]
  · have hz0 : z ≠ 0 := by
      intro h; rw [h, map_zero, zero_div] at hxd; exact hx0 hxd.symm
    have hd0 : d ≠ 0 := fun h => hd (by rw [h, map_zero])
    have hv := vq0Fun_eq_of_frac hx0 hd0 hxd
    have hordd : ordQ d = 0 := ordQ_eq_zero_of_rho5_ne hd
    change rho5Z z = 0 ↔ vq0Fun x.1 < expZ 0
    rw [hv, hordd, expZ_lt_iff]
    constructor
    · intro h5
      have hpos : 0 < ordQ z := by
        rw [ordQ, dif_pos ⟨hz0, h5⟩]
        omega
      omega
    · intro hlt
      by_contra hne
      rw [ordQ_eq_zero_of_rho5_ne hne] at hlt
      omega

lemma res5Q_intCast (n : ℤ) : res5Q ⟨(n : QGauss), vq0_intCast_le_one n⟩ = (n : ZMod 5) := by
  have heq : embedZ ⟨n, 0⟩ / embedZ 1 = (n : QGauss) := by
    rw [map_one, div_one]
    apply QGauss.ext
    · rw [intCast_re]; rfl
    · rw [intCast_im]; rfl
  have h := res5QFun_eq (vq0_intCast_le_one n) (z := ⟨n, 0⟩) (d := 1) (by decide) heq
  simpa [res5Q, rho5Z] using h

end QGauss

/- ============================================================================
   Section 2: Lift to Type u, cubic Galois extension K = F(alpha), valuation v
   ============================================================================ -/

section BaseAndCubic

universe u

structure FBase : Type u where
  down : QGauss
  deriving DecidableEq

namespace FBase

def up (x : QGauss) : FBase.{u} := ⟨x⟩

lemma ext {x y : FBase.{u}} (h : x.down = y.down) : x = y := by
  cases x; cases y; cases h; rfl

instance : Zero FBase.{u} := ⟨⟨0⟩⟩
instance : One FBase.{u} := ⟨⟨1⟩⟩
instance : Add FBase.{u} := ⟨fun x y => ⟨x.down + y.down⟩⟩
instance : Neg FBase.{u} := ⟨fun x => ⟨-x.down⟩⟩
instance : Sub FBase.{u} := ⟨fun x y => ⟨x.down - y.down⟩⟩
instance : Mul FBase.{u} := ⟨fun x y => ⟨x.down * y.down⟩⟩

lemma zero_down : (0 : FBase.{u}).down = 0 := rfl
lemma one_down : (1 : FBase.{u}).down = 1 := rfl
lemma add_down (x y : FBase.{u}) : (x + y).down = x.down + y.down := rfl
lemma neg_down (x : FBase.{u}) : (-x).down = -x.down := rfl
lemma sub_down (x y : FBase.{u}) : (x - y).down = x.down - y.down := rfl
lemma mul_down (x y : FBase.{u}) : (x * y).down = x.down * y.down := rfl

instance : CommRing FBase.{u} where
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  add_comm a b := ext (add_comm _ _)
  neg_add_cancel a := ext (neg_add_cancel _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)
  mul_assoc a b c := ext (mul_assoc _ _ _)
  one_mul a := ext (one_mul _)
  mul_one a := ext (mul_one _)
  left_distrib a b c := ext (left_distrib _ _ _)
  right_distrib a b c := ext (right_distrib _ _ _)
  mul_comm a b := ext (mul_comm _ _)
  zero_mul a := ext (zero_mul _)
  mul_zero a := ext (mul_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨(n : QGauss)⟩
  natCast_zero := ext Nat.cast_zero
  natCast_succ n := ext (Nat.cast_succ n)
  intCast z := ⟨(z : QGauss)⟩
  intCast_ofNat n := ext (Int.cast_natCast n)
  intCast_negSucc n := ext (Int.cast_negSucc n)

noncomputable instance : Field FBase.{u} where
  inv x := ⟨x.down⁻¹⟩
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg FBase.down h)⟩
  mul_inv_cancel x hx := ext (mul_inv_cancel₀ fun h0 => hx (ext h0))
  inv_zero := ext inv_zero
  nnqsmul := _
  qsmul := _

instance : CharZero FBase.{u} where
  cast_injective _ _ h := Nat.cast_injective (congrArg FBase.down h)

def equivQGauss : FBase.{u} ≃+* QGauss where
  toFun := FBase.down
  invFun := FBase.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end FBase

lemma FBase_algebraMap_eq (q : ℚ) : algebraMap ℚ FBase.{u} q = FBase.up (algebraMap ℚ QGauss q) := by
  have h : algebraMap ℚ FBase.{u} = FBase.equivQGauss.symm.toRingHom.comp (algebraMap ℚ QGauss) :=
    RingHom.ext_rat _ _
  rw [h]; rfl

noncomputable def FBase_ratLinearEquiv : FBase.{u} ≃ₗ[ℚ] QGauss where
  toFun := FBase.down
  invFun := FBase.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' q x := by
    rw [Algebra.smul_def, Algebra.smul_def, FBase_algebraMap_eq]
    rfl

instance : FiniteDimensional ℚ FBase.{u} :=
  FiniteDimensional.of_injective FBase_ratLinearEquiv.toLinearMap FBase_ratLinearEquiv.injective

instance : NumberField FBase.{u} where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

lemma FBase_globalWithoutRealPlaces : GlobalWithoutRealPlaces FBase.{u} := by
  left
  refine ⟨inferInstance, ⟨fun φ => ?_⟩⟩
  exact QGauss.isEmpty_real_hom.false (φ.comp FBase.equivQGauss.symm.toRingHom)

def vF : DiscreteValuation FBase.{u} :=
  QGauss.vq0.comap FBase.equivQGauss.toRingHom

def piF : FBase.{u} := FBase.up QGauss.piQ

lemma vF_piF : vF.{u} piF = expZ (-1) :=
  QGauss.vq0_piQ

lemma vF_piF_pow (k : ℤ) :
    vF.{u} (piF ^ k) = expZ (-k) := by
  rw [map_zpow₀, vF_piF, expZ_zpow]
  congr 1; ring

lemma piF_ne_zero : (piF : FBase.{u}) ≠ 0 := by
  intro h
  have h1 := vF_piF.{u}
  rw [h, map_zero] at h1
  exact (expZ_ne_zero (-1)) h1.symm

def vFIntegerToQ : vF.{u}.integer →+* QGauss.vq0.integer where
  toFun x := ⟨x.1.down, x.2⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def res5F : vF.{u}.integer →+* ZMod 5 :=
  QGauss.res5Q.comp vFIntegerToQ

lemma res5F_eq_zero_iff (x : vF.{u}.integer) : res5F x = 0 ↔ vF x.1 < 1 :=
  QGauss.res5Q_eq_zero_iff ⟨x.1.down, x.2⟩

lemma vF_intCast_le_one (n : ℤ) : vF.{u} (n : FBase.{u}) ≤ 1 :=
  QGauss.vq0_intCast_le_one n

lemma res5F_intCast (n : ℤ) : res5F ⟨(n : FBase.{u}), vF_intCast_le_one.{u} n⟩ = (n : ZMod 5) :=
  QGauss.res5Q_intCast n

def fCubic : (FBase.{u})[X] := X ^ 3 + X ^ 2 - 2 * X - 1

lemma fCubic_monic : fCubic.{u}.Monic := by
  have hdeg : (X ^ 2 - 2 * X - 1 : (FBase.{u})[X]).degree < (X ^ 3 : (FBase.{u})[X]).degree := by
    compute_degree!
  have heq : fCubic.{u} = X ^ 3 + (X ^ 2 - 2 * X - 1) := by dsimp [fCubic]; ring
  rw [heq]
  exact (Polynomial.monic_X_pow 3).add_of_left hdeg

lemma fCubic_natDegree : fCubic.{u}.natDegree = 3 := by
  dsimp [fCubic]
  compute_degree!

lemma fCubic_ne_zero : fCubic.{u} ≠ 0 := fCubic_monic.ne_zero

lemma fCubic_not_isRoot (x : FBase.{u}) : ¬ fCubic.IsRoot x := by
  intro hr
  have hev : x ^ 3 + x ^ 2 - 2 * x - 1 = 0 := by
    simpa [Polynomial.IsRoot, fCubic] using hr
  have hvle : vF x ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hx3 : vF (x ^ 3) = vF x * vF x * vF x := by rw [pow_succ, pow_succ, pow_one, map_mul, map_mul]
    have hx2 : vF (x ^ 2) < vF (x ^ 3) := by
      rw [sq, map_mul, hx3]
      have hpos : (0 : WithZero (Multiplicative ℤ)) < vF x * vF x := by
        have hx0 : (0 : WithZero (Multiplicative ℤ)) < vF x := lt_trans zero_lt_one hgt
        exact mul_pos hx0 hx0
      exact lt_mul_of_one_lt_right hpos hgt
    have h2le : vF (2 : FBase.{u}) ≤ 1 := vF_intCast_le_one.{u} 2
    have h2x : vF (2 * x) < vF (x ^ 3) := by
      rw [map_mul, hx3]
      have h1 : vF (2 : FBase.{u}) * vF x ≤ 1 * vF x := mul_le_mul_of_nonneg_right h2le zero_le
      rw [one_mul] at h1
      have h2 : vF x < vF x * vF x := lt_mul_of_one_lt_right (lt_trans zero_lt_one hgt) hgt
      have h3 : vF x * vF x < vF x * vF x * vF x :=
        lt_mul_of_one_lt_right (mul_pos (lt_trans zero_lt_one hgt) (lt_trans zero_lt_one hgt)) hgt
      exact lt_of_le_of_lt h1 (lt_trans h2 h3)
    have h1lt : vF (1 : FBase.{u}) < vF (x ^ 3) := by
      rw [map_one]
      have h2 : (1 : WithZero (Multiplicative ℤ)) < vF x * vF x :=
        one_lt_mul_of_lt_of_le hgt hgt.le
      rw [hx3]
      exact one_lt_mul_of_lt_of_le h2 hgt.le
    have hsum : vF (x ^ 2 - 2 * x - 1) < vF (x ^ 3) := by
      have hsub1 : vF (x ^ 2 - 2 * x) ≤ max (vF (x ^ 2)) (vF (2 * x)) := vF.map_sub _ _
      have hsub2 : vF (x ^ 2 - 2 * x - 1) ≤ max (vF (x ^ 2 - 2 * x)) (vF (1 : FBase.{u})) := vF.map_sub _ _
      exact lt_of_le_of_lt hsub2 (max_lt (lt_of_le_of_lt hsub1 (max_lt hx2 h2x)) h1lt)
    have heq0 : x ^ 3 = -(x ^ 2 - 2 * x - 1) := by linear_combination hev
    rw [heq0, vF.map_neg] at hsum
    exact lt_irrefl _ hsum
  let r : ZMod 5 := res5F ⟨x, hvle⟩
  have h5 : r ^ 3 + r ^ 2 - 2 * r - 1 = 0 := by
    have hzero : res5F (⟨x ^ 3 + x ^ 2 - 2 * x - 1, by rw [hev]; simp⟩ : vF.{u}.integer) = 0 := by
      have hsub0 : (⟨x ^ 3 + x ^ 2 - 2 * x - 1, by rw [hev]; simp⟩ : vF.{u}.integer) = 0 :=
        Subtype.ext hev
      rw [hsub0, map_zero]
    have h2 : vF.{u} (2 : FBase.{u}) ≤ 1 := vF_intCast_le_one.{u} 2
    have h_eq : (⟨x ^ 3 + x ^ 2 - 2 * x - 1, by rw [hev]; simp⟩ : vF.{u}.integer) =
        (⟨x, hvle⟩ : vF.{u}.integer) ^ 3 + ⟨x, hvle⟩ ^ 2 - ⟨2, h2⟩ * ⟨x, hvle⟩ - 1 :=
      Subtype.ext (by simp)
    rw [h_eq, map_sub, map_sub, map_add, map_pow, map_pow, map_mul, map_one] at hzero
    have hres2 : res5F ⟨2, h2⟩ = (2 : ZMod 5) := res5F_intCast.{u} 2
    rw [hres2] at hzero
    exact hzero
  have hno : ∀ t : ZMod 5, t ^ 3 + t ^ 2 - 2 * t - 1 ≠ 0 := by decide
  exact hno r h5

lemma fCubic_irreducible : Irreducible fCubic.{u} := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fCubic_not_isRoot
  rw [fCubic_natDegree]; decide

instance : Fact (Irreducible fCubic.{u}) := ⟨fCubic_irreducible⟩

abbrev KExt : Type u := AdjoinRoot fCubic.{u}

def alphaK : KExt.{u} := AdjoinRoot.root fCubic.{u}

lemma alphaK_cube : alphaK.{u} ^ 3 = -alphaK ^ 2 + 2 * alphaK + 1 := by
  have h : Polynomial.aeval alphaK.{u} fCubic.{u} = 0 := by
    rw [alphaK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [fCubic, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X] at h
  linear_combination h

noncomputable def pbK : PowerBasis FBase.{u} KExt.{u} := AdjoinRoot.powerBasis fCubic_ne_zero

lemma pbK_dim : pbK.{u}.dim = 3 := by
  change fCubic.{u}.natDegree = 3
  exact fCubic_natDegree

lemma pbK_gen : pbK.{u}.gen = alphaK.{u} := rfl

instance : FiniteDimensional FBase.{u} KExt.{u} := pbK.finite

lemma finrank_F_K : Module.finrank FBase.{u} KExt.{u} = 3 := by
  rw [Module.finrank_eq_card_basis pbK.{u}.basis, Fintype.card_fin, pbK_dim]

def betaK : KExt.{u} := alphaK ^ 2 - 2
def gammaK : KExt.{u} := -alphaK ^ 2 - alphaK + 1

lemma betaK_root : Polynomial.aeval betaK.{u} fCubic.{u} = 0 := by
  simp only [fCubic, betaK, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
  have h := alphaK_cube.{u}
  linear_combination (alphaK ^ 3 - alphaK ^ 2 - 2 * alphaK + 1) * h

lemma gammaK_root : Polynomial.aeval gammaK.{u} fCubic.{u} = 0 := by
  simp only [fCubic, gammaK, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
  have h := alphaK_cube.{u}
  linear_combination (-alphaK ^ 3 - 2 * alphaK ^ 2 + alphaK + 1) * h

lemma fCubic_map_eq_prod :
    fCubic.{u}.map (algebraMap FBase.{u} KExt.{u}) =
      (X - C alphaK) * (X - C betaK) * (X - C gammaK) := by
  have h := alphaK_cube.{u}
  have h1 : alphaK.{u} + betaK + gammaK = -1 := by dsimp [betaK, gammaK]; ring
  have h2 : alphaK.{u} * betaK + betaK * gammaK + gammaK * alphaK = -2 := by
    dsimp [betaK, gammaK]; linear_combination -alphaK * h
  have h3 : alphaK.{u} * betaK * gammaK = 1 := by
    dsimp [betaK, gammaK]; linear_combination (-alphaK ^ 2 + 1) * h
  have hlhs : fCubic.{u}.map (algebraMap FBase.{u} KExt.{u}) =
      X ^ 3 + X ^ 2 - 2 * X - 1 := by
    let φ := algebraMap FBase.{u} KExt.{u}
    change (X ^ 3 + X ^ 2 - 2 * X - 1 : (FBase.{u})[X]).map φ = X ^ 3 + X ^ 2 - 2 * X - 1
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  rw [hlhs]
  have hexp : (X - C alphaK.{u}) * (X - C betaK) * (X - C gammaK) =
      X ^ 3 - C (alphaK + betaK + gammaK) * X ^ 2 +
      C (alphaK * betaK + betaK * gammaK + gammaK * alphaK) * X -
      C (alphaK * betaK * gammaK) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp, h1, h2, h3]
  simp only [map_neg, map_one, map_ofNat]
  ring

instance : Polynomial.IsSplittingField FBase.{u} KExt.{u} fCubic.{u} where
  splits' := by
    rw [fCubic_map_eq_prod]
    exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
      (Polynomial.Splits.X_sub_C _)
  adjoin_rootSet' := by
    rw [eq_top_iff]
    intro x _
    have hgen : x ∈ Algebra.adjoin FBase.{u} ({alphaK.{u}} : Set KExt.{u}) := by
      have : Algebra.adjoin FBase.{u} ({pbK.{u}.gen} : Set KExt.{u}) = ⊤ := pbK.adjoin_gen_eq_top
      rw [pbK_gen] at this
      rw [this]
      trivial
    have ha_mem : alphaK.{u} ∈ fCubic.{u}.rootSet KExt.{u} := by
      rw [Polynomial.mem_rootSet_of_ne fCubic_ne_zero]
      rw [alphaK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ha_mem) hgen

instance : Normal FBase.{u} KExt.{u} := Normal.of_isSplittingField fCubic.{u}

instance : IsGalois FBase.{u} KExt.{u} :=
  isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

instance : IsCyclic (KExt.{u} ≃ₐ[FBase.{u}] KExt.{u}) := by
  have hcard : Nat.card (KExt.{u} ≃ₐ[FBase.{u}] KExt.{u}) = 3 := by
    rw [IsGalois.card_aut_eq_finrank, finrank_F_K]
  exact isCyclic_of_prime_card hcard

/- Explicit coordinates of KExt over FBase and Galois generator sigmaK -/

noncomputable def c0 (x : KExt.{u}) : FBase.{u} := pbK.{u}.basis.repr x ⟨0, by rw [pbK_dim]; omega⟩
noncomputable def c1 (x : KExt.{u}) : FBase.{u} := pbK.{u}.basis.repr x ⟨1, by rw [pbK_dim]; omega⟩
noncomputable def c2 (x : KExt.{u}) : FBase.{u} := pbK.{u}.basis.repr x ⟨2, by rw [pbK_dim]; omega⟩

lemma eq_coords (x : KExt.{u}) :
    x = algebraMap FBase.{u} KExt.{u} (c0 x) +
        algebraMap FBase.{u} KExt.{u} (c1 x) * alphaK +
        algebraMap FBase.{u} KExt.{u} (c2 x) * alphaK ^ 2 := by
  have hsum := (pbK.{u}.basis.sum_repr x).symm
  let e : Fin 3 ≃ Fin pbK.{u}.dim := finCongr pbK_dim.symm
  have hsum' : ∑ j : Fin 3, pbK.{u}.basis.repr x (e j) • pbK.{u}.basis (e j) =
      ∑ i : Fin pbK.{u}.dim, pbK.{u}.basis.repr x i • pbK.{u}.basis i :=
    Fintype.sum_equiv e (fun j => pbK.{u}.basis.repr x (e j) • pbK.{u}.basis (e j))
      (fun i => pbK.{u}.basis.repr x i • pbK.{u}.basis i) (fun _ => rfl)
  rw [← hsum', Fin.sum_univ_three] at hsum
  have h0 : pbK.{u}.basis (e 0) = 1 := by rw [PowerBasis.coe_basis]; simp [e]
  have h1 : pbK.{u}.basis (e 1) = alphaK := by rw [PowerBasis.coe_basis]; simp [e, pbK_gen]
  have h2 : pbK.{u}.basis (e 2) = alphaK ^ 2 := by rw [PowerBasis.coe_basis]; simp [e, pbK_gen]
  rw [h0, h1, h2] at hsum
  have he0 : e 0 = ⟨0, by rw [pbK_dim]; omega⟩ := rfl
  have he1 : e 1 = ⟨1, by rw [pbK_dim]; omega⟩ := rfl
  have he2 : e 2 = ⟨2, by rw [pbK_dim]; omega⟩ := rfl
  rw [he0, he1, he2] at hsum
  conv_lhs => rw [hsum]
  simp only [Algebra.smul_def, mul_one, c0, c1, c2]

lemma coords_unique {a₀ a₁ a₂ : FBase.{u}}
    (h : algebraMap FBase.{u} KExt.{u} a₀ +
         algebraMap FBase.{u} KExt.{u} a₁ * alphaK +
         algebraMap FBase.{u} KExt.{u} a₂ * alphaK ^ 2 = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  let e : Fin 3 ≃ Fin pbK.{u}.dim := finCongr pbK_dim.symm
  let v : Fin pbK.{u}.dim → FBase.{u} := fun i =>
    match (e.symm i).1 with
    | 0 => a₀
    | 1 => a₁
    | _ => a₂
  have hlin : ∑ i : Fin pbK.{u}.dim, v i • pbK.{u}.basis i = 0 := by
    rw [← Fintype.sum_equiv e (fun j => v (e j) • pbK.{u}.basis (e j))
      (fun i => v i • pbK.{u}.basis i) (fun _ => rfl)]
    rw [Fin.sum_univ_three]
    have h0 : pbK.{u}.basis (e 0) = 1 := by rw [PowerBasis.coe_basis]; simp [e]
    have h1 : pbK.{u}.basis (e 1) = alphaK := by rw [PowerBasis.coe_basis]; simp [e, pbK_gen]
    have h2 : pbK.{u}.basis (e 2) = alphaK ^ 2 := by rw [PowerBasis.coe_basis]; simp [e, pbK_gen]
    rw [h0, h1, h2]
    have hv0 : v (e 0) = a₀ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
    have hv1 : v (e 1) = a₁ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
    have hv2 : v (e 2) = a₂ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
    rw [hv0, hv1, hv2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_one]
    exact h
  have hall := Fintype.linearIndependent_iff.mp pbK.{u}.basis.linearIndependent v hlin
  have h0' : v (e 0) = a₀ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
  have h1' : v (e 1) = a₁ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
  have h2' : v (e 2) = a₂ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
  exact ⟨h0' ▸ hall (e 0), h1' ▸ hall (e 1), h2' ▸ hall (e 2)⟩

lemma coords_add (x y : KExt.{u}) :
    c0 (x + y) = c0 x + c0 y ∧ c1 (x + y) = c1 x + c1 y ∧ c2 (x + y) = c2 x + c2 y := by
  simp [c0, c1, c2]

lemma coords_smul (a : FBase.{u}) (x : KExt.{u}) :
    c0 (algebraMap FBase KExt a * x) = a * c0 x ∧
    c1 (algebraMap FBase KExt a * x) = a * c1 x ∧
    c2 (algebraMap FBase KExt a * x) = a * c2 x := by
  have heq : algebraMap FBase.{u} KExt.{u} a * x = a • x := (Algebra.smul_def a x).symm
  rw [heq]
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp [c0, c1, c2]; rw [LinearEquiv.map_smul]; rfl)

lemma coords_of_eq {x : KExt.{u}} {a₀ a₁ a₂ : FBase.{u}}
    (hx : x = algebraMap FBase KExt a₀ + algebraMap FBase KExt a₁ * alphaK +
              algebraMap FBase KExt a₂ * alphaK ^ 2) :
    c0 x = a₀ ∧ c1 x = a₁ ∧ c2 x = a₂ := by
  have hdiff : algebraMap FBase KExt (c0 x - a₀) +
      algebraMap FBase KExt (c1 x - a₁) * alphaK +
      algebraMap FBase KExt (c2 x - a₂) * alphaK ^ 2 = 0 := by
    simp only [map_sub]
    have h1 := eq_coords x
    linear_combination -h1 + hx
  obtain ⟨h0, h1, h2⟩ := coords_unique hdiff
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

lemma coords_mul (x y : KExt.{u}) :
    c0 (x * y) = c0 x * c0 y + c1 x * c2 y + c2 x * c1 y - c2 x * c2 y ∧
    c1 (x * y) = c0 x * c1 y + c1 x * c0 y + 2 * (c1 x * c2 y + c2 x * c1 y) - c2 x * c2 y ∧
    c2 (x * y) = c0 x * c2 y + c1 x * c1 y + c2 x * c0 y - c1 x * c2 y - c2 x * c1 y +
        3 * (c2 x * c2 y) := by
  refine coords_of_eq ?_
  have hx := eq_coords x
  have hy := eq_coords y
  have h3 := alphaK_cube.{u}
  have h4 : alphaK.{u} ^ 4 = 3 * alphaK ^ 2 - alphaK - 1 := by
    linear_combination (alphaK - 1) * h3
  set x0 := algebraMap FBase.{u} KExt.{u} (c0 x)
  set x1 := algebraMap FBase.{u} KExt.{u} (c1 x)
  set x2 := algebraMap FBase.{u} KExt.{u} (c2 x)
  set y0 := algebraMap FBase.{u} KExt.{u} (c0 y)
  set y1 := algebraMap FBase.{u} KExt.{u} (c1 y)
  set y2 := algebraMap FBase.{u} KExt.{u} (c2 y)
  conv_lhs => rw [hx, hy]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  linear_combination (x1 * y2 + x2 * y1) * h3 + (x2 * y2) * h4

/- The finite residue field F_125 = F_5[X]/(X^3 + X^2 - 2X - 1) -/

def fCubic5 : (ZMod 5)[X] := X ^ 3 + X ^ 2 - 2 * X - 1

lemma fCubic5_ne_zero : fCubic5 ≠ 0 := by
  intro h
  have h0 := congrArg (fun p => p.eval 0) h
  norm_num [fCubic5] at h0

lemma fCubic5_irreducible : Irreducible fCubic5 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdeg : fCubic5.natDegree = 3 := by dsimp [fCubic5]; compute_degree!
    rw [hdeg]; decide
  · intro x hx
    have h0 : x ^ 3 + x ^ 2 - 2 * x - 1 = 0 := by simpa [Polynomial.IsRoot, fCubic5] using hx
    have hno : ∀ t : ZMod 5, t ^ 3 + t ^ 2 - 2 * t - 1 ≠ 0 := by decide
    exact hno x h0

instance : Fact (Irreducible fCubic5) := ⟨fCubic5_irreducible⟩

abbrev F125 : Type := AdjoinRoot fCubic5

def alpha5 : F125 := AdjoinRoot.root fCubic5

lemma alpha5_cube : alpha5 ^ 3 = -alpha5 ^ 2 + 2 * alpha5 + 1 := by
  have h : Polynomial.aeval alpha5 fCubic5 = 0 := by
    rw [alpha5, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [fCubic5, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X] at h
  linear_combination h

lemma f125_basis_inj {a₀ a₁ a₂ : ZMod 5}
    (h : algebraMap (ZMod 5) F125 a₀ + algebraMap (ZMod 5) F125 a₁ * alpha5 +
         algebraMap (ZMod 5) F125 a₂ * alpha5 ^ 2 = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  let pb := AdjoinRoot.powerBasis fCubic5_ne_zero
  have hdim : pb.dim = 3 := by
    change fCubic5.natDegree = 3
    dsimp [fCubic5]; compute_degree!
  let e : Fin 3 ≃ Fin pb.dim := finCongr hdim.symm
  let v : Fin pb.dim → ZMod 5 := fun i =>
    match (e.symm i).1 with
    | 0 => a₀
    | 1 => a₁
    | _ => a₂
  have hlin : ∑ i : Fin pb.dim, v i • pb.basis i = 0 := by
    rw [← Fintype.sum_equiv e (fun j => v (e j) • pb.basis (e j)) _ (fun _ => rfl)]
    rw [Fin.sum_univ_three]
    have h0 : pb.basis (e 0) = 1 := by rw [PowerBasis.coe_basis]; simp [e]
    have h1 : pb.basis (e 1) = alpha5 := by rw [PowerBasis.coe_basis]; simp [e, pb, alpha5]
    have h2 : pb.basis (e 2) = alpha5 ^ 2 := by rw [PowerBasis.coe_basis]; simp [e, pb, alpha5]
    rw [h0, h1, h2]
    have hv0 : v (e 0) = a₀ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
    have hv1 : v (e 1) = a₁ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
    have hv2 : v (e 2) = a₂ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
    rw [hv0, hv1, hv2]
    simpa only [Algebra.smul_def, mul_one, add_assoc] using h
  have hall := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent v hlin
  have h0' : v (e 0) = a₀ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
  have h1' : v (e 1) = a₁ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
  have h2' : v (e 2) = a₂ := by dsimp [v]; rw [Equiv.symm_apply_apply]; rfl
  exact ⟨h0' ▸ hall (e 0), h1' ▸ hall (e 1), h2' ▸ hall (e 2)⟩

/- Valuation vK on KExt defined by max of vF on coordinates -/

noncomputable def vKFun (x : KExt.{u}) : WithZero (Multiplicative ℤ) :=
  max (vF (c0 x)) (max (vF (c1 x)) (vF (c2 x)))

lemma vKFun_zero : vKFun.{u} 0 = 0 := by
  have hc := coords_of_eq (x := (0 : KExt.{u})) (a₀ := 0) (a₁ := 0) (a₂ := 0) (by simp)
  simp [vKFun, hc.1, hc.2.1, hc.2.2]

lemma vKFun_one : vKFun.{u} 1 = 1 := by
  have hc := coords_of_eq (x := (1 : KExt.{u})) (a₀ := 1) (a₁ := 0) (a₂ := 0) (by simp)
  simp [vKFun, hc.1, hc.2.1, hc.2.2]

lemma vKFun_algebraMap (a : FBase.{u}) : vKFun (algebraMap FBase KExt a) = vF a := by
  have hc := coords_of_eq (x := algebraMap FBase KExt a) (a₀ := a) (a₁ := 0) (a₂ := 0) (by simp)
  change max (vF (c0 (algebraMap FBase KExt a)))
    (max (vF (c1 (algebraMap FBase KExt a))) (vF (c2 (algebraMap FBase KExt a)))) = vF a
  rw [hc.1, hc.2.1, hc.2.2]
  simp

lemma vKFun_smul (a : FBase.{u}) (x : KExt.{u}) :
    vKFun (algebraMap FBase KExt a * x) = vF a * vKFun x := by
  have hc := coords_smul a x
  change max (vF (c0 (algebraMap FBase KExt a * x)))
    (max (vF (c1 (algebraMap FBase KExt a * x))) (vF (c2 (algebraMap FBase KExt a * x)))) =
    vF a * max (vF (c0 x)) (max (vF (c1 x)) (vF (c2 x)))
  rw [hc.1, hc.2.1, hc.2.2, map_mul, map_mul, map_mul]
  have hmul_max : ∀ u v : WithZero (Multiplicative ℤ),
      vF a * max u v = max (vF a * u) (vF a * v) := fun u v => by
    rcases le_total u v with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h zero_le)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h zero_le)]
  rw [hmul_max, hmul_max]

lemma vKFun_add_le (x y : KExt.{u}) : vKFun (x + y) ≤ max (vKFun x) (vKFun y) := by
  have hc := coords_add x y
  dsimp [vKFun]
  rw [hc.1, hc.2.1, hc.2.2]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (vF.map_add _ _).trans (max_le_max (le_max_left _ _) (le_max_left _ _))
  · exact (vF.map_add _ _).trans
      (max_le_max ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (vF.map_add _ _).trans
      (max_le_max ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))

lemma vKFun_eq_zero_iff (x : KExt.{u}) : vKFun x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : vF (c0 x) ≤ 0 := (le_max_left _ _).trans h.le
    have h1 : vF (c1 x) ≤ 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans h.le
    have h2 : vF (c2 x) ≤ 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans h.le
    have hc0 : c0 x = 0 := vF.zero_iff.mp (le_antisymm h0 zero_le)
    have hc1 : c1 x = 0 := vF.zero_iff.mp (le_antisymm h1 zero_le)
    have hc2 : c2 x = 0 := vF.zero_iff.mp (le_antisymm h2 zero_le)
    rw [eq_coords x, hc0, hc1, hc2]
    simp
  · rintro rfl; exact vKFun_zero

noncomputable def res125Fun (x : KExt.{u}) (hx : vKFun x ≤ 1) : F125 :=
  let h0 : vF (c0 x) ≤ 1 := (le_max_left _ _).trans hx
  let h1 : vF (c1 x) ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  let h2 : vF (c2 x) ≤ 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  algebraMap (ZMod 5) F125 (res5F ⟨c0 x, h0⟩) +
    algebraMap (ZMod 5) F125 (res5F ⟨c1 x, h1⟩) * alpha5 +
    algebraMap (ZMod 5) F125 (res5F ⟨c2 x, h2⟩) * alpha5 ^ 2

lemma res125Fun_eq_zero_iff {x : KExt.{u}} (hx : vKFun x ≤ 1) :
    res125Fun x hx = 0 ↔ vKFun x < 1 := by
  have h0 : vF (c0 x) ≤ 1 := (le_max_left _ _).trans hx
  have h1 : vF (c1 x) ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have h2 : vF (c2 x) ≤ 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  constructor
  · intro h
    obtain ⟨r0, r1, r2⟩ := f125_basis_inj h
    have l0 : vF (c0 x) < 1 := (res5F_eq_zero_iff ⟨c0 x, h0⟩).mp r0
    have l1 : vF (c1 x) < 1 := (res5F_eq_zero_iff ⟨c1 x, h1⟩).mp r1
    have l2 : vF (c2 x) < 1 := (res5F_eq_zero_iff ⟨c2 x, h2⟩).mp r2
    exact max_lt l0 (max_lt l1 l2)
  · intro hlt
    have r0 : res5F ⟨c0 x, h0⟩ = 0 := (res5F_eq_zero_iff ⟨c0 x, h0⟩).mpr (lt_of_le_of_lt (le_max_left _ _) hlt)
    have r1 : res5F ⟨c1 x, h1⟩ = 0 :=
      (res5F_eq_zero_iff ⟨c1 x, h1⟩).mpr (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt)
    have r2 : res5F ⟨c2 x, h2⟩ = 0 :=
      (res5F_eq_zero_iff ⟨c2 x, h2⟩).mpr (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlt)
    dsimp [res125Fun]
    rw [r0, r1, r2]
    simp

lemma vKFun_mul_le_one {x y : KExt.{u}} (hx : vKFun x ≤ 1) (hy : vKFun y ≤ 1) :
    vKFun (x * y) ≤ 1 := by
  have hx0 : vF (c0 x) ≤ 1 := (le_max_left _ _).trans hx
  have hx1 : vF (c1 x) ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx2 : vF (c2 x) ≤ 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hy0 : vF (c0 y) ≤ 1 := (le_max_left _ _).trans hy
  have hy1 : vF (c1 y) ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have hy2 : vF (c2 y) ≤ 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  have h2F : vF (2 : FBase.{u}) ≤ 1 := vF_intCast_le_one.{u} 2
  have h3F : vF (3 : FBase.{u}) ≤ 1 := vF_intCast_le_one.{u} 3
  have hm := coords_mul x y
  have hmul : ∀ a b : FBase.{u}, vF a ≤ 1 → vF b ≤ 1 → vF (a * b) ≤ 1 := fun a b ha hb => by
    rw [map_mul]; exact mul_le_one' ha hb
  have hadd : ∀ a b : FBase.{u}, vF a ≤ 1 → vF b ≤ 1 → vF (a + b) ≤ 1 := fun a b ha hb =>
    (vF.map_add a b).trans (max_le ha hb)
  have hsub : ∀ a b : FBase.{u}, vF a ≤ 1 → vF b ≤ 1 → vF (a - b) ≤ 1 := fun a b ha hb =>
    (vF.map_sub a b).trans (max_le ha hb)
  dsimp [vKFun]
  rw [hm.1, hm.2.1, hm.2.2]
  refine max_le ?_ (max_le ?_ ?_)
  · exact hsub _ _ (hadd _ _ (hadd _ _ (hmul _ _ hx0 hy0) (hmul _ _ hx1 hy2)) (hmul _ _ hx2 hy1))
      (hmul _ _ hx2 hy2)
  · exact hsub _ _ (hadd _ _ (hadd _ _ (hmul _ _ hx0 hy1) (hmul _ _ hx1 hy0))
      (hmul _ _ h2F (hadd _ _ (hmul _ _ hx1 hy2) (hmul _ _ hx2 hy1)))) (hmul _ _ hx2 hy2)
  · exact hadd _ _ (hsub _ _ (hsub _ _ (hadd _ _ (hadd _ _ (hmul _ _ hx0 hy2) (hmul _ _ hx1 hy1))
      (hmul _ _ hx2 hy0)) (hmul _ _ hx1 hy2)) (hmul _ _ hx2 hy1))
      (hmul _ _ h3F (hmul _ _ hx2 hy2))

lemma res125Fun_mul {x y : KExt.{u}} (hx : vKFun x ≤ 1) (hy : vKFun y ≤ 1) :
    res125Fun (x * y) (vKFun_mul_le_one hx hy) = res125Fun x hx * res125Fun y hy := by
  have hx0 : vF (c0 x) ≤ 1 := (le_max_left _ _).trans hx
  have hx1 : vF (c1 x) ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx2 : vF (c2 x) ≤ 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hy0 : vF (c0 y) ≤ 1 := (le_max_left _ _).trans hy
  have hy1 : vF (c1 y) ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have hy2 : vF (c2 y) ≤ 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  have h2F : vF (2 : FBase.{u}) ≤ 1 := vF_intCast_le_one.{u} 2
  have h3F : vF (3 : FBase.{u}) ≤ 1 := vF_intCast_le_one.{u} 3
  have hm := coords_mul x y
  set r0 := res5F ⟨c0 x, hx0⟩
  set r1 := res5F ⟨c1 x, hx1⟩
  set r2 := res5F ⟨c2 x, hx2⟩
  set s0 := res5F ⟨c0 y, hy0⟩
  set s1 := res5F ⟨c1 y, hy1⟩
  set s2 := res5F ⟨c2 y, hy2⟩
  have hres2 : res5F ⟨2, h2F⟩ = 2 := res5F_intCast.{u} 2
  have hres3 : res5F ⟨3, h3F⟩ = 3 := res5F_intCast.{u} 3
  have hmul0 : res5F ⟨c0 (x * y), (le_max_left _ _).trans (vKFun_mul_le_one hx hy)⟩ =
      r0 * s0 + r1 * s2 + r2 * s1 - r2 * s2 := by
    have : (⟨c0 (x * y), (le_max_left _ _).trans (vKFun_mul_le_one hx hy)⟩ : vF.{u}.integer) =
        (⟨c0 x, hx0⟩ : vF.{u}.integer) * ⟨c0 y, hy0⟩ + ⟨c1 x, hx1⟩ * ⟨c2 y, hy2⟩ +
        ⟨c2 x, hx2⟩ * ⟨c1 y, hy1⟩ - ⟨c2 x, hx2⟩ * ⟨c2 y, hy2⟩ := Subtype.ext hm.1
    rw [this]; simp [r0, r1, r2, s0, s1, s2]
  have hmul1 : res5F ⟨c1 (x * y), ((le_max_left _ _).trans (le_max_right _ _)).trans (vKFun_mul_le_one hx hy)⟩ =
      r0 * s1 + r1 * s0 + 2 * (r1 * s2 + r2 * s1) - r2 * s2 := by
    have : (⟨c1 (x * y), ((le_max_left _ _).trans (le_max_right _ _)).trans (vKFun_mul_le_one hx hy)⟩ :
        vF.{u}.integer) =
        (⟨c0 x, hx0⟩ : vF.{u}.integer) * ⟨c1 y, hy1⟩ + ⟨c1 x, hx1⟩ * ⟨c0 y, hy0⟩ +
        ⟨2, h2F⟩ * (⟨c1 x, hx1⟩ * ⟨c2 y, hy2⟩ + ⟨c2 x, hx2⟩ * ⟨c1 y, hy1⟩) -
        ⟨c2 x, hx2⟩ * ⟨c2 y, hy2⟩ := Subtype.ext hm.2.1
    rw [this]; simp only [map_sub, map_add, map_mul]; rw [hres2]
  have hmul2 : res5F ⟨c2 (x * y), ((le_max_right _ _).trans (le_max_right _ _)).trans (vKFun_mul_le_one hx hy)⟩ =
      r0 * s2 + r1 * s1 + r2 * s0 - r1 * s2 - r2 * s1 + 3 * (r2 * s2) := by
    have : (⟨c2 (x * y), ((le_max_right _ _).trans (le_max_right _ _)).trans (vKFun_mul_le_one hx hy)⟩ :
        vF.{u}.integer) =
        (⟨c0 x, hx0⟩ : vF.{u}.integer) * ⟨c2 y, hy2⟩ + ⟨c1 x, hx1⟩ * ⟨c1 y, hy1⟩ +
        ⟨c2 x, hx2⟩ * ⟨c0 y, hy0⟩ - ⟨c1 x, hx1⟩ * ⟨c2 y, hy2⟩ - ⟨c2 x, hx2⟩ * ⟨c1 y, hy1⟩ +
        ⟨3, h3F⟩ * (⟨c2 x, hx2⟩ * ⟨c2 y, hy2⟩) := Subtype.ext hm.2.2
    rw [this]; simp only [map_sub, map_add, map_mul]; rw [hres3]
  dsimp [res125Fun]
  rw [hmul0, hmul1, hmul2]
  have h3 := alpha5_cube
  have h4 : alpha5 ^ 4 = 3 * alpha5 ^ 2 - alpha5 - 1 := by
    linear_combination (alpha5 - 1) * h3
  simp only [map_add, map_sub, map_mul, map_ofNat]
  linear_combination -((AdjoinRoot.of fCubic5 r1 * AdjoinRoot.of fCubic5 s2 +
    AdjoinRoot.of fCubic5 r2 * AdjoinRoot.of fCubic5 s1) * h3) -
    ((AdjoinRoot.of fCubic5 r2 * AdjoinRoot.of fCubic5 s2) * h4)

lemma vKFun_mul_eq_one {x y : KExt.{u}} (hx : vKFun x = 1) (hy : vKFun y = 1) :
    vKFun (x * y) = 1 := by
  have hle : vKFun (x * y) ≤ 1 := vKFun_mul_le_one hx.le hy.le
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have h0 : res125Fun (x * y) hle = 0 := (res125Fun_eq_zero_iff hle).mpr hlt
  rw [res125Fun_mul hx.le hy.le, mul_eq_zero] at h0
  rcases h0 with h | h
  · exact absurd ((res125Fun_eq_zero_iff hx.le).mp h) (by rw [hx]; exact lt_irrefl _)
  · exact absurd ((res125Fun_eq_zero_iff hy.le).mp h) (by rw [hy]; exact lt_irrefl _)

lemma vKFun_mul (x y : KExt.{u}) : vKFun (x * y) = vKFun x * vKFun y := by
  by_cases hx : x = 0
  · subst hx; simp [vKFun_zero]
  by_cases hy : y = 0
  · subst hy; simp [vKFun_zero]
  have hxne : vKFun x ≠ 0 := mt (vKFun_eq_zero_iff x).mp hx
  have hyne : vKFun y ≠ 0 := mt (vKFun_eq_zero_iff y).mp hy
  obtain ⟨kx, hax'⟩ := eq_expZ_of_ne_zero hxne
  obtain ⟨ky, hay'⟩ := eq_expZ_of_ne_zero hyne
  let x' : KExt.{u} := algebraMap FBase KExt (piF ^ kx) * x
  let y' : KExt.{u} := algebraMap FBase KExt (piF ^ ky) * y
  have hx' : vKFun x' = 1 := by
    rw [vKFun_smul, vF_piF_pow, hax', ← expZ_add, neg_add_cancel, expZ_zero]
  have hy' : vKFun y' = 1 := by
    rw [vKFun_smul, vF_piF_pow, hay', ← expZ_add, neg_add_cancel, expZ_zero]
  have hxy' : vKFun (x' * y') = 1 := vKFun_mul_eq_one hx' hy'
  have heq : x' * y' = algebraMap FBase KExt (piF ^ (kx + ky)) * (x * y) := by
    dsimp [x', y']
    rw [zpow_add₀ piF_ne_zero, map_mul]
    ring
  rw [heq, vKFun_smul, vF_piF_pow] at hxy'
  have hinv : expZ (kx + ky) * (expZ (-(kx + ky)) * vKFun (x * y)) = vKFun (x * y) := by
    rw [← mul_assoc, ← expZ_add, add_neg_cancel, expZ_zero, one_mul]
  calc vKFun (x * y)
      = expZ (kx + ky) * (expZ (-(kx + ky)) * vKFun (x * y)) := hinv.symm
    _ = expZ (kx + ky) * 1 := by rw [hxy']
    _ = expZ (kx + ky) := mul_one _
    _ = vKFun x * vKFun y := by rw [hax', hay', expZ_add]

noncomputable def vK : DiscreteValuation KExt.{u} where
  toFun := vKFun
  map_zero' := vKFun_zero
  map_one' := vKFun_one
  map_mul' := vKFun_mul
  map_add_le_max' := vKFun_add_le

lemma vK_surjective : Function.Surjective vK.{u} := by
  intro g
  by_cases hg : g = 0
  · subst hg; exact ⟨0, vK.map_zero⟩
  · obtain ⟨k, rfl⟩ := eq_expZ_of_ne_zero hg
    refine ⟨algebraMap FBase KExt (piF ^ (-k)), ?_⟩
    change vKFun (algebraMap FBase KExt (piF ^ (-k))) = expZ k
    rw [vKFun_algebraMap, vF_piF_pow, neg_neg]

lemma vK_comap_aut (σ : KExt.{u} ≃ₐ[FBase.{u}] KExt.{u}) :
    vK.comap σ.toRingHom = vK := by
  have hroot : Polynomial.aeval (σ alphaK) fCubic.{u} = 0 := by
    rw [← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply]
    have h0 : Polynomial.aeval alphaK.{u} fCubic.{u} = 0 := by
      rw [alphaK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [h0, map_zero]
  have hfac : (σ alphaK - alphaK) * (σ alphaK - betaK) * (σ alphaK - gammaK) = 0 := by
    have heval := congrArg (Polynomial.eval (σ alphaK)) fCubic_map_eq_prod.{u}
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, hroot] at heval
    simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using heval.symm
  have hv_alpha_std : vK alphaK.{u} ≤ 1 ∧ vK betaK.{u} ≤ 1 ∧ vK gammaK.{u} ≤ 1 := by
    refine ⟨?_, ?_, ?_⟩
    · have hc := coords_of_eq (x := alphaK.{u}) (a₀ := 0) (a₁ := 1) (a₂ := 0) (by simp)
      change vKFun alphaK ≤ 1
      dsimp [vKFun]; rw [hc.1, hc.2.1, hc.2.2]; simp
    · have hc := coords_of_eq (x := betaK.{u}) (a₀ := -2) (a₁ := 0) (a₂ := 1)
        (by dsimp [betaK]; rw [map_neg, map_ofNat, map_zero, zero_mul, add_zero, map_one, one_mul]; ring)
      change vKFun betaK ≤ 1
      dsimp [vKFun]; rw [hc.1, hc.2.1, hc.2.2, vF.map_neg, map_zero, map_one]
      exact max_le (vF_intCast_le_one.{u} 2) (max_le zero_le le_rfl)
    · have hc := coords_of_eq (x := gammaK.{u}) (a₀ := 1) (a₁ := -1) (a₂ := -1)
        (by dsimp [gammaK]; rw [map_one, map_neg, map_one]; ring)
      change vKFun gammaK ≤ 1
      dsimp [vKFun]; rw [hc.1, hc.2.1, hc.2.2, map_one, vF.map_neg, map_one]
      simp
  have hv_alpha : vK (σ alphaK) ≤ 1 := by
    rcases mul_eq_zero.mp hfac with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · rw [sub_eq_zero.mp h1']; exact hv_alpha_std.1
      · rw [sub_eq_zero.mp h2']; exact hv_alpha_std.2.1
    · rw [sub_eq_zero.mp h3']; exact hv_alpha_std.2.2
  have hle_any : ∀ (τ : KExt.{u} ≃ₐ[FBase.{u}] KExt.{u}),
      vK (τ alphaK) ≤ 1 → ∀ x : KExt.{u}, vK (τ x) ≤ vK x := by
    intro τ hτα x
    have hτ2 : vK (τ alphaK ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hτα 2
    have hmap : τ x = algebraMap FBase KExt (c0 x) +
        algebraMap FBase KExt (c1 x) * τ alphaK +
        algebraMap FBase KExt (c2 x) * τ alphaK ^ 2 := by
      conv_lhs => rw [eq_coords x]
      simp only [map_add, map_mul, map_pow, AlgEquiv.commutes]
    rw [hmap]
    have ht0 : vK (algebraMap FBase KExt (c0 x)) ≤ vK x := by
      change vKFun (algebraMap FBase KExt (c0 x)) ≤ vKFun x
      rw [vKFun_algebraMap]; exact le_max_left _ _
    have ht1 : vK (algebraMap FBase KExt (c1 x) * τ alphaK) ≤ vK x := by
      rw [map_mul]
      have hc1 : vK (algebraMap FBase KExt (c1 x)) ≤ vK x := by
        change vKFun (algebraMap FBase KExt (c1 x)) ≤ vKFun x
        rw [vKFun_algebraMap]; exact (le_max_left _ _).trans (le_max_right _ _)
      exact (mul_le_mul_of_nonneg_left hτα zero_le).trans (by simpa using hc1)
    have ht2 : vK (algebraMap FBase KExt (c2 x) * τ alphaK ^ 2) ≤ vK x := by
      rw [map_mul]
      have hc2 : vK (algebraMap FBase KExt (c2 x)) ≤ vK x := by
        change vKFun (algebraMap FBase KExt (c2 x)) ≤ vKFun x
        rw [vKFun_algebraMap]; exact (le_max_right _ _).trans (le_max_right _ _)
      exact (mul_le_mul_of_nonneg_left hτ2 zero_le).trans (by simpa using hc2)
    exact (vK.map_add _ _).trans (max_le ((vK.map_add _ _).trans (max_le ht0 ht1)) ht2)
  have hv_alpha_inv : vK (σ.symm alphaK) ≤ 1 := by
    have hroot' : Polynomial.aeval (σ.symm alphaK) fCubic.{u} = 0 := by
      rw [← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply]
      have h0 : Polynomial.aeval alphaK.{u} fCubic.{u} = 0 := by
        rw [alphaK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rw [h0, map_zero]
    have hfac' : (σ.symm alphaK - alphaK) * (σ.symm alphaK - betaK) * (σ.symm alphaK - gammaK) = 0 := by
      have heval := congrArg (Polynomial.eval (σ.symm alphaK)) fCubic_map_eq_prod.{u}
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, hroot'] at heval
      simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using heval.symm
    rcases mul_eq_zero.mp hfac' with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · rw [sub_eq_zero.mp h1']; exact hv_alpha_std.1
      · rw [sub_eq_zero.mp h2']; exact hv_alpha_std.2.1
    · rw [sub_eq_zero.mp h3']; exact hv_alpha_std.2.2
  ext x
  change vK (σ x) = vK x
  refine le_antisymm (hle_any σ hv_alpha x) ?_
  have hback := hle_any σ.symm hv_alpha_inv (σ x)
  simpa using hback

/- ============================================================================
   Section 3: Cubic Newton/Hensel in vK.Completion and Gal(L/F) ~= Z/9
   ============================================================================ -/

def f125TupleMul (p q : ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 :=
  let (a0, a1, a2) := p
  let (b0, b1, b2) := q
  (a0 * b0 + a1 * b2 + a2 * b1 - a2 * b2,
   a0 * b1 + a1 * b0 + 2 * (a1 * b2 + a2 * b1) - a2 * b2,
   a0 * b2 + a1 * b1 + a2 * b0 - a1 * b2 - a2 * b1 + 3 * (a2 * b2))

def f125TupleAdd (p q : ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)

def f125TupleScale (c : ZMod 5) (p : ZMod 5 × ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 :=
  (c * p.1, c * p.2.1, c * p.2.2)

def simpleRootTable (a b : ZMod 5) : ZMod 5 × ZMod 5 × ZMod 5 :=
  match a.val, b.val with
  | 0, 1 => (4, 0, 0)
  | 0, 2 => (2, 0, 0)
  | 0, 3 => (3, 0, 0)
  | 0, 4 => (1, 0, 0)
  | 1, 0 => (0, 0, 0)
  | 1, 1 => (0, 0, 4)
  | 1, 2 => (4, 0, 0)
  | 1, 3 => (1, 0, 0)
  | 1, 4 => (0, 0, 1)
  | 2, 0 => (0, 0, 0)
  | 2, 1 => (2, 1, 3)
  | 2, 2 => (3, 0, 0)
  | 2, 3 => (2, 0, 0)
  | 2, 4 => (1, 3, 1)
  | 3, 0 => (0, 0, 0)
  | 3, 1 => (1, 0, 0)
  | 3, 2 => (1, 3, 4)
  | 3, 3 => (3, 4, 1)
  | 3, 4 => (4, 0, 0)
  | 4, 0 => (0, 0, 0)
  | 4, 1 => (3, 0, 0)
  | 4, 2 => (0, 0, 2)
  | 4, 3 => (0, 0, 3)
  | 4, 4 => (2, 0, 0)
  | _, _ => (0, 0, 0)

def tupleToF125 (p : ZMod 5 × ZMod 5 × ZMod 5) : F125 :=
  algebraMap (ZMod 5) F125 p.1 + algebraMap (ZMod 5) F125 p.2.1 * alpha5 +
    algebraMap (ZMod 5) F125 p.2.2 * alpha5 ^ 2

lemma tupleToF125_add (p q : ZMod 5 × ZMod 5 × ZMod 5) :
    tupleToF125 (f125TupleAdd p q) = tupleToF125 p + tupleToF125 q := by
  dsimp [tupleToF125, f125TupleAdd]
  simp only [map_add]
  ring

lemma tupleToF125_scale (c : ZMod 5) (p : ZMod 5 × ZMod 5 × ZMod 5) :
    tupleToF125 (f125TupleScale c p) = algebraMap (ZMod 5) F125 c * tupleToF125 p := by
  dsimp [tupleToF125, f125TupleScale]
  simp only [map_mul]
  ring

lemma tupleToF125_mul (p q : ZMod 5 × ZMod 5 × ZMod 5) :
    tupleToF125 (f125TupleMul p q) = tupleToF125 p * tupleToF125 q := by
  rcases p with ⟨a0, a1, a2⟩
  rcases q with ⟨b0, b1, b2⟩
  dsimp [tupleToF125, f125TupleMul]
  have h3 := alpha5_cube
  have h4 : alpha5 ^ 4 = 3 * alpha5 ^ 2 - alpha5 - 1 := by linear_combination (alpha5 - 1) * h3
  simp only [map_add, map_sub, map_mul, map_ofNat]
  linear_combination -((AdjoinRoot.of fCubic5 a1 * AdjoinRoot.of fCubic5 b2 +
    AdjoinRoot.of fCubic5 a2 * AdjoinRoot.of fCubic5 b1) * h3) -
    ((AdjoinRoot.of fCubic5 a2 * AdjoinRoot.of fCubic5 b2) * h4)

lemma tupleToF125_eq_zero_iff (p : ZMod 5 × ZMod 5 × ZMod 5) :
    tupleToF125 p = 0 ↔ p = (0, 0, 0) := by
  rcases p with ⟨a0, a1, a2⟩
  constructor
  · intro h
    obtain ⟨h0, h1, h2⟩ := f125_basis_inj h
    exact Prod.ext h0 (Prod.ext h1 h2)
  · intro h
    rcases Prod.mk.inj h with ⟨rfl, h23⟩
    rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
    simp [tupleToF125]

lemma simpleRootTable_spec (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    let r := simpleRootTable a b
    let r2 := f125TupleMul r r
    let r3 := f125TupleMul r2 r
    f125TupleAdd (f125TupleAdd r3 (f125TupleScale a r)) (b, 0, 0) = (0, 0, 0) ∧
    f125TupleAdd (f125TupleScale 3 r2) (a, 0, 0) ≠ (0, 0, 0) := by
  revert a b hab
  decide

lemma exists_simple_root_F125 (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ r : ZMod 5 × ZMod 5 × ZMod 5,
      tupleToF125 r ^ 3 + algebraMap (ZMod 5) F125 a * tupleToF125 r +
        algebraMap (ZMod 5) F125 b = 0 ∧
      3 * tupleToF125 r ^ 2 + algebraMap (ZMod 5) F125 a ≠ 0 := by
  refine ⟨simpleRootTable a b, ?_, ?_⟩
  · have h := (simpleRootTable_spec a b hab).1
    have h0 := congrArg tupleToF125 h
    rw [tupleToF125_add, tupleToF125_add, tupleToF125_mul, tupleToF125_mul,
        tupleToF125_scale] at h0
    have hz : tupleToF125 (0, 0, 0) = 0 := by simp [tupleToF125]
    have hb : tupleToF125 (b, 0, 0) = algebraMap (ZMod 5) F125 b := by simp [tupleToF125]
    rw [hz, hb] at h0
    linear_combination h0
  · have h := (simpleRootTable_spec a b hab).2
    intro hzero
    apply h
    rw [← tupleToF125_eq_zero_iff, tupleToF125_add, tupleToF125_scale, tupleToF125_mul]
    have ha : tupleToF125 (a, 0, 0) = algebraMap (ZMod 5) F125 a := by simp [tupleToF125]
    have h3 : algebraMap (ZMod 5) F125 (3 : ZMod 5) = 3 := map_ofNat _ 3
    rw [ha, h3]
    linear_combination hzero

/- 6-case Z_5 cubic discriminant lemma over FBase -/

lemma cubic_discriminant_forces_unit {a b d : FBase.{u}}
    (ha : vF a ≤ 1) (hb : vF b ≤ 1)
    (hmin : ¬ (vF a ≤ expZ (-2) ∧ vF b ≤ expZ (-3)))
    (hdisc : d ^ 2 = -4 * a ^ 3 - 27 * b ^ 2) :
    vF a = 1 ∨ vF b = 1 := by
  by_contra hboth
  push Not at hboth
  have ha_lt : vF a < 1 := lt_of_le_of_ne ha hboth.1
  have hb_lt : vF b < 1 := lt_of_le_of_ne hb hboth.2
  have hv4 : vF.{u} (-4 : FBase.{u}) = 1 := by
    rw [vF.map_neg]
    refine le_antisymm (vF_intCast_le_one.{u} 4) ?_
    by_contra hlt
    push Not at hlt
    have h0 : res5F ⟨((4 : ℤ) : FBase.{u}), vF_intCast_le_one.{u} 4⟩ = 0 :=
      (res5F_eq_zero_iff _).mpr (by simpa using hlt)
    rw [res5F_intCast.{u} 4] at h0
    exact (by decide : ((4 : ℤ) : ZMod 5) ≠ 0) h0
  have hv27 : vF.{u} (-27 : FBase.{u}) = 1 := by
    rw [vF.map_neg]
    refine le_antisymm (vF_intCast_le_one.{u} 27) ?_
    by_contra hlt
    push Not at hlt
    have h0 : res5F ⟨((27 : ℤ) : FBase.{u}), vF_intCast_le_one.{u} 27⟩ = 0 :=
      (res5F_eq_zero_iff _).mpr (by simpa using hlt)
    rw [res5F_intCast.{u} 27] at h0
    exact (by decide : ((27 : ℤ) : ZMod 5) ≠ 0) h0
  have ha_le1 : vF a ≤ expZ (-1) := by
    by_cases h0 : vF a = 0
    · rw [h0]; exact zero_le
    · obtain ⟨ka, hka⟩ := eq_expZ_of_ne_zero h0
      rw [hka, ← expZ_zero, expZ_lt_iff] at ha_lt
      rw [hka, expZ_le_iff]; omega
  have hb_le1 : vF b ≤ expZ (-1) := by
    by_cases h0 : vF b = 0
    · rw [h0]; exact zero_le
    · obtain ⟨kb, hkb⟩ := eq_expZ_of_ne_zero h0
      rw [hkb, ← expZ_zero, expZ_lt_iff] at hb_lt
      rw [hkb, expZ_le_iff]; omega
  have h_b_dom : ∀ (k : ℤ), vF b = expZ (-k) → vF (a ^ 3) < vF (b ^ 2) → False := by
    intro k hbk hlt
    have hbne : b ≠ 0 := by
      intro h; rw [h, map_zero] at hbk; exact (expZ_ne_zero (-k)) hbk.symm
    let t : FBase.{u} := d / b
    have ht_sq : t ^ 2 = -27 - 4 * (a ^ 3 / b ^ 2) := by
      dsimp [t]
      field_simp [hbne]
      linear_combination hdisc
    have hfrac_lt : vF (4 * (a ^ 3 / b ^ 2)) < 1 := by
      rw [map_mul, map_div₀]
      have h4le : vF.{u} (4 : FBase.{u}) ≤ 1 := vF_intCast_le_one.{u} 4
      have hdiv : vF (a ^ 3) / vF (b ^ 2) < 1 := by
        have hbp : (0 : WithZero (Multiplicative ℤ)) < vF (b ^ 2) := by
          rw [map_pow, hbk, expZ_pow]
          exact expZ_pos _
        exact (div_lt_one₀ hbp).mpr hlt
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h4le zero_le) (by simpa using hdiv)
    have ht_le : vF t ≤ 1 := by
      have hsq_le : vF (t ^ 2) ≤ 1 := by
        rw [ht_sq]
        have h27le : vF.{u} (-27 : FBase.{u}) ≤ 1 := by rw [hv27]
        exact (vF.map_sub _ _).trans (max_le h27le hfrac_lt.le)
      rw [map_pow] at hsq_le
      by_contra hgt
      push Not at hgt
      have h1 : (1 : WithZero (Multiplicative ℤ)) < vF t ^ 2 := by
        rw [sq]; exact one_lt_mul_of_lt_of_le hgt hgt.le
      exact not_lt_of_ge hsq_le h1
    have h27_le : vF.{u} (-27 : FBase.{u}) ≤ 1 := by rw [hv27]
    have hsub_eq : (⟨t, ht_le⟩ : vF.{u}.integer) ^ 2 =
        ⟨-27, h27_le⟩ - ⟨4 * (a ^ 3 / b ^ 2), hfrac_lt.le⟩ := Subtype.ext ht_sq
    have hres := congrArg res5F hsub_eq
    rw [map_pow, map_sub, (res5F_eq_zero_iff ⟨4 * (a ^ 3 / b ^ 2), hfrac_lt.le⟩).mpr hfrac_lt, sub_zero] at hres
    have hres27 : res5F ⟨-27, h27_le⟩ = (-27 : ZMod 5) := by simpa using res5F_intCast.{u} (-27)
    rw [hres27] at hres
    have hnosq : ∀ z : ZMod 5, z ^ 2 ≠ (-27 : ZMod 5) := by decide
    exact hnosq (res5F ⟨t, ht_le⟩) hres
  by_cases ha_eq1 : vF a = expZ (-1)
  · by_cases hb_eq1 : vF b = expZ (-1)
    · refine h_b_dom 1 hb_eq1 ?_
      rw [map_pow, map_pow, ha_eq1, hb_eq1, expZ_pow, expZ_pow, expZ_lt_iff]
      omega
    · have hb_le2 : vF b ≤ expZ (-2) := by
        by_cases h0 : vF b = 0
        · rw [h0]; exact zero_le
        · obtain ⟨kb, hkb⟩ := eq_expZ_of_ne_zero h0
          rw [hkb, expZ_le_iff] at hb_le1
          have hne : kb ≠ -1 := fun h => hb_eq1 (by rw [hkb, h])
          rw [hkb, expZ_le_iff]; omega
      have hlt : vF (-27 * b ^ 2) < vF (-4 * a ^ 3) := by
        rw [map_mul, map_mul, hv4, hv27, one_mul, one_mul, map_pow, map_pow, ha_eq1, expZ_pow]
        have hb2 : vF b ^ 2 ≤ expZ (-4) := by
          have h1 := pow_le_pow_left' hb_le2 2
          rwa [expZ_pow] at h1
        exact lt_of_le_of_lt hb2 ((expZ_lt_iff _ _).mpr (by omega))
      have hd2 : vF (d ^ 2) = expZ (-3) := by
        have hsum : -4 * a ^ 3 - 27 * b ^ 2 = (-4 * a ^ 3) + (-27 * b ^ 2) := by ring
        rw [hdisc, hsum, vF.map_add_eq_of_lt_left hlt, map_mul, hv4, one_mul, map_pow, ha_eq1, expZ_pow]
        rfl
      by_cases hd0 : vF d = 0
      · rw [map_pow, hd0, zero_pow (by decide)] at hd2
        exact (expZ_ne_zero (-3)) hd2.symm
      · obtain ⟨kd, hkd⟩ := eq_expZ_of_ne_zero hd0
        rw [map_pow, hkd, expZ_pow, expZ_inj] at hd2
        omega
  · have ha_le2 : vF a ≤ expZ (-2) := by
      by_cases h0 : vF a = 0
      · rw [h0]; exact zero_le
      · obtain ⟨ka, hka⟩ := eq_expZ_of_ne_zero h0
        rw [hka, expZ_le_iff] at ha_le1
        have hne : ka ≠ -1 := fun h => ha_eq1 (by rw [hka, h])
        rw [hka, expZ_le_iff]; omega
    have ha3_le6 : vF (a ^ 3) ≤ expZ (-6) := by
      rw [map_pow]
      have h1 := pow_le_pow_left' ha_le2 3
      rwa [expZ_pow] at h1
    have hb_gt3 : expZ (-3) < vF b := by
      by_contra hle3
      push Not at hle3
      exact hmin ⟨ha_le2, hle3⟩
    by_cases hb0 : vF b = 0
    · rw [hb0] at hb_gt3; exact not_lt_of_ge zero_le hb_gt3
    · obtain ⟨kb, hkb⟩ := eq_expZ_of_ne_zero hb0
      rw [hkb, expZ_le_iff] at hb_le1
      rw [hkb, expZ_lt_iff] at hb_gt3
      have hcases : kb = -1 ∨ kb = -2 := by omega
      rcases hcases with h1 | h2
      · refine h_b_dom 1 (by rw [hkb, h1]) ?_
        refine lt_of_le_of_lt ha3_le6 ?_
        rw [map_pow, hkb, expZ_pow, expZ_lt_iff]; omega
      · refine h_b_dom 2 (by rw [hkb, h2]) ?_
        refine lt_of_le_of_lt ha3_le6 ?_
        rw [map_pow, hkb, expZ_pow, expZ_lt_iff]; omega

/- Cubic Newton/Hensel iteration in vK.Completion -/

lemma newton_root_in_completion (a b : FBase.{u}) (ha : vF a ≤ 1) (hb : vF b ≤ 1)
    (hunit : vF a = 1 ∨ vF b = 1) :
    let emb : KExt.{u} →+* vK.{u}.Completion :=
      (UniformSpace.Completion.coeRingHom : WithVal vK.{u} →+* vK.{u}.Completion).comp
        (WithVal.equiv vK.{u}).symm.toRingHom
    let ιF : FBase.{u} →+* vK.{u}.Completion := emb.comp (algebraMap FBase KExt)
    ∃ ρ : vK.{u}.Completion, ρ ^ 3 + ιF a * ρ + ιF b = 0 := by
  intro emb ιF
  have hab5 : res5F ⟨a, ha⟩ ≠ 0 ∨ res5F ⟨b, hb⟩ ≠ 0 := by
    rcases hunit with ha1 | hb1
    · left; intro h; have := (res5F_eq_zero_iff ⟨a, ha⟩).mp h; rw [ha1] at this; exact lt_irrefl _ this
    · right; intro h; have := (res5F_eq_zero_iff ⟨b, hb⟩).mp h; rw [hb1] at this; exact lt_irrefl _ this
  obtain ⟨r, hr0, hr'⟩ := exists_simple_root_F125 (res5F ⟨a, ha⟩) (res5F ⟨b, hb⟩) hab5
  let liftZ5 : ZMod 5 → FBase.{u} := fun t => (t.val : FBase.{u})
  have hlift_le : ∀ t : ZMod 5, vF (liftZ5 t) ≤ 1 := fun t => by
    have : liftZ5 t = ((t.val : ℤ) : FBase.{u}) := by simp [liftZ5]
    rw [this]; exact vF_intCast_le_one.{u} (t.val : ℤ)
  have hlift_res : ∀ t : ZMod 5, res5F ⟨liftZ5 t, hlift_le t⟩ = t := fun t => by
    have : (⟨liftZ5 t, hlift_le t⟩ : vF.{u}.integer) =
        ⟨((t.val : ℤ) : FBase.{u}), vF_intCast_le_one.{u} (t.val : ℤ)⟩ := Subtype.ext (by simp [liftZ5])
    rw [this, res5F_intCast.{u}]
    simp
  let x0K : KExt.{u} :=
    algebraMap FBase KExt (liftZ5 r.1) +
    algebraMap FBase KExt (liftZ5 r.2.1) * alphaK +
    algebraMap FBase KExt (liftZ5 r.2.2) * alphaK ^ 2
  have hx0_coords := coords_of_eq (x := x0K) (a₀ := liftZ5 r.1) (a₁ := liftZ5 r.2.1)
    (a₂ := liftZ5 r.2.2) rfl
  have hx0_le : vK x0K ≤ 1 := by
    change vKFun x0K ≤ 1
    dsimp [vKFun]
    rw [hx0_coords.1, hx0_coords.2.1, hx0_coords.2.2]
    exact max_le (hlift_le _) (max_le (hlift_le _) (hlift_le _))
  have hx0_res : res125Fun x0K hx0_le = tupleToF125 r := by
    dsimp [res125Fun, tupleToF125]
    have e0 : (⟨c0 x0K, (le_max_left _ _).trans hx0_le⟩ : vF.{u}.integer) =
        ⟨liftZ5 r.1, hlift_le r.1⟩ := Subtype.ext hx0_coords.1
    have e1 : (⟨c1 x0K, ((le_max_left _ _).trans (le_max_right _ _)).trans hx0_le⟩ : vF.{u}.integer) =
        ⟨liftZ5 r.2.1, hlift_le r.2.1⟩ := Subtype.ext hx0_coords.2.1
    have e2 : (⟨c2 x0K, ((le_max_right _ _).trans (le_max_right _ _)).trans hx0_le⟩ : vF.{u}.integer) =
        ⟨liftZ5 r.2.2, hlift_le r.2.2⟩ := Subtype.ext hx0_coords.2.2
    rw [e0, e1, e2, hlift_res, hlift_res, hlift_res]
  have hres125_alg : ∀ (y : FBase.{u}) (hy : vF y ≤ 1),
      res125Fun (algebraMap FBase KExt y) (by rwa [vKFun_algebraMap]) =
      algebraMap (ZMod 5) F125 (res5F ⟨y, hy⟩) := by
    intro y hy
    have hc := coords_of_eq (x := algebraMap FBase KExt y) (a₀ := y) (a₁ := 0) (a₂ := 0) (by simp)
    have hyK : vKFun (algebraMap FBase KExt y) ≤ 1 := by rwa [vKFun_algebraMap]
    dsimp only [res125Fun]
    have e0 : res5F ⟨c0 (algebraMap FBase KExt y), (le_max_left _ _).trans hyK⟩ = res5F ⟨y, hy⟩ :=
      congrArg res5F (Subtype.ext hc.1)
    have e1 : res5F ⟨c1 (algebraMap FBase KExt y), ((le_max_left _ _).trans (le_max_right _ _)).trans hyK⟩ = 0 :=
      (congrArg res5F (Subtype.ext hc.2.1 :
        (⟨c1 (algebraMap FBase KExt y), ((le_max_left _ _).trans (le_max_right _ _)).trans hyK⟩ :
          vF.{u}.integer) = 0)).trans res5F.{u}.map_zero
    have e2 : res5F ⟨c2 (algebraMap FBase KExt y), ((le_max_right _ _).trans (le_max_right _ _)).trans hyK⟩ = 0 :=
      (congrArg res5F (Subtype.ext hc.2.2 :
        (⟨c2 (algebraMap FBase KExt y), ((le_max_right _ _).trans (le_max_right _ _)).trans hyK⟩ :
          vF.{u}.integer) = 0)).trans res5F.{u}.map_zero
    rw [e0, e1, e2]
    simp
  have hres125_congr : ∀ {x y : KExt.{u}} (hxy : x = y) (hx : vKFun x ≤ 1) (hy : vKFun y ≤ 1),
      res125Fun x hx = res125Fun y hy := by
    rintro x _ rfl _ _; rfl
  have hres125_add : ∀ (x y : KExt.{u}) (hx : vKFun x ≤ 1) (hy : vKFun y ≤ 1),
      res125Fun (x + y) ((vKFun_add_le x y).trans (max_le hx hy)) =
      res125Fun x hx + res125Fun y hy := by
    intro x y hx hy
    have hc := coords_add x y
    dsimp [res125Fun]
    have hxy := (vKFun_add_le x y).trans (max_le hx hy)
    have e0 : res5F ⟨c0 (x + y), (le_max_left _ _).trans hxy⟩ =
        res5F ⟨c0 x, (le_max_left _ _).trans hx⟩ + res5F ⟨c0 y, (le_max_left _ _).trans hy⟩ := by
      rw [← map_add]; congr 1; exact Subtype.ext hc.1
    have e1 : res5F ⟨c1 (x + y), ((le_max_left _ _).trans (le_max_right _ _)).trans hxy⟩ =
        res5F ⟨c1 x, ((le_max_left _ _).trans (le_max_right _ _)).trans hx⟩ +
        res5F ⟨c1 y, ((le_max_left _ _).trans (le_max_right _ _)).trans hy⟩ := by
      rw [← map_add]; congr 1; exact Subtype.ext hc.2.1
    have e2 : res5F ⟨c2 (x + y), ((le_max_right _ _).trans (le_max_right _ _)).trans hxy⟩ =
        res5F ⟨c2 x, ((le_max_right _ _).trans (le_max_right _ _)).trans hx⟩ +
        res5F ⟨c2 y, ((le_max_right _ _).trans (le_max_right _ _)).trans hy⟩ := by
      rw [← map_add]; congr 1; exact Subtype.ext hc.2.2
    rw [e0, e1, e2]
    simp only [map_add]
    ring
  let gK : KExt.{u} := x0K ^ 3 + algebraMap FBase KExt a * x0K + algebraMap FBase KExt b
  let g'K : KExt.{u} := 3 * x0K ^ 2 + algebraMap FBase KExt a
  have haK_le : vKFun (algebraMap FBase KExt a) ≤ 1 := by rw [vKFun_algebraMap]; exact ha
  have hbK_le : vKFun (algebraMap FBase KExt b) ≤ 1 := by rw [vKFun_algebraMap]; exact hb
  have h3K_le : vKFun (3 : KExt.{u}) ≤ 1 := by
    have : (3 : KExt.{u}) = algebraMap FBase KExt (3 : FBase.{u}) :=
      (map_ofNat (algebraMap FBase KExt) 3).symm
    rw [this, vKFun_algebraMap]; exact vF_intCast_le_one.{u} 3
  have hx02_le : vKFun (x0K ^ 2) ≤ 1 := by
    rw [sq]; exact vKFun_mul_le_one hx0_le hx0_le
  have hx03_le : vKFun (x0K ^ 3) ≤ 1 := by
    rw [pow_succ]; exact vKFun_mul_le_one hx02_le hx0_le
  have hgK_le : vKFun gK ≤ 1 :=
    (vKFun_add_le _ _).trans (max_le ((vKFun_add_le _ _).trans
      (max_le hx03_le (vKFun_mul_le_one haK_le hx0_le))) hbK_le)
  have hg'K_le : vKFun g'K ≤ 1 :=
    (vKFun_add_le _ _).trans (max_le (vKFun_mul_le_one h3K_le hx02_le) haK_le)
  have hgK_lt : vK gK < 1 := by
    refine (res125Fun_eq_zero_iff hgK_le).mp ?_
    change res125Fun (x0K ^ 3 + algebraMap FBase KExt a * x0K + algebraMap FBase KExt b) hgK_le = 0
    rw [hres125_add _ _ ((vKFun_add_le _ _).trans (max_le hx03_le (vKFun_mul_le_one haK_le hx0_le))) hbK_le,
        hres125_add _ _ hx03_le (vKFun_mul_le_one haK_le hx0_le)]
    have hpow3 : res125Fun (x0K ^ 3) hx03_le = tupleToF125 r ^ 3 := by
      rw [hres125_congr (show x0K ^ 3 = (x0K * x0K) * x0K by ring) hx03_le
            (vKFun_mul_le_one (vKFun_mul_le_one hx0_le hx0_le) hx0_le),
          res125Fun_mul (vKFun_mul_le_one hx0_le hx0_le) hx0_le, res125Fun_mul hx0_le hx0_le, hx0_res]
      ring
    rw [hpow3, res125Fun_mul haK_le hx0_le, hres125_alg a ha, hres125_alg b hb, hx0_res]
    exact hr0
  have hg'K_eq1 : vK g'K = 1 := by
    refine le_antisymm hg'K_le ?_
    by_contra hlt
    push Not at hlt
    have h0 := (res125Fun_eq_zero_iff hg'K_le).mpr hlt
    change res125Fun (3 * x0K ^ 2 + algebraMap FBase KExt a) hg'K_le = 0 at h0
    rw [hres125_add _ _ (vKFun_mul_le_one h3K_le hx02_le) haK_le,
        res125Fun_mul h3K_le hx02_le, hres125_alg a ha] at h0
    have hpow2 : res125Fun (x0K ^ 2) hx02_le = tupleToF125 r ^ 2 := by
      rw [hres125_congr (show x0K ^ 2 = x0K * x0K by ring) hx02_le (vKFun_mul_le_one hx0_le hx0_le),
          res125Fun_mul hx0_le hx0_le, hx0_res]
      ring
    have hres3 : res125Fun (3 : KExt.{u}) h3K_le = 3 := by
      have heq3 : (3 : KExt.{u}) = algebraMap FBase KExt (3 : FBase.{u}) :=
        (map_ofNat (algebraMap FBase KExt) 3).symm
      have h3res : res5F ⟨(3 : FBase.{u}), vF_intCast_le_one.{u} 3⟩ = (3 : ZMod 5) := by
        simpa using res5F_intCast.{u} 3
      have h3v : res125Fun (algebraMap FBase KExt (3 : FBase.{u}))
          (by rw [vKFun_algebraMap]; exact vF_intCast_le_one.{u} 3) = 3 := by
        rw [hres125_alg (3 : FBase.{u}) (vF_intCast_le_one.{u} 3), h3res, map_ofNat]
      exact (hres125_congr heq3 h3K_le _).trans h3v
    rw [hpow2, hres3] at h0
    exact hr' h0
  let w : Valuation vK.{u}.Completion (WithZero (Multiplicative ℤ)) := Valued.v
  have hw_emb : ∀ z : KExt.{u}, w (emb z) = vK z := fun z => by
    change Valued.v ((UniformSpace.Completion.coeRingHom : WithVal vK →+* vK.Completion)
      ((WithVal.equiv vK).symm z)) = vK z
    exact Valued.valuedCompletion_apply ((WithVal.equiv vK).symm z)
  have hw_int : ∀ m : ℤ, w (m : vK.{u}.Completion) ≤ 1 := fun m => by
    have : (m : vK.{u}.Completion) = emb (algebraMap FBase KExt (m : FBase.{u})) := by simp
    rw [this, hw_emb]
    change vKFun (algebraMap FBase KExt (m : FBase.{u})) ≤ 1
    rw [vKFun_algebraMap]
    exact vF_intCast_le_one.{u} m
  let A : vK.{u}.Completion := ιF a
  let B : vK.{u}.Completion := ιF b
  let g : vK.{u}.Completion → vK.{u}.Completion := fun z => z ^ 3 + A * z + B
  let g' : vK.{u}.Completion → vK.{u}.Completion := fun z => 3 * z ^ 2 + A
  let step : vK.{u}.Completion → vK.{u}.Completion := fun z => z - g z / g' z
  let seq : ℕ → vK.{u}.Completion := fun n => Nat.rec (emb x0K) (fun _ y => step y) n
  have hseq0 : seq 0 = emb x0K := rfl
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) := fun _ => rfl
  have hg0_le : w (g (seq 0)) ≤ expZ (-1) := by
    have heq : g (seq 0) = emb gK := by
      dsimp [g, gK, A, B, ιF]
      rw [hseq0]
      simp [map_add, map_mul, map_pow]
    rw [heq, hw_emb]
    by_cases hv0 : vK gK = 0
    · rw [hv0]; exact zero_le
    · obtain ⟨kg, hkg⟩ := eq_expZ_of_ne_zero hv0
      rw [hkg, ← expZ_zero, expZ_lt_iff] at hgK_lt
      rw [hkg, expZ_le_iff]; omega
  have hg'0_eq1 : w (g' (seq 0)) = 1 := by
    have heq : g' (seq 0) = emb g'K := by
      dsimp [g', g'K, A, ιF]
      rw [hseq0]
      simp [map_add, map_mul, map_pow, map_ofNat]
    rw [heq, hw_emb, hg'K_eq1]
  have hx0_w : w (seq 0) ≤ 1 := by rw [hseq0, hw_emb]; exact hx0_le
  have h_inv : ∀ n : ℕ, w (seq n) ≤ 1 ∧ w (g' (seq n)) = 1 ∧
      w (g (seq n)) ≤ expZ (-(2 ^ n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨hx0_w, hg'0_eq1, by simpa using hg0_le⟩
    | succ k ih =>
      rcases ih with ⟨hxk, hg'k, hgk⟩
      set z := seq k
      set h := -(g z / g' z)
      have hstep : seq (k + 1) = z + h := by
        rw [hseq_succ]; dsimp [step, z, h]; ring
      have hh_bound : w h ≤ expZ (-(2 ^ k : ℤ)) := by
        dsimp [h]
        rw [w.map_neg, map_div₀, hg'k, div_one]
        exact hgk
      have hh_lt1 : w h < 1 := by
        refine lt_of_le_of_lt hh_bound ?_
        rw [← expZ_zero, expZ_lt_iff]
        have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        omega
      have hx_next : w (seq (k + 1)) ≤ 1 := by
        rw [hstep]
        exact (w.map_add z h).trans (max_le hxk hh_lt1.le)
      have hg'_next : w (g' (seq (k + 1))) = 1 := by
        have hdiff : g' (seq (k + 1)) = g' z + (6 * z * h + 3 * h ^ 2) := by
          rw [hstep]; dsimp [g']; ring
        have hsmall : w (6 * z * h + 3 * h ^ 2) < w (g' z) := by
          rw [hg'k]
          have h1 : w (6 * z * h) < 1 := by
            rw [map_mul, map_mul]
            have h6z : w (6 : vK.{u}.Completion) * w z ≤ 1 := mul_le_one' (hw_int 6) hxk
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h6z zero_le) (by simpa using hh_lt1)
          have h2 : w (3 * h ^ 2) < 1 := by
            rw [map_mul, map_pow]
            have hh2 : w h ^ 2 < 1 := by
              rw [sq]
              exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh_lt1.le zero_le) (by simpa using hh_lt1)
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hw_int 3) zero_le) (by simpa using hh2)
          exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)
        rw [hdiff, w.map_add_eq_of_lt_left hsmall, hg'k]
      have hg_next : w (g (seq (k + 1))) ≤ expZ (-(2 ^ (k + 1) : ℤ)) := by
        have hg'ne : g' z ≠ 0 := by
          intro h0; rw [h0, map_zero] at hg'k; exact zero_ne_one hg'k
        have htaylor : g (seq (k + 1)) = (3 * z + h) * h ^ 2 := by
          have hg_eq : g z = -h * g' z := by dsimp [h]; field_simp [hg'ne]
          have hexp : g (seq (k + 1)) = g z + g' z * h + (3 * z + h) * h ^ 2 := by
            rw [hstep]; dsimp [g, g']; ring
          rw [hexp, hg_eq]; ring
        rw [htaylor, map_mul, map_pow]
        have hcoef : w (3 * z + h) ≤ 1 :=
          (w.map_add _ _).trans
            (max_le (by rw [map_mul]; exact mul_le_one' (hw_int 3) hxk) hh_lt1.le)
        have hh2 : w h ^ 2 ≤ expZ (-(2 ^ (k + 1) : ℤ)) := by
          have h1 := pow_le_pow_left' hh_bound 2
          rw [expZ_pow] at h1
          have hexp : (2 : ℕ) * (-(2 ^ k : ℤ)) = -(2 ^ (k + 1) : ℤ) := by
            push_cast; rw [pow_succ]; ring
          rwa [hexp] at h1
        exact (mul_le_mul_of_nonneg_right hcoef zero_le).trans (by simpa using hh2)
      exact ⟨hx_next, hg'_next, hg_next⟩
  have hdiff_bound : ∀ n m : ℕ, n ≤ m →
      w (seq m - seq n) ≤ expZ (-(2 ^ n : ℤ)) := by
    intro n m hnm
    induction hnm with
    | refl => simp
    | @step k hnk ih =>
      have hsplit : seq (k + 1) - seq n = (seq (k + 1) - seq k) + (seq k - seq n) := by ring
      rw [hsplit]
      have hstep_b : w (seq (k + 1) - seq k) ≤ expZ (-(2 ^ n : ℤ)) := by
        have heq : seq (k + 1) - seq k = -(g (seq k) / g' (seq k)) := by
          rw [hseq_succ]; dsimp [step]; ring
        rw [heq, w.map_neg, map_div₀, (h_inv k).2.1, div_one]
        refine (h_inv k).2.2.trans ?_
        rw [expZ_le_iff]
        have : (2 : ℤ) ^ n ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hnk
        omega
      exact (w.map_add _ _).trans (max_le hstep_b ih)
  have h_arch : ∀ γ : (MonoidWithZeroHom.ValueGroup₀ (.ofClass w))ˣ,
      ∃ N : ℕ, expZ (-(2 ^ N : ℤ)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    intro γ
    have hne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
      intro h0
      have h1 : γ.1 = 0 := MonoidWithZeroHom.ValueGroup₀.embedding_injective (by simp at h0)
      exact γ.ne_zero h1
    obtain ⟨k, hk⟩ := eq_expZ_of_ne_zero hne
    refine ⟨((-k).toNat + 1), ?_⟩
    rw [hk, expZ_lt_iff]
    have hpow : (((-k).toNat + 1 : ℕ) : ℤ) < 2 ^ ((-k).toNat + 1) := by
      exact_mod_cast Nat.lt_two_pow_self (n := (-k).toNat + 1)
    omega
  have hCauchy : CauchySeq seq := by
    rw [cauchySeq_iff]
    intro U hU
    rw [(Valued.hasBasis_uniformity vK.{u}.Completion (WithZero (Multiplicative ℤ))).mem_iff] at hU
    obtain ⟨γ, _, hγU⟩ := hU
    obtain ⟨N, hN⟩ := h_arch γ
    refine ⟨N, fun m hm n hn => hγU ?_⟩
    change w.restrict (seq n - seq m) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    rcases le_total m n with hmn | hnm
    · refine lt_of_le_of_lt ((hdiff_bound m n hmn).trans ?_) hN
      rw [expZ_le_iff]
      have : (2 : ℤ) ^ N ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
      omega
    · rw [← w.map_neg, neg_sub]
      refine lt_of_le_of_lt ((hdiff_bound n m hnm).trans ?_) hN
      rw [expZ_le_iff]
      have : (2 : ℤ) ^ N ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      omega
  obtain ⟨ρ, hρ⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨ρ, ?_⟩
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have ht1 : Filter.Tendsto (fun n => g (seq n)) Filter.atTop (𝓝 (g ρ)) :=
    (hg_cont.tendsto ρ).comp hρ
  have ht0 : Filter.Tendsto (fun n => g (seq n)) Filter.atTop (𝓝 0) := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    rw [(Valued.hasBasis_nhds_zero vK.{u}.Completion (WithZero (Multiplicative ℤ))).mem_iff] at hU
    obtain ⟨γ, _, hγU⟩ := hU
    obtain ⟨N, hN⟩ := h_arch γ
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => hγU ?_⟩
    change w.restrict (g (seq n)) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    refine lt_of_le_of_lt ((h_inv n).2.2.trans ?_) hN
    rw [expZ_le_iff]
    have : (2 : ℤ) ^ N ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    omega
  exact tendsto_nhds_unique ht1 ht0

lemma cubic_galois_embeds_in_completion {M : Type u} [Field M] [Algebra FBase.{u} M]
    [FiniteDimensional FBase.{u} M] [IsGalois FBase.{u} M]
    (hdim : Module.finrank FBase.{u} M = 3) :
    let emb : KExt.{u} →+* vK.{u}.Completion :=
      (UniformSpace.Completion.coeRingHom : WithVal vK.{u} →+* vK.{u}.Completion).comp
        (WithVal.equiv vK.{u}).symm.toRingHom
    letI : Algebra FBase.{u} vK.{u}.Completion := (emb.comp (algebraMap FBase KExt)).toAlgebra
    Nonempty (M →ₐ[FBase.{u}] vK.{u}.Completion) := by
  intro emb
  let : Algebra FBase.{u} vK.{u}.Completion := (emb.comp (algebraMap FBase KExt)).toAlgebra
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap FBase.{u} M).injective
  have hcard : Nat.card (M ≃ₐ[FBase.{u}] M) = 3 := by
    rw [IsGalois.card_aut_eq_finrank, hdim]
  have hcyc : IsCyclic (M ≃ₐ[FBase.{u}] M) := isCyclic_of_prime_card hcard
  obtain ⟨τ, hτgen⟩ := hcyc.exists_generator
  have hτ_ord : orderOf τ = 3 := by
    rw [← hcard, orderOf_eq_card_of_forall_mem_zpowers hτgen]
  have hτ3 : τ ^ 3 = 1 := by rw [← hτ_ord, pow_orderOf_eq_one]
  have hτ_apply3 : ∀ x : M, τ (τ (τ x)) = x := fun x => by
    have := AlgEquiv.ext_iff.mp hτ3 x
    simpa [pow_succ, AlgEquiv.mul_apply] using this
  have hfixed : ∀ x : M, τ x = x → ∃ c : FBase.{u}, algebraMap FBase M c = x := by
    intro x hx
    have hall : x ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[FBase.{u}] M)) := by
      intro g
      obtain ⟨k, hk⟩ := hτgen g.1
      change g.1 x = x
      rw [← hk]
      clear hk
      dsimp only
      induction k with
      | zero => simp
      | succ n ih =>
        rw [zpow_add_one, AlgEquiv.mul_apply, hx, ih]
      | pred n ih =>
        rw [zpow_sub_one, AlgEquiv.mul_apply]
        have hxinv : τ⁻¹ x = x := by
          apply τ.injective
          simpa using hx.symm
        rw [hxinv, ih]
    rw [IsGalois.fixedField_top] at hall
    exact hall
  have hex_gamma : ∃ γ : M, ∀ c : FBase.{u}, algebraMap FBase M c ≠ γ := by
    by_contra hall
    push Not at hall
    have htop : (⊥ : IntermediateField FBase.{u} M) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact hall x
    have h1 : Module.finrank FBase.{u} M = 1 := by
      have h := congrArg (fun E : IntermediateField FBase.{u} M => Module.finrank FBase.{u} E) htop
      rw [IntermediateField.finrank_bot, IntermediateField.finrank_top'] at h
      exact h.symm
    omega
  obtain ⟨γ, hγ⟩ := hex_gamma
  let β0 : M := 2 * γ - τ γ - τ (τ γ)
  have hβ0_tr : β0 + τ β0 + τ (τ β0) = 0 := by
    dsimp [β0]
    simp only [map_sub, map_mul, map_ofNat, hτ_apply3]
    ring
  have hβ0_notF : ∀ c : FBase.{u}, algebraMap FBase M c ≠ β0 := by
    intro c hc
    have hsumF : ∃ s : FBase.{u}, algebraMap FBase M s = γ + τ γ + τ (τ γ) := by
      refine hfixed _ ?_
      simp only [map_add, hτ_apply3]
      ring
    obtain ⟨s, hs⟩ := hsumF
    have h3γ : algebraMap FBase M ((c + s) / 3) = γ := by
      have h3ne : (3 : M) ≠ 0 := by norm_num
      rw [map_div₀, map_add, map_ofNat, hc, hs]
      dsimp [β0]
      field_simp [h3ne]
      ring
    exact hγ ((c + s) / 3) h3γ
  let r1 := β0
  let r2 := τ β0
  let r3 := τ (τ β0)
  have hr_sum : r1 + r2 + r3 = 0 := hβ0_tr
  obtain ⟨a0, ha0⟩ := hfixed (r1 * r2 + r2 * r3 + r3 * r1) (by
    dsimp [r1, r2, r3]; simp only [map_add, map_mul, hτ_apply3]; ring)
  obtain ⟨b0, hb0⟩ := hfixed (-(r1 * r2 * r3)) (by
    dsimp [r1, r2, r3]; simp only [map_neg, map_mul, hτ_apply3]; ring)
  obtain ⟨d0, hd0⟩ := hfixed ((r1 - r2) * (r2 - r3) * (r3 - r1)) (by
    dsimp [r1, r2, r3]; simp only [map_sub, map_mul, hτ_apply3]; ring)
  have hβ0_eq : β0 ^ 3 + algebraMap FBase M a0 * β0 + algebraMap FBase M b0 = 0 := by
    rw [ha0, hb0]
    dsimp [r1, r2, r3] at hr_sum ⊢
    linear_combination (β0 ^ 2) * hr_sum
  have hd0_sq' : d0 ^ 2 = -4 * a0 ^ 3 - 27 * b0 ^ 2 := by
    apply (algebraMap FBase.{u} M).injective
    simp only [map_pow, map_sub, map_mul, map_neg, map_ofNat, ha0, hb0, hd0]
    have hr3_eq : r3 = -r1 - r2 := by linear_combination hr_sum
    rw [hr3_eq]
    ring
  have ha0b0 : a0 ≠ 0 ∨ b0 ≠ 0 := by
    by_contra h00
    push Not at h00
    rw [h00.1, h00.2, map_zero, zero_mul, add_zero, add_zero] at hβ0_eq
    have hβz : β0 = 0 := by by_contra h; exact pow_ne_zero 3 h hβ0_eq
    exact hβ0_notF 0 (by simp [hβz])
  have hex_k : ∃ k : ℤ,
      vF (piF ^ (2 * k) * a0) ≤ 1 ∧ vF (piF ^ (3 * k) * b0) ≤ 1 ∧
      ¬ (vF (piF ^ (2 * k) * a0) ≤ expZ (-2) ∧ vF (piF ^ (3 * k) * b0) ≤ expZ (-3)) := by
    have h_upper : ∃ K : ℤ, vF (piF ^ (2 * K) * a0) ≤ 1 ∧ vF (piF ^ (3 * K) * b0) ≤ 1 := by
      have ha_ex : ∃ ka : ℤ, ∀ K : ℤ, ka ≤ K → vF (piF ^ (2 * K) * a0) ≤ 1 := by
        by_cases h0 : vF a0 = 0
        · exact ⟨0, fun K _ => by rw [map_mul, h0, mul_zero]; exact zero_le⟩
        · obtain ⟨ga, hga⟩ := eq_expZ_of_ne_zero h0
          refine ⟨max 0 ga, fun K hK => ?_⟩
          rw [map_mul, vF_piF_pow, hga, ← expZ_add, ← expZ_zero, expZ_le_iff]
          omega
      have hb_ex : ∃ kb : ℤ, ∀ K : ℤ, kb ≤ K → vF (piF ^ (3 * K) * b0) ≤ 1 := by
        by_cases h0 : vF b0 = 0
        · exact ⟨0, fun K _ => by rw [map_mul, h0, mul_zero]; exact zero_le⟩
        · obtain ⟨gb, hgb⟩ := eq_expZ_of_ne_zero h0
          refine ⟨max 0 gb, fun K hK => ?_⟩
          rw [map_mul, vF_piF_pow, hgb, ← expZ_add, ← expZ_zero, expZ_le_iff]
          omega
      obtain ⟨ka, hka⟩ := ha_ex
      obtain ⟨kb, hkb⟩ := hb_ex
      exact ⟨max ka kb, hka _ (le_max_left _ _), hkb _ (le_max_right _ _)⟩
    have h_lower : ∃ L : ℤ, ∀ k : ℤ, k < L →
        ¬ (vF (piF ^ (2 * k) * a0) ≤ 1 ∧ vF (piF ^ (3 * k) * b0) ≤ 1) := by
      rcases ha0b0 with ha0ne | hb0ne
      · obtain ⟨ga, hga⟩ := eq_expZ_of_ne_zero (mt vF.zero_iff.mp ha0ne)
        refine ⟨ga / 2, fun k hk hboth => ?_⟩
        have h1 := hboth.1
        rw [map_mul, vF_piF_pow, hga, ← expZ_add, ← expZ_zero, expZ_le_iff] at h1
        omega
      · obtain ⟨gb, hgb⟩ := eq_expZ_of_ne_zero (mt vF.zero_iff.mp hb0ne)
        refine ⟨gb / 3, fun k hk hboth => ?_⟩
        have h1 := hboth.2
        rw [map_mul, vF_piF_pow, hgb, ← expZ_add, ← expZ_zero, expZ_le_iff] at h1
        omega
    obtain ⟨K, hK⟩ := h_upper
    obtain ⟨L, hL⟩ := h_lower
    have hKL : L ≤ K := by
      by_contra hlt; push Not at hlt; exact hL K hlt hK
    have hexN : ∃ n : ℕ, vF (piF ^ (2 * (L + n)) * a0) ≤ 1 ∧ vF (piF ^ (3 * (L + n)) * b0) ≤ 1 :=
      ⟨(K - L).toNat, by
        have : L + ((K - L).toNat : ℤ) = K := by omega
        rwa [this]⟩
    classical
    let n₀ := Nat.find hexN
    have hn₀ := Nat.find_spec hexN
    refine ⟨L + n₀, hn₀.1, hn₀.2, ?_⟩
    rintro ⟨ha2, hb3⟩
    have hprev : vF (piF ^ (2 * (L + n₀ - 1)) * a0) ≤ 1 ∧
        vF (piF ^ (3 * (L + n₀ - 1)) * b0) ≤ 1 := by
      constructor
      · have heq : piF ^ (2 * (L + n₀ - 1)) * a0 = piF ^ (-2 : ℤ) * (piF ^ (2 * (L + n₀)) * a0) := by
          rw [← mul_assoc, ← zpow_add₀ piF_ne_zero]; congr 2; omega
        rw [heq, map_mul, vF_piF_pow]
        have h1 := mul_le_mul_of_nonneg_left ha2 (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ expZ (-(-2)))
        rw [← expZ_add] at h1
        exact h1.trans (by rw [← expZ_zero, expZ_le_iff]; omega)
      · have heq : piF ^ (3 * (L + n₀ - 1)) * b0 = piF ^ (-3 : ℤ) * (piF ^ (3 * (L + n₀)) * b0) := by
          rw [← mul_assoc, ← zpow_add₀ piF_ne_zero]; congr 2; omega
        rw [heq, map_mul, vF_piF_pow]
        have h1 := mul_le_mul_of_nonneg_left hb3 (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ expZ (-(-3)))
        rw [← expZ_add] at h1
        exact h1.trans (by rw [← expZ_zero, expZ_le_iff]; omega)
    cases hn : n₀ with
    | zero =>
      rw [hn] at hprev
      exact hL (L + 0 - 1) (by omega) hprev
    | succ m =>
      have hmin' := Nat.find_min hexN (show m < n₀ by omega)
      have heq : L + (m : ℤ) = L + (n₀ : ℤ) - 1 := by omega
      rw [heq] at hmin'
      exact hmin' hprev
  obtain ⟨k, ha_le, hb_le, hmin⟩ := hex_k
  let a : FBase.{u} := piF ^ (2 * k) * a0
  let b : FBase.{u} := piF ^ (3 * k) * b0
  let d : FBase.{u} := piF ^ (3 * k) * d0
  let β : M := algebraMap FBase M (piF ^ k) * β0
  have hd_sq : d ^ 2 = -4 * a ^ 3 - 27 * b ^ 2 := by
    dsimp [a, b, d]
    have h6 : (piF.{u} ^ (3 * k)) ^ 2 = piF ^ (6 * k) := by rw [← zpow_natCast, ← zpow_mul]; ring_nf
    have h6' : (piF.{u} ^ (2 * k)) ^ 3 = piF ^ (6 * k) := by rw [← zpow_natCast, ← zpow_mul]; ring_nf
    rw [mul_pow, mul_pow, mul_pow, h6, h6']
    linear_combination (piF ^ (6 * k)) * hd0_sq'
  have hunit : vF a = 1 ∨ vF b = 1 := cubic_discriminant_forces_unit ha_le hb_le hmin hd_sq
  obtain ⟨ρ, hρ⟩ := newton_root_in_completion a b ha_le hb_le hunit
  -- Show minpoly FBase β = X^3 + C a * X + C b and M = FBase(β)
  let gP : (FBase.{u})[X] := X ^ 3 + Polynomial.C a * X + Polynomial.C b
  have hβ_root : Polynomial.aeval β gP = 0 := by
    simp only [gP, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    dsimp [β, a, b]
    have h2k : piF.{u} ^ (2 * k) * a0 * piF ^ k = piF ^ (3 * k) * a0 := by
      rw [mul_right_comm, ← zpow_add₀ piF_ne_zero]; congr 2; omega
    have h3k : (piF.{u} ^ k) ^ 3 = piF ^ (3 * k) := by
      rw [← zpow_natCast, ← zpow_mul]; ring_nf
    rw [mul_pow, ← map_pow, h3k, ← mul_assoc, ← map_mul, h2k, map_mul, map_mul]
    linear_combination (algebraMap FBase M (piF ^ (3 * k))) * hβ0_eq
  have hβ_notF : ∀ c : FBase.{u}, algebraMap FBase M c ≠ β := by
    intro c hc
    have hne : piF.{u} ^ k ≠ 0 := zpow_ne_zero k piF_ne_zero
    apply hβ0_notF (c / piF ^ k)
    rw [map_div₀, hc]
    dsimp [β]
    have hneM : algebraMap FBase M (piF ^ k) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap FBase M).injective).mpr hne
    field_simp [hneM]
  have hβ_int : IsIntegral FBase.{u} β := Algebra.IsIntegral.isIntegral β
  have hmin_dvd : minpoly FBase.{u} β ∣ gP := minpoly.dvd FBase.{u} β hβ_root
  have hdeg_gP : gP.natDegree = 3 := by
    dsimp [gP]
    compute_degree!
  have hgP_monic : gP.Monic := by
    have hlt : (Polynomial.C a * X + Polynomial.C b).degree < (X ^ 3 : (FBase.{u})[X]).degree := by
      compute_degree!
    have heq : gP = X ^ 3 + (Polynomial.C a * X + Polynomial.C b) := by dsimp [gP]; ring
    rw [heq]
    exact (Polynomial.monic_X_pow 3).add_of_left hlt
  have hdeg_ge2 : 2 ≤ (minpoly FBase.{u} β).natDegree := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (minpoly FBase.{u} β).natDegree := minpoly.natDegree_pos hβ_int
    have h1 : (minpoly FBase.{u} β).natDegree = 1 := by omega
    have hmem : β ∈ (⊥ : IntermediateField FBase.{u} M) := by
      have hfin := IntermediateField.adjoin.finrank hβ_int
      rw [h1] at hfin
      have heq : IntermediateField.adjoin FBase.{u} ({β} : Set M) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.mp hfin
      rw [← heq]
      exact IntermediateField.mem_adjoin_simple_self FBase.{u} β
    exact hβ_notF hmem.choose hmem.choose_spec
  have hfin_adj : Module.finrank FBase.{u} (IntermediateField.adjoin FBase.{u} ({β} : Set M)) = 3 := by
    have hmul := Module.finrank_mul_finrank FBase.{u}
      (IntermediateField.adjoin FBase.{u} ({β} : Set M)) M
    rw [hdim] at hmul
    have hge : 2 ≤ Module.finrank FBase.{u} (IntermediateField.adjoin FBase.{u} ({β} : Set M)) := by
      rw [IntermediateField.adjoin.finrank hβ_int]; exact hdeg_ge2
    have hdiv : Module.finrank FBase.{u} (IntermediateField.adjoin FBase.{u} ({β} : Set M)) ∣ 3 :=
      ⟨_, hmul.symm⟩
    rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hdiv) with h1 | h3
    · omega
    · exact h3
  have hmin_eq : minpoly FBase.{u} β = gP := by
    have hdeg3 : (minpoly FBase.{u} β).natDegree = 3 := by
      rw [← IntermediateField.adjoin.finrank hβ_int, hfin_adj]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβ_int) hgP_monic
      hmin_dvd (by rw [hdeg_gP, hdeg3])).symm
  have hadj_top : IntermediateField.adjoin FBase.{u} ({β} : Set M) = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    rw [hfin_adj, IntermediateField.finrank_top', hdim]
  -- Build M ->_FBase vK.Completion via AdjoinRoot (minpoly FBase β)
  let eTop : M ≃ₐ[FBase.{u}] IntermediateField.adjoin FBase.{u} ({β} : Set M) :=
    (IntermediateField.topEquiv (F := FBase.{u}) (E := M)).symm.trans
      (IntermediateField.equivOfEq hadj_top.symm)
  let eRoot : AdjoinRoot (minpoly FBase.{u} β) ≃ₐ[FBase.{u}]
      IntermediateField.adjoin FBase.{u} ({β} : Set M) :=
    IntermediateField.adjoinRootEquivAdjoin FBase.{u} hβ_int
  have hρ_min : Polynomial.aeval ρ (minpoly FBase.{u} β) = 0 := by
    rw [hmin_eq]
    simp only [gP, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact hρ
  let φRoot : AdjoinRoot (minpoly FBase.{u} β) →ₐ[FBase.{u}] vK.{u}.Completion :=
    AdjoinRoot.liftAlgHom (minpoly FBase.{u} β) (Algebra.ofId FBase.{u} vK.{u}.Completion) ρ hρ_min
  exact ⟨(φRoot.comp eRoot.symm.toAlgHom).comp eTop.toAlgHom⟩

lemma isCyclic_gal_F_L {L : Type u} [Field L] [Algebra FBase.{u} L] [Algebra KExt.{u} L]
    [IsScalarTower FBase.{u} KExt.{u} L] [FiniteDimensional KExt.{u} L]
    (hfinKL : Module.finrank KExt.{u} L = 3)
    (hnormFL : Normal FBase.{u} L)
    (hfull : HasFullLocalDegree (L := L) vK.{u}) :
    IsCyclic (L ≃ₐ[FBase.{u}] L) := by
  have : FiniteDimensional FBase.{u} L := Module.Finite.trans KExt.{u} L
  have hfinFL : Module.finrank FBase.{u} L = 9 := by
    rw [← Module.finrank_mul_finrank FBase.{u} KExt.{u} L, finrank_F_K, hfinKL]
  have : IsGalois FBase.{u} L := isGalois_iff.mpr ⟨inferInstance, hnormFL⟩
  have hcardG : Nat.card (L ≃ₐ[FBase.{u}] L) = 9 := by
    rw [IsGalois.card_aut_eq_finrank, hfinFL]
  by_contra hnotcyc
  -- Every group of order 9 = 3^2 is commutative
  have hcomm : ∀ a b : L ≃ₐ[FBase.{u}] L, a * b = b * a :=
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by rw [hcardG]; norm_num)).is_comm.comm
  -- Fixing subgroup of K in L has order 3
  let Ksub : IntermediateField FBase.{u} L := (IsScalarTower.toAlgHom FBase.{u} KExt.{u} L).fieldRange
  let N : Subgroup (L ≃ₐ[FBase.{u}] L) := Ksub.fixingSubgroup
  have hfinKsub : Module.finrank FBase.{u} Ksub = 3 := by
    have eK : KExt.{u} ≃ₐ[FBase.{u}] Ksub :=
      AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom FBase.{u} KExt.{u} L)
    rw [← eK.toLinearEquiv.finrank_eq, finrank_F_K]
  have hcardN : Nat.card N = 3 := by
    have hmul := Module.finrank_mul_finrank FBase.{u} Ksub L
    rw [hfinKsub, hfinFL] at hmul
    have hfinKL' : Module.finrank Ksub L = 3 := by omega
    rw [← IntermediateField.finrank_fixedField_eq_card N,
        IsGalois.fixedField_fixingSubgroup Ksub, hfinKL']
  -- Pick g in G \ N
  have hex_g : ∃ g : L ≃ₐ[FBase.{u}] L, g ∉ N := by
    by_contra hall
    push Not at hall
    have htop : N = ⊤ := eq_top_iff.mpr fun g _ => hall g
    have : Nat.card N = 9 := by rw [htop, Subgroup.card_top, hcardG]
    omega
  obtain ⟨g, hgN⟩ := hex_g
  have hg_ne1 : g ≠ 1 := fun h => hgN (h ▸ N.one_mem)
  have hg_ord : orderOf g = 3 := by
    have hdvd : orderOf g ∣ 9 := by
      rw [← hcardG]
      exact orderOf_dvd_natCard g
    have hne1 : orderOf g ≠ 1 := fun h => hg_ne1 (orderOf_eq_one_iff.mp h)
    have hne9 : orderOf g ≠ 9 := by
      intro h9
      apply hnotcyc
      refine ⟨⟨g, fun x => ?_⟩⟩
      have hcard_z : Nat.card (Subgroup.zpowers g) = 9 := by
        rw [Nat.card_zpowers, h9]
      have htop : Subgroup.zpowers g = ⊤ := by
        refine Subgroup.eq_top_of_card_eq _ ?_
        rw [hcard_z, hcardG]
      have hx : x ∈ Subgroup.zpowers g := by rw [htop]; trivial
      exact hx
    have h3 : orderOf g = 1 ∨ orderOf g = 3 ∨ orderOf g = 9 := by
      have hdiv : orderOf g ∈ Nat.divisors 9 := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
      have hset : Nat.divisors 9 = {1, 3, 9} := by decide
      rw [hset] at hdiv
      simpa using hdiv
    rcases h3 with h | h | h
    · exact absurd h hne1
    · exact h
    · exact absurd h hne9
  let H : Subgroup (L ≃ₐ[FBase.{u}] L) := Subgroup.zpowers g
  have hcardH : Nat.card H = 3 := by rw [Nat.card_zpowers, hg_ord]
  let M : IntermediateField FBase.{u} L := IntermediateField.fixedField H
  have hfinML : Module.finrank M L = 3 := by
    rw [IntermediateField.finrank_fixedField_eq_card H, hcardH]
  have hfinFM : Module.finrank FBase.{u} M = 3 := by
    have hmul := Module.finrank_mul_finrank FBase.{u} M L
    rw [hfinML, hfinFL] at hmul
    omega
  -- Since G is abelian, H is normal in G, so M/FBase is Galois
  have : H.Normal := ⟨fun a ha b => by rw [hcomm b a, mul_inv_cancel_right]; exact ha⟩
  -- H ⊓ N = ⊥ and M ⊔ Ksub = ⊤
  have hHN_bot : H ⊓ N = ⊥ := by
    have hle : H ⊓ N ≤ H := inf_le_left
    have hdvd : Nat.card ↥(H ⊓ N) ∣ 3 := by
      rw [← hcardH]
      exact Subgroup.card_dvd_of_le hle
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      have hsub : Subsingleton ↥(H ⊓ N) := (Nat.card_eq_one_iff_unique.mp h1).1
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ↥(H ⊓ N)) 1)
    · exfalso
      have heq : H ⊓ N = H := by
        apply Subgroup.eq_of_le_of_card_ge hle
        rw [h3, hcardH]
      have hgH : g ∈ H := Subgroup.mem_zpowers g
      rw [← heq] at hgH
      exact hgN hgH.2
  have hMK_top : M ⊔ Ksub = ⊤ := by
    have hfix : (M ⊔ Ksub).fixingSubgroup = ⊥ := by
      rw [IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_fixedField H]
      exact hHN_bot
    rw [← IsGalois.fixedField_fixingSubgroup (M ⊔ Ksub), hfix, IntermediateField.fixedField_bot]
  -- Get FBase-algebra embedding ψ : M →ₐ[FBase] vK.Completion
  let emb : KExt.{u} →+* vK.{u}.Completion :=
    (UniformSpace.Completion.coeRingHom : WithVal vK.{u} →+* vK.{u}.Completion).comp
      (WithVal.equiv vK.{u}).symm.toRingHom
  let : Algebra KExt.{u} vK.{u}.Completion := emb.toAlgebra
  let : Algebra FBase.{u} vK.{u}.Completion := (emb.comp (algebraMap FBase KExt)).toAlgebra
  obtain ⟨ψ⟩ := cubic_galois_embeds_in_completion (M := M) hfinFM
  -- Build FBase-algebra isomorphism Θ : M ⊗[FBase] KExt ≃ₐ[FBase] L
  let Θ : M ⊗[FBase.{u}] KExt.{u} →ₐ[FBase.{u}] L :=
    Algebra.TensorProduct.lift M.val (IsScalarTower.toAlgHom FBase.{u} KExt.{u} L)
      (fun _ _ => Commute.all _ _)
  have hΘ_surj : Function.Surjective Θ := by
    let S : Subalgebra FBase.{u} L := Θ.range
    let I : IntermediateField FBase.{u} L :=
      Subalgebra.IsAlgebraic.toIntermediateField (S := S)
        (fun x _ => (Algebra.IsIntegral.isIntegral x).isAlgebraic)
    have hMI : M ≤ I := by
      intro m hm
      exact ⟨⟨m, hm⟩ ⊗ₜ 1, by simp [Θ]⟩
    have hKI : Ksub ≤ I := by
      rintro _ ⟨k, rfl⟩
      exact ⟨1 ⊗ₜ k, by simp [Θ]⟩
    have hItop : I = ⊤ := eq_top_iff.mpr (hMK_top ▸ sup_le hMI hKI)
    intro y
    have hy : y ∈ I := by rw [hItop]; trivial
    exact hy
  have hΘ_fin : Module.finrank FBase.{u} (M ⊗[FBase.{u}] KExt.{u}) = Module.finrank FBase.{u} L := by
    rw [Module.finrank_tensorProduct, hfinFM, finrank_F_K, hfinFL]
  have hΘ_bij : Function.Bijective Θ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hΘ_fin).mpr hΘ_surj, hΘ_surj⟩
  let eΘ : M ⊗[FBase.{u}] KExt.{u} ≃ₐ[FBase.{u}] L := AlgEquiv.ofBijective Θ hΘ_bij
  -- Construct KExt-algebra hom φK : L →ₐ[KExt] vK.Completion
  let embAlg : KExt.{u} →ₐ[FBase.{u}] vK.{u}.Completion :=
    { emb with commutes' := fun _ => rfl }
  let φF : L →ₐ[FBase.{u}] vK.{u}.Completion :=
    (Algebra.TensorProduct.lift ψ embAlg (fun _ _ => Commute.all _ _)).comp eΘ.symm.toAlgHom
  have hφK_comm : ∀ k : KExt.{u}, φF (algebraMap KExt L k) = algebraMap KExt vK.{u}.Completion k := by
    intro k
    have h1 : eΘ (1 ⊗ₜ k) = algebraMap KExt L k := by simp [eΘ, Θ]
    have h2 : eΘ.symm (algebraMap KExt L k) = 1 ⊗ₜ k := by rw [← h1, AlgEquiv.symm_apply_apply]
    dsimp [φF]
    rw [h2, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  let φK : L →ₐ[KExt.{u}] vK.{u}.Completion :=
    { φF.toRingHom with commutes' := hφK_comm }
  -- Lift to Ψ : L ⊗[KExt] vK.Completion →ₐ[KExt] vK.Completion
  let Ψ : L ⊗[KExt.{u}] vK.{u}.Completion →ₐ[KExt.{u}] vK.{u}.Completion :=
    Algebra.TensorProduct.lift φK (AlgHom.id KExt.{u} vK.{u}.Completion)
      (fun _ _ => Commute.all _ _)
  -- Pick x ∈ M \ Ksub; then z = x ⊗ₜ 1 - 1 ⊗ₜ (ψ x) is nonzero with Ψ z = 0
  have hex_x : ∃ x : M, (x : L) ∉ Ksub := by
    by_contra hall
    push Not at hall
    have hle : M ≤ Ksub := fun y hy => hall ⟨y, hy⟩
    have hsup : M ⊔ Ksub = Ksub := sup_eq_right.mpr hle
    rw [hsup] at hMK_top
    have : Module.finrank FBase.{u} Ksub = 9 := by
      rw [hMK_top, IntermediateField.finrank_top', hfinFL]
    omega
  obtain ⟨x, hxK⟩ := hex_x
  let z : L ⊗[KExt.{u}] vK.{u}.Completion := (x : L) ⊗ₜ 1 - 1 ⊗ₜ (ψ x)
  have hΨz : Ψ z = 0 := by
    have hφx : φK (x : L) = ψ x := by
      have h1 : eΘ (x ⊗ₜ 1) = (x : L) := by simp [eΘ, Θ]
      have h2 : eΘ.symm (x : L) = x ⊗ₜ 1 := by rw [← h1, AlgEquiv.symm_apply_apply]
      change φF (x : L) = ψ x
      dsimp [φF]
      rw [h2, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    simp [z, Ψ, hφx]
  have hz_ne : z ≠ 0 := by
    classical
    intro hz0
    have h1_ne_x : (1 : L) ≠ (x : L) := fun h => hxK ⟨1, by rw [map_one, h]⟩
    let s : Set L := {(1 : L), (x : L)}
    have hlin_s : LinearIndepOn KExt.{u} id s := by
      rw [linearIndepOn_iff']
      intro t g hts hsum i hi
      have hsub : t ⊆ ({(1 : L), (x : L)} : Finset L) := by
        intro y hy; simpa [s] using hts hy
      have hsum2 : ∑ y ∈ ({(1 : L), (x : L)} : Finset L), (if y ∈ t then g y else 0) • y = 0 := by
        have h1 : ∑ y ∈ ({(1 : L), (x : L)} : Finset L), (if y ∈ t then g y • y else 0) = 0 := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]; exact hsum
        rw [← h1]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_pair h1_ne_x] at hsum2
      have hx0 : (if (x : L) ∈ t then g (x : L) else 0) = 0 := by
        by_contra hne
        have h1L : algebraMap KExt L (if (x : L) ∈ t then g (x : L) else 0) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap KExt L).injective).mpr hne
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hsum2
        apply hxK
        refine ⟨-(if (1 : L) ∈ t then g 1 else 0) / (if (x : L) ∈ t then g (x : L) else 0), ?_⟩
        change algebraMap KExt L (-(if (1 : L) ∈ t then g 1 else 0) / (if (x : L) ∈ t then g (x : L) else 0)) = ↑x
        rw [map_div₀, map_neg, div_eq_iff h1L]
        linear_combination -hsum2
      have h10 : (if (1 : L) ∈ t then g 1 else 0) = 0 := by
        rw [hx0, zero_smul, add_zero, Algebra.smul_def, mul_one] at hsum2
        exact (map_eq_zero_iff _ (algebraMap KExt L).injective).mp hsum2
      rcases Finset.mem_insert.mp (hsub hi) with rfl | hmemx
      · simpa [hi] using h10
      · rcases Finset.mem_singleton.mp hmemx with rfl
        simpa [hi] using hx0
    -- Extend the linear functional (1 ↦ 0, x ↦ 1) on K-span{1, x} to L →ₗ[KExt] KExt
    let b := Module.Basis.extend hlin_s
    let fL : L →ₗ[KExt.{u}] KExt.{u} :=
      b.constr KExt.{u} (fun i => if (i : L) = (x : L) then 1 else 0)
    have hfL_x : fL (x : L) = 1 := by
      have hx_sub : (x : L) ∈ hlin_s.extend (Set.subset_univ _) :=
        hlin_s.subset_extend (Set.subset_univ _) (by simp [s])
      have hb : b ⟨(x : L), hx_sub⟩ = (x : L) := Module.Basis.extend_apply_self hlin_s _
      rw [← hb, Module.Basis.constr_basis]
      simp
    have hfL_1 : fL (1 : L) = 0 := by
      have h1_sub : (1 : L) ∈ hlin_s.extend (Set.subset_univ _) :=
        hlin_s.subset_extend (Set.subset_univ _) (by simp [s])
      have hb : b ⟨(1 : L), h1_sub⟩ = (1 : L) := Module.Basis.extend_apply_self hlin_s _
      rw [← hb, Module.Basis.constr_basis]
      simp [h1_ne_x]
    let evalMap : L ⊗[KExt.{u}] vK.{u}.Completion →ₗ[KExt.{u}] vK.{u}.Completion :=
      TensorProduct.lift (LinearMap.mk₂ KExt.{u}
        (fun l c => algebraMap KExt vK.{u}.Completion (fL l) * c)
        (fun l₁ l₂ c => by simp [add_mul])
        (fun k l c => by rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc])
        (fun l c₁ c₂ => by simp [mul_add])
        (fun k l c => by simp [Algebra.smul_def]; ring))
    have h0 := congrArg evalMap hz0
    simp only [z, map_sub, map_zero, evalMap, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      hfL_x, hfL_1, map_one, map_zero, one_mul, zero_mul, sub_zero] at h0
    exact one_ne_zero h0
  obtain ⟨zinv, hzinv⟩ := hfull.mul_inv_cancel hz_ne
  have h10 : (1 : vK.{u}.Completion) = 0 := by
    calc (1 : vK.{u}.Completion)
        = Ψ 1 := (map_one Ψ).symm
      _ = Ψ (z * zinv) := by rw [hzinv]
      _ = Ψ z * Ψ zinv := map_mul Ψ z zinv
      _ = 0 := by rw [hΨz, zero_mul]
  exact one_ne_zero h10

/- ============================================================================
   Section 4: Integral Fermat descent in Z[omega][i] and Kummer norm obstruction
   ============================================================================ -/

structure Zwi where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

namespace Zwi

lemma ext {x y : Zwi} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; simp_all

instance : Zero Zwi := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Zwi := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Zwi := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg Zwi := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub Zwi := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
-- (a + b w + c i + d w i) with w^2 = -1 - w, i^2 = -1
instance : Mul Zwi := ⟨fun x y =>
  let u0 := x.a * y.a - x.b * y.b - (x.c * y.c - x.d * y.d)
  let u1 := x.a * y.b + x.b * y.a - x.b * y.b - (x.c * y.d + x.d * y.c - x.d * y.d)
  let v0 := x.a * y.c - x.b * y.d + x.c * y.a - x.d * y.b
  let v1 := x.a * y.d + x.b * y.c - x.b * y.d + x.c * y.b + x.d * y.a - x.d * y.b
  ⟨u0, u1, v0, v1⟩⟩

lemma zero_a : (0 : Zwi).a = 0 := rfl
lemma zero_b : (0 : Zwi).b = 0 := rfl
lemma zero_c : (0 : Zwi).c = 0 := rfl
lemma zero_d : (0 : Zwi).d = 0 := rfl
lemma one_a : (1 : Zwi).a = 1 := rfl
lemma one_b : (1 : Zwi).b = 0 := rfl
lemma one_c : (1 : Zwi).c = 0 := rfl
lemma one_d : (1 : Zwi).d = 0 := rfl
lemma add_a (x y : Zwi) : (x + y).a = x.a + y.a := rfl
lemma add_b (x y : Zwi) : (x + y).b = x.b + y.b := rfl
lemma add_c (x y : Zwi) : (x + y).c = x.c + y.c := rfl
lemma add_d (x y : Zwi) : (x + y).d = x.d + y.d := rfl
lemma neg_a (x : Zwi) : (-x).a = -x.a := rfl
lemma neg_b (x : Zwi) : (-x).b = -x.b := rfl
lemma neg_c (x : Zwi) : (-x).c = -x.c := rfl
lemma neg_d (x : Zwi) : (-x).d = -x.d := rfl
lemma sub_a (x y : Zwi) : (x - y).a = x.a - y.a := rfl
lemma sub_b (x y : Zwi) : (x - y).b = x.b - y.b := rfl
lemma sub_c (x y : Zwi) : (x - y).c = x.c - y.c := rfl
lemma sub_d (x y : Zwi) : (x - y).d = x.d - y.d := rfl
lemma mul_a (x y : Zwi) : (x * y).a = x.a * y.a - x.b * y.b - (x.c * y.c - x.d * y.d) := rfl
lemma mul_b (x y : Zwi) :
    (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b - (x.c * y.d + x.d * y.c - x.d * y.d) := rfl
lemma mul_c (x y : Zwi) : (x * y).c = x.a * y.c - x.b * y.d + x.c * y.a - x.d * y.b := rfl
lemma mul_d (x y : Zwi) :
    (x * y).d = x.a * y.d + x.b * y.c - x.b * y.d + x.c * y.b + x.d * y.a - x.d * y.b := rfl

instance : CommRing Zwi where
  add_assoc x y z := by apply Zwi.ext <;> simp only [add_a, add_b, add_c, add_d] <;> ring
  zero_add x := by apply Zwi.ext <;> simp only [add_a, add_b, add_c, add_d, zero_a, zero_b, zero_c, zero_d] <;> ring
  add_zero x := by apply Zwi.ext <;> simp only [add_a, add_b, add_c, add_d, zero_a, zero_b, zero_c, zero_d] <;> ring
  add_comm x y := by apply Zwi.ext <;> simp only [add_a, add_b, add_c, add_d] <;> ring
  neg_add_cancel x := by apply Zwi.ext <;> simp only [add_a, add_b, add_c, add_d, neg_a, neg_b, neg_c, neg_d, zero_a, zero_b, zero_c, zero_d] <;> ring
  sub_eq_add_neg x y := by apply Zwi.ext <;> simp only [sub_a, sub_b, sub_c, sub_d, add_a, add_b, add_c, add_d, neg_a, neg_b, neg_c, neg_d] <;> ring
  mul_assoc x y z := by apply Zwi.ext <;> simp only [mul_a, mul_b, mul_c, mul_d] <;> ring
  one_mul x := by apply Zwi.ext <;> simp only [mul_a, mul_b, mul_c, mul_d, one_a, one_b, one_c, one_d] <;> ring
  mul_one x := by apply Zwi.ext <;> simp only [mul_a, mul_b, mul_c, mul_d, one_a, one_b, one_c, one_d] <;> ring
  left_distrib x y z := by apply Zwi.ext <;> simp only [mul_a, mul_b, mul_c, mul_d, add_a, add_b, add_c, add_d] <;> ring
  right_distrib x y z := by apply Zwi.ext <;> simp only [mul_a, mul_b, mul_c, mul_d, add_a, add_b, add_c, add_d] <;> ring
  mul_comm x y := by apply Zwi.ext <;> simp only [mul_a, mul_b, mul_c, mul_d] <;> ring
  zero_mul x := by apply Zwi.ext <;> simp only [mul_a, mul_b, mul_c, mul_d, zero_a, zero_b, zero_c, zero_d] <;> ring
  mul_zero x := by apply Zwi.ext <;> simp only [mul_a, mul_b, mul_c, mul_d, zero_a, zero_b, zero_c, zero_d] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := ⟨(n : ℤ), 0, 0, 0⟩
  natCast_zero := by apply Zwi.ext <;> rfl
  natCast_succ n := by apply Zwi.ext <;> simp only [add_a, add_b, add_c, add_d, one_a, one_b, one_c, one_d, Nat.cast_succ, add_zero]
  intCast z := ⟨z, 0, 0, 0⟩
  intCast_ofNat n := by apply Zwi.ext <;> rfl
  intCast_negSucc n := by
    apply Zwi.ext
    · change Int.negSucc n = -(((n + 1 : ℕ) : ℤ)); omega
    · rfl
    · rfl
    · rfl

def wZ : Zwi := ⟨0, 1, 0, 0⟩
def iZ : Zwi := ⟨0, 0, 1, 0⟩
def pi2Z : Zwi := ⟨-1, -3, 0, 0⟩
def pi1Z : Zwi := ⟨2, 3, 0, 0⟩
def u0Z : Zwi := ⟨-5, 3, 0, 0⟩
def uZ : Zwi := ⟨14, 21, 0, 0⟩

lemma uZ_eq : uZ = pi2Z * u0Z := by
  apply Zwi.ext <;> decide

def normZ (x : Zwi) : ℕ :=
  let r := (x.a * x.a - x.b * x.b) + (x.c * x.c - x.d * x.d)
  let s := (2 * x.a * x.b - x.b * x.b) + (2 * x.c * x.d - x.d * x.d)
  (r * r - r * s + s * s).natAbs

lemma normZ_nonneg_int (x : Zwi) :
    let r := (x.a * x.a - x.b * x.b) + (x.c * x.c - x.d * x.d)
    let s := (2 * x.a * x.b - x.b * x.b) + (2 * x.c * x.d - x.d * x.d)
    0 ≤ r * r - r * s + s * s := by
  dsimp only
  nlinarith [sq_nonneg (2 * ((x.a * x.a - x.b * x.b) + (x.c * x.c - x.d * x.d)) -
    ((2 * x.a * x.b - x.b * x.b) + (2 * x.c * x.d - x.d * x.d))),
    sq_nonneg ((2 * x.a * x.b - x.b * x.b) + (2 * x.c * x.d - x.d * x.d))]

lemma normZ_mul (x y : Zwi) : normZ (x * y) = normZ x * normZ y := by
  dsimp [normZ]
  rw [← Int.natAbs_mul]
  congr 1
  simp only [mul_a, mul_b, mul_c, mul_d]
  ring

lemma normZ_pi2 : normZ pi2Z = 49 := by decide

lemma int_sq_eq_three_mul_sq {p q : ℤ} (h : p ^ 2 = 3 * q ^ 2) : p = 0 ∧ q = 0 := by
  have hnat : p.natAbs ^ 2 = 3 * q.natAbs ^ 2 := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hzero : p.natAbs = 0 ∧ q.natAbs = 0 := by
    suffices ∀ m : ℕ, ∀ a b : ℕ, a + b ≤ m → a ^ 2 = 3 * b ^ 2 → a = 0 ∧ b = 0 by
      exact this (p.natAbs + q.natAbs) p.natAbs q.natAbs le_rfl hnat
    intro m
    induction m with
    | zero => intro a b hle _; omega
    | succ k ih =>
      intro a b hle heq
      by_cases ha : a = 0
      · subst ha
        have hb0 : b = 0 := by nlinarith
        exact ⟨rfl, hb0⟩
      · have h3a : 3 ∣ a := by
          have h3a2 : 3 ∣ a ^ 2 := ⟨b ^ 2, heq⟩
          exact Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3a2
        rcases h3a with ⟨a', rfl⟩
        have hb2 : b ^ 2 = 3 * a' ^ 2 := by nlinarith
        have h3b : 3 ∣ b := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨a' ^ 2, hb2⟩
        rcases h3b with ⟨b', rfl⟩
        have heq' : a' ^ 2 = 3 * b' ^ 2 := by nlinarith
        have hle' : a' + b' ≤ k := by omega
        obtain ⟨h1, h2⟩ := ih a' b' hle' heq'
        omega
  exact ⟨Int.natAbs_eq_zero.mp hzero.1, Int.natAbs_eq_zero.mp hzero.2⟩

lemma normZ_eq_zero_iff (x : Zwi) : normZ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    dsimp [normZ] at h
    have h0 := Int.natAbs_eq_zero.mp h
    set r := (x.a * x.a - x.b * x.b) + (x.c * x.c - x.d * x.d)
    set s := (2 * x.a * x.b - x.b * x.b) + (2 * x.c * x.d - x.d * x.d)
    have hrs : (2 * r - s) ^ 2 + 3 * s ^ 2 = 0 := by linear_combination 4 * h0
    have hs0 : s = 0 := by nlinarith [sq_nonneg (2 * r - s), sq_nonneg s]
    have hr0 : r = 0 := by nlinarith [sq_nonneg (2 * r - s)]
    set A : ℤ := 2 * x.a - x.b with hA_def
    set B : ℤ := x.b with hB_def
    set C : ℤ := 2 * x.c - x.d with hC_def
    set D : ℤ := x.d with hD_def
    have hAB : A * B + C * D = 0 := by
      have : A * B + C * D = s := by dsimp [A, B, C, D, s]; ring
      rw [this, hs0]
    have hAC : A ^ 2 + C ^ 2 = 3 * (B ^ 2 + D ^ 2) := by
      have : A ^ 2 + C ^ 2 - 3 * (B ^ 2 + D ^ 2) = 4 * r - 2 * s := by dsimp [A, B, C, D, r, s]; ring
      linarith
    have hsq3 : (A ^ 2 + C ^ 2) ^ 2 = 3 * (A * D - B * C) ^ 2 := by
      have hid : (A ^ 2 + C ^ 2) * (B ^ 2 + D ^ 2) = (A * B + C * D) ^ 2 + (A * D - B * C) ^ 2 := by ring
      rw [hAB, zero_pow two_ne_zero, zero_add] at hid
      calc (A ^ 2 + C ^ 2) ^ 2
          = (A ^ 2 + C ^ 2) * (A ^ 2 + C ^ 2) := sq _
        _ = (A ^ 2 + C ^ 2) * (3 * (B ^ 2 + D ^ 2)) := by rw [hAC]
        _ = 3 * ((A ^ 2 + C ^ 2) * (B ^ 2 + D ^ 2)) := by ring
        _ = 3 * (A * D - B * C) ^ 2 := by rw [hid]
    obtain ⟨hAC0, _⟩ := int_sq_eq_three_mul_sq hsq3
    have hA0 : A = 0 := by
      have h1 : 0 ≤ A ^ 2 := sq_nonneg A
      have h2 : 0 ≤ C ^ 2 := sq_nonneg C
      have hA2 : A ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hA2
    have hC0 : C = 0 := by
      have h1 : 0 ≤ A ^ 2 := sq_nonneg A
      have h2 : 0 ≤ C ^ 2 := sq_nonneg C
      have hC2 : C ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hC2
    have hBD0 : B ^ 2 + D ^ 2 = 0 := by linarith
    have hB0 : B = 0 := by
      have h1 : 0 ≤ B ^ 2 := sq_nonneg B
      have h2 : 0 ≤ D ^ 2 := sq_nonneg D
      have hB2 : B ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hB2
    have hD0 : D = 0 := by
      have h1 : 0 ≤ B ^ 2 := sq_nonneg B
      have h2 : 0 ≤ D ^ 2 := sq_nonneg D
      have hD2 : D ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hD2
    apply Zwi.ext
    · change x.a = 0; omega
    · change x.b = 0; exact hB0
    · change x.c = 0; omega
    · change x.d = 0; exact hD0
  · rintro rfl; decide

lemma mul_left_cancel_pi2 {x y : Zwi} (h : pi2Z * x = pi2Z * y) : x = y := by
  have h0 : pi2Z * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  have hn := congrArg normZ h0
  rw [normZ_mul, normZ_pi2, (normZ_eq_zero_iff 0).mpr rfl] at hn
  have hxy0 : normZ (x - y) = 0 := by omega
  exact sub_eq_zero.mp ((normZ_eq_zero_iff (x - y)).mp hxy0)

/- Residue ring F_7[i] represented as ZMod 7 × ZMod 7 -/

def f49Mul (p q : ZMod 7 × ZMod 7) : ZMod 7 × ZMod 7 :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

def f49Cube (p : ZMod 7 × ZMod 7) : ZMod 7 × ZMod 7 :=
  f49Mul (f49Mul p p) p

def rho7 (x : Zwi) : ZMod 7 × ZMod 7 :=
  ((x.a + 2 * x.b : ℤ), (x.c + 2 * x.d : ℤ))

lemma rho7_add (x y : Zwi) :
    rho7 (x + y) = ((rho7 x).1 + (rho7 y).1, (rho7 x).2 + (rho7 y).2) := by
  dsimp [rho7]
  ext
  · change (((x.a + y.a) + 2 * (x.b + y.b) : ℤ) : ZMod 7) = _
    push_cast; ring
  · change (((x.c + y.c) + 2 * (x.d + y.d) : ℤ) : ZMod 7) = _
    push_cast; ring

lemma rho7_sub (x y : Zwi) :
    rho7 (x - y) = ((rho7 x).1 - (rho7 y).1, (rho7 x).2 - (rho7 y).2) := by
  dsimp [rho7]
  ext
  · change (((x.a - y.a) + 2 * (x.b - y.b) : ℤ) : ZMod 7) = _
    push_cast; ring
  · change (((x.c - y.c) + 2 * (x.d - y.d) : ℤ) : ZMod 7) = _
    push_cast; ring

lemma rho7_mul (x y : Zwi) : rho7 (x * y) = f49Mul (rho7 x) (rho7 y) := by
  have h7 : (7 : ZMod 7) = 0 := by decide
  dsimp [rho7, f49Mul]
  ext
  · change ((x.a * y.a - x.b * y.b - (x.c * y.c - x.d * y.d) +
      2 * (x.a * y.b + x.b * y.a - x.b * y.b - (x.c * y.d + x.d * y.c - x.d * y.d)) : ℤ) : ZMod 7) = _
    push_cast
    linear_combination (-((x.b : ZMod 7) * y.b) + (x.d : ZMod 7) * y.d) * h7
  · change ((x.a * y.c - x.b * y.d + x.c * y.a - x.d * y.b +
      2 * (x.a * y.d + x.b * y.c - x.b * y.d + x.c * y.b + x.d * y.a - x.d * y.b) : ℤ) : ZMod 7) = _
    push_cast
    linear_combination (-((x.b : ZMod 7) * y.d) - (x.d : ZMod 7) * y.b) * h7

lemma rho7_pi2 : rho7 pi2Z = (0, 0) := by decide
lemma rho7_u0 : rho7 u0Z = (1, 0) := by decide
lemma rho7_w : rho7 wZ = (2, 0) := by decide

lemma f49_cube_eq_zero {p : ZMod 7 × ZMod 7} (h : f49Cube p = (0, 0)) : p = (0, 0) := by
  revert p h; decide

lemma f49_no_cube_eq_two : ∀ r : ZMod 7 × ZMod 7, f49Cube r ≠ (2, 0) := by decide

lemma f49_norm_ne_zero : ∀ q : ZMod 7 × ZMod 7, q ≠ (0, 0) → q.1 * q.1 + q.2 * q.2 ≠ 0 := by decide

lemma f49_no_cube_eq_two_mul_cube {p q : ZMod 7 × ZMod 7}
    (hq : q ≠ (0, 0)) : f49Cube p ≠ f49Mul (f49Cube q) (2, 0) := by
  intro heq
  let ninv : ZMod 7 := (q.1 * q.1 + q.2 * q.2)⁻¹
  let qinv : ZMod 7 × ZMod 7 := (q.1 * ninv, -q.2 * ninv)
  have hnorm : q.1 * q.1 + q.2 * q.2 ≠ 0 := f49_norm_ne_zero q hq
  have hqmul : f49Mul q qinv = (1, 0) := by
    dsimp [f49Mul, qinv, ninv]
    ext
    · have : q.1 * (q.1 * (q.1 * q.1 + q.2 * q.2)⁻¹) - q.2 * (-q.2 * (q.1 * q.1 + q.2 * q.2)⁻¹) =
        (q.1 * q.1 + q.2 * q.2) * (q.1 * q.1 + q.2 * q.2)⁻¹ := by ring
      rw [this, mul_inv_cancel₀ hnorm]
    · ring
  have hf49_assoc : ∀ a b c : ZMod 7 × ZMod 7, f49Mul (f49Mul a b) c = f49Mul a (f49Mul b c) := by
    intro a b c; dsimp [f49Mul]; ext <;> ring
  have hf49_comm : ∀ a b : ZMod 7 × ZMod 7, f49Mul a b = f49Mul b a := by
    intro a b; dsimp [f49Mul]; ext <;> ring
  have hf49_one : ∀ a : ZMod 7 × ZMod 7, f49Mul (1, 0) a = a := by
    intro a; dsimp [f49Mul]; ext <;> ring
  have hcube_mul : ∀ a b : ZMod 7 × ZMod 7, f49Cube (f49Mul a b) = f49Mul (f49Cube a) (f49Cube b) := by
    intro a b; dsimp [f49Cube, f49Mul]; ext <;> ring
  have hqcube : f49Mul (f49Cube q) (f49Cube qinv) = (1, 0) := by
    rw [← hcube_mul, hqmul]; decide
  have hcontra : f49Cube (f49Mul p qinv) = (2, 0) := by
    rw [hcube_mul, heq, hf49_assoc, hf49_comm (2, 0), ← hf49_assoc, hqcube, hf49_one]
  exact f49_no_cube_eq_two (f49Mul p qinv) hcontra

lemma f49Mul_zero_left (p : ZMod 7 × ZMod 7) : f49Mul (0, 0) p = (0, 0) := by
  dsimp [f49Mul]; ext <;> ring

lemma f49Mul_zero_right (p : ZMod 7 × ZMod 7) : f49Mul p (0, 0) = (0, 0) := by
  dsimp [f49Mul]; ext <;> ring

lemma pi2_dvd_of_rho7_eq_zero {x : Zwi} (hx : rho7 x = (0, 0)) : ∃ y : Zwi, x = pi2Z * y := by
  have h1 : ((x.a + 2 * x.b : ℤ) : ZMod 7) = 0 := congrArg Prod.fst hx
  have h2 : ((x.c + 2 * x.d : ℤ) : ZMod 7) = 0 := congrArg Prod.snd hx
  obtain ⟨k1, hk1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h1
  obtain ⟨k2, hk2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h2
  -- Write a + b w = 7*k1 + b*(w - 2) = pi2Z * (pi1Z * k1 + (-1 - w) * b)
  refine ⟨⟨2 * k1 - x.b, 3 * k1 - x.b, 2 * k2 - x.d, 3 * k2 - x.d⟩, ?_⟩
  apply Zwi.ext <;> (simp only [pi2Z, mul_a, mul_b, mul_c, mul_d]; omega)

lemma no_norm_eq_w_in_Zwi :
    ∀ (m : ℕ) (X Y Z D : Zwi), normZ D ≤ m → D ≠ 0 →
      X ^ 3 + uZ * Y ^ 3 + uZ ^ 2 * Z ^ 3 - 3 * uZ * X * Y * Z = D ^ 3 * wZ → False := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X Y Z D hle hD0 heq
    rw [uZ_eq] at heq
    have hmod1 := congrArg rho7 heq
    have hr_cube : ∀ T : Zwi, rho7 (T ^ 3) = f49Cube (rho7 T) := fun T => by
      rw [show T ^ 3 = T * T * T by ring, rho7_mul, rho7_mul]; rfl
    have hr_lhs : rho7 (X ^ 3 + pi2Z * u0Z * Y ^ 3 + (pi2Z * u0Z) ^ 2 * Z ^ 3 -
        3 * (pi2Z * u0Z) * X * Y * Z) = f49Cube (rho7 X) := by
      rw [rho7_sub, rho7_add, rho7_add, hr_cube]
      have hz1 : rho7 (pi2Z * u0Z * Y ^ 3) = (0, 0) := by
        simp [rho7_mul, rho7_pi2, f49Mul_zero_left]
      have hz2 : rho7 ((pi2Z * u0Z) ^ 2 * Z ^ 3) = (0, 0) := by
        simp [sq, rho7_mul, rho7_pi2, f49Mul_zero_left]
      have hz3 : rho7 (3 * (pi2Z * u0Z) * X * Y * Z) = (0, 0) := by
        rw [show 3 * (pi2Z * u0Z) * X * Y * Z = pi2Z * (3 * u0Z * X * Y * Z) by ring]
        simp [rho7_mul, rho7_pi2, f49Mul_zero_left]
      rw [hz1, hz2, hz3]
      simp
    rw [hr_lhs, rho7_mul, hr_cube, rho7_w] at hmod1
    by_cases hD7 : rho7 D = (0, 0)
    · rw [hD7] at hmod1
      have hX7 : rho7 X = (0, 0) := by
        refine f49_cube_eq_zero ?_
        rw [hmod1]; decide
      obtain ⟨D', rfl⟩ := pi2_dvd_of_rho7_eq_zero hD7
      obtain ⟨X', rfl⟩ := pi2_dvd_of_rho7_eq_zero hX7
      have heq2 : pi2Z * (pi2Z ^ 2 * X' ^ 3 + u0Z * Y ^ 3 + pi2Z * u0Z ^ 2 * Z ^ 3 -
          3 * pi2Z * u0Z * X' * Y * Z) = pi2Z * (pi2Z ^ 2 * D' ^ 3 * wZ) := by
        linear_combination heq
      have h2 := mul_left_cancel_pi2 heq2
      have hmod2 := congrArg rho7 h2
      have hr2_lhs : rho7 (pi2Z ^ 2 * X' ^ 3 + u0Z * Y ^ 3 + pi2Z * u0Z ^ 2 * Z ^ 3 -
          3 * pi2Z * u0Z * X' * Y * Z) = f49Cube (rho7 Y) := by
        rw [rho7_sub, rho7_add, rho7_add]
        have hz1 : rho7 (pi2Z ^ 2 * X' ^ 3) = (0, 0) := by
          simp [sq, rho7_mul, rho7_pi2, f49Mul_zero_left]
        have hz2 : rho7 (pi2Z * u0Z ^ 2 * Z ^ 3) = (0, 0) := by
          simp [rho7_mul, rho7_pi2, f49Mul_zero_left]
        have hz3 : rho7 (3 * pi2Z * u0Z * X' * Y * Z) = (0, 0) := by
          rw [show 3 * pi2Z * u0Z * X' * Y * Z = pi2Z * (3 * u0Z * X' * Y * Z) by ring]
          simp [rho7_mul, rho7_pi2, f49Mul_zero_left]
        have hyu : rho7 (u0Z * Y ^ 3) = f49Cube (rho7 Y) := by
          rw [rho7_mul, rho7_u0, hr_cube]
          rcases f49Cube (rho7 Y) with ⟨p, q⟩
          simp [f49Mul]
        rw [hz1, hz2, hz3, hyu]
        simp
      have hr2_rhs : rho7 (pi2Z ^ 2 * D' ^ 3 * wZ) = (0, 0) := by
        simp [sq, rho7_mul, rho7_pi2, f49Mul_zero_left]
      rw [hr2_lhs, hr2_rhs] at hmod2
      have hY7 : rho7 Y = (0, 0) := f49_cube_eq_zero hmod2
      obtain ⟨Y', rfl⟩ := pi2_dvd_of_rho7_eq_zero hY7
      have heq3 : pi2Z * (pi2Z * X' ^ 3 + pi2Z ^ 2 * u0Z * Y' ^ 3 + u0Z ^ 2 * Z ^ 3 -
          3 * pi2Z * u0Z * X' * Y' * Z) = pi2Z * (pi2Z * D' ^ 3 * wZ) := by
        linear_combination h2
      have h3 := mul_left_cancel_pi2 heq3
      have hmod3 := congrArg rho7 h3
      have hr3_lhs : rho7 (pi2Z * X' ^ 3 + pi2Z ^ 2 * u0Z * Y' ^ 3 + u0Z ^ 2 * Z ^ 3 -
          3 * pi2Z * u0Z * X' * Y' * Z) = f49Cube (rho7 Z) := by
        rw [rho7_sub, rho7_add, rho7_add]
        have hz1 : rho7 (pi2Z * X' ^ 3) = (0, 0) := by simp [rho7_mul, rho7_pi2, f49Mul_zero_left]
        have hz2 : rho7 (pi2Z ^ 2 * u0Z * Y' ^ 3) = (0, 0) := by
          simp [sq, rho7_mul, rho7_pi2, f49Mul_zero_left]
        have hz3 : rho7 (3 * pi2Z * u0Z * X' * Y' * Z) = (0, 0) := by
          rw [show 3 * pi2Z * u0Z * X' * Y' * Z = pi2Z * (3 * u0Z * X' * Y' * Z) by ring]
          simp [rho7_mul, rho7_pi2, f49Mul_zero_left]
        have hzu : rho7 (u0Z ^ 2 * Z ^ 3) = f49Cube (rho7 Z) := by
          rw [sq, rho7_mul, rho7_mul, rho7_u0, hr_cube]
          rcases f49Cube (rho7 Z) with ⟨p, q⟩
          simp [f49Mul]
        rw [hz1, hz2, hz3, hzu]
        simp
      have hr3_rhs : rho7 (pi2Z * D' ^ 3 * wZ) = (0, 0) := by
        simp [rho7_mul, rho7_pi2, f49Mul_zero_left]
      rw [hr3_lhs, hr3_rhs] at hmod3
      have hZ7 : rho7 Z = (0, 0) := f49_cube_eq_zero hmod3
      obtain ⟨Z', rfl⟩ := pi2_dvd_of_rho7_eq_zero hZ7
      have heq4 : pi2Z * (X' ^ 3 + pi2Z * u0Z * Y' ^ 3 + (pi2Z * u0Z) ^ 2 * Z' ^ 3 -
          3 * (pi2Z * u0Z) * X' * Y' * Z') = pi2Z * (D' ^ 3 * wZ) := by
        linear_combination h3
      have h4 := mul_left_cancel_pi2 heq4
      have hD'0 : D' ≠ 0 := fun h => hD0 (by rw [h, mul_zero])
      have hpos : 0 < normZ D' := Nat.pos_of_ne_zero (mt (normZ_eq_zero_iff D').mp hD'0)
      have hlt : normZ D' < m := by
        rw [normZ_mul, normZ_pi2] at hle
        omega
      rw [← uZ_eq] at h4
      exact ih (normZ D') hlt X' Y' Z' D' le_rfl hD'0 h4
    · exact f49_no_cube_eq_two_mul_cube hD7 hmod1

end Zwi

/- Adjoin omega (X^2 + X + 1) to FBase, KExt, L and derive Kummer norm contradiction -/

def p3Poly (R : Type*) [CommRing R] : R[X] := X ^ 2 + X + 1

lemma p3Poly_FBase_irreducible : Irreducible (p3Poly FBase.{u}) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdeg : (p3Poly FBase.{u}).natDegree = 2 := by dsimp [p3Poly]; compute_degree!
    rw [hdeg]; decide
  · intro x hx
    have hev : x ^ 2 + x + 1 = 0 := by simpa [Polynomial.IsRoot, p3Poly] using hx
    let a := x.down.re
    let b := x.down.im
    have hre : a * a - b * b + a + 1 = 0 := by
      have := congrArg (fun z : FBase => z.down.re) hev
      simpa [sq, FBase.mul_down, FBase.add_down, FBase.one_down, FBase.zero_down,
        QGauss.mul_re, QGauss.add_re, QGauss.one_re, QGauss.zero_re, a, b] using this
    have him : 2 * a * b + b = 0 := by
      have := congrArg (fun z : FBase => z.down.im) hev
      have h1 : a * b + b * a + b + 0 = 0 := by
        simpa [sq, FBase.mul_down, FBase.add_down, FBase.one_down, FBase.zero_down,
          QGauss.mul_im, QGauss.add_im, QGauss.one_im, QGauss.zero_im, a, b] using this
      linarith
    have hbne : b ≠ 0 := by
      intro hb0
      rw [hb0] at hre
      nlinarith [sq_nonneg (2 * a + 1)]
    have ha : a = -1 / 2 := by
      have hfac : b * (2 * a + 1) = 0 := by linarith
      have : 2 * a + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hbne
      linarith
    rw [ha] at hre
    have hb2 : (2 * b) ^ 2 = 3 := by linarith
    have hnum : ((2 * b).num) ^ 2 = 3 * ((2 * b).den : ℤ) ^ 2 := by
      have hq : ((2 * b).num : ℚ) = (2 * b) * ((2 * b).den : ℚ) := (Rat.mul_den_eq_num (2 * b)).symm
      have hq2 : ((2 * b).num : ℚ) ^ 2 = 3 * ((2 * b).den : ℚ) ^ 2 := by
        rw [hq, mul_pow, hb2]
      exact_mod_cast hq2
    obtain ⟨_, hden0⟩ := Zwi.int_sq_eq_three_mul_sq hnum
    have hpos : 0 < (2 * b).den := (2 * b).pos
    omega

lemma p3Poly_irreducible_of_odd_finrank {E : Type u} [Field E] [Algebra FBase.{u} E]
    [FiniteDimensional FBase.{u} E] (hodd : Odd (Module.finrank FBase.{u} E)) :
    Irreducible (p3Poly E) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdeg : (p3Poly E).natDegree = 2 := by dsimp [p3Poly]; compute_degree!
    rw [hdeg]; decide
  · intro ω hω
    have hev : ω ^ 2 + ω + 1 = 0 := by simpa [Polynomial.IsRoot, p3Poly] using hω
    have hrootF : Polynomial.aeval ω (p3Poly FBase.{u}) = 0 := by
      simpa [p3Poly] using hev
    have hmin : minpoly FBase.{u} ω = p3Poly FBase.{u} := by
      have hmon : (p3Poly FBase.{u}).Monic := by
        have hlt : (X + 1 : (FBase.{u})[X]).degree < (X ^ 2 : (FBase.{u})[X]).degree := by
          compute_degree!
        have : p3Poly FBase.{u} = X ^ 2 + (X + 1) := by dsimp [p3Poly]; ring
        rw [this]; exact (Polynomial.monic_X_pow 2).add_of_left hlt
      exact (minpoly.eq_of_irreducible_of_monic p3Poly_FBase_irreducible hrootF hmon).symm
    have hdeg2 : (minpoly FBase.{u} ω).natDegree = 2 := by
      rw [hmin]; dsimp [p3Poly]; compute_degree!
    have hfin2 : Module.finrank FBase.{u} (IntermediateField.adjoin FBase.{u} ({ω} : Set E)) = 2 := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ω), hdeg2]
    have hmul := Module.finrank_mul_finrank FBase.{u}
      (IntermediateField.adjoin FBase.{u} ({ω} : Set E)) E
    rw [hfin2] at hmul
    rcases hodd with ⟨m, hm⟩
    omega

lemma no_norm_eq_omega_in_F' :
    ∀ [Fact (Irreducible (p3Poly FBase.{u}))],
    let F' := AdjoinRoot (p3Poly FBase.{u})
    let ω : F' := AdjoinRoot.root (p3Poly FBase.{u})
    let uF : F' := 14 + 21 * ω
    ∀ x y z : F', x ^ 3 + uF * y ^ 3 + uF ^ 2 * z ^ 3 - 3 * uF * x * y * z = ω → False := by
  intro _ F' ω uF x y z heq
  have hp3ne : p3Poly FBase.{u} ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 0) h; norm_num [p3Poly] at this
  have hω2 : ω ^ 2 = -ω - 1 := by
    have h : Polynomial.aeval ω (p3Poly FBase.{u}) = 0 := by
      rw [show ω = AdjoinRoot.root (p3Poly FBase.{u}) from rfl, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [p3Poly, map_add, map_pow, map_one, Polynomial.aeval_X] at h
    linear_combination h
  -- Express any element of F' in basis {1, ω} over FBase
  let pb := AdjoinRoot.powerBasis hp3ne
  have hdim : pb.dim = 2 := by
    change (p3Poly FBase.{u}).natDegree = 2
    dsimp [p3Poly]; compute_degree!
  let toCoords : F' → QGauss × QGauss := fun t =>
    ((pb.basis.repr t ⟨0, by rw [hdim]; omega⟩).down,
     (pb.basis.repr t ⟨1, by rw [hdim]; omega⟩).down)
  have hrepr : ∀ t : F',
      t = algebraMap FBase F' (FBase.up (toCoords t).1) +
          algebraMap FBase F' (FBase.up (toCoords t).2) * ω := by
    intro t
    have hsum := (pb.basis.sum_repr t).symm
    let e : Fin 2 ≃ Fin pb.dim := finCongr hdim.symm
    rw [← Fintype.sum_equiv e (fun j => pb.basis.repr t (e j) • pb.basis (e j))
      (fun i => pb.basis.repr t i • pb.basis i) (fun _ => rfl)] at hsum
    rw [Fin.sum_univ_two] at hsum
    have h0 : pb.basis (e 0) = 1 := by rw [PowerBasis.coe_basis]; simp [e]
    have h1 : pb.basis (e 1) = ω := by rw [PowerBasis.coe_basis]; simp [e, pb, ω]
    have he0 : e 0 = ⟨0, by rw [hdim]; omega⟩ := rfl
    have he1 : e 1 = ⟨1, by rw [hdim]; omega⟩ := rfl
    rw [h0, h1, he0, he1] at hsum
    have hup : ∀ a : FBase.{u}, FBase.up a.down = a := fun ⟨_⟩ => rfl
    change t = AdjoinRoot.of (p3Poly FBase.{u}) (FBase.up (toCoords t).1) +
      AdjoinRoot.of (p3Poly FBase.{u}) (FBase.up (toCoords t).2) * ω
    simpa [Algebra.smul_def, toCoords, hup] using hsum
  -- Define ring homomorphism φ : Zwi →+* F' sending (a,b,c,d) to (a + c i) + (b + d i) ω
  let iF' : F' := algebraMap FBase F' (FBase.up QGauss.I)
  have hiF'2 : iF' ^ 2 = -1 := by
    dsimp [iF']
    rw [sq, ← map_mul]
    have : (FBase.up QGauss.I : FBase.{u}) * FBase.up QGauss.I = -1 := by
      apply FBase.ext
      change QGauss.I * QGauss.I = -1
      exact QGauss.I_sq
    rw [this, map_neg, map_one]
  let φ : Zwi →+* F' :=
    { toFun := fun t => (t.a : F') + (t.b : F') * ω + (t.c : F') * iF' + (t.d : F') * ω * iF'
      map_zero' := by simp [Zwi.zero_a, Zwi.zero_b, Zwi.zero_c, Zwi.zero_d]
      map_one' := by simp [Zwi.one_a, Zwi.one_b, Zwi.one_c, Zwi.one_d]
      map_add' := fun p q => by
        change ((p.a + q.a : ℤ) : F') + ((p.b + q.b : ℤ) : F') * ω +
          ((p.c + q.c : ℤ) : F') * iF' + ((p.d + q.d : ℤ) : F') * ω * iF' = _
        push_cast; ring
      map_mul' := fun p q => by
        change (((p.a * q.a - p.b * q.b - (p.c * q.c - p.d * q.d) : ℤ) : F') +
          ((p.a * q.b + p.b * q.a - p.b * q.b - (p.c * q.d + p.d * q.c - p.d * q.d) : ℤ) : F') * ω +
          ((p.a * q.c - p.b * q.d + p.c * q.a - p.d * q.b : ℤ) : F') * iF' +
          ((p.a * q.d + p.b * q.c - p.b * q.d + p.c * q.b + p.d * q.a - p.d * q.b : ℤ) : F') * ω * iF') = _
        push_cast
        linear_combination -(((p.b : F') * q.b + (p.b : F') * q.d * iF' +
          (p.d : F') * q.b * iF' + (p.d : F') * q.d * iF' ^ 2) * hω2) -
          (((p.c : F') * q.c + ((p.c : F') * q.d + (p.d : F') * q.c) * ω -
            (p.d : F') * q.d * (ω + 1)) * hiF'2) }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have h_eq : algebraMap FBase F' (FBase.up ⟨(t.a : ℚ), (t.c : ℚ)⟩) +
        algebraMap FBase F' (FBase.up ⟨(t.b : ℚ), (t.d : ℚ)⟩) * ω = 0 := by
      have h1 : ∀ m n : ℤ, algebraMap FBase F' (FBase.up ⟨(m : ℚ), (n : ℚ)⟩) =
          (m : F') + (n : F') * iF' := fun m n => by
        have hq : (FBase.up ⟨(m : ℚ), (n : ℚ)⟩ : FBase.{u}) = (m : FBase.{u}) + (n : FBase.{u}) * FBase.up QGauss.I := by
          apply FBase.ext
          apply QGauss.ext
          · change (m : ℚ) = (m : ℚ) + ((n : ℚ) * 0 - 0 * 1); ring
          · change (n : ℚ) = 0 + ((n : ℚ) * 1 + 0 * 0); ring
        rw [hq, map_add, map_mul, map_intCast, map_intCast]
      rw [h1 t.a t.c, h1 t.b t.d]
      dsimp [φ] at ht
      linear_combination ht
    let e : Fin 2 ≃ Fin pb.dim := finCongr hdim.symm
    let v : Fin pb.dim → FBase.{u} := fun idx =>
      if (e.symm idx).1 = 0 then FBase.up ⟨(t.a : ℚ), (t.c : ℚ)⟩
      else FBase.up ⟨(t.b : ℚ), (t.d : ℚ)⟩
    have hlin : ∑ idx : Fin pb.dim, v idx • pb.basis idx = 0 := by
      rw [← Fintype.sum_equiv e (fun j => v (e j) • pb.basis (e j)) _ (fun _ => rfl)]
      rw [Fin.sum_univ_two]
      have h0 : pb.basis (e 0) = 1 := by rw [PowerBasis.coe_basis]; simp [e]
      have h1 : pb.basis (e 1) = ω := by rw [PowerBasis.coe_basis]; simp [e, pb, ω]
      rw [h0, h1]
      have hv0 : v (e 0) = FBase.up ⟨(t.a : ℚ), (t.c : ℚ)⟩ := by dsimp [v]
      have hv1 : v (e 1) = FBase.up ⟨(t.b : ℚ), (t.d : ℚ)⟩ := by dsimp [v]
      rw [hv0, hv1, Algebra.smul_def, Algebra.smul_def, mul_one]
      exact h_eq
    have hall := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent v hlin
    have h0v : FBase.up ⟨(t.a : ℚ), (t.c : ℚ)⟩ = 0 := by
      have := hall (e 0); dsimp [v] at this; exact this
    have h1v : FBase.up ⟨(t.b : ℚ), (t.d : ℚ)⟩ = 0 := by
      have := hall (e 1); dsimp [v] at this; exact this
    have hz0 : (⟨(t.a : ℚ), (t.c : ℚ)⟩ : QGauss) = 0 := congrArg FBase.down h0v
    have hz1 : (⟨(t.b : ℚ), (t.d : ℚ)⟩ : QGauss) = 0 := congrArg FBase.down h1v
    apply Zwi.ext
    · exact Int.cast_injective (congrArg QGauss.re hz0)
    · exact Int.cast_injective (congrArg QGauss.re hz1)
    · exact Int.cast_injective (congrArg QGauss.im hz0)
    · exact Int.cast_injective (congrArg QGauss.im hz1)
  -- Clear denominators of x, y, z
  have hclear : ∀ t : F', ∃ (D : ℕ), 0 < D ∧ ∃ T : Zwi, φ T = (D : F') * t := by
    intro t
    let p0 := (toCoords t).1
    let p1 := (toCoords t).2
    let D : ℕ := p0.re.den * p0.im.den * p1.re.den * p1.im.den
    have hDpos : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p0.re.pos p0.im.pos) p1.re.pos) p1.im.pos
    let a : ℤ := p0.re.num * (p0.im.den * p1.re.den * p1.im.den : ℕ)
    let c : ℤ := p0.im.num * (p0.re.den * p1.re.den * p1.im.den : ℕ)
    let b : ℤ := p1.re.num * (p0.re.den * p0.im.den * p1.im.den : ℕ)
    let d : ℤ := p1.im.num * (p0.re.den * p0.im.den * p1.re.den : ℕ)
    refine ⟨D, hDpos, ⟨a, b, c, d⟩, ?_⟩
    have hq_eq : ∀ (r : ℚ) (m : ℕ), ((r.num * (m : ℤ) : ℤ) : ℚ) = ((r.den * m : ℕ) : ℚ) * r := fun r m => by
      push_cast; rw [← Rat.mul_den_eq_num r]; ring
    have h0 : (FBase.up ⟨(a : ℚ), (c : ℚ)⟩ : FBase.{u}) = (D : FBase.{u}) * FBase.up p0 := by
      apply FBase.ext
      apply QGauss.ext
      · change ((p0.re.num * ((p0.im.den * p1.re.den * p1.im.den : ℕ) : ℤ) : ℤ) : ℚ) =
          (D : ℚ) * p0.re - 0 * p0.im
        rw [hq_eq p0.re (p0.im.den * p1.re.den * p1.im.den)]
        dsimp [D]; push_cast; ring
      · change ((p0.im.num * ((p0.re.den * p1.re.den * p1.im.den : ℕ) : ℤ) : ℤ) : ℚ) =
          (D : ℚ) * p0.im + 0 * p0.re
        rw [hq_eq p0.im (p0.re.den * p1.re.den * p1.im.den)]
        dsimp [D]; push_cast; ring
    have h1 : (FBase.up ⟨(b : ℚ), (d : ℚ)⟩ : FBase.{u}) = (D : FBase.{u}) * FBase.up p1 := by
      apply FBase.ext
      apply QGauss.ext
      · change ((p1.re.num * ((p0.re.den * p0.im.den * p1.im.den : ℕ) : ℤ) : ℤ) : ℚ) =
          (D : ℚ) * p1.re - 0 * p1.im
        rw [hq_eq p1.re (p0.re.den * p0.im.den * p1.im.den)]
        dsimp [D]; push_cast; ring
      · change ((p1.im.num * ((p0.re.den * p0.im.den * p1.re.den : ℕ) : ℤ) : ℤ) : ℚ) =
          (D : ℚ) * p1.im + 0 * p1.re
        rw [hq_eq p1.im (p0.re.den * p0.im.den * p1.re.den)]
        dsimp [D]; push_cast; ring
    have hlin : ∀ m n : ℤ, algebraMap FBase F' (FBase.up ⟨(m : ℚ), (n : ℚ)⟩) =
        (m : F') + (n : F') * iF' := fun m n => by
      have hq : (FBase.up ⟨(m : ℚ), (n : ℚ)⟩ : FBase.{u}) = (m : FBase.{u}) + (n : FBase.{u}) * FBase.up QGauss.I := by
        apply FBase.ext
        apply QGauss.ext
        · change (m : ℚ) = (m : ℚ) + ((n : ℚ) * 0 - 0 * 1); ring
        · change (n : ℚ) = 0 + ((n : ℚ) * 1 + 0 * 0); ring
      rw [hq, map_add, map_mul, map_intCast, map_intCast]
    calc φ ⟨a, b, c, d⟩
        = ((a : F') + (c : F') * iF') + ((b : F') + (d : F') * iF') * ω := by dsimp [φ]; ring
      _ = algebraMap FBase F' (FBase.up ⟨(a : ℚ), (c : ℚ)⟩) +
          algebraMap FBase F' (FBase.up ⟨(b : ℚ), (d : ℚ)⟩) * ω := by rw [hlin, hlin]
      _ = algebraMap FBase F' ((D : FBase.{u}) * FBase.up p0) +
          algebraMap FBase F' ((D : FBase.{u}) * FBase.up p1) * ω := by rw [h0, h1]
      _ = (D : F') * (algebraMap FBase F' (FBase.up p0) + algebraMap FBase F' (FBase.up p1) * ω) := by
          simp only [map_mul, map_natCast]; ring
      _ = (D : F') * t := by rw [← hrepr t]
  obtain ⟨Dx, hDx, X0, hX0⟩ := hclear x
  obtain ⟨Dy, hDy, Y0, hY0⟩ := hclear y
  obtain ⟨Dz, hDz, Z0, hZ0⟩ := hclear z
  let Dnat : ℕ := Dx * Dy * Dz
  have hDpos : 0 < Dnat := Nat.mul_pos (Nat.mul_pos hDx hDy) hDz
  let DZ : Zwi := (Dnat : Zwi)
  let XZ : Zwi := ((Dy * Dz : ℕ) : Zwi) * X0
  let YZ : Zwi := ((Dx * Dz : ℕ) : Zwi) * Y0
  let ZZ : Zwi := ((Dx * Dy : ℕ) : Zwi) * Z0
  have hDcast : (Dnat : F') = (Dx : F') * (Dy : F') * (Dz : F') := by
    dsimp [Dnat]; rw [Nat.cast_mul, Nat.cast_mul]
  have hXeq : φ XZ = (Dnat : F') * x := by
    dsimp [XZ]; rw [map_mul, map_natCast, hX0, Nat.cast_mul, hDcast]; ring
  have hYeq : φ YZ = (Dnat : F') * y := by
    dsimp [YZ]; rw [map_mul, map_natCast, hY0, Nat.cast_mul, hDcast]; ring
  have hZeq : φ ZZ = (Dnat : F') * z := by
    dsimp [ZZ]; rw [map_mul, map_natCast, hZ0, Nat.cast_mul, hDcast]; ring
  have hDeq : φ DZ = (Dnat : F') := by dsimp [DZ]; rw [map_natCast]
  have hφu : φ Zwi.uZ = uF := by dsimp [φ, Zwi.uZ, uF]; norm_num
  have hφw : φ Zwi.wZ = ω := by dsimp [φ, Zwi.wZ]; simp
  have heqZ : XZ ^ 3 + Zwi.uZ * YZ ^ 3 + Zwi.uZ ^ 2 * ZZ ^ 3 - 3 * Zwi.uZ * XZ * YZ * ZZ =
      DZ ^ 3 * Zwi.wZ := by
    apply hφ_inj
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hXeq, hYeq, hZeq, hDeq, hφu, hφw]
    linear_combination ((Dnat : F') ^ 3) * heq
  have hDZne : DZ ≠ 0 := by
    intro h0
    have := congrArg Zwi.a h0
    change (Dnat : ℤ) = 0 at this
    omega
  exact Zwi.no_norm_eq_w_in_Zwi (Zwi.normZ DZ) XZ YZ ZZ DZ le_rfl hDZne heqZ

private lemma theta_basis_in_K' [Fact (Irreducible (p3Poly FBase.{u}))]
    [Fact (Irreducible (p3Poly KExt.{u}))]
    (ιFK : AdjoinRoot (p3Poly FBase.{u}) →+* AdjoinRoot (p3Poly KExt.{u}))
    (hιFK_ω : ιFK (AdjoinRoot.root (p3Poly FBase.{u})) = AdjoinRoot.root (p3Poly KExt.{u}))
    (hιFK_of : ∀ a : FBase.{u}, ιFK (AdjoinRoot.of (p3Poly FBase.{u}) a) =
      AdjoinRoot.of (p3Poly KExt.{u}) (algebraMap FBase KExt a))
    (hωF2 : AdjoinRoot.root (p3Poly FBase.{u}) ^ 2 = -AdjoinRoot.root (p3Poly FBase.{u}) - 1)
    (hωK2 : AdjoinRoot.root (p3Poly KExt.{u}) ^ 2 = -AdjoinRoot.root (p3Poly KExt.{u}) - 1) :
    let ωF : AdjoinRoot (p3Poly FBase.{u}) := AdjoinRoot.root (p3Poly FBase.{u})
    let ωK : AdjoinRoot (p3Poly KExt.{u}) := AdjoinRoot.root (p3Poly KExt.{u})
    let θ : AdjoinRoot (p3Poly KExt.{u}) :=
      AdjoinRoot.of (p3Poly KExt.{u}) alphaK +
      ωK * AdjoinRoot.of (p3Poly KExt.{u}) betaK +
      ωK ^ 2 * AdjoinRoot.of (p3Poly KExt.{u}) gammaK
    θ ^ 3 = ιFK (14 + 21 * ωF) ∧
      ∀ c0 : AdjoinRoot (p3Poly KExt.{u}), ∃ x y z : AdjoinRoot (p3Poly FBase.{u}),
        c0 = ιFK x + ιFK y * θ + ιFK z * θ ^ 2 := by
  intro ωF ωK θ
  let F' := AdjoinRoot (p3Poly FBase.{u})
  let K' := AdjoinRoot (p3Poly KExt.{u})
  have hιFK_ω' : ιFK ωF = ωK := hιFK_ω
  have hωF2 : ωF ^ 2 = -ωF - 1 := hωF2
  have hωK2 : ωK ^ 2 = -ωK - 1 := hωK2
  have : CharZero KExt.{u} := charZero_of_injective_algebraMap (algebraMap FBase.{u} KExt.{u}).injective
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap FBase.{u} F').injective
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap KExt.{u} K').injective
  let α0K : K' := AdjoinRoot.of (p3Poly KExt.{u}) alphaK
  let α1K : K' := AdjoinRoot.of (p3Poly KExt.{u}) betaK
  let α2K : K' := AdjoinRoot.of (p3Poly KExt.{u}) gammaK
  have hα0_cube : α0K ^ 3 = -α0K ^ 2 + 2 * α0K + 1 := by
    have := congrArg (AdjoinRoot.of (p3Poly KExt.{u})) alphaK_cube.{u}
    simp only [map_add, map_neg, map_mul, map_pow, map_one, map_ofNat] at this
    exact this
  have hα1_eq : α1K = α0K ^ 2 - 2 := by
    dsimp [α1K, α0K, betaK]; simp only [map_sub, map_pow, map_ofNat]
  have hα2_eq : α2K = -α0K ^ 2 - α0K + 1 := by
    dsimp [α2K, α0K, gammaK]; simp only [map_add, map_sub, map_neg, map_pow, map_one]
  let uF : F' := 14 + 21 * ωF
  have hθ_cube : θ ^ 3 = ιFK uF := by
    have hιu : ιFK uF = 14 + 21 * ωK := by
      dsimp [uF]; simp only [map_add, map_mul, map_ofNat, hιFK_ω']
    rw [hιu]
    change (α0K + ωK * α1K + ωK ^ 2 * α2K) ^ 3 = 14 + 21 * ωK
    rw [hα1_eq, hα2_eq]
    have hω3 : ωK ^ 3 = 1 := by linear_combination (ωK - 1) * hωK2
    have hstep : (α0K + ωK * (α0K ^ 2 - 2) + (-ωK - 1) * (-α0K ^ 2 - α0K + 1)) ^ 3 = 14 + 21 * ωK := by
      have h1 : α0K + ωK * (α0K ^ 2 - 2) + (-ωK - 1) * (-α0K ^ 2 - α0K + 1) =
          (α0K ^ 2 + 2 * α0K - 1) + ωK * (2 * α0K ^ 2 + α0K - 3) := by ring
      rw [h1]
      set A := α0K ^ 2 + 2 * α0K - 1
      set B := 2 * α0K ^ 2 + α0K - 3
      have hA3 : A ^ 3 = 7 * α0K ^ 2 + 14 * α0K := by
        dsimp [A]
        linear_combination (α0K ^ 3 + 5 * α0K ^ 2 + 6 * α0K + 1) * hα0_cube
      have hA2B : A ^ 2 * B = 7 * α0K ^ 2 + 7 * α0K - 7 := by
        dsimp [A, B]
        linear_combination (2 * α0K ^ 3 + 7 * α0K ^ 2 + 2 * α0K - 4) * hα0_cube
      have hAB2 : A * B ^ 2 = 7 * α0K ^ 2 + 7 * α0K - 14 := by
        dsimp [A, B]
        linear_combination (4 * α0K ^ 3 + 8 * α0K ^ 2 - 7 * α0K - 5) * hα0_cube
      have hB3 : B ^ 3 = 14 * α0K ^ 2 + 7 * α0K - 28 := by
        dsimp [B]
        linear_combination (8 * α0K ^ 3 + 4 * α0K ^ 2 - 18 * α0K - 1) * hα0_cube
      have hexp : (A + ωK * B) ^ 3 = (A ^ 3 + B ^ 3 - 3 * (A * B ^ 2)) +
          ωK * (3 * (A ^ 2 * B) - 3 * (A * B ^ 2)) := by
        linear_combination (3 * A * B ^ 2) * hωK2 + (B ^ 3) * hω3
      rw [hexp, hA3, hA2B, hAB2, hB3]
      ring
    rw [hωK2]
    exact hstep
  refine ⟨hθ_cube, fun c0 => ?_⟩
  have hp3Kne : p3Poly KExt.{u} ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 0) h; norm_num [p3Poly] at this
  let pbK' := AdjoinRoot.powerBasis hp3Kne
  have hdimK' : pbK'.dim = 2 := by
    change (p3Poly KExt.{u}).natDegree = 2
    dsimp [p3Poly]; compute_degree!
  let k0 : KExt.{u} := pbK'.basis.repr c0 ⟨0, by rw [hdimK']; omega⟩
  let k1 : KExt.{u} := pbK'.basis.repr c0 ⟨1, by rw [hdimK']; omega⟩
  have hc0_eq : c0 = AdjoinRoot.of (p3Poly KExt.{u}) k0 + AdjoinRoot.of (p3Poly KExt.{u}) k1 * ωK := by
    have hsum := (pbK'.basis.sum_repr c0).symm
    let e : Fin 2 ≃ Fin pbK'.dim := finCongr hdimK'.symm
    rw [← Fintype.sum_equiv e (fun j => pbK'.basis.repr c0 (e j) • pbK'.basis (e j))
      (fun i => pbK'.basis.repr c0 i • pbK'.basis i) (fun _ => rfl)] at hsum
    rw [Fin.sum_univ_two] at hsum
    have h0 : pbK'.basis (e 0) = 1 := by rw [PowerBasis.coe_basis]; simp [e]
    have h1 : pbK'.basis (e 1) = ωK := by rw [PowerBasis.coe_basis]; simp [e, pbK', ωK]
    have he0 : e 0 = ⟨0, by rw [hdimK']; omega⟩ := rfl
    have he1 : e 1 = ⟨1, by rw [hdimK']; omega⟩ := rfl
    rw [h0, h1, he0, he1] at hsum
    simpa [Algebra.smul_def, k0, k1] using hsum
  let A0 : F' := AdjoinRoot.of (p3Poly FBase.{u}) (MO466255Disproof.c0 k0) +
    AdjoinRoot.of (p3Poly FBase.{u}) (MO466255Disproof.c0 k1) * ωF
  let A1 : F' := AdjoinRoot.of (p3Poly FBase.{u}) (MO466255Disproof.c1 k0) +
    AdjoinRoot.of (p3Poly FBase.{u}) (MO466255Disproof.c1 k1) * ωF
  let A2 : F' := AdjoinRoot.of (p3Poly FBase.{u}) (MO466255Disproof.c2 k0) +
    AdjoinRoot.of (p3Poly FBase.{u}) (MO466255Disproof.c2 k1) * ωF
  have hc0_A : c0 = ιFK A0 + ιFK A1 * α0K + ιFK A2 * α0K ^ 2 := by
    rw [hc0_eq]
    conv_lhs => rw [eq_coords k0, eq_coords k1]
    dsimp [A0, A1, A2]
    simp only [map_add, map_mul, map_pow, hιFK_of, hιFK_ω', α0K, AdjoinRoot.algebraMap_eq]
    ring
  let inv23 : F' := (2 + 3 * ωF)⁻¹
  have h23_ne : (2 + 3 * ωF : F') ≠ 0 := by
    intro h0
    have h7 : (7 : F') = (2 + 3 * ωF) * (-1 - 3 * ωF) := by
      linear_combination 9 * hωF2
    rw [h0, zero_mul] at h7
    exact (by norm_num : (7 : F') ≠ 0) h7
  let θbar : K' := α0K + ωK ^ 2 * α1K + ωK * α2K
  have hθ_θbar : θ * θbar = 7 := by
    change (α0K + ωK * α1K + ωK ^ 2 * α2K) * (α0K + ωK ^ 2 * α1K + ωK * α2K) = 7
    rw [hα1_eq, hα2_eq]
    have h1 : α0K + ωK * (α0K ^ 2 - 2) + ωK ^ 2 * (-α0K ^ 2 - α0K + 1) =
        (α0K ^ 2 + 2 * α0K - 1) + ωK * (2 * α0K ^ 2 + α0K - 3) := by
      linear_combination (-α0K ^ 2 - α0K + 1) * hωK2
    have h2 : α0K + ωK ^ 2 * (α0K ^ 2 - 2) + ωK * (-α0K ^ 2 - α0K + 1) =
        (-α0K ^ 2 + α0K + 2) + ωK * (-2 * α0K ^ 2 - α0K + 3) := by
      linear_combination (α0K ^ 2 - 2) * hωK2
    rw [h1, h2]
    linear_combination (3 * α0K) * hα0_cube - ((2 * α0K ^ 2 + α0K - 3) ^ 2) * hωK2
  have hθbar_eq : θbar = ιFK inv23 * θ ^ 2 := by
    have h23K : ιFK (2 + 3 * ωF) = 2 + 3 * ωK := by
      simp only [map_add, map_mul, map_ofNat, hιFK_ω']
    have h23K_ne : (2 + 3 * ωK : K') ≠ 0 := by
      rw [← h23K]; exact (map_ne_zero_iff ιFK ιFK.injective).mpr h23_ne
    have hθne : θ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hθ_θbar
      exact (by norm_num : (0 : K') ≠ 7) hθ_θbar
    have hmul : (2 + 3 * ωK) * (θ * θbar) = θ * θ ^ 2 := by
      rw [hθ_θbar, ← pow_succ', hθ_cube]
      have : ιFK uF = 7 * (2 + 3 * ωK) := by
        dsimp [uF]; simp only [map_add, map_mul, map_ofNat, hιFK_ω']; ring
      rw [this]; ring
    have hcancel : (2 + 3 * ωK) * θbar = θ ^ 2 :=
      mul_left_cancel₀ hθne (by linear_combination hmul)
    have hinv : ιFK inv23 = (2 + 3 * ωK)⁻¹ := by
      dsimp [inv23]; rw [map_inv₀, h23K]
    rw [hinv]
    apply mul_left_cancel₀ h23K_ne
    rw [← mul_assoc, mul_inv_cancel₀ h23K_ne, one_mul]
    exact hcancel
  have h3α0 : 3 * α0K = -1 + θ + θbar := by
    change 3 * α0K = -1 + (α0K + ωK * α1K + ωK ^ 2 * α2K) + (α0K + ωK ^ 2 * α1K + ωK * α2K)
    rw [hα1_eq, hα2_eq]
    linear_combination (α0K + 1) * hωK2
  have h3α0_sq : 3 * α0K ^ 2 = 5 + ωK ^ 2 * θ + ωK * θbar := by
    change 3 * α0K ^ 2 = 5 + ωK ^ 2 * (α0K + ωK * α1K + ωK ^ 2 * α2K) +
      ωK * (α0K + ωK ^ 2 * α1K + ωK * α2K)
    rw [hα1_eq, hα2_eq]
    linear_combination (3 * α0K ^ 2 + ωK ^ 2 * (α0K ^ 2 + α0K - 1) +
      ωK * (-3 * α0K ^ 2 - α0K + 5) - 5) * hωK2
  have h3ne : (3 : K') ≠ 0 := by norm_num
  have h3div : ∀ t : K', 3 * (t / 3) = t := fun t => mul_div_cancel₀ t h3ne
  have hα0_in : α0K = ιFK (-1 / 3) + ιFK (1 / 3) * θ + ιFK (inv23 / 3) * θ ^ 2 := by
    rw [hθbar_eq] at h3α0
    apply mul_left_cancel₀ h3ne
    simp only [map_div₀, map_neg, map_one, map_ofNat]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, h3div, h3div, h3div, one_mul]
    exact h3α0
  have hα0sq_in : α0K ^ 2 = ιFK (5 / 3) + ιFK (ωF ^ 2 / 3) * θ + ιFK (ωF * inv23 / 3) * θ ^ 2 := by
    rw [hθbar_eq] at h3α0_sq
    apply mul_left_cancel₀ h3ne
    simp only [map_div₀, map_mul, map_pow, map_ofNat, hιFK_ω']
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, h3div, h3div, h3div]
    linear_combination h3α0_sq
  refine ⟨A0 + A1 * (-1 / 3) + A2 * (5 / 3),
          A1 * (1 / 3) + A2 * (ωF ^ 2 / 3),
          A1 * (inv23 / 3) + A2 * (ωF * inv23 / 3), ?_⟩
  rw [hc0_A, hα0sq_in, hα0_in]
  simp only [map_add, map_mul]
  ring

lemma not_isCyclic_gal_F_L {L : Type u} [Field L] [Algebra FBase.{u} L] [Algebra KExt.{u} L]
    [IsScalarTower FBase.{u} KExt.{u} L] [FiniteDimensional KExt.{u} L]
    (hfinKL : Module.finrank KExt.{u} L = 3)
    (hnormFL : Normal FBase.{u} L)
    (hcyc : IsCyclic (L ≃ₐ[FBase.{u}] L)) : False := by
  have : FiniteDimensional FBase.{u} L := Module.Finite.trans KExt.{u} L
  have hfinFL : Module.finrank FBase.{u} L = 9 := by
    rw [← Module.finrank_mul_finrank FBase.{u} KExt.{u} L, finrank_F_K, hfinKL]
  have : IsGalois FBase.{u} L := isGalois_iff.mpr ⟨inferInstance, hnormFL⟩
  have hcardG : Nat.card (L ≃ₐ[FBase.{u}] L) = 9 := by
    rw [IsGalois.card_aut_eq_finrank, hfinFL]
  have : Fact (Irreducible (p3Poly FBase.{u})) := ⟨p3Poly_FBase_irreducible⟩
  have : Fact (Irreducible (p3Poly KExt.{u})) :=
    ⟨p3Poly_irreducible_of_odd_finrank (by rw [finrank_F_K]; exact ⟨1, rfl⟩)⟩
  have : Fact (Irreducible (p3Poly L)) :=
    ⟨p3Poly_irreducible_of_odd_finrank (by rw [hfinFL]; exact ⟨4, rfl⟩)⟩
  let F' := AdjoinRoot (p3Poly FBase.{u})
  let K' := AdjoinRoot (p3Poly KExt.{u})
  let L' := AdjoinRoot (p3Poly L)
  let ωF : F' := AdjoinRoot.root (p3Poly FBase.{u})
  let ωK : K' := AdjoinRoot.root (p3Poly KExt.{u})
  let ωL : L' := AdjoinRoot.root (p3Poly L)
  have hωL2 : ωL ^ 2 = -ωL - 1 := by
    have h : Polynomial.aeval ωL (p3Poly L) = 0 := by
      rw [show ωL = AdjoinRoot.root (p3Poly L) from rfl, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [p3Poly, map_add, map_pow, map_one, Polynomial.aeval_X] at h
    linear_combination h
  have hωL3 : ωL ^ 3 = 1 := by
    linear_combination (ωL - 1) * hωL2
  have hωK2 : ωK ^ 2 = -ωK - 1 := by
    have h : Polynomial.aeval ωK (p3Poly KExt.{u}) = 0 := by
      rw [show ωK = AdjoinRoot.root (p3Poly KExt.{u}) from rfl, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [p3Poly, map_add, map_pow, map_one, Polynomial.aeval_X] at h
    linear_combination h
  have hωF2 : ωF ^ 2 = -ωF - 1 := by
    have h : Polynomial.aeval ωF (p3Poly FBase.{u}) = 0 := by
      rw [show ωF = AdjoinRoot.root (p3Poly FBase.{u}) from rfl, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [p3Poly, map_add, map_pow, map_one, Polynomial.aeval_X] at h
    linear_combination h
  -- Natural field embeddings F' -> K' -> L' sending ωF ↦ ωK ↦ ωL
  let ιFK : F' →+* K' :=
    AdjoinRoot.lift ((AdjoinRoot.of (p3Poly KExt.{u})).comp (algebraMap FBase KExt)) ωK (by
      show Polynomial.eval₂ _ ωK (X ^ 2 + X + 1) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one]
      linear_combination hωK2)
  let ιKL : K' →+* L' :=
    AdjoinRoot.lift ((AdjoinRoot.of (p3Poly L)).comp (algebraMap KExt L)) ωL (by
      show Polynomial.eval₂ _ ωL (X ^ 2 + X + 1) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one]
      linear_combination hωL2)
  have hιFK_ω : ιFK ωF = ωK := AdjoinRoot.lift_root _
  have hιKL_ω : ιKL ωK = ωL := AdjoinRoot.lift_root _
  have hιFK_of : ∀ a : FBase.{u}, ιFK (AdjoinRoot.of _ a) = AdjoinRoot.of _ (algebraMap FBase KExt a) :=
    fun a => AdjoinRoot.lift_of _
  have hιKL_of : ∀ k : KExt.{u}, ιKL (AdjoinRoot.of _ k) = AdjoinRoot.of _ (algebraMap KExt L k) :=
    fun k => AdjoinRoot.lift_of _
  -- Generator σ of Gal(L/F) of order 9
  obtain ⟨σ, hσgen⟩ := hcyc.exists_generator
  have hσ_ord : orderOf σ = 9 := by
    rw [← hcardG, orderOf_eq_card_of_forall_mem_zpowers hσgen]
  have hσ9 : σ ^ 9 = 1 := by rw [← hσ_ord, pow_orderOf_eq_one]
  -- σ³ fixes KExt (unique subgroup of order 3 in cyclic group of order 9)
  let Ksub : IntermediateField FBase.{u} L := (IsScalarTower.toAlgHom FBase.{u} KExt.{u} L).fieldRange
  let N : Subgroup (L ≃ₐ[FBase.{u}] L) := Ksub.fixingSubgroup
  have hfinKsub : Module.finrank FBase.{u} Ksub = 3 := by
    have eK : KExt.{u} ≃ₐ[FBase.{u}] Ksub :=
      AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom FBase.{u} KExt.{u} L)
    rw [← eK.toLinearEquiv.finrank_eq, finrank_F_K]
  have hcardN : Nat.card N = 3 := by
    have hmul := Module.finrank_mul_finrank FBase.{u} Ksub L
    rw [hfinKsub, hfinFL] at hmul
    have hfinKL' : Module.finrank Ksub L = 3 := by omega
    rw [← IntermediateField.finrank_fixedField_eq_card N,
        IsGalois.fixedField_fixingSubgroup Ksub, hfinKL']
  have hσ3_mem_N : σ ^ 3 ∈ N := by
    -- Pick any non-identity element h ∈ N; h = σ^m with 3 ∣ m and 9 ∤ m, so σ^3 ∈ ⟨h⟩ ≤ N
    have hex : ∃ h ∈ N, h ≠ 1 := by
      by_contra hall
      push Not at hall
      have hbot : N = ⊥ := (Subgroup.eq_bot_iff_forall N).mpr fun x hx => hall x hx
      rw [hbot, Subgroup.card_bot] at hcardN
      omega
    obtain ⟨h, hhN, hh1⟩ := hex
    obtain ⟨k, hk⟩ := hσgen h
    dsimp only at hk
    have hh3 : h ^ 3 = 1 := by
      have : (⟨h, hhN⟩ : N) ^ 3 = 1 := by
        have hord := orderOf_dvd_natCard (⟨h, hhN⟩ : N)
        rw [hcardN] at hord
        exact orderOf_dvd_iff_pow_eq_one.mp hord
      exact congrArg Subtype.val this
    have h9dvd : (9 : ℤ) ∣ 3 * k := by
      have hpow : σ ^ (3 * k) = 1 := by
        rw [mul_comm, zpow_mul, hk]
        change h ^ ((3 : ℕ) : ℤ) = 1
        rw [zpow_natCast]
        exact hh3
      have := orderOf_dvd_iff_zpow_eq_one.mpr hpow
      rwa [hσ_ord] at this
    have h3dvd : (3 : ℤ) ∣ k := by omega
    rcases h3dvd with ⟨m, rfl⟩
    have hm_n3 : ¬ (3 : ℤ) ∣ m := by
      intro h3m
      rcases h3m with ⟨q, rfl⟩
      apply hh1
      rw [← hk]
      have : (3 * (3 * q) : ℤ) = ((9 : ℕ) : ℤ) * q := by push_cast; ring
      rw [this, zpow_mul, zpow_natCast, hσ9, one_zpow]
    have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
    have hpow_m : h = (σ ^ 3) ^ m := by
      rw [← hk, show (3 * m : ℤ) = ((3 : ℕ) : ℤ) * m from rfl, zpow_mul, zpow_natCast]
    have hσ3_3 : (σ ^ 3) ^ (3 : ℤ) = 1 := by
      change (σ ^ 3) ^ ((3 : ℕ) : ℤ) = 1
      rw [zpow_natCast, ← pow_mul, hσ9]
    rcases hmod with hm1 | hm2
    · have h1 : h = σ ^ 3 := by
        have hq : m = 3 * (m / 3) + 1 := by omega
        rw [hpow_m, hq, zpow_add, zpow_one, zpow_mul, hσ3_3, one_zpow, one_mul]
      rwa [← h1]
    · have h2 : h ^ 2 = σ ^ 3 := by
        have hq : 2 * m = 3 * (2 * (m / 3) + 1) + 1 := by omega
        have hsq : h ^ 2 = (σ ^ 3) ^ (2 * m) := by
          rw [hpow_m, ← zpow_natCast, ← zpow_mul, mul_comm]
          rfl
        rw [hsq, hq, zpow_add, zpow_one, zpow_mul, hσ3_3, one_zpow, one_mul]
      rw [← h2]
      exact N.pow_mem hhN 2
  have hσ3_fixes_K : ∀ k : KExt.{u}, (σ ^ 3) (algebraMap KExt L k) = algebraMap KExt L k :=
    fun k => hσ3_mem_N ⟨algebraMap KExt L k, ⟨k, rfl⟩⟩
  -- Restrict σ to KExt as an automorphism σK : KExt ≃ₐ[FBase] KExt of order 3
  have hσ_pres_K : ∀ k : KExt.{u}, ∃ k' : KExt.{u}, σ (algebraMap KExt L k) = algebraMap KExt L k' := by
    intro k
    have hmem : σ (algebraMap KExt L k) ∈ Ksub := by
      have hnormK : Normal FBase.{u} Ksub := by
        let eK : KExt.{u} ≃ₐ[FBase.{u}] Ksub :=
          AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom FBase.{u} KExt.{u} L)
        exact Normal.of_algEquiv eK
      exact AlgEquiv.restrictNormal_commutes σ Ksub ⟨algebraMap KExt L k, ⟨k, rfl⟩⟩ ▸
        (σ.restrictNormal Ksub ⟨algebraMap KExt L k, ⟨k, rfl⟩⟩).2
    rcases hmem with ⟨k', hk'⟩
    exact ⟨k', hk'.symm⟩
  -- Lift any FBase-automorphism g of L to an automorphism liftAut g of L' fixing ωL
  let liftAut : (L ≃ₐ[FBase.{u}] L) → (L' →+* L') := fun g =>
    AdjoinRoot.lift ((AdjoinRoot.of (p3Poly L)).comp g.toRingHom) ωL (by
      show Polynomial.eval₂ _ ωL (X ^ 2 + X + 1) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one]
      linear_combination hωL2)
  have hlift_of : ∀ g (x : L), liftAut g (AdjoinRoot.of _ x) = AdjoinRoot.of _ (g x) :=
    fun g x => AdjoinRoot.lift_of _
  have hlift_ω : ∀ g, liftAut g ωL = ωL := fun g => AdjoinRoot.lift_root _
  have hlift_mul : ∀ g₁ g₂, liftAut (g₁ * g₂) = (liftAut g₁).comp (liftAut g₂) := by
    intro g₁ g₂
    apply AdjoinRoot.ringHom_ext
    · ext x; simp [hlift_of, AlgEquiv.mul_apply]
    · change liftAut (g₁ * g₂) ωL = liftAut g₁ (liftAut g₂ ωL)
      simp [hlift_ω]
  have hlift_one : liftAut 1 = RingHom.id L' := by
    apply AdjoinRoot.ringHom_ext
    · ext x; simp [hlift_of]
    · change liftAut 1 ωL = ωL
      exact hlift_ω 1
  have hlift_pow : ∀ g (n : ℕ) (x : L'), liftAut (g ^ n) x = (liftAut g)^[n] x := by
    intro g n
    induction n with
    | zero => intro x; simp [hlift_one]
    | succ k ih =>
      intro x
      rw [pow_succ', hlift_mul, RingHom.comp_apply, ih, Function.iterate_succ_apply']
  let σ' : L' →+* L' := liftAut σ
  let τ' : L' →+* L' := liftAut (σ ^ 3)
  have hσ'ω : σ' ωL = ωL := hlift_ω σ
  have hτ'ω : τ' ωL = ωL := hlift_ω (σ ^ 3)
  have hτ'_eq : ∀ x : L', τ' x = σ' (σ' (σ' x)) := fun x => by
    dsimp [τ', σ']; rw [hlift_pow]; rfl
  have hτ'_comm : ∀ x : L', τ' (σ' x) = σ' (τ' x) := fun x => by
    rw [hτ'_eq, hτ'_eq]
  have hτ'3 : ∀ x : L', τ' (τ' (τ' x)) = x := fun x => by
    have : τ' (τ' (τ' x)) = liftAut ((σ ^ 3) ^ 3) x := (hlift_pow (σ ^ 3) 3 x).symm
    rw [this, ← pow_mul, hσ9, hlift_one, RingHom.id_apply]
  have hτ'_ne_id : τ' ≠ RingHom.id L' := by
    intro h
    have hσ3_eq1 : σ ^ 3 = 1 := by
      ext x
      have hx := RingHom.congr_fun h (AdjoinRoot.of (p3Poly L) x)
      rw [hlift_of, RingHom.id_apply] at hx
      exact (AdjoinRoot.of (p3Poly L)).injective hx
    have hdiv : orderOf σ ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hσ3_eq1
    rw [hσ_ord] at hdiv
    omega
  have hτ'2_ne_id : τ'.comp τ' ≠ RingHom.id L' := by
    intro h
    have hσ6_eq1 : σ ^ 6 = 1 := by
      ext x
      have hx := RingHom.congr_fun h (AdjoinRoot.of (p3Poly L) x)
      simp only [RingHom.comp_apply, RingHom.id_apply, τ', hlift_of] at hx
      have h1 : (σ ^ 3) ((σ ^ 3) x) = (σ ^ 6) x := by
        rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, AlgEquiv.mul_apply]
      rw [h1] at hx
      exact (AdjoinRoot.of (p3Poly L)).injective hx
    have hdiv : orderOf σ ∣ 6 := orderOf_dvd_iff_pow_eq_one.mpr hσ6_eq1
    rw [hσ_ord] at hdiv
    omega
  have hτ'_ne_τ'2 : τ' ≠ τ'.comp τ' := by
    intro h
    apply hτ'_ne_id
    apply RingHom.ext
    intro x
    have hx := RingHom.congr_fun h (τ' (τ' x))
    simp only [RingHom.comp_apply, hτ'3] at hx
    exact hx.symm
  -- Lagrange resolvent: find η ≠ 0 in L' with τ' η = ωL * η using Dedekind's linear independence
  have hex_η : ∃ η : L', η ≠ 0 ∧ τ' η = ωL * η := by
    have hne_all : ∃ x : L', x + ωL ^ 2 * τ' x + ωL * τ' (τ' x) ≠ 0 := by
      by_contra hall
      push Not at hall
      let f0 : L' →* L' := (RingHom.id L').toMonoidHom
      let f1 : L' →* L' := τ'.toMonoidHom
      let f2 : L' →* L' := (τ'.comp τ').toMonoidHom
      have hf01 : f0 ≠ f1 := fun h => hτ'_ne_id (RingHom.ext fun x => DFunLike.congr_fun h x).symm
      have hf02 : f0 ≠ f2 := fun h => hτ'2_ne_id (RingHom.ext fun x => DFunLike.congr_fun h x).symm
      have hf12 : f1 ≠ f2 := fun h => hτ'_ne_τ'2 (RingHom.ext fun x => DFunLike.congr_fun h x)
      let g : Fin 3 → (L' →* L') := ![f0, f1, f2]
      have hg_inj : Function.Injective g := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
        · exact absurd hij hf01
        · exact absurd hij hf02
        · exact absurd hij.symm hf01
        · exact absurd hij hf12
        · exact absurd hij.symm hf02
        · exact absurd hij.symm hf12
      have hli := (linearIndependent_monoidHom L' L').comp g hg_inj
      let coef : Fin 3 → L' := ![1, ωL ^ 2, ωL]
      have hsum0 : ∑ i : Fin 3, coef i • (g i : L' → L') = 0 := by
        funext x
        rw [Finset.sum_apply, Fin.sum_univ_three]
        simpa [coef, g, f0, f1, f2] using hall x
      have hc0 := Fintype.linearIndependent_iff.mp hli coef hsum0 0
      exact one_ne_zero hc0
    obtain ⟨x, hx⟩ := hne_all
    refine ⟨x + ωL ^ 2 * τ' x + ωL * τ' (τ' x), hx, ?_⟩
    simp only [map_add, map_mul, map_pow, hτ'ω, hτ'3]
    linear_combination -(τ' x) * hωL3
  obtain ⟨η, hη0, hτη⟩ := hex_η
  -- Albert-Kummer element c = σ' η / η is fixed by τ' and has norm ωL
  let c : L' := σ' η / η
  have hτc : τ' c = c := by
    dsimp [c]
    rw [map_div₀, hτ'_comm, hτη, map_mul, hσ'ω]
    have hωne : ωL ≠ 0 := by intro h; rw [h] at hωL3; norm_num at hωL3
    exact mul_div_mul_left (σ' η) η hωne
  have hnorm_c : c * σ' c * σ' (σ' c) = ωL := by
    dsimp [c]
    have h1 : σ' η ≠ 0 := (map_ne_zero_iff σ' σ'.injective).mpr hη0
    have h2 : σ' (σ' η) ≠ 0 := (map_ne_zero_iff σ' σ'.injective).mpr h1
    simp only [map_div₀]
    rw [← hτ'_eq, hτη, div_mul_div_comm, div_mul_div_comm,
        div_eq_iff (mul_ne_zero (mul_ne_zero hη0 h1) h2)]
    ring
  -- Show c lies in the image of ιKL : K' →+* L' (fixed by τ' ⇔ in K' since L' = L + L*ωL and τ' fixes ωL)
  have hc_in_K' : ∃ c0 : K', ιKL c0 = c := by
    have hp3Lne : p3Poly L ≠ 0 := by
      intro h; have := congrArg (Polynomial.eval 0) h; norm_num [p3Poly] at this
    let pbL := AdjoinRoot.powerBasis hp3Lne
    have hdimL : pbL.dim = 2 := by
      change (p3Poly L).natDegree = 2
      dsimp [p3Poly]; compute_degree!
    let aL : L := pbL.basis.repr c ⟨0, by rw [hdimL]; omega⟩
    let bL : L := pbL.basis.repr c ⟨1, by rw [hdimL]; omega⟩
    have hc_repr : c = AdjoinRoot.of (p3Poly L) aL + AdjoinRoot.of (p3Poly L) bL * ωL := by
      have hsum := (pbL.basis.sum_repr c).symm
      let e : Fin 2 ≃ Fin pbL.dim := finCongr hdimL.symm
      rw [← Fintype.sum_equiv e (fun j => pbL.basis.repr c (e j) • pbL.basis (e j))
        (fun i => pbL.basis.repr c i • pbL.basis i) (fun _ => rfl)] at hsum
      rw [Fin.sum_univ_two] at hsum
      have h0 : pbL.basis (e 0) = 1 := by rw [PowerBasis.coe_basis]; simp [e]
      have h1 : pbL.basis (e 1) = ωL := by rw [PowerBasis.coe_basis]; simp [e, pbL, ωL]
      have he0 : e 0 = ⟨0, by rw [hdimL]; omega⟩ := rfl
      have he1 : e 1 = ⟨1, by rw [hdimL]; omega⟩ := rfl
      rw [h0, h1, he0, he1] at hsum
      simpa [Algebra.smul_def, aL, bL] using hsum
    have hfix_ab : (σ ^ 3) aL = aL ∧ (σ ^ 3) bL = bL := by
      have hτc' : AdjoinRoot.of (p3Poly L) ((σ ^ 3) aL - aL) +
          AdjoinRoot.of (p3Poly L) ((σ ^ 3) bL - bL) * ωL = 0 := by
        simp only [map_sub]
        have h1 : τ' c = AdjoinRoot.of (p3Poly L) ((σ ^ 3) aL) +
            AdjoinRoot.of (p3Poly L) ((σ ^ 3) bL) * ωL := by
          conv_lhs => rw [hc_repr]
          simp [τ', map_add, map_mul, hlift_of, hlift_ω]
        have h2 := hτc.symm.trans h1
        rw [hc_repr] at h2
        linear_combination h2.symm
      let e : Fin 2 ≃ Fin pbL.dim := finCongr hdimL.symm
      let v : Fin pbL.dim → L := fun i => if (e.symm i).1 = 0 then (σ ^ 3) aL - aL else (σ ^ 3) bL - bL
      have hlin : ∑ i : Fin pbL.dim, v i • pbL.basis i = 0 := by
        rw [← Fintype.sum_equiv e (fun j => v (e j) • pbL.basis (e j)) _ (fun _ => rfl)]
        rw [Fin.sum_univ_two]
        have h0 : pbL.basis (e 0) = 1 := by rw [PowerBasis.coe_basis]; simp [e]
        have h1 : pbL.basis (e 1) = ωL := by rw [PowerBasis.coe_basis]; simp [e, pbL, ωL]
        rw [h0, h1]
        have hv0 : v (e 0) = (σ ^ 3) aL - aL := by dsimp [v]
        have hv1 : v (e 1) = (σ ^ 3) bL - bL := by dsimp [v]
        rw [hv0, hv1, Algebra.smul_def, Algebra.smul_def, mul_one]
        exact hτc'
      have hall := Fintype.linearIndependent_iff.mp pbL.basis.linearIndependent v hlin
      have h0v : (σ ^ 3) aL - aL = 0 := by
        have := hall (e 0); dsimp [v] at this; exact this
      have h1v : (σ ^ 3) bL - bL = 0 := by
        have := hall (e 1); dsimp [v] at this; exact this
      exact ⟨sub_eq_zero.mp h0v, sub_eq_zero.mp h1v⟩
    -- Since N = ⟨σ^3⟩, any element of L fixed by σ^3 lies in Ksub = fixedField N
    have hN_eq : N = Subgroup.zpowers (σ ^ 3) := by
      have hle : Subgroup.zpowers (σ ^ 3) ≤ N := Subgroup.zpowers_le.mpr hσ3_mem_N
      have hord3 : orderOf (σ ^ 3) = 3 := by
        rw [orderOf_pow, hσ_ord]; decide
      refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
      rw [Nat.card_zpowers, hord3, hcardN]
    have hfixed_in_K : ∀ x : L, (σ ^ 3) x = x → ∃ k : KExt.{u}, algebraMap KExt L k = x := by
      intro x hx
      have hmem : x ∈ IntermediateField.fixedField N := by
        rw [hN_eq]
        intro g
        obtain ⟨m, hm⟩ := g.2
        change g.1 x = x
        rw [← hm]
        clear hm
        dsimp only
        induction m with
        | zero => simp
        | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hx, ih]
        | pred n ih =>
          rw [zpow_sub_one, AlgEquiv.mul_apply]
          have hxinv : (σ ^ 3)⁻¹ x = x := by apply (σ ^ 3).injective; simpa using hx.symm
          rw [hxinv, ih]
      rw [IsGalois.fixedField_fixingSubgroup Ksub] at hmem
      exact hmem
    obtain ⟨ka, hka⟩ := hfixed_in_K aL hfix_ab.1
    obtain ⟨kb, hkb⟩ := hfixed_in_K bL hfix_ab.2
    refine ⟨AdjoinRoot.of (p3Poly KExt.{u}) ka + AdjoinRoot.of (p3Poly KExt.{u}) kb * ωK, ?_⟩
    rw [map_add, map_mul, hιKL_of, hιKL_of, hιKL_ω, hka, hkb, ← hc_repr]
  obtain ⟨c0, hc0⟩ := hc_in_K'
  -- Express c0 in K' over F' using Lagrange resolvent basis {1, θ, θ^2} where θ^3 = u = 14 + 21*ωF
  let α0K : K' := AdjoinRoot.of (p3Poly KExt.{u}) alphaK
  let α1K : K' := AdjoinRoot.of (p3Poly KExt.{u}) betaK
  let α2K : K' := AdjoinRoot.of (p3Poly KExt.{u}) gammaK
  let θ : K' := α0K + ωK * α1K + ωK ^ 2 * α2K
  let uF : F' := 14 + 21 * ωF
  obtain ⟨hθ_cube, hc0_basis⟩ := theta_basis_in_K' ιFK hιFK_ω hιFK_of hωF2 hωK2
  -- Action of σ on alphaK is either betaK or gammaK (it cannot fix alphaK since σ has order 9 and σ^3 fixes K)
  have hσ_alpha_ne : σ (algebraMap KExt L alphaK) ≠ algebraMap KExt L alphaK := by
    intro hfix
    have hσ_in_N : σ ∈ N := by
      intro y
      rcases y with ⟨y, k, rfl⟩
      have h1 : ∀ t : KExt.{u}, σ (algebraMap KExt L t) = algebraMap KExt L t := by
        intro t
        conv_lhs => rw [eq_coords t]
        simp only [map_add, map_mul, map_pow]
        have hF : ∀ a : FBase.{u}, σ (algebraMap KExt L (algebraMap FBase KExt a)) =
            algebraMap KExt L (algebraMap FBase KExt a) := fun a => by
          rw [← IsScalarTower.algebraMap_apply]; exact σ.commutes a
        rw [hF, hF, hF, hfix]
        conv_rhs => rw [eq_coords t]
        simp only [map_add, map_mul, map_pow]
      exact h1 k
    have hcard_le : orderOf σ ∣ 3 := by
      have : (⟨σ, hσ_in_N⟩ : N) ^ 3 = 1 := by
        have hord := orderOf_dvd_natCard (⟨σ, hσ_in_N⟩ : N)
        rw [hcardN] at hord
        exact orderOf_dvd_iff_pow_eq_one.mp hord
      exact orderOf_dvd_iff_pow_eq_one.mpr (congrArg Subtype.val this)
    rw [hσ_ord] at hcard_le
    omega
  have hσ_alpha_cases : σ (algebraMap KExt L alphaK) = algebraMap KExt L betaK ∨
      σ (algebraMap KExt L alphaK) = algebraMap KExt L gammaK := by
    have hroot : Polynomial.aeval (σ (algebraMap KExt L alphaK)) fCubic.{u} = 0 := by
      rw [← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply]
      have hα0 : Polynomial.aeval alphaK.{u} fCubic.{u} = 0 := by
        rw [alphaK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      have h1 : Polynomial.aeval (algebraMap KExt L alphaK) fCubic.{u} = 0 := by
        have htower := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom FBase.{u} KExt.{u} L)
          alphaK.{u} fCubic.{u}
        change Polynomial.aeval (algebraMap KExt L alphaK) fCubic.{u} =
          algebraMap KExt L (Polynomial.aeval alphaK fCubic.{u}) at htower
        rw [htower, hα0, map_zero]
      rw [h1, map_zero]
    have hfac := congrArg (Polynomial.eval (σ (algebraMap KExt L alphaK)))
      (congrArg (Polynomial.map (algebraMap KExt L)) fCubic_map_eq_prod.{u})
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq FBase KExt L,
        Polynomial.eval_map, ← Polynomial.aeval_def, hroot] at hfac
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hfac
    rcases mul_eq_zero.mp hfac.symm with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hσ_alpha_ne
      · left; exact sub_eq_zero.mp h2
    · right; exact sub_eq_zero.mp h3
  obtain ⟨x, y, z, hc0_θ⟩ := hc0_basis c0
  -- Compute σ'(ιKL θ) = ζ * ιKL θ where ζ ∈ {ωL, ωL^2}
  have hσ_θ : σ' (ιKL θ) = ωL ^ 2 * ιKL θ ∨ σ' (ιKL θ) = ωL * ιKL θ := by
    have hθ_L : ιKL θ = AdjoinRoot.of (p3Poly L) (algebraMap KExt L alphaK) +
        ωL * AdjoinRoot.of (p3Poly L) (algebraMap KExt L betaK) +
        ωL ^ 2 * AdjoinRoot.of (p3Poly L) (algebraMap KExt L gammaK) := by
      dsimp [θ, α0K, α1K, α2K]
      simp only [map_add, map_mul, map_pow, hιKL_of, hιKL_ω]
    have hσ_beta_of_1 : σ (algebraMap KExt L alphaK) = algebraMap KExt L betaK →
        σ (algebraMap KExt L betaK) = algebraMap KExt L gammaK ∧
        σ (algebraMap KExt L gammaK) = algebraMap KExt L alphaK := by
      intro h1
      have h2 : σ (algebraMap KExt L betaK) = algebraMap KExt L gammaK := by
        have hb : algebraMap KExt L betaK = algebraMap KExt L alphaK ^ 2 - 2 := by
          dsimp [betaK]; simp only [map_sub, map_pow, map_ofNat]
        rw [hb, map_sub, map_pow, map_ofNat, h1]
        have h3 := congrArg (algebraMap KExt L) alphaK_cube.{u}
        simp only [map_add, map_neg, map_mul, map_pow, map_one, map_ofNat] at h3
        dsimp [betaK, gammaK]
        simp only [map_add, map_sub, map_neg, map_pow, map_one, map_ofNat]
        linear_combination (algebraMap KExt L alphaK - 1) * h3
      have h3 : σ (algebraMap KExt L gammaK) = algebraMap KExt L alphaK := by
        have hg : algebraMap KExt L gammaK = -algebraMap KExt L alphaK ^ 2 - algebraMap KExt L alphaK + 1 := by
          dsimp [gammaK]; simp only [map_add, map_sub, map_neg, map_pow, map_one]
        rw [hg, map_add, map_sub, map_neg, map_pow, map_one, h1]
        have hcube := congrArg (algebraMap KExt L) alphaK_cube.{u}
        simp only [map_add, map_neg, map_mul, map_pow, map_one, map_ofNat] at hcube
        dsimp [betaK]
        simp only [map_sub, map_pow, map_ofNat]
        linear_combination -(algebraMap KExt L alphaK - 1) * hcube
      exact ⟨h2, h3⟩
    have hσ_beta_of_2 : σ (algebraMap KExt L alphaK) = algebraMap KExt L gammaK →
        σ (algebraMap KExt L gammaK) = algebraMap KExt L betaK ∧
        σ (algebraMap KExt L betaK) = algebraMap KExt L alphaK := by
      intro h1
      have h2 : σ (algebraMap KExt L betaK) = algebraMap KExt L alphaK := by
        have hb : algebraMap KExt L betaK = algebraMap KExt L alphaK ^ 2 - 2 := by
          dsimp [betaK]; simp only [map_sub, map_pow, map_ofNat]
        rw [hb, map_sub, map_pow, map_ofNat, h1]
        have hcube := congrArg (algebraMap KExt L) alphaK_cube.{u}
        simp only [map_add, map_neg, map_mul, map_pow, map_one, map_ofNat] at hcube
        dsimp [gammaK]
        simp only [map_add, map_sub, map_neg, map_pow, map_one]
        linear_combination (algebraMap KExt L alphaK + 1) * hcube
      have h3 : σ (algebraMap KExt L gammaK) = algebraMap KExt L betaK := by
        have hg : algebraMap KExt L gammaK = -algebraMap KExt L alphaK ^ 2 - algebraMap KExt L alphaK + 1 := by
          dsimp [gammaK]; simp only [map_add, map_sub, map_neg, map_pow, map_one]
        rw [hg, map_add, map_sub, map_neg, map_pow, map_one, h1]
        have hcube := congrArg (algebraMap KExt L) alphaK_cube.{u}
        simp only [map_add, map_neg, map_mul, map_pow, map_one, map_ofNat] at hcube
        dsimp [betaK, gammaK]
        simp only [map_add, map_sub, map_neg, map_pow, map_one, map_ofNat]
        linear_combination -(algebraMap KExt L alphaK + 1) * hcube
      exact ⟨h3, h2⟩
    rcases hσ_alpha_cases with h1 | h2
    · left
      obtain ⟨hb, hg⟩ := hσ_beta_of_1 h1
      rw [hθ_L]
      simp only [σ', map_add, map_mul, map_pow, hlift_of, hlift_ω, h1, hb, hg]
      linear_combination -(AdjoinRoot.of (p3Poly L) (algebraMap KExt L betaK) +
        ωL * AdjoinRoot.of (p3Poly L) (algebraMap KExt L gammaK)) * hωL3
    · right
      obtain ⟨hg, hb⟩ := hσ_beta_of_2 h2
      rw [hθ_L]
      simp only [σ', map_add, map_mul, map_pow, hlift_of, hlift_ω, h2, hb, hg]
      linear_combination -(AdjoinRoot.of (p3Poly L) (algebraMap KExt L gammaK)) * hωL3
  -- σ' fixes ιKL (ιFK t) for all t : F'
  have hσ_fix_F' : ∀ t : F', σ' (ιKL (ιFK t)) = ιKL (ιFK t) := by
    have hcomp : σ'.comp (ιKL.comp ιFK) = ιKL.comp ιFK := by
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext
        intro a
        simp only [RingHom.comp_apply, hιFK_of, hιKL_of, σ', hlift_of]
        rw [← IsScalarTower.algebraMap_apply, σ.commutes a]
      · simp only [RingHom.comp_apply]
        exact (congrArg (fun z => σ' (ιKL z)) hιFK_ω).trans
          ((congrArg σ' hιKL_ω).trans (hσ'ω.trans (hιKL_ω.symm.trans (congrArg ιKL hιFK_ω.symm))))
    exact fun t => RingHom.congr_fun hcomp t
  -- Compute norm c * σ' c * σ'(σ' c) = ιKL (ιFK (x^3 + uF y^3 + uF^2 z^3 - 3 uF x y z)) = ωL
  let X' := ιKL (ιFK x)
  let Y' := ιKL (ιFK y)
  let Z' := ιKL (ιFK z)
  let T' := ιKL θ
  have hT'3 : T' ^ 3 = ιKL (ιFK uF) := by
    dsimp [T']; rw [← map_pow, hθ_cube]
  have hc_L : c = X' + Y' * T' + Z' * T' ^ 2 := by
    have hθ_eq : AdjoinRoot.of (p3Poly KExt.{u}) alphaK +
        ωK * AdjoinRoot.of (p3Poly KExt.{u}) betaK +
        ωK ^ 2 * AdjoinRoot.of (p3Poly KExt.{u}) gammaK = θ := rfl
    rw [← hc0, hc0_θ, hθ_eq]
    simp only [map_add, map_mul, map_pow]
    rfl
  -- Clean norm formula for both branches via a single clean helper!
  have hnorm_both : X' ^ 3 + ιKL (ιFK uF) * Y' ^ 3 + ιKL (ιFK uF) ^ 2 * Z' ^ 3 -
      3 * ιKL (ιFK uF) * X' * Y' * Z' = ωL := by
    rw [← hnorm_c]
    have hBC_id : ∀ (a B C e : L'), e ^ 2 = -e - 1 →
        (a + B + C) * (a + e * B + (-e - 1) * C) * (a + (-e - 1) * B + e * C) =
          a ^ 3 + B ^ 3 + C ^ 3 - 3 * a * B * C := by
      intro a B C e he
      linear_combination -((a + B + C) * (B - C) ^ 2) * he
    have hT6 : T' ^ 6 = ιKL (ιFK uF) ^ 2 := by
      rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hT'3]
    have hσX : σ' X' = X' := hσ_fix_F' x
    have hσY : σ' Y' = Y' := hσ_fix_F' y
    have hσZ : σ' Z' = Z' := hσ_fix_F' z
    rcases hσ_θ with hζ | hζ
    · have hσT : σ' T' = ωL ^ 2 * T' := hζ
      have hσc : σ' c = X' + (-ωL - 1) * (Y' * T') + ωL * (Z' * T' ^ 2) := by
        rw [hc_L]
        simp only [map_add, map_mul, map_pow, hσX, hσY, hσZ, hσT]
        linear_combination (Y' * T') * hωL2 + (ωL * Z' * T' ^ 2) * hωL3
      have hσ2c : σ' (σ' c) = X' + ωL * (Y' * T') + (-ωL - 1) * (Z' * T' ^ 2) := by
        rw [hσc]
        simp only [map_add, map_mul, map_pow, map_neg, map_sub, map_one, hσX, hσY, hσZ, hσT, hσ'ω]
        linear_combination (T' ^ 2 * Z' * ωL ^ 3 - T' ^ 2 * Z' * ωL ^ 2 + T' ^ 2 * Z' - T' * Y' * ωL) * hωL2
      rw [hσ2c, hσc, hc_L]
      have hcomm_prod : (X' + Y' * T' + Z' * T' ^ 2) *
            (X' + (-ωL - 1) * (Y' * T') + ωL * (Z' * T' ^ 2)) *
            (X' + ωL * (Y' * T') + (-ωL - 1) * (Z' * T' ^ 2)) =
          (X' + Y' * T' + Z' * T' ^ 2) *
            (X' + ωL * (Y' * T') + (-ωL - 1) * (Z' * T' ^ 2)) *
            (X' + (-ωL - 1) * (Y' * T') + ωL * (Z' * T' ^ 2)) := by ring
      rw [hcomm_prod, hBC_id X' (Y' * T') (Z' * T' ^ 2) ωL hωL2]
      have : (Y' * T') ^ 3 = Y' ^ 3 * T' ^ 3 := by ring
      have h2 : (Z' * T' ^ 2) ^ 3 = Z' ^ 3 * T' ^ 6 := by ring
      rw [this, h2, hT'3, hT6]
      linear_combination (3 * X' * Y' * Z') * hT'3
    · have hσT : σ' T' = ωL * T' := hζ
      have hσc : σ' c = X' + ωL * (Y' * T') + (-ωL - 1) * (Z' * T' ^ 2) := by
        rw [hc_L]
        simp only [map_add, map_mul, map_pow, hσX, hσY, hσZ, hσT]
        linear_combination (Z' * T' ^ 2) * hωL2
      have hσ2c : σ' (σ' c) = X' + (-ωL - 1) * (Y' * T') + ωL * (Z' * T' ^ 2) := by
        rw [hσc]
        simp only [map_add, map_mul, map_pow, map_neg, map_sub, map_one, hσX, hσY, hσZ, hσT, hσ'ω]
        linear_combination (-T' ^ 2 * Z' * ωL + T' * Y') * hωL2
      rw [hσ2c, hσc, hc_L, hBC_id X' (Y' * T') (Z' * T' ^ 2) ωL hωL2]
      have : (Y' * T') ^ 3 = Y' ^ 3 * T' ^ 3 := by ring
      have h2 : (Z' * T' ^ 2) ^ 3 = Z' ^ 3 * T' ^ 6 := by ring
      rw [this, h2, hT'3, hT6]
      linear_combination (3 * X' * Y' * Z') * hT'3
  -- Pull back along injective ιKL ∘ ιFK to F' and contradict no_norm_eq_omega_in_F'
  have heqF' : x ^ 3 + uF * y ^ 3 + uF ^ 2 * z ^ 3 - 3 * uF * x * y * z = ωF := by
    apply (ιKL.comp ιFK).injective
    simp only [RingHom.comp_apply, map_sub, map_add, map_mul, map_pow, map_ofNat, hιFK_ω, hιKL_ω]
    exact hnorm_both
  exact no_norm_eq_omega_in_F' x y z heqF'

end BaseAndCubic

end

end MO466255Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466255.main) := by
  intro hmain
  let S : Finset (DiscreteValuation MO466255Disproof.KExt) := {MO466255Disproof.vK}
  have hsurj : ∀ v ∈ S, Function.Surjective v := by
    intro v hv
    rw [Finset.mem_singleton.mp hv]
    exact MO466255Disproof.vK_surjective
  have hinv : ∀ σ : MO466255Disproof.KExt ≃ₐ[MO466255Disproof.FBase] MO466255Disproof.KExt,
      ∀ v ∈ S, v.comap σ.toRingHom ∈ S := by
    intro σ v hv
    rw [Finset.mem_singleton.mp hv, Finset.mem_singleton]
    exact MO466255Disproof.vK_comap_aut σ
  obtain ⟨L, fL, aFL, bKL, htower, hfinKL, hrankKL, _, _, hnormFL, hloc⟩ :=
    hmain MO466255Disproof.FBase MO466255Disproof.KExt
      MO466255Disproof.FBase_globalWithoutRealPlaces 1 le_rfl S hsurj hinv
  let _ := fL
  let _ := aFL
  let _ := bKL
  have hrank3 : Module.finrank MO466255Disproof.KExt L = 3 := by
    rw [hrankKL, pow_one, MO466255Disproof.finrank_F_K]
  have hfull : OMA.S_mo_466255.HasFullLocalDegree (L := L) MO466255Disproof.vK :=
    hloc MO466255Disproof.vK (Finset.mem_singleton_self _)
  have hcyc : IsCyclic (L ≃ₐ[MO466255Disproof.FBase] L) :=
    MO466255Disproof.isCyclic_gal_F_L hrank3 hnormFL hfull
  exact MO466255Disproof.not_isCyclic_gal_F_L hrank3 hnormFL hcyc
