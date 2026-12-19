import OMAReductions.R_arxiv_2410_19186_R1
import Mathlib

/-
Reduction arxiv-2410.19186.R1.H2.R2 of Cooper-Huber-Opoku Conjecture 5.1 (step R1.H2)
Credit: @para1lel

Overview:
We analyze the rational-primitive classification for
  f(a, b, c)(k) = (1 - k^2)^a * (1 + k - k^2)^b * (1 - 4*k - k^2)^c / k^(a + b + c + 1)
by introducing the fourth exponent d = -(a + b + c + 1) (so a + b + c + d = -1) and exploiting
the Atkin-Lehner Klein four-group V_4 acting on RatFunc C together with pure PowerSeries Z
residue obstructions.

Unconditionally proved in this file:
  1. Formal PowerSeries k = 0 residue obstruction (no partial fractions or complex analysis):
     factoring Q = X^m * Q_0 with Q_0(0) != 0 and R = P * Q_0^{-1} in PowerSeries C gives
     X^n * (X * R' - m * R) = X^m * G, whose (n + m)-th coefficient vanishes, forcing
     res0 a b c = 0 in PowerSeries Z whenever 0 <= a + b + c.
  2. Explicit Atkin-Lehner V_4 Mobius pullbacks on RatFunc C via homogenization + chain rule:
     phi_1(k) = (k - 1) / (k + 1) induces (a, b, c, d) -> (d, c, b, a), and
     phi_2(k) = (-k + u) / (u * k + 1) (with u = (1 + sqrt 5) / 2, u^2 = u + 1) induces
     (a, b, c, d) -> (c, d, a, b), with phi_3 = phi_1 o phi_2 inducing (b, a, d, c).
     This preserves both `primitive` and `listed`, collapses all 12 explicit triples and all 4
     infinite families to {(0, 2, 1), (1, 3, 0), (2m + 1, 0, 0)}, and converts every pole
     (including irrational sqrt 5 poles) into an integer PowerSeries Z coefficient res0.
  3. Complete unconditional eliminations:
     - Any coordinate equal to -1 gives a + b + c = 0, hence res0 = 1 != 0.
     - Single-factor axis (a, 0, 0): res0 a 0 0 = 0 -> Odd a (via central binomial coefficient),
       discharging all 4 infinite families and all even counterparts unconditionally.
     - Axis (0, b, 0): Odd (res0 0 b 0) (via evenness of choose (2k) k for k >= 1), discharging
       all 4 V_4-images of (0, b, 0).
     - Exact 3-term recurrences + L^1 coefficient bound |res0 a b 0| <= 2^a * 3^b prove
       0 < res0 a b (-m) for all a, b >= 0, m >= 1, m <= a + b, and
       0 < res0 (-p) b (-q) for all p >= 0, q >= 1, p + q <= b, unconditionally eliminating
       ALL 4 three-negative sign patterns and both {c < 0, d < 0} / {a < 0, b < 0} patterns.

The ONLY 3 remaining V_4-orbits in Z^3 are separated into 3 disjoint, strictly necessary,
pure-integer hypotheses (with zero RatFunc, C, or derivative):
  * H1: nonnegative octant (1 negative exponent) in Polynomial Z.
  * H2: two-negative orbit {b <= -2, d <= -2} / {a <= -2, c <= -2} in PowerSeries Z.
  * H3: two-negative orbit {a <= -2, d <= -2} / {b <= -2, c <= -2} in PowerSeries Z.
-/

namespace OMA.R_arxiv_2410_19186_R1_H2_R2

open Polynomial

/- Section 1: Target abbreviations and PowerSeries Z residue definitions -/

private def isListed (a b c : ℤ) : Prop :=
  (a, b, c) ∈ ([(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2),
    (1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
    (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ)) ∨
  ∃ m : ℕ,
    let t := (m : ℤ)
    (a, b, c) = (0, -2 * t - 2, 2 * t + 1) ∨
    (a, b, c) = (2 * t + 1, 0, 0) ∨
    (a, b, c) = (-2 * t - 2, 0, 0) ∨
    (a, b, c) = (0, 2 * t + 1, -2 * t - 2)

private noncomputable def integrand (a b c : ℤ) : RatFunc ℂ :=
  let k : RatFunc ℂ := RatFunc.X
  (1 - k ^ (2 : ℕ)) ^ a * (1 + k - k ^ (2 : ℕ)) ^ b *
    (1 - 4 * k - k ^ (2 : ℕ)) ^ c / k ^ (a + b + c + 1)

private def hasPrim (f : RatFunc ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
      f * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q ^ 2)

private noncomputable def psU1 : PowerSeries ℤ := 1 - PowerSeries.X ^ 2
private noncomputable def psU2 : PowerSeries ℤ := 1 + PowerSeries.X - PowerSeries.X ^ 2
private noncomputable def psU3 : PowerSeries ℤ := 1 - 4 * PowerSeries.X - PowerSeries.X ^ 2

private theorem psU1_const : PowerSeries.constantCoeff psU1 = 1 := by
  simp [psU1]

private theorem psU2_const : PowerSeries.constantCoeff psU2 = 1 := by
  simp [psU2]

private theorem psU3_const : PowerSeries.constantCoeff psU3 = 1 := by
  simp [psU3]

private noncomputable def u1 : (PowerSeries ℤ)ˣ :=
  ⟨psU1, PowerSeries.invOfUnit psU1 1,
    PowerSeries.mul_invOfUnit psU1 1 psU1_const,
    PowerSeries.invOfUnit_mul psU1 1 psU1_const⟩

private noncomputable def u2 : (PowerSeries ℤ)ˣ :=
  ⟨psU2, PowerSeries.invOfUnit psU2 1,
    PowerSeries.mul_invOfUnit psU2 1 psU2_const,
    PowerSeries.invOfUnit_mul psU2 1 psU2_const⟩

private noncomputable def u3 : (PowerSeries ℤ)ˣ :=
  ⟨psU3, PowerSeries.invOfUnit psU3 1,
    PowerSeries.mul_invOfUnit psU3 1 psU3_const,
    PowerSeries.invOfUnit_mul psU3 1 psU3_const⟩

private theorem u1_val : (u1 : PowerSeries ℤ) = psU1 := rfl
private theorem u2_val : (u2 : PowerSeries ℤ) = psU2 := rfl
private theorem u3_val : (u3 : PowerSeries ℤ) = psU3 := rfl
private theorem u1_inv_val : ((u1⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = PowerSeries.invOfUnit psU1 1 := rfl
private theorem u2_inv_val : ((u2⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = PowerSeries.invOfUnit psU2 1 := rfl
private theorem u3_inv_val : ((u3⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = PowerSeries.invOfUnit psU3 1 := rfl

private theorem constantCoeff_unit_zpow (u : (PowerSeries ℤ)ˣ)
    (hu : PowerSeries.constantCoeff (u : PowerSeries ℤ) = 1) (e : ℤ) :
    PowerSeries.constantCoeff ((u ^ e : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
  have hinv : PowerSeries.constantCoeff ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
    have hmul : PowerSeries.constantCoeff ((u : PowerSeries ℤ) * ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [map_mul, hu, one_mul] at hmul
    exact hmul
  induction e with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, Units.val_mul, map_mul, zpow_one, hu, mul_one]
    exact ih
  | pred n ih =>
    rw [zpow_sub, Units.val_mul, map_mul, zpow_one, hinv, mul_one]
    exact ih

private noncomputable def psProd (a b c : ℤ) : PowerSeries ℤ :=
  ((u1 ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
  ((u2 ^ b : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
  ((u3 ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)

private noncomputable def res0 (a b c : ℤ) : ℤ :=
  PowerSeries.coeff (a + b + c).toNat (psProd a b c)

private theorem constantCoeff_psProd (a b c : ℤ) :
    PowerSeries.constantCoeff (psProd a b c) = 1 := by
  unfold psProd
  rw [map_mul, map_mul,
    constantCoeff_unit_zpow u1 psU1_const a,
    constantCoeff_unit_zpow u2 psU2_const b,
    constantCoeff_unit_zpow u3 psU3_const c]
  ring

private theorem res0_of_sum_eq_zero {a b c : ℤ} (h : a + b + c = 0) :
    res0 a b c = 1 := by
  unfold res0
  rw [h]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_psProd]

private theorem ps_coe_4 : ((4 : Polynomial ℤ) : PowerSeries ℤ) = 4 :=
  map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) 4

private theorem psProd_nonneg (a b c : ℕ) :
    psProd (a : ℤ) (b : ℤ) (c : ℤ) =
      (((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ a *
        (1 + Polynomial.X - Polynomial.X ^ 2) ^ b *
        (1 - 4 * Polynomial.X - Polynomial.X ^ 2) ^ c : Polynomial ℤ) : PowerSeries ℤ) := by
  unfold psProd
  rw [zpow_natCast, zpow_natCast, zpow_natCast,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    u1_val, u2_val, u3_val]
  simp only [psU1, psU2, psU3, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, ps_coe_4]

private theorem res0_nonneg (a b c : ℕ) :
    res0 (a : ℤ) (b : ℤ) (c : ℤ) =
      ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ a *
        (1 + Polynomial.X - Polynomial.X ^ 2) ^ b *
        (1 - 4 * Polynomial.X - Polynomial.X ^ 2) ^ c).coeff (a + b + c) := by
  unfold res0
  rw [psProd_nonneg]
  have hnat : ((a : ℤ) + (b : ℤ) + (c : ℤ)).toNat = a + b + c := by omega
  rw [hnat, Polynomial.coeff_coe]

/- Section 2: Formal PowerSeries C k = 0 residue obstruction -/

private theorem factor_X_pow_poly (Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ∃ (m : ℕ) (Q₀ : Polynomial ℂ), Q = Polynomial.X ^ m * Q₀ ∧ Q₀.coeff 0 ≠ 0 := by
  suffices ∀ d : ℕ, ∀ Q : Polynomial ℂ, Q ≠ 0 → Q.natDegree ≤ d →
      ∃ (m : ℕ) (Q₀ : Polynomial ℂ), Q = Polynomial.X ^ m * Q₀ ∧ Q₀.coeff 0 ≠ 0 from
    this Q.natDegree Q hQ le_rfl
  intro d
  induction d with
  | zero =>
    intro Q hQ hdeg
    refine ⟨0, Q, by simp, ?_⟩
    intro h0
    have hconst : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [h0, map_zero] at hconst
    exact hQ hconst
  | succ d ih =>
    intro Q hQ hdeg
    by_cases h0 : Q.coeff 0 = 0
    · obtain ⟨Q₁, hQ₁⟩ := Polynomial.X_dvd_iff.mpr h0
      have hQ₁_ne : Q₁ ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hQ₁
        exact hQ hQ₁
      have hdeg₁ : Q₁.natDegree ≤ d := by
        have hX : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
        have hsum := Polynomial.natDegree_mul hX hQ₁_ne
        rw [← hQ₁, Polynomial.natDegree_X] at hsum
        omega
      obtain ⟨m, Q₀, hfac, hc0⟩ := ih Q₁ hQ₁_ne hdeg₁
      refine ⟨m + 1, Q₀, ?_, hc0⟩
      rw [hQ₁, hfac, pow_succ', mul_assoc]
    · exact ⟨0, Q, by simp, h0⟩

private theorem powerSeries_deriv_coeff_zero {P Q : Polynomial ℂ} (hQ : Q ≠ 0)
    {G : PowerSeries ℂ} {n : ℕ}
    (heq : (PowerSeries.X : PowerSeries ℂ) ^ (n + 1) *
      (((P.derivative * Q - P * Q.derivative : Polynomial ℂ) : PowerSeries ℂ)) =
      G * ((Q ^ 2 : Polynomial ℂ) : PowerSeries ℂ)) :
    PowerSeries.coeff n G = 0 := by
  obtain ⟨m, Q₀, rfl, hQ₀⟩ := factor_X_pow_poly Q hQ
  have hQ₀_unit : IsUnit (Q₀ : PowerSeries ℂ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]
    exact isUnit_iff_ne_zero.mpr hQ₀
  obtain ⟨u, hu⟩ := hQ₀_unit
  set pX : PowerSeries ℂ := PowerSeries.X
  set pQ₀ : PowerSeries ℂ := (Q₀ : PowerSeries ℂ)
  set pP : PowerSeries ℂ := (P : PowerSeries ℂ)
  let R : PowerSeries ℂ := pP * ((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
  set dR : PowerSeries ℂ := PowerSeries.derivative ℂ R
  set dQ₀ : PowerSeries ℂ := PowerSeries.derivative ℂ pQ₀
  have hP : pP = R * pQ₀ := by
    dsimp only [R]
    rw [mul_assoc, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hQ_ps : ((Polynomial.X ^ m * Q₀ : Polynomial ℂ) : PowerSeries ℂ) = pX ^ m * pQ₀ := by
    simp [pX, pQ₀]
  have hdP : ((P.derivative : Polynomial ℂ) : PowerSeries ℂ) = dR * pQ₀ + R * dQ₀ := by
    rw [← PowerSeries.derivative_coe]
    change PowerSeries.derivative ℂ pP = dR * pQ₀ + R * dQ₀
    rw [hP, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hdQ : pX * (((Polynomial.X ^ m * Q₀).derivative : Polynomial ℂ) : PowerSeries ℂ) =
      (m : PowerSeries ℂ) * pX ^ m * pQ₀ + pX ^ (m + 1) * dQ₀ := by
    rw [← PowerSeries.derivative_coe, hQ_ps, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
    cases m with
    | zero => simp [pX, pQ₀, dQ₀]
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have hwronsk : pX *
      (((P.derivative * (Polynomial.X ^ m * Q₀) - P * (Polynomial.X ^ m * Q₀).derivative : Polynomial ℂ) : PowerSeries ℂ)) =
      pX ^ m * pQ₀ ^ 2 * (pX * dR - (m : PowerSeries ℂ) * R) := by
    rw [Polynomial.coe_sub, Polynomial.coe_mul P.derivative, Polynomial.coe_mul P]
    set pQ : PowerSeries ℂ := ((Polynomial.X ^ m * Q₀ : Polynomial ℂ) : PowerSeries ℂ)
    set pdP : PowerSeries ℂ := ((P.derivative : Polynomial ℂ) : PowerSeries ℂ)
    set pdQ : PowerSeries ℂ := (((Polynomial.X ^ m * Q₀).derivative : Polynomial ℂ) : PowerSeries ℂ)
    calc pX * (pdP * pQ - pP * pdQ)
        = pX * pdP * pQ - pP * (pX * pdQ) := by ring
      _ = pX * (dR * pQ₀ + R * dQ₀) * (pX ^ m * pQ₀) -
          (R * pQ₀) * ((m : PowerSeries ℂ) * pX ^ m * pQ₀ + pX ^ (m + 1) * dQ₀) := by
            rw [hdP, hQ_ps, hP, hdQ]
      _ = pX ^ m * pQ₀ ^ 2 * (pX * dR - (m : PowerSeries ℂ) * R) := by
            rw [pow_succ pX m]
            ring
  have hmulX := congrArg (pX * ·) heq
  set W : PowerSeries ℂ :=
    (((P.derivative * (Polynomial.X ^ m * Q₀) - P * (Polynomial.X ^ m * Q₀).derivative : Polynomial ℂ) : PowerSeries ℂ))
  have hlhs : pX * (pX ^ (n + 1) * W) =
      pX ^ (m + 1) * (pQ₀ ^ 2 * (pX ^ n * (pX * dR - (m : PowerSeries ℂ) * R))) := by
    calc pX * (pX ^ (n + 1) * W)
        = pX ^ (n + 1) * (pX * W) := by ring
      _ = pX ^ (n + 1) * (pX ^ m * pQ₀ ^ 2 * (pX * dR - (m : PowerSeries ℂ) * R)) := by rw [hwronsk]
      _ = pX ^ (m + 1) * (pQ₀ ^ 2 * (pX ^ n * (pX * dR - (m : PowerSeries ℂ) * R))) := by
            rw [pow_succ pX n, pow_succ pX m]
            ring
  have hrhs : pX * (G * (((Polynomial.X ^ m * Q₀) ^ 2 : Polynomial ℂ) : PowerSeries ℂ)) =
      pX ^ (m + 1) * (pQ₀ ^ 2 * (pX ^ m * G)) := by
    have hQ2 : (((Polynomial.X ^ m * Q₀) ^ 2 : Polynomial ℂ) : PowerSeries ℂ) = (pX ^ m * pQ₀) ^ 2 := by
      simp [pX, pQ₀]
    rw [hQ2, pow_succ pX m]
    ring
  rw [hlhs, hrhs] at hmulX
  have hstep1 := PowerSeries.X_pow_mul_cancel hmulX
  have hu2 : (((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ 2) * pQ₀ ^ 2 = 1 := by
    rw [← hu, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  have hkey : pX ^ n * (pX * dR - (m : PowerSeries ℂ) * R) = pX ^ m * G := by
    calc pX ^ n * (pX * dR - (m : PowerSeries ℂ) * R)
        = ((((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ 2) * pQ₀ ^ 2) *
            (pX ^ n * (pX * dR - (m : PowerSeries ℂ) * R)) := by rw [hu2, one_mul]
      _ = (((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ 2) *
            (pQ₀ ^ 2 * (pX ^ n * (pX * dR - (m : PowerSeries ℂ) * R))) := by ring
      _ = (((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ 2) * (pQ₀ ^ 2 * (pX ^ m * G)) := by
            rw [hstep1]
      _ = ((((u⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ 2) * pQ₀ ^ 2) * (pX ^ m * G) := by ring
      _ = pX ^ m * G := by rw [hu2, one_mul]
  have hcoeff := congrArg (PowerSeries.coeff (n + m)) hkey
  have hr : PowerSeries.coeff (n + m) (pX ^ m * G) = PowerSeries.coeff n G :=
    PowerSeries.coeff_X_pow_mul G m n
  have hl : PowerSeries.coeff (n + m) (pX ^ n * (pX * dR - (m : PowerSeries ℂ) * R)) = 0 := by
    rw [add_comm n m, PowerSeries.coeff_X_pow_mul, map_sub]
    cases m with
    | zero =>
      simp [pX, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ k =>
      have hX1 : PowerSeries.coeff (k + 1) (pX * dR) = PowerSeries.coeff k dR := by
        have := PowerSeries.coeff_X_pow_mul dR 1 k
        rwa [pow_one] at this
      rw [hX1, PowerSeries.coeff_derivative]
      have hm1 : PowerSeries.coeff (k + 1) (((k + 1 : ℕ) : PowerSeries ℂ) * R) =
          ((k + 1 : ℕ) : ℂ) * PowerSeries.coeff (k + 1) R := by
        have hC : ((k + 1 : ℕ) : PowerSeries ℂ) = PowerSeries.C ((k + 1 : ℕ) : ℂ) := by simp
        rw [hC, PowerSeries.coeff_C_mul]
      rw [hm1]
      push_cast
      ring
  rw [hl, hr] at hcoeff
  exact hcoeff.symm

private theorem map_psUnit_zpow_to_C (u : (PowerSeries ℤ)ˣ)
    (p : Polynomial ℤ)
    (hp : (p : PowerSeries ℤ) = (u : PowerSeries ℤ)) (e : ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) ((u ^ e : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
      ((p.map (Int.castRingHom ℂ) : Polynomial ℂ) : PowerSeries ℂ) ^ (-e).toNat =
    ((p.map (Int.castRingHom ℂ) : Polynomial ℂ) : PowerSeries ℂ) ^ e.toNat := by
  let f : PowerSeries ℤ →+* PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ)
  have hf_p : f (u : PowerSeries ℤ) = ((p.map (Int.castRingHom ℂ) : Polynomial ℂ) : PowerSeries ℂ) := by
    rw [← hp]
    ext n
    simp [f, PowerSeries.coeff_map]
  have hmul_inv : f (u : PowerSeries ℤ) * f ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  cases e with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
    have hneg : (-(n : ℤ)).toNat = 0 := by omega
    have hpos : ((n : ℤ)).toNat = n := by omega
    rw [hneg, hpos, pow_zero, mul_one]
    dsimp only [f] at hf_p
    rw [hf_p]
  | negSucc n =>
    have hpos : (Int.negSucc n).toNat = 0 := rfl
    have hneg : (-Int.negSucc n).toNat = n + 1 := by omega
    dsimp only [f] at hf_p hmul_inv
    rw [hpos, hneg, pow_zero, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow, ← hf_p,
      ← mul_pow, mul_comm (PowerSeries.map (Int.castRingHom ℂ) ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)),
      hmul_inv, one_pow]

private theorem res0_eq_zero_of_hasPrim {a b c : ℤ} (hsum : 0 ≤ a + b + c)
    (hprim : hasPrim (integrand a b c)) : res0 a b c = 0 := by
  obtain ⟨P, Q, hQ, hder⟩ := hprim
  let p1Z : Polynomial ℤ := 1 - Polynomial.X ^ 2
  let p2Z : Polynomial ℤ := 1 + Polynomial.X - Polynomial.X ^ 2
  let p3Z : Polynomial ℤ := 1 - 4 * Polynomial.X - Polynomial.X ^ 2
  let p1 : Polynomial ℂ := 1 - Polynomial.X ^ 2
  let p2 : Polynomial ℂ := 1 + Polynomial.X - Polynomial.X ^ 2
  let p3 : Polynomial ℂ := 1 - 4 * Polynomial.X - Polynomial.X ^ 2
  have hp1_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) p1 ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    norm_num [p1] at this
  have hp2_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) p2 ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    norm_num [p2] at this
  have hp3_ne : algebraMap (Polynomial ℂ) (RatFunc ℂ) p3 ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    norm_num [p3] at this
  have hX_ne : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  let n : ℕ := (a + b + c).toNat
  have hn : a + b + c = (n : ℤ) := by omega
  have hrf_zpow : ∀ (x : RatFunc ℂ) (e : ℤ), x ≠ 0 →
      x ^ e * x ^ (-e).toNat = x ^ e.toNat := by
    intro x e hx
    rw [← zpow_natCast x (-e).toNat, ← zpow_natCast x e.toNat, ← zpow_add₀ hx]
    congr 1
    omega
  have halg_p1 : algebraMap (Polynomial ℂ) (RatFunc ℂ) p1 = 1 - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ) := by
    simp [p1, RatFunc.algebraMap_X]
  have halg_p2 : algebraMap (Polynomial ℂ) (RatFunc ℂ) p2 = 1 + RatFunc.X - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ) := by
    simp [p2, RatFunc.algebraMap_X]
  have halg_p3 : algebraMap (Polynomial ℂ) (RatFunc ℂ) p3 = 1 - 4 * RatFunc.X - (RatFunc.X : RatFunc ℂ) ^ (2 : ℕ) := by
    simp [p3, RatFunc.algebraMap_X, map_ofNat]
  have hpoly_rf :
      algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (Polynomial.X ^ (n + 1) * p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat *
          (P.derivative * Q - P * Q.derivative)) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (p1 ^ a.toNat * p2 ^ b.toNat * p3 ^ c.toNat * Q ^ 2) := by
    simp only [map_mul, map_pow, RatFunc.algebraMap_X]
    rw [hder, map_pow]
    unfold integrand
    dsimp only
    rw [hn, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [← halg_p1, ← halg_p2, ← halg_p3]
    have h1 := hrf_zpow (algebraMap (Polynomial ℂ) (RatFunc ℂ) p1) a hp1_ne
    have h2 := hrf_zpow (algebraMap (Polynomial ℂ) (RatFunc ℂ) p2) b hp2_ne
    have h3 := hrf_zpow (algebraMap (Polynomial ℂ) (RatFunc ℂ) p3) c hp3_ne
    have hXn : (RatFunc.X : RatFunc ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hX_ne
    calc (RatFunc.X : RatFunc ℂ) ^ (n + 1) *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) p1 ^ (-a).toNat *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) p2 ^ (-b).toNat *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) p3 ^ (-c).toNat *
          ((algebraMap (Polynomial ℂ) (RatFunc ℂ) p1 ^ a *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) p2 ^ b *
            algebraMap (Polynomial ℂ) (RatFunc ℂ) p3 ^ c /
            (RatFunc.X : RatFunc ℂ) ^ (n + 1)) * algebraMap (Polynomial ℂ) (RatFunc ℂ) Q ^ 2)
        = (algebraMap (Polynomial ℂ) (RatFunc ℂ) p1 ^ a * algebraMap (Polynomial ℂ) (RatFunc ℂ) p1 ^ (-a).toNat) *
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) p2 ^ b * algebraMap (Polynomial ℂ) (RatFunc ℂ) p2 ^ (-b).toNat) *
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) p3 ^ c * algebraMap (Polynomial ℂ) (RatFunc ℂ) p3 ^ (-c).toNat) *
          ((RatFunc.X : RatFunc ℂ) ^ (n + 1) / (RatFunc.X : RatFunc ℂ) ^ (n + 1)) *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) Q ^ 2 := by ring
      _ = algebraMap (Polynomial ℂ) (RatFunc ℂ) p1 ^ a.toNat *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) p2 ^ b.toNat *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) p3 ^ c.toNat *
          algebraMap (Polynomial ℂ) (RatFunc ℂ) Q ^ 2 := by
            rw [h1, h2, h3, div_self hXn, mul_one]
  have hpoly := RatFunc.algebraMap_injective ℂ hpoly_rf
  have hps_eq := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hpoly
  have hp1_map : p1Z.map (Int.castRingHom ℂ) = p1 := by simp [p1Z, p1]
  have hp2_map : p2Z.map (Int.castRingHom ℂ) = p2 := by simp [p2Z, p2]
  have hp3_map : p3Z.map (Int.castRingHom ℂ) = p3 := by simp [p3Z, p3]
  have hp1_ps : (p1Z : PowerSeries ℤ) = (u1 : PowerSeries ℤ) := by simp [p1Z, u1_val, psU1]
  have hp2_ps : (p2Z : PowerSeries ℤ) = (u2 : PowerSeries ℤ) := by simp [p2Z, u2_val, psU2]
  have hp3_ps : (p3Z : PowerSeries ℤ) = (u3 : PowerSeries ℤ) := by
    rw [u3_val]
    simp only [p3Z, psU3, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_one, Polynomial.coe_X, ps_coe_4]
  let G : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) (psProd a b c)
  have hm1 := map_psUnit_zpow_to_C u1 p1Z hp1_ps a
  have hm2 := map_psUnit_zpow_to_C u2 p2Z hp2_ps b
  have hm3 := map_psUnit_zpow_to_C u3 p3Z hp3_ps c
  rw [hp1_map] at hm1
  rw [hp2_map] at hm2
  rw [hp3_map] at hm3
  have hG_mul : G * (((p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat : Polynomial ℂ) : PowerSeries ℂ)) =
      ((p1 ^ a.toNat * p2 ^ b.toNat * p3 ^ c.toNat : Polynomial ℂ) : PowerSeries ℂ) := by
    dsimp only [G, psProd]
    simp only [map_mul, Polynomial.coe_mul, Polynomial.coe_pow]
    calc PowerSeries.map (Int.castRingHom ℂ) ((u1 ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          PowerSeries.map (Int.castRingHom ℂ) ((u2 ^ b : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          PowerSeries.map (Int.castRingHom ℂ) ((u3 ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          ((p1 : PowerSeries ℂ) ^ (-a).toNat * (p2 : PowerSeries ℂ) ^ (-b).toNat * (p3 : PowerSeries ℂ) ^ (-c).toNat)
        = (PowerSeries.map (Int.castRingHom ℂ) ((u1 ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (p1 : PowerSeries ℂ) ^ (-a).toNat) *
          (PowerSeries.map (Int.castRingHom ℂ) ((u2 ^ b : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (p2 : PowerSeries ℂ) ^ (-b).toNat) *
          (PowerSeries.map (Int.castRingHom ℂ) ((u3 ^ c : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (p3 : PowerSeries ℂ) ^ (-c).toNat) := by ring
      _ = (p1 : PowerSeries ℂ) ^ a.toNat * (p2 : PowerSeries ℂ) ^ b.toNat * (p3 : PowerSeries ℂ) ^ c.toNat := by
            rw [hm1, hm2, hm3]
  have hunit_den : IsUnit (((p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat : Polynomial ℂ) : PowerSeries ℂ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]
    have h0 : (p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [p1, p2, p3]
    rw [h0]
    exact isUnit_one
  obtain ⟨v, hv⟩ := hunit_den
  have hps_clean : (PowerSeries.X : PowerSeries ℂ) ^ (n + 1) *
      (((P.derivative * Q - P * Q.derivative : Polynomial ℂ) : PowerSeries ℂ)) =
      G * ((Q ^ 2 : Polynomial ℂ) : PowerSeries ℂ) := by
    have hps_eq' :
        (((p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat : Polynomial ℂ) : PowerSeries ℂ)) *
        ((PowerSeries.X : PowerSeries ℂ) ^ (n + 1) *
          (((P.derivative * Q - P * Q.derivative : Polynomial ℂ) : PowerSeries ℂ))) =
        (((p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat : Polynomial ℂ) : PowerSeries ℂ)) *
        (G * ((Q ^ 2 : Polynomial ℂ) : PowerSeries ℂ)) := by
      have h1 : (((p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat : Polynomial ℂ) : PowerSeries ℂ)) *
          ((PowerSeries.X : PowerSeries ℂ) ^ (n + 1) *
            (((P.derivative * Q - P * Q.derivative : Polynomial ℂ) : PowerSeries ℂ))) =
          Polynomial.coeToPowerSeries.ringHom
            (Polynomial.X ^ (n + 1) * p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat *
              (P.derivative * Q - P * Q.derivative)) := by
        simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
        ring
      have h2 : (((p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat : Polynomial ℂ) : PowerSeries ℂ)) *
          (G * ((Q ^ 2 : Polynomial ℂ) : PowerSeries ℂ)) =
          Polynomial.coeToPowerSeries.ringHom (p1 ^ a.toNat * p2 ^ b.toNat * p3 ^ c.toNat * Q ^ 2) := by
        simp only [Polynomial.coeToPowerSeries.ringHom_apply]
        calc (((p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat : Polynomial ℂ) : PowerSeries ℂ)) *
              (G * ((Q ^ 2 : Polynomial ℂ) : PowerSeries ℂ))
            = (G * (((p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat : Polynomial ℂ) : PowerSeries ℂ))) *
              ((Q ^ 2 : Polynomial ℂ) : PowerSeries ℂ) := by ring
          _ = ((p1 ^ a.toNat * p2 ^ b.toNat * p3 ^ c.toNat : Polynomial ℂ) : PowerSeries ℂ) *
              ((Q ^ 2 : Polynomial ℂ) : PowerSeries ℂ) := by rw [hG_mul]
          _ = ((p1 ^ a.toNat * p2 ^ b.toNat * p3 ^ c.toNat * Q ^ 2 : Polynomial ℂ) : PowerSeries ℂ) := by
              simp only [Polynomial.coe_mul]
      rw [h1, h2, hps_eq]
    have hmul := congrArg (((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * ·) hps_eq'
    have hv1 : ((v⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
        (((p1 ^ (-a).toNat * p2 ^ (-b).toNat * p3 ^ (-c).toNat : Polynomial ℂ) : PowerSeries ℂ)) = 1 := by
      rw [← hv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [← mul_assoc, hv1, one_mul, ← mul_assoc, hv1, one_mul] at hmul
    exact hmul
  have hGc : PowerSeries.coeff n G = 0 := powerSeries_deriv_coeff_zero hQ hps_clean
  have hcast : ((res0 a b c : ℤ) : ℂ) = 0 := by
    unfold res0
    simpa [G, PowerSeries.coeff_map, n] using hGc
  exact Int.cast_eq_zero.mp hcast

/- Section 3: General Mobius pullback theorem and Atkin-Lehner V_4 symmetry -/

private noncomputable def homog (d : ℕ) (N D F : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (d + 1), C (F.coeff i) * N ^ i * D ^ (d - i)

private theorem algebraMap_homog {d : ℕ} {N D F : Polynomial ℂ} (hdeg : F.natDegree ≤ d)
    (hD : algebraMap (Polynomial ℂ) (RatFunc ℂ) D ≠ 0) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (homog d N D F) =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ d *
        Polynomial.aeval (algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D) F := by
  unfold homog
  rw [Polynomial.aeval_eq_sum_range' (n := d + 1) (by omega), Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hil : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, map_pow, Algebra.smul_def]
  have hC : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (F.coeff i)) = algebraMap ℂ (RatFunc ℂ) (F.coeff i) :=
    rfl
  rw [hC, div_pow]
  have hsplit : (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ d =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ (d - i) * (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hil]
  rw [hsplit]
  have hDi : (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ i ≠ 0 := pow_ne_zero i hD
  field_simp [hDi]

private theorem eval_homog (d : ℕ) (N D F : Polynomial ℂ) (hdeg : F.natDegree ≤ d)
    (z : ℂ) (hDz : D.eval z ≠ 0) :
    (homog d N D F).eval z = (D.eval z) ^ d * F.eval (N.eval z / D.eval z) := by
  unfold homog
  conv_rhs => arg 2; rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega)]
  rw [Finset.mul_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hil : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, div_pow]
  have hsplit : (D.eval z) ^ d = (D.eval z) ^ (d - i) * (D.eval z) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hil]
  rw [hsplit]
  have hDi : (D.eval z) ^ i ≠ 0 := pow_ne_zero i hDz
  field_simp [hDi]

private theorem mobius_aeval_injective {α β γ δ : ℂ} (hdet : α * δ - β * γ ≠ 0) :
    Function.Injective
      (Polynomial.aeval
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) (C α * Polynomial.X + C β) /
         algebraMap (Polynomial ℂ) (RatFunc ℂ) (C γ * Polynomial.X + C δ)) :
        Polynomial ℂ →ₐ[ℂ] RatFunc ℂ).toRingHom := by
  let N : Polynomial ℂ := C α * Polynomial.X + C β
  let D : Polynomial ℂ := C γ * Polynomial.X + C δ
  have hDne : D ≠ 0 := by
    intro h0
    have hc0 : D.coeff 0 = 0 := by rw [h0]; simp
    have hc1 : D.coeff 1 = 0 := by rw [h0]; simp
    simp [D] at hc0 hc1
    apply hdet
    rw [hc0, hc1]
    ring
  have hDalg : algebraMap (Polynomial ℂ) (RatFunc ℂ) D ≠ 0 := RatFunc.algebraMap_ne_zero hDne
  rw [injective_iff_map_eq_zero]
  intro F hF
  have hhom : homog F.natDegree N D F = 0 := by
    apply RatFunc.algebraMap_injective ℂ
    rw [algebraMap_homog le_rfl hDalg, map_zero]
    change (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ F.natDegree *
      Polynomial.aeval (algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D) F = 0
    have hF' : Polynomial.aeval
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D) F = 0 := hF
    rw [hF', mul_zero]
  let L : Polynomial ℂ := C α - C γ * Polynomial.X
  have hLne : L ≠ 0 := by
    intro h0
    have hc0 : L.coeff 0 = 0 := by rw [h0]; simp
    have hc1 : L.coeff 1 = 0 := by rw [h0]; simp
    simp [L] at hc0 hc1
    apply hdet
    rw [hc0, hc1]
    ring
  have hLF_zero : L * F = 0 := by
    apply Polynomial.funext
    intro w
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_zero, L]
    by_cases hw : α - γ * w = 0
    · rw [hw, zero_mul]
    · let z : ℂ := (δ * w - β) / (α - γ * w)
      have hDz : D.eval z ≠ 0 := by
        have heq : D.eval z = (α * δ - β * γ) / (α - γ * w) := by
          simp only [D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, z]
          field_simp [hw]
          ring
        rw [heq]
        exact div_ne_zero hdet hw
      have hratio : N.eval z / D.eval z = w := by
        have hw' : α - w * γ ≠ 0 := by rwa [mul_comm w γ]
        have hNz : N.eval z = w * (α * δ - β * γ) / (α - γ * w) := by
          simp only [N, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, z]
          field_simp [hw, hw']
          ring
        have hDz' : D.eval z = (α * δ - β * γ) / (α - γ * w) := by
          simp only [D, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, z]
          field_simp [hw, hw']
          ring
        rw [hNz, hDz']
        field_simp [hdet, hw, hw']
      have hev := eval_homog F.natDegree N D F le_rfl z hDz
      rw [hhom, Polynomial.eval_zero, hratio] at hev
      have hFw : F.eval w = 0 := by
        rcases mul_eq_zero.mp hev.symm with h1 | h2
        · exact absurd h1 (pow_ne_zero _ hDz)
        · exact h2
      rw [hFw, mul_zero]
  exact (mul_eq_zero.mp hLF_zero).resolve_left hLne

private theorem homog_deriv (n : ℕ) (N D F : Polynomial ℂ) :
    D * (homog (n + 1) N D F).derivative - ((n + 1 : ℕ) : Polynomial ℂ) * D.derivative * homog (n + 1) N D F =
      (N.derivative * D - N * D.derivative) * homog n N D F.derivative := by
  unfold homog
  rw [derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_range_succ']
  have hzero : D * (C (F.coeff 0) * N ^ 0 * D ^ (n + 1 - 0)).derivative -
      ((n + 1 : ℕ) : Polynomial ℂ) * D.derivative * (C (F.coeff 0) * N ^ 0 * D ^ (n + 1 - 0)) = 0 := by
    simp only [pow_zero, mul_one, Nat.sub_zero, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_pow, Nat.add_sub_cancel, map_natCast]
    ring
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjl : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_derivative]
  have hsub : n + 1 - (j + 1) = n - j := by omega
  rw [hsub]
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, Nat.add_sub_cancel]
  rcases Nat.eq_or_lt_of_le hjl with rfl | hlt
  · simp only [Nat.sub_self, pow_zero, Nat.cast_zero, map_zero, mul_zero, zero_mul, add_zero, mul_one,
      map_mul, map_natCast, map_add, map_one]
    push_cast
    ring
  · have hpos : n - j = (n - j - 1) + 1 := by omega
    have hDpow : D * D ^ (n - j - 1) = D ^ (n - j) := by
      conv_rhs => rw [hpos, pow_succ']
    have hDcast : ((n - j : ℕ) : Polynomial ℂ) + ((j + 1 : ℕ) : Polynomial ℂ) =
        ((n + 1 : ℕ) : Polynomial ℂ) := by
      have : (n - j) + (j + 1) = n + 1 := by omega
      exact_mod_cast this
    simp only [map_mul, map_natCast, map_add, map_one]
    calc D * (C (F.coeff (j + 1)) * (↑(j + 1) * N ^ j * N.derivative) * D ^ (n - j) +
            C (F.coeff (j + 1)) * N ^ (j + 1) * (↑(n - j) * D ^ (n - j - 1) * D.derivative)) -
          ↑(n + 1) * D.derivative * (C (F.coeff (j + 1)) * N ^ (j + 1) * D ^ (n - j))
        = C (F.coeff (j + 1)) * ↑(j + 1) * N ^ j * D ^ (n - j) * (N.derivative * D) +
          C (F.coeff (j + 1)) * N ^ (j + 1) * ↑(n - j) * (D * D ^ (n - j - 1)) * D.derivative -
          C (F.coeff (j + 1)) * N ^ (j + 1) * ↑(n + 1) * D ^ (n - j) * D.derivative := by ring
      _ = C (F.coeff (j + 1)) * ↑(j + 1) * N ^ j * D ^ (n - j) * (N.derivative * D) +
          C (F.coeff (j + 1)) * N ^ (j + 1) * (↑(n - j) - ↑(n + 1)) * D ^ (n - j) * D.derivative := by
            rw [hDpow]; ring
      _ = (N.derivative * D - N * D.derivative) *
          (C (F.coeff (j + 1)) * (↑j + 1) * N ^ j * D ^ (n - j)) := by
            have hdiff : ((n - j : ℕ) : Polynomial ℂ) - ((n + 1 : ℕ) : Polynomial ℂ) =
                -(((j + 1 : ℕ) : Polynomial ℂ)) := by
              rw [← hDcast]
              ring
            rw [hdiff, pow_succ]
            push_cast
            ring

private theorem hasPrim_mobius_pullback {α β γ δ c : ℂ} (hdet : α * δ - β * γ ≠ 0) (hc : c ≠ 0)
    {f g : RatFunc ℂ}
    (hpull :
      let D : Polynomial ℂ := C γ * Polynomial.X + C δ
      let Φ : RatFunc ℂ →+* RatFunc ℂ := IsFractionRing.lift (mobius_aeval_injective hdet)
      Φ f * (algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (α * δ - β * γ)) /
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ 2) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (C c) * g)
    (hprim : hasPrim f) : hasPrim g := by
  let N : Polynomial ℂ := C α * Polynomial.X + C β
  let D : Polynomial ℂ := C γ * Polynomial.X + C δ
  let Φ : RatFunc ℂ →+* RatFunc ℂ := IsFractionRing.lift (mobius_aeval_injective hdet)
  have hDne : D ≠ 0 := by
    intro h0
    have hc0 : D.coeff 0 = 0 := by rw [h0]; simp
    have hc1 : D.coeff 1 = 0 := by rw [h0]; simp
    simp [D] at hc0 hc1
    apply hdet
    rw [hc0, hc1]
    ring
  have hDalg : algebraMap (Polynomial ℂ) (RatFunc ℂ) D ≠ 0 := RatFunc.algebraMap_ne_zero hDne
  have hND : N.derivative * D - N * D.derivative = C (α * δ - β * γ) := by
    simp only [N, D, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
      mul_one, map_sub, map_mul]
    ring
  obtain ⟨P, Q, hQ, hder⟩ := hprim
  let n : ℕ := max P.natDegree Q.natDegree
  have hPdeg : P.natDegree ≤ n + 1 := by omega
  have hQdeg : Q.natDegree ≤ n + 1 := by omega
  have hP'deg : P.derivative.natDegree ≤ n := (Polynomial.natDegree_derivative_le P).trans (by omega)
  have hQ'deg : Q.derivative.natDegree ≤ n := (Polynomial.natDegree_derivative_le Q).trans (by omega)
  let P₁ : Polynomial ℂ := homog (n + 1) N D P
  let Q₁ : Polynomial ℂ := homog (n + 1) N D Q
  have hΦ_alg : ∀ F : Polynomial ℂ, Φ (algebraMap (Polynomial ℂ) (RatFunc ℂ) F) =
      Polynomial.aeval (algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D) F :=
    fun F => IsFractionRing.lift_algebraMap (mobius_aeval_injective hdet) F
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    have h1 := algebraMap_homog (d := n + 1) (N := N) (D := D) hQdeg hDalg
    rw [show homog (n + 1) N D Q = Q₁ from rfl, h0, map_zero] at h1
    rcases mul_eq_zero.mp h1.symm with hD0 | haev0
    · exact pow_ne_zero _ hDalg hD0
    · exact hQ ((injective_iff_map_eq_zero _).mp (mobius_aeval_injective hdet) Q haev0)
  have hpoly_wr : D * (P₁.derivative * Q₁ - P₁ * Q₁.derivative) =
      C (α * δ - β * γ) * (homog n N D P.derivative * Q₁ - P₁ * homog n N D Q.derivative) := by
    have hP1 := homog_deriv n N D P
    have hQ1 := homog_deriv n N D Q
    rw [hND] at hP1 hQ1
    calc D * (P₁.derivative * Q₁ - P₁ * Q₁.derivative)
        = (D * P₁.derivative - ((n + 1 : ℕ) : Polynomial ℂ) * D.derivative * P₁) * Q₁ -
          P₁ * (D * Q₁.derivative - ((n + 1 : ℕ) : Polynomial ℂ) * D.derivative * Q₁) := by ring
      _ = (C (α * δ - β * γ) * homog n N D P.derivative) * Q₁ -
          P₁ * (C (α * δ - β * γ) * homog n N D Q.derivative) := by rw [hP1, hQ1]
      _ = C (α * δ - β * γ) * (homog n N D P.derivative * Q₁ - P₁ * homog n N D Q.derivative) := by ring
  have hwr_rf : algebraMap (Polynomial ℂ) (RatFunc ℂ) (P₁.derivative * Q₁ - P₁ * Q₁.derivative) =
      (Φ f * (algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (α * δ - β * γ)) /
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ 2)) *
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q₁ ^ 2) := by
    have hΦ_der := congrArg Φ hder
    simp only [map_mul, map_sub, map_pow, hΦ_alg] at hΦ_der
    have halg_wr := congrArg (algebraMap (Polynomial ℂ) (RatFunc ℂ)) hpoly_wr
    rw [map_mul (algebraMap (Polynomial ℂ) (RatFunc ℂ)) D,
      map_mul (algebraMap (Polynomial ℂ) (RatFunc ℂ)) (C (α * δ - β * γ)),
      map_sub (algebraMap (Polynomial ℂ) (RatFunc ℂ)) (homog n N D P.derivative * Q₁),
      map_mul (algebraMap (Polynomial ℂ) (RatFunc ℂ)) (homog n N D P.derivative),
      map_mul (algebraMap (Polynomial ℂ) (RatFunc ℂ)) P₁] at halg_wr
    rw [algebraMap_homog hP'deg hDalg, algebraMap_homog hQ'deg hDalg,
      algebraMap_homog hPdeg hDalg, algebraMap_homog hQdeg hDalg] at halg_wr
    have halgQ₁ : algebraMap (Polynomial ℂ) (RatFunc ℂ) Q₁ =
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ (n + 1) *
        Polynomial.aeval (algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D) Q :=
      algebraMap_homog hQdeg hDalg
    have hmid :
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ n *
          Polynomial.aeval (algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D) P.derivative *
          ((algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ (n + 1) *
            Polynomial.aeval (algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D) Q) -
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ (n + 1) *
          Polynomial.aeval (algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D) P *
          ((algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ n *
            Polynomial.aeval (algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D) Q.derivative) =
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ (2 * n + 1) *
          (Φ f * (Polynomial.aeval (algebraMap (Polynomial ℂ) (RatFunc ℂ) N / algebraMap (Polynomial ℂ) (RatFunc ℂ) D) Q) ^ 2) := by
      rw [← hΦ_der]
      have hpow : (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ n * (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ (n + 1) =
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ (2 * n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      ring
    rw [hmid] at halg_wr
    rw [map_pow, halgQ₁]
    have hpow2 : (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ (2 * n + 1) *
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) D) =
        ((algebraMap (Polynomial ℂ) (RatFunc ℂ) D) ^ (n + 1)) ^ 2 := by
      rw [← pow_succ, ← pow_mul]
      congr 1
      omega
    apply mul_left_cancel₀ hDalg
    rw [halg_wr]
    field_simp [hDalg]
    rw [← hpow2]
    ring
  rw [hpull] at hwr_rf
  refine ⟨C c⁻¹ * P₁, Q₁, hQ₁_ne, ?_⟩
  have hder_scale : (C c⁻¹ * P₁).derivative * Q₁ - (C c⁻¹ * P₁) * Q₁.derivative =
      C c⁻¹ * (P₁.derivative * Q₁ - P₁ * Q₁.derivative) := by
    simp only [derivative_mul, derivative_C, zero_mul, zero_add]
    ring
  rw [hder_scale, map_mul, hwr_rf]
  have hcinv : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C c⁻¹) * algebraMap (Polynomial ℂ) (RatFunc ℂ) (C c) = 1 := by
    rw [← map_mul, ← C_mul, inv_mul_cancel₀ hc, map_one, map_one]
  calc algebraMap (Polynomial ℂ) (RatFunc ℂ) (C c⁻¹) *
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) (C c) * g * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q₁ ^ 2))
      = (algebraMap (Polynomial ℂ) (RatFunc ℂ) (C c⁻¹) * algebraMap (Polynomial ℂ) (RatFunc ℂ) (C c)) *
        (g * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q₁ ^ 2)) := by ring
    _ = g * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q₁ ^ 2) := by rw [hcinv, one_mul]

private theorem algC (x : ℂ) :
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (C x) = algebraMap ℂ (RatFunc ℂ) x := rfl

private theorem hasPrim_sigma1 {a b c : ℤ} (hprim : hasPrim (integrand a b c)) :
    hasPrim (integrand (-(a + b + c + 1)) c b) := by
  let d : ℤ := -(a + b + c + 1)
  have hdet : (1 : ℂ) * 1 - (-1 : ℂ) * 1 ≠ 0 := by norm_num
  let const : ℂ := (-1 : ℂ) ^ (b + d) * 2 * (4 : ℂ) ^ (a + c)
  have hconst_ne : const ≠ 0 := by
    dsimp only [const]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (by norm_num))
      (zpow_ne_zero _ (by norm_num))
  refine hasPrim_mobius_pullback (α := 1) (β := -1) (γ := 1) (δ := 1) (c := const) hdet hconst_ne ?_ hprim
  dsimp only
  let k : RatFunc ℂ := RatFunc.X
  let Φ : RatFunc ℂ →+* RatFunc ℂ := IsFractionRing.lift (mobius_aeval_injective hdet)
  have hk_ne : k ≠ 0 := RatFunc.X_ne_zero
  have hkp1_ne : k + 1 ≠ 0 := by
    rw [show k + 1 = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X + 1) by simp [k, RatFunc.algebraMap_X]]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    norm_num at this
  have hkm1_ne : k - 1 ≠ 0 := by
    rw [show k - 1 = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X - 1) by simp [k, RatFunc.algebraMap_X]]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    norm_num at this
  have hΦX : Φ k = (k - 1) / (k + 1) := by
    have h1 : Φ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) =
        Polynomial.aeval
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (1 : ℂ) * Polynomial.X + C (-1 : ℂ)) /
           algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (1 : ℂ) * Polynomial.X + C (1 : ℂ))) Polynomial.X :=
      IsFractionRing.lift_algebraMap (mobius_aeval_injective hdet) Polynomial.X
    simpa [k, RatFunc.algebraMap_X, sub_eq_add_neg] using h1
  have hΦ_int : Φ (integrand a b c) =
      (1 - ((k - 1) / (k + 1)) ^ (2 : ℕ)) ^ a *
      (1 + (k - 1) / (k + 1) - ((k - 1) / (k + 1)) ^ (2 : ℕ)) ^ b *
      (1 - 4 * ((k - 1) / (k + 1)) - ((k - 1) / (k + 1)) ^ (2 : ℕ)) ^ c /
      ((k - 1) / (k + 1)) ^ (a + b + c + 1) := by
    unfold integrand
    change Φ ((1 - k ^ (2 : ℕ)) ^ a * (1 + k - k ^ (2 : ℕ)) ^ b *
      (1 - 4 * k - k ^ (2 : ℕ)) ^ c / k ^ (a + b + c + 1)) = _
    simp only [map_div₀, map_mul, map_zpow₀, map_sub, map_add, map_pow, map_one, map_ofNat, hΦX]
  have hf1 : 1 - ((k - 1) / (k + 1)) ^ (2 : ℕ) = 4 * k / (k + 1) ^ (2 : ℕ) := by
    rw [div_pow]; field_simp [hkp1_ne]; ring
  have hf2 : 1 + (k - 1) / (k + 1) - ((k - 1) / (k + 1)) ^ (2 : ℕ) =
      -(1 - 4 * k - k ^ (2 : ℕ)) / (k + 1) ^ (2 : ℕ) := by
    rw [div_pow]; field_simp [hkp1_ne]; ring
  have hf3 : 1 - 4 * ((k - 1) / (k + 1)) - ((k - 1) / (k + 1)) ^ (2 : ℕ) =
      4 * (1 + k - k ^ (2 : ℕ)) / (k + 1) ^ (2 : ℕ) := by
    rw [div_pow]; field_simp [hkp1_ne]; ring
  have hN_alg : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C ((1 : ℂ) * 1 - (-1 : ℂ) * 1)) = 2 := by
    rw [algC, show (1 : ℂ) * 1 - (-1 : ℂ) * 1 = 2 by norm_num, map_ofNat]
  have hD_alg : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (1 : ℂ) * Polynomial.X + C (1 : ℂ)) = k + 1 := by
    simp [k, RatFunc.algebraMap_X]
  have hC_alg : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C const) =
      (-1 : RatFunc ℂ) ^ (b + d) * 2 * (4 : RatFunc ℂ) ^ (a + c) := by
    rw [algC]
    simp only [const, map_mul, map_zpow₀, map_neg, map_one, map_ofNat]
  rw [hΦ_int, hf1, hf2, hf3, hN_alg, hD_alg, hC_alg]
  unfold integrand
  change _ = (-1 : RatFunc ℂ) ^ (b + d) * 2 * (4 : RatFunc ℂ) ^ (a + c) *
    ((1 - k ^ (2 : ℕ)) ^ d * (1 + k - k ^ (2 : ℕ)) ^ c *
      (1 - 4 * k - k ^ (2 : ℕ)) ^ b / k ^ (d + c + b + 1))
  have hsum_d : d + c + b + 1 = -a := by dsimp only [d]; omega
  rw [hsum_d, show a + b + c + 1 = -d by dsimp only [d]; omega]
  have h4ne : (4 : RatFunc ℂ) ≠ 0 := by norm_num
  have h1ne : (-1 : RatFunc ℂ) ≠ 0 := by norm_num
  rw [div_zpow, div_zpow, div_zpow, div_zpow, mul_zpow, mul_zpow,
    show -(1 - 4 * k - k ^ (2 : ℕ)) = (-1 : RatFunc ℂ) * (1 - 4 * k - k ^ (2 : ℕ)) by ring,
    mul_zpow]
  have hkp1_pow : ∀ e : ℤ, ((k + 1) ^ (2 : ℕ)) ^ e = (k + 1) ^ (2 * e) := fun e => by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
  rw [hkp1_pow, hkp1_pow, hkp1_pow,
    show (1 - k ^ (2 : ℕ)) = (-1 : RatFunc ℂ) * ((k - 1) * (k + 1)) by ring,
    mul_zpow, mul_zpow, zpow_add₀ h1ne, zpow_add₀ h4ne]
  have hkp1_zpow : ((k + 1) ^ (2 * a))⁻¹ * ((k + 1) ^ (2 * b))⁻¹ * ((k + 1) ^ (2 * c))⁻¹ *
      ((k + 1) ^ (2 : ℕ))⁻¹ * (k + 1) ^ (-d) = (k + 1) ^ d := by
    rw [← zpow_neg, ← zpow_neg, ← zpow_neg, ← zpow_natCast (k + 1) 2, ← zpow_neg,
      ← zpow_add₀ hkp1_ne, ← zpow_add₀ hkp1_ne, ← zpow_add₀ hkp1_ne, ← zpow_add₀ hkp1_ne]
    congr 1; dsimp only [d]; omega
  have hkm1_inv : ((k - 1) ^ (-d))⁻¹ = (k - 1) ^ d := by rw [zpow_neg, inv_inv]
  have hk_inv : (k ^ (-a))⁻¹ = k ^ a := by rw [zpow_neg, inv_inv]
  have hm1sq : (-1 : RatFunc ℂ) ^ d * (-1 : RatFunc ℂ) ^ d = 1 := by
    rw [← zpow_add₀ h1ne, show d + d = 2 * d by ring, zpow_mul]
    norm_num
  simp only [div_eq_mul_inv, mul_inv, inv_inv, hkm1_inv, hk_inv]
  calc 4 ^ a * k ^ a * ((k + 1) ^ (2 * a))⁻¹ *
        ((-1) ^ b * (1 - 4 * k - k ^ (2 : ℕ)) ^ b * ((k + 1) ^ (2 * b))⁻¹) *
        (4 ^ c * (1 + k - k ^ (2 : ℕ)) ^ c * ((k + 1) ^ (2 * c))⁻¹) *
        ((k - 1) ^ d * (k + 1) ^ (-d)) * (2 * ((k + 1) ^ (2 : ℕ))⁻¹)
      = (-1) ^ b * 2 * (4 ^ a * 4 ^ c) * (k - 1) ^ d *
        (((k + 1) ^ (2 * a))⁻¹ * ((k + 1) ^ (2 * b))⁻¹ * ((k + 1) ^ (2 * c))⁻¹ *
          ((k + 1) ^ (2 : ℕ))⁻¹ * (k + 1) ^ (-d)) *
        (1 + k - k ^ (2 : ℕ)) ^ c * (1 - 4 * k - k ^ (2 : ℕ)) ^ b * k ^ a := by ring
    _ = (-1) ^ b * ((-1) ^ d * (-1) ^ d) * 2 * (4 ^ a * 4 ^ c) * (k - 1) ^ d * (k + 1) ^ d *
        (1 + k - k ^ (2 : ℕ)) ^ c * (1 - 4 * k - k ^ (2 : ℕ)) ^ b * k ^ a := by
          rw [hkp1_zpow, hm1sq]; ring
    _ = (-1) ^ b * (-1) ^ d * 2 * (4 ^ a * 4 ^ c) *
        ((-1) ^ d * ((k - 1) ^ d * (k + 1) ^ d) * (1 + k - k ^ (2 : ℕ)) ^ c *
          (1 - 4 * k - k ^ (2 : ℕ)) ^ b * k ^ a) := by ring

private theorem hasPrim_sigma2 {a b c : ℤ} (hprim : hasPrim (integrand a b c)) :
    hasPrim (integrand c (-(a + b + c + 1)) a) := by
  let d : ℤ := -(a + b + c + 1)
  let s5 : ℝ := Real.sqrt 5
  have hs5sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
  let uR : ℝ := (1 + s5) / 2
  have huR_pos : 0 < uR := by dsimp only [uR]; linarith
  let u : ℂ := (uR : ℂ)
  have hu_ne : u ≠ 0 := Complex.ofReal_ne_zero.mpr huR_pos.ne'
  have hu_sq : u ^ 2 = u + 1 := by
    have hR : uR ^ 2 = uR + 1 := by
      dsimp only [uR]
      nlinarith [hs5sq]
    dsimp only [u]
    exact_mod_cast hR
  have hu2_ne : u + 2 ≠ 0 := by
    have hR : uR + 2 ≠ 0 := by linarith
    dsimp only [u]
    exact_mod_cast hR
  have hdet_eq : (-1 : ℂ) * 1 - u * u = -(u + 2) := by
    linear_combination -hu_sq
  have hdet : (-1 : ℂ) * 1 - u * u ≠ 0 := by
    rw [hdet_eq]
    exact neg_ne_zero.mpr hu2_ne
  let const : ℂ := (-1 : ℂ) ^ (a + c + 1) * (5 : ℂ) ^ (b + c) * (u + 2) / u
  have hconst_ne : const ≠ 0 := by
    dsimp only [const]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num))) hu2_ne)
      hu_ne
  refine hasPrim_mobius_pullback (α := -1) (β := u) (γ := u) (δ := 1) (c := const) hdet hconst_ne ?_ hprim
  dsimp only
  let k : RatFunc ℂ := RatFunc.X
  let uF : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) u
  have huF_ne : uF ≠ 0 := by
    intro h0
    exact hu_ne ((algebraMap ℂ (RatFunc ℂ)).injective (by simpa [uF] using h0))
  have huF_sq : uF ^ 2 = uF + 1 := by
    have := congrArg (algebraMap ℂ (RatFunc ℂ)) hu_sq
    simpa [uF] using this
  let Φ : RatFunc ℂ →+* RatFunc ℂ := IsFractionRing.lift (mobius_aeval_injective hdet)
  have hukp1_ne : uF * k + 1 ≠ 0 := by
    have heq : uF * k + 1 = algebraMap (Polynomial ℂ) (RatFunc ℂ) (C u * Polynomial.X + 1) := by
      simp [uF, k, RatFunc.algebraMap_X]
    rw [heq]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    norm_num at this
  have hnku_ne : -k + uF ≠ 0 := by
    have heq : -k + uF = algebraMap (Polynomial ℂ) (RatFunc ℂ) (-Polynomial.X + C u) := by
      simp [uF, k, RatFunc.algebraMap_X]
    rw [heq]
    apply RatFunc.algebraMap_ne_zero
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
    exact hu_ne this
  have hΦX : Φ k = (-k + uF) / (uF * k + 1) := by
    have h1 : Φ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) =
        Polynomial.aeval
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) (C (-1 : ℂ) * Polynomial.X + C u) /
           algebraMap (Polynomial ℂ) (RatFunc ℂ) (C u * Polynomial.X + C (1 : ℂ))) Polynomial.X :=
      IsFractionRing.lift_algebraMap (mobius_aeval_injective hdet) Polynomial.X
    simpa [k, uF, RatFunc.algebraMap_X, algC] using h1
  have hΦ_int : Φ (integrand a b c) =
      (1 - ((-k + uF) / (uF * k + 1)) ^ (2 : ℕ)) ^ a *
      (1 + (-k + uF) / (uF * k + 1) - ((-k + uF) / (uF * k + 1)) ^ (2 : ℕ)) ^ b *
      (1 - 4 * ((-k + uF) / (uF * k + 1)) - ((-k + uF) / (uF * k + 1)) ^ (2 : ℕ)) ^ c /
      ((-k + uF) / (uF * k + 1)) ^ (a + b + c + 1) := by
    unfold integrand
    change Φ ((1 - k ^ (2 : ℕ)) ^ a * (1 + k - k ^ (2 : ℕ)) ^ b *
      (1 - 4 * k - k ^ (2 : ℕ)) ^ c / k ^ (a + b + c + 1)) = _
    simp only [map_div₀, map_mul, map_zpow₀, map_sub, map_add, map_pow, map_one, map_ofNat, hΦX]
  have hmul_div : (-k + uF) / (uF * k + 1) * (uF * k + 1) ^ (2 : ℕ) = (-k + uF) * (uF * k + 1) := by
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hukp1_ne]
  have hf1 : 1 - ((-k + uF) / (uF * k + 1)) ^ (2 : ℕ) =
      (-uF) * (1 - 4 * k - k ^ (2 : ℕ)) / (uF * k + 1) ^ (2 : ℕ) := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hukp1_ne), sub_mul, one_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hukp1_ne)]
    linear_combination (k ^ 2 - 1) * huF_sq
  have hf2 : 1 + (-k + uF) / (uF * k + 1) - ((-k + uF) / (uF * k + 1)) ^ (2 : ℕ) =
      (5 * uF) * k / (uF * k + 1) ^ (2 : ℕ) := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hukp1_ne), sub_mul, add_mul, one_mul,
      hmul_div, div_mul_cancel₀ _ (pow_ne_zero 2 hukp1_ne)]
    linear_combination (k ^ 2 + k - 1) * huF_sq
  have hf3 : 1 - 4 * ((-k + uF) / (uF * k + 1)) - ((-k + uF) / (uF * k + 1)) ^ (2 : ℕ) =
      (-5 * uF) * (1 - k ^ (2 : ℕ)) / (uF * k + 1) ^ (2 : ℕ) := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hukp1_ne), sub_mul, sub_mul, one_mul,
      mul_assoc 4, hmul_div, div_mul_cancel₀ _ (pow_ne_zero 2 hukp1_ne)]
    linear_combination (k ^ 2 - 4 * k - 1) * huF_sq
  have hprod_den : (-k + uF) * (uF * k + 1) = uF * (1 + k - k ^ (2 : ℕ)) := by
    linear_combination k * huF_sq
  have hN_alg : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C ((-1 : ℂ) * 1 - u * u)) = -(uF + 2) := by
    rw [hdet_eq, algC, map_neg, map_add, map_ofNat]
  have hD_alg : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C u * Polynomial.X + C (1 : ℂ)) = uF * k + 1 := by
    simp [uF, k, RatFunc.algebraMap_X]
  have hC_alg : algebraMap (Polynomial ℂ) (RatFunc ℂ) (C const) =
      (-1 : RatFunc ℂ) ^ (a + c + 1) * (5 : RatFunc ℂ) ^ (b + c) * (uF + 2) / uF := by
    rw [algC]
    simp only [const, map_div₀, map_mul, map_zpow₀, map_neg, map_one, map_ofNat, map_add, uF]
  rw [hΦ_int, hf1, hf2, hf3, hN_alg, hD_alg, hC_alg]
  unfold integrand
  change _ = (-1 : RatFunc ℂ) ^ (a + c + 1) * (5 : RatFunc ℂ) ^ (b + c) * (uF + 2) / uF *
    ((1 - k ^ (2 : ℕ)) ^ c * (1 + k - k ^ (2 : ℕ)) ^ d * (1 - 4 * k - k ^ (2 : ℕ)) ^ a / k ^ (c + d + a + 1))
  have hsum_d : c + d + a + 1 = -b := by dsimp only [d]; omega
  rw [hsum_d, show a + b + c + 1 = -d by dsimp only [d]; omega]
  have h5ne : (5 : RatFunc ℂ) ≠ 0 := by norm_num
  have h1ne : (-1 : RatFunc ℂ) ≠ 0 := by norm_num
  rw [div_zpow, div_zpow, div_zpow, div_zpow,
    show (-uF) * (1 - 4 * k - k ^ (2 : ℕ)) = (-1 : RatFunc ℂ) * uF * (1 - 4 * k - k ^ (2 : ℕ)) by ring,
    show (-5 * uF) * (1 - k ^ (2 : ℕ)) = (-1 : RatFunc ℂ) * 5 * uF * (1 - k ^ (2 : ℕ)) by ring,
    mul_zpow, mul_zpow, mul_zpow, mul_zpow, mul_zpow, mul_zpow, mul_zpow]
  have huk_pow : ∀ e : ℤ, ((uF * k + 1) ^ (2 : ℕ)) ^ e = (uF * k + 1) ^ (2 * e) := fun e => by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
  rw [huk_pow, huk_pow, huk_pow]
  have huk_zpow : ((uF * k + 1) ^ (2 * a))⁻¹ * ((uF * k + 1) ^ (2 * b))⁻¹ * ((uF * k + 1) ^ (2 * c))⁻¹ *
      ((uF * k + 1) ^ (2 : ℕ))⁻¹ * (uF * k + 1) ^ (-d) = (uF * k + 1) ^ d := by
    rw [← zpow_neg, ← zpow_neg, ← zpow_neg, ← zpow_natCast (uF * k + 1) 2, ← zpow_neg,
      ← zpow_add₀ hukp1_ne, ← zpow_add₀ hukp1_ne, ← zpow_add₀ hukp1_ne, ← zpow_add₀ hukp1_ne]
    congr 1; dsimp only [d]; omega
  have hprod_d : (-k + uF) ^ d * (uF * k + 1) ^ d = uF ^ d * (1 + k - k ^ (2 : ℕ)) ^ d := by
    rw [← mul_zpow, hprod_den, mul_zpow]
  have huF_comb : uF ^ a * uF ^ b * uF ^ c * uF ^ d = uF⁻¹ := by
    rw [← zpow_add₀ huF_ne, ← zpow_add₀ huF_ne, ← zpow_add₀ huF_ne,
      show a + b + c + d = -1 by dsimp only [d]; omega, zpow_neg_one]
  have hnku_inv : ((-k + uF) ^ (-d))⁻¹ = (-k + uF) ^ d := by rw [zpow_neg, inv_inv]
  have hkb_inv : (k ^ (-b))⁻¹ = k ^ b := by rw [zpow_neg, inv_inv]
  rw [zpow_add₀ h1ne, zpow_add₀ h1ne, zpow_one, zpow_add₀ h5ne]
  simp only [div_eq_mul_inv, mul_inv, inv_inv, hnku_inv, hkb_inv]
  calc (-1) ^ a * uF ^ a * (1 - 4 * k - k ^ (2 : ℕ)) ^ a * ((uF * k + 1) ^ (2 * a))⁻¹ *
        (5 ^ b * uF ^ b * k ^ b * ((uF * k + 1) ^ (2 * b))⁻¹) *
        ((-1) ^ c * 5 ^ c * uF ^ c * (1 - k ^ (2 : ℕ)) ^ c * ((uF * k + 1) ^ (2 * c))⁻¹) *
        ((-k + uF) ^ d * (uF * k + 1) ^ (-d)) * (-(uF + 2) * ((uF * k + 1) ^ (2 : ℕ))⁻¹)
      = (-1) ^ a * (-1) ^ c * (-1) * (5 ^ b * 5 ^ c) * (uF + 2) *
        (uF ^ a * uF ^ b * uF ^ c) *
        ((-k + uF) ^ d * (((uF * k + 1) ^ (2 * a))⁻¹ * ((uF * k + 1) ^ (2 * b))⁻¹ *
          ((uF * k + 1) ^ (2 * c))⁻¹ * ((uF * k + 1) ^ (2 : ℕ))⁻¹ * (uF * k + 1) ^ (-d))) *
        (1 - k ^ (2 : ℕ)) ^ c * (1 - 4 * k - k ^ (2 : ℕ)) ^ a * k ^ b := by ring
    _ = (-1) ^ a * (-1) ^ c * (-1) * (5 ^ b * 5 ^ c) * (uF + 2) *
        (uF ^ a * uF ^ b * uF ^ c * uF ^ d) *
        (1 - k ^ (2 : ℕ)) ^ c * (1 + k - k ^ (2 : ℕ)) ^ d * (1 - 4 * k - k ^ (2 : ℕ)) ^ a * k ^ b := by
          rw [huk_zpow, hprod_d]; ring
    _ = (-1) ^ a * (-1) ^ c * (-1) * (5 ^ b * 5 ^ c) * (uF + 2) * uF⁻¹ *
        ((1 - k ^ (2 : ℕ)) ^ c * (1 + k - k ^ (2 : ℕ)) ^ d * (1 - 4 * k - k ^ (2 : ℕ)) ^ a * k ^ b) := by
          rw [huF_comb]; ring

private theorem hasPrim_sigma3 {a b c : ℤ} (hprim : hasPrim (integrand a b c)) :
    hasPrim (integrand b a (-(a + b + c + 1))) := by
  have h1 := hasPrim_sigma1 (hasPrim_sigma2 hprim)
  have heq : -(c + -(a + b + c + 1) + a + 1) = b := by omega
  rw [heq] at h1
  exact h1

private theorem isListed_sigma1 {a b c : ℤ} :
    isListed (-(a + b + c + 1)) c b → isListed a b c := by
  unfold isListed
  rintro (hmem | ⟨m, h1 | h2 | h3 | h4⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have ha : a = 0 := by omega
      have hb : b = 1 := by omega
      have hc : c = -2 := by omega
      subst ha hb hc; left; simp
    · have ha : a = -2 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 1 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 0 := by omega
      have hb : b = -2 := by omega
      have hc : c = 1 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 2 := by omega
      have hb : b = 0 := by omega
      have hc : c = -4 := by omega
      subst ha hb hc; left; simp
    · have ha : a = -4 := by omega
      have hb : b = 1 := by omega
      have hc : c = 2 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 0 := by omega
      have hb : b = 2 := by omega
      have hc : c = 1 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 1 := by omega
      have hb : b = -4 := by omega
      have hc : c = 0 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 3 := by omega
      have hb : b = 1 := by omega
      have hc : c = -5 := by omega
      subst ha hb hc; left; simp
    · have ha : a = -5 := by omega
      have hb : b = 0 := by omega
      have hc : c = 3 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 1 := by omega
      have hb : b = 3 := by omega
      have hc : c = 0 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 0 := by omega
      have hb : b = -5 := by omega
      have hc : c = 1 := by omega
      subst ha hb hc; left; simp
  · simp only [Prod.mk.injEq] at h1
    right; refine ⟨m, Or.inr (Or.inr (Or.inr ?_))⟩
    simp only [Prod.mk.injEq]; omega
  · simp only [Prod.mk.injEq] at h2
    right; refine ⟨m, Or.inr (Or.inr (Or.inl ?_))⟩
    simp only [Prod.mk.injEq]; omega
  · simp only [Prod.mk.injEq] at h3
    right; refine ⟨m, Or.inr (Or.inl ?_)⟩
    simp only [Prod.mk.injEq]; omega
  · simp only [Prod.mk.injEq] at h4
    right; refine ⟨m, Or.inl ?_⟩
    simp only [Prod.mk.injEq]; omega

private theorem isListed_sigma2 {a b c : ℤ} :
    isListed c (-(a + b + c + 1)) a → isListed a b c := by
  unfold isListed
  rintro (hmem | ⟨m, h1 | h2 | h3 | h4⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have ha : a = 1 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 0 := by omega
      have hb : b = -2 := by omega
      have hc : c = 1 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 0 := by omega
      have hb : b = 1 := by omega
      have hc : c = -2 := by omega
      subst ha hb hc; left; simp
    · have ha : a = -2 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 0 := by omega
      have hb : b = 2 := by omega
      have hc : c = 1 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 1 := by omega
      have hb : b = -4 := by omega
      have hc : c = 0 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 2 := by omega
      have hb : b = 0 := by omega
      have hc : c = -4 := by omega
      subst ha hb hc; left; simp
    · have ha : a = -4 := by omega
      have hb : b = 1 := by omega
      have hc : c = 2 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 1 := by omega
      have hb : b = 3 := by omega
      have hc : c = 0 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 0 := by omega
      have hb : b = -5 := by omega
      have hc : c = 1 := by omega
      subst ha hb hc; left; simp
    · have ha : a = 3 := by omega
      have hb : b = 1 := by omega
      have hc : c = -5 := by omega
      subst ha hb hc; left; simp
    · have ha : a = -5 := by omega
      have hb : b = 0 := by omega
      have hc : c = 3 := by omega
      subst ha hb hc; left; simp
  · simp only [Prod.mk.injEq] at h1
    right; refine ⟨m, Or.inr (Or.inl ?_)⟩
    simp only [Prod.mk.injEq]; omega
  · simp only [Prod.mk.injEq] at h2
    right; refine ⟨m, Or.inl ?_⟩
    simp only [Prod.mk.injEq]; omega
  · simp only [Prod.mk.injEq] at h3
    right; refine ⟨m, Or.inr (Or.inr (Or.inr ?_))⟩
    simp only [Prod.mk.injEq]; omega
  · simp only [Prod.mk.injEq] at h4
    right; refine ⟨m, Or.inr (Or.inr (Or.inl ?_))⟩
    simp only [Prod.mk.injEq]; omega

private theorem isListed_sigma3 {a b c : ℤ} :
    isListed b a (-(a + b + c + 1)) → isListed a b c := by
  intro h
  apply isListed_sigma2
  apply isListed_sigma1
  have heq : -(c + -(a + b + c + 1) + a + 1) = b := by omega
  rw [heq]
  exact h

/- Section 4: Unconditional axis eliminations (b = c = 0 and a = c = 0) -/

private theorem coeff_one_sub_X_sq_pow (n k : ℕ) :
    ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ n).coeff k =
      if Even k then (-1 : ℤ) ^ (k / 2) * (n.choose (k / 2) : ℤ) else 0 := by
  have hexp : (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ n =
      ∑ j ∈ Finset.range (n + 1), C ((-1 : ℤ) ^ j * (n.choose j : ℤ)) * Polynomial.X ^ (2 * j) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm 2 j]
    simp [mul_assoc, mul_comm]
  rw [hexp, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
    by_cases hm : m ≤ n
    · rw [Finset.sum_eq_single m]
      · simp [two_mul]
      · intro j _ hjm
        rw [if_neg (by omega)]
      · intro hnm
        exact absurd (Finset.mem_range.mpr (by omega)) hnm
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [if_neg (by omega)]
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [if_neg]
    intro h
    exact hev ⟨j, by omega⟩

private theorem res0_axis_a {a : ℕ} (h : res0 (a : ℤ) 0 0 = 0) : Odd a := by
  have h' : res0 (a : ℤ) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = 0 := by simpa using h
  rw [res0_nonneg] at h'
  simp only [pow_zero, mul_one, add_zero] at h'
  rw [coeff_one_sub_X_sq_pow] at h'
  by_contra hnotodd
  have hev : Even a := Nat.not_odd_iff_even.mp hnotodd
  rw [if_pos hev] at h'
  obtain ⟨m, rfl⟩ := hev
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv] at h'
  have hch : 0 < (m + m).choose m := Nat.choose_pos (by omega)
  have hne : (-1 : ℤ) ^ m * ((m + m).choose m : ℤ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hch.ne')
  exact hne h'

private theorem two_dvd_central_binom {m : ℕ} (hm : 1 ≤ m) :
    2 ∣ (2 * m).choose m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : (2 * (k + 1)).choose (k + 1) =
      (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
  have h2 : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
    congr 1; omega
  rw [h1, h2, ← two_mul]
  exact dvd_mul_right 2 _

private theorem res0_axis_b_ne_zero (b : ℕ) : res0 0 (b : ℤ) 0 ≠ 0 := by
  change res0 ((0 : ℕ) : ℤ) (b : ℤ) ((0 : ℕ) : ℤ) ≠ 0
  rw [res0_nonneg]
  simp only [pow_zero, one_mul, mul_one, zero_add, add_zero]
  have hexp : (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) ^ b =
      ∑ k ∈ Finset.range (b + 1),
        (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ k * Polynomial.X ^ (b - k) * C (b.choose k : ℤ) := by
    rw [show (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) = (1 - Polynomial.X ^ 2) + Polynomial.X by ring,
      add_pow]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [mul_assoc]
  rw [hexp, Polynomial.finsetSum_coeff]
  rw [Finset.sum_range_succ']
  have hzero : ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 0 * Polynomial.X ^ (b - 0) * C (b.choose 0 : ℤ)).coeff b = 1 := by
    simp
  rw [hzero]
  have heven : 2 ∣ ∑ k ∈ Finset.range b,
      ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ (k + 1) * Polynomial.X ^ (b - (k + 1)) * C (b.choose (k + 1) : ℤ)).coeff b := by
    refine Finset.dvd_sum (fun k hk => ?_)
    have hkb : k + 1 ≤ b := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_mul_C, mul_comm ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ (k + 1)),
      Polynomial.coeff_X_pow_mul']
    rw [if_pos (by omega), show b - (b - (k + 1)) = k + 1 by omega, coeff_one_sub_X_sq_pow]
    split_ifs with hev
    · obtain ⟨m, hm⟩ := hev
      have hm1 : 1 ≤ m := by omega
      have hdiv : (k + 1) / 2 = m := by omega
      have h2m : k + 1 = 2 * m := by omega
      rw [hdiv, h2m]
      have hdvd : (2 : ℤ) ∣ ((2 * m).choose m : ℤ) := by exact_mod_cast two_dvd_central_binom hm1
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _
    · simp
  obtain ⟨q, hq⟩ := heven
  omega

/- Section 5: Exact recurrences, L^1 bound, and unconditional sign-pattern eliminations -/

private theorem res0_rec_a {a b c : ℤ} (hsum : 0 ≤ a + b + c) :
    res0 (a + 1) b c = res0 a b (c + 1) + 4 * res0 a b c := by
  have hrel : psU1 = psU3 + 4 * PowerSeries.X := by
    unfold psU1 psU3
    ring
  have hprod : psProd (a + 1) b c = psProd a b (c + 1) + 4 * (PowerSeries.X * psProd a b c) := by
    unfold psProd
    rw [zpow_add, zpow_one, Units.val_mul, u1_val, hrel,
      zpow_add, zpow_one, Units.val_mul, u3_val]
    ring
  unfold res0
  have h1 : (a + 1 + b + c).toNat = (a + b + c).toNat + 1 := by omega
  have h2 : (a + b + (c + 1)).toNat = (a + b + c).toNat + 1 := by omega
  rw [h1, h2, hprod, map_add]
  have hC4 : PowerSeries.coeff ((a + b + c).toNat + 1) ((4 : PowerSeries ℤ) * (PowerSeries.X * psProd a b c)) =
      4 * PowerSeries.coeff ((a + b + c).toNat + 1) (PowerSeries.X * psProd a b c) := by
    have h4 : (4 : PowerSeries ℤ) = PowerSeries.C 4 := by simp
    rw [h4, PowerSeries.coeff_C_mul]
  have hX : PowerSeries.coeff ((a + b + c).toNat + 1) (PowerSeries.X * psProd a b c) =
      PowerSeries.coeff (a + b + c).toNat (psProd a b c) := by
    have := PowerSeries.coeff_X_pow_mul (psProd a b c) 1 (a + b + c).toNat
    rwa [pow_one] at this
  rw [hC4, hX]

private theorem res0_rec_b {a b c : ℤ} (hsum : 0 ≤ a + b + c) :
    res0 a (b + 1) c = res0 a b (c + 1) + 5 * res0 a b c := by
  have hrel : psU2 = psU3 + 5 * PowerSeries.X := by
    unfold psU2 psU3
    ring
  have hprod : psProd a (b + 1) c = psProd a b (c + 1) + 5 * (PowerSeries.X * psProd a b c) := by
    unfold psProd
    rw [zpow_add, zpow_one, Units.val_mul, u2_val, hrel,
      zpow_add, zpow_one, Units.val_mul, u3_val]
    ring
  unfold res0
  have h1 : (a + (b + 1) + c).toNat = (a + b + c).toNat + 1 := by omega
  have h2 : (a + b + (c + 1)).toNat = (a + b + c).toNat + 1 := by omega
  rw [h1, h2, hprod, map_add]
  have hC5 : PowerSeries.coeff ((a + b + c).toNat + 1) ((5 : PowerSeries ℤ) * (PowerSeries.X * psProd a b c)) =
      5 * PowerSeries.coeff ((a + b + c).toNat + 1) (PowerSeries.X * psProd a b c) := by
    have h5 : (5 : PowerSeries ℤ) = PowerSeries.C 5 := by simp
    rw [h5, PowerSeries.coeff_C_mul]
  have hX : PowerSeries.coeff ((a + b + c).toNat + 1) (PowerSeries.X * psProd a b c) =
      PowerSeries.coeff (a + b + c).toNat (psProd a b c) := by
    have := PowerSeries.coeff_X_pow_mul (psProd a b c) 1 (a + b + c).toNat
    rwa [pow_one] at this
  rw [hC5, hX]

private theorem res0_rec_ab {a b c : ℤ} (hsum : 0 ≤ a + b + c) :
    res0 a (b + 1) c = res0 (a + 1) b c + res0 a b c := by
  have hrel : psU2 = psU1 + PowerSeries.X := by
    unfold psU2 psU1
    ring
  have hprod : psProd a (b + 1) c = psProd (a + 1) b c + PowerSeries.X * psProd a b c := by
    unfold psProd
    rw [zpow_add, zpow_one, Units.val_mul, u2_val, hrel,
      zpow_add, zpow_one, Units.val_mul, u1_val]
    ring
  unfold res0
  have h1 : (a + (b + 1) + c).toNat = (a + b + c).toNat + 1 := by omega
  have h2 : (a + 1 + b + c).toNat = (a + b + c).toNat + 1 := by omega
  rw [h1, h2, hprod, map_add]
  have hX : PowerSeries.coeff ((a + b + c).toNat + 1) (PowerSeries.X * psProd a b c) =
      PowerSeries.coeff (a + b + c).toNat (psProd a b c) := by
    have := PowerSeries.coeff_X_pow_mul (psProd a b c) 1 (a + b + c).toNat
    rwa [pow_one] at this
  rw [hX]

private theorem poly_coeff_bound (a b : ℕ) :
    ∀ n : ℕ, |(((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ a *
      (1 + Polynomial.X - Polynomial.X ^ 2) ^ b).coeff n)| ≤ (2 : ℤ) ^ a * 3 ^ b := by
  induction b with
  | zero =>
    simp only [pow_zero, mul_one]
    induction a with
    | zero =>
      intro n
      simp only [pow_zero, Polynomial.coeff_one]
      split_ifs <;> norm_num
    | succ a ih =>
      intro n
      rw [pow_succ (1 - Polynomial.X ^ 2 : Polynomial ℤ) a, mul_sub, mul_one,
        Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
      have h1 := ih n
      have h2 : |if 2 ≤ n then ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ a).coeff (n - 2) else 0| ≤ (2 : ℤ) ^ a := by
        split_ifs
        · exact ih (n - 2)
        · rw [abs_zero]; positivity
      have htri := abs_sub (((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ a).coeff n)
        (if 2 ≤ n then ((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ a).coeff (n - 2) else 0)
      rw [pow_succ (2 : ℤ) a]
      linarith
  | succ b ih =>
    intro n
    rw [pow_succ (1 + Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ) b, ← mul_assoc]
    set P : Polynomial ℤ := (1 - Polynomial.X ^ 2) ^ a * (1 + Polynomial.X - Polynomial.X ^ 2) ^ b
    have hmul : P * (1 + Polynomial.X - Polynomial.X ^ 2) = P + P * Polynomial.X - P * Polynomial.X ^ 2 := by
      ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
      show P * Polynomial.X = P * Polynomial.X ^ 1 by simp, Polynomial.coeff_mul_X_pow']
    have h0 := ih n
    have h1 : |if 1 ≤ n then P.coeff (n - 1) else 0| ≤ (2 : ℤ) ^ a * 3 ^ b := by
      split_ifs
      · exact ih (n - 1)
      · rw [abs_zero]; positivity
    have h2 : |if 2 ≤ n then P.coeff (n - 2) else 0| ≤ (2 : ℤ) ^ a * 3 ^ b := by
      split_ifs
      · exact ih (n - 2)
      · rw [abs_zero]; positivity
    have htri1 := abs_sub (P.coeff n + if 1 ≤ n then P.coeff (n - 1) else 0)
      (if 2 ≤ n then P.coeff (n - 2) else 0)
    have htri2 := abs_add_le (P.coeff n) (if 1 ≤ n then P.coeff (n - 1) else 0)
    rw [pow_succ (3 : ℤ) b]
    linarith

private theorem abs_res0_zero_le (a b : ℕ) :
    |res0 (a : ℤ) (b : ℤ) 0| ≤ (2 : ℤ) ^ a * 3 ^ b := by
  change |res0 (a : ℤ) (b : ℤ) ((0 : ℕ) : ℤ)| ≤ _
  rw [res0_nonneg]
  simp only [pow_zero, mul_one, add_zero]
  exact poly_coeff_bound a b (a + b)

private theorem res0_small_1_0 : res0 1 0 (-1) = 1 := res0_of_sum_eq_zero (by omega)
private theorem res0_small_0_1 : res0 0 1 (-1) = 1 := res0_of_sum_eq_zero (by omega)

private theorem res0_val_1_0_0 : res0 1 0 0 = 0 := by
  change res0 ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = 0
  rw [res0_nonneg]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

private theorem res0_val_0_1_0 : res0 0 1 0 = 1 := by
  change res0 ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = 1
  rw [res0_nonneg]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]

private theorem res0_val_2_0_0 : res0 2 0 0 = -2 := by
  change res0 ((2 : ℕ) : ℤ) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = -2
  rw [res0_nonneg]
  have h : (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 2 * (1 + Polynomial.X - Polynomial.X ^ 2) ^ 0 *
      (1 - 4 * Polynomial.X - Polynomial.X ^ 2) ^ 0 =
      1 - 2 * Polynomial.X ^ 2 + Polynomial.X ^ 4 := by ring
  rw [h]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

private theorem res0_val_1_1_0 : res0 1 1 0 = -2 := by
  change res0 ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = -2
  rw [res0_nonneg]
  have h : (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 1 * (1 + Polynomial.X - Polynomial.X ^ 2) ^ 1 *
      (1 - 4 * Polynomial.X - Polynomial.X ^ 2) ^ 0 =
      1 + Polynomial.X - 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4 := by ring
  rw [h]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]

private theorem res0_val_0_2_0 : res0 0 2 0 = -1 := by
  change res0 ((0 : ℕ) : ℤ) ((2 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = -1
  rw [res0_nonneg]
  have h : (1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ 0 * (1 + Polynomial.X - Polynomial.X ^ 2) ^ 2 *
      (1 - 4 * Polynomial.X - Polynomial.X ^ 2) ^ 0 =
      1 + 2 * Polynomial.X - Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by ring
  rw [h]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]

private theorem res0_small_2_0 : res0 2 0 (-1) = 4 := by
  have := res0_rec_a (a := 1) (b := 0) (c := -1) (by omega)
  norm_num [res0_val_1_0_0, res0_small_1_0] at this
  exact this

private theorem res0_small_1_1 : res0 1 1 (-1) = 5 := by
  have := res0_rec_a (a := 0) (b := 1) (c := -1) (by omega)
  norm_num [res0_val_0_1_0, res0_small_0_1] at this
  exact this

private theorem res0_small_0_2 : res0 0 2 (-1) = 6 := by
  have := res0_rec_b (a := 0) (b := 1) (c := -1) (by omega)
  norm_num [res0_val_0_1_0, res0_small_0_1] at this
  exact this

private theorem res0_small_3_0 : res0 3 0 (-1) = 14 := by
  have := res0_rec_a (a := 2) (b := 0) (c := -1) (by omega)
  norm_num [res0_val_2_0_0, res0_small_2_0] at this
  exact this

private theorem res0_small_2_1 : res0 2 1 (-1) = 18 := by
  have := res0_rec_a (a := 1) (b := 1) (c := -1) (by omega)
  norm_num [res0_val_1_1_0, res0_small_1_1] at this
  exact this

private theorem res0_small_1_2 : res0 1 2 (-1) = 23 := by
  have := res0_rec_a (a := 0) (b := 2) (c := -1) (by omega)
  norm_num [res0_val_0_2_0, res0_small_0_2] at this
  exact this

private theorem res0_small_0_3 : res0 0 3 (-1) = 29 := by
  have := res0_rec_b (a := 0) (b := 2) (c := -1) (by omega)
  norm_num [res0_val_0_2_0, res0_small_0_2] at this
  exact this

private theorem res0_neg_one_ge_pow :
    ∀ s : ℕ, 3 ≤ s → ∀ a b : ℕ, a + b = s → (2 : ℤ) ^ a * 3 ^ b ≤ res0 (a : ℤ) (b : ℤ) (-1) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro a b hab
    have : (a = 3 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num [res0_small_3_0]
    · norm_num [res0_small_2_1]
    · norm_num [res0_small_1_2]
    · norm_num [res0_small_0_3]
  | succ s hs ih =>
    intro a b hab
    by_cases ha : 1 ≤ a
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
      have hrec := res0_rec_a (a := (a' : ℤ)) (b := (b : ℤ)) (c := -1) (by omega)
      have h0 : (-1 : ℤ) + 1 = 0 := by norm_num
      rw [h0] at hrec
      have hih := ih a' b (by omega)
      have hbd := (abs_le.mp (abs_res0_zero_le a' b)).1
      have hstep : (2 : ℤ) ^ (a' + 1) * 3 ^ b ≤ res0 ((a' + 1 : ℕ) : ℤ) (b : ℤ) (-1) := by
        rw [Nat.cast_add, Nat.cast_one, hrec, pow_succ]
        nlinarith [show (0 : ℤ) ≤ (2 : ℤ) ^ a' * 3 ^ b by positivity]
      exact hstep
    · have hb : 1 ≤ b := by omega
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
      have hrec := res0_rec_b (a := (a : ℤ)) (b := (b' : ℤ)) (c := -1) (by omega)
      have h0 : (-1 : ℤ) + 1 = 0 := by norm_num
      rw [h0] at hrec
      have hih := ih a b' (by omega)
      have hbd := (abs_le.mp (abs_res0_zero_le a b')).1
      have hstep : (2 : ℤ) ^ a * 3 ^ (b' + 1) ≤ res0 (a : ℤ) ((b' + 1 : ℕ) : ℤ) (-1) := by
        rw [Nat.cast_add, Nat.cast_one, hrec, pow_succ]
        nlinarith [show (0 : ℤ) ≤ (2 : ℤ) ^ a * 3 ^ b' by positivity]
      exact hstep

private theorem res0_pos_neg_one {a b : ℕ} (hab : 1 ≤ a + b) :
    0 < res0 (a : ℤ) (b : ℤ) (-1) := by
  by_cases h3 : 3 ≤ a + b
  · have hge := res0_neg_one_ge_pow (a + b) h3 a b rfl
    have hpos : (0 : ℤ) < (2 : ℤ) ^ a * 3 ^ b := by positivity
    linarith
  · have : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num [res0_small_1_0]
    · norm_num [res0_small_0_1]
    · norm_num [res0_small_2_0]
    · norm_num [res0_small_1_1]
    · norm_num [res0_small_0_2]

private theorem res0_pos_of_neg_c :
    ∀ m : ℕ, 1 ≤ m → ∀ a b : ℕ, m ≤ a + b → 0 < res0 (a : ℤ) (b : ℤ) (-(m : ℤ)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro a b hab
    exact res0_pos_neg_one hab
  | succ m hm ih =>
    suffices ∀ t : ℕ, ∀ a b : ℕ, a + b = m + 1 + t → 0 < res0 (a : ℤ) (b : ℤ) (-((m + 1 : ℕ) : ℤ)) by
      intro a b hab
      exact this (a + b - (m + 1)) a b (by omega)
    intro t
    induction t with
    | zero =>
      intro a b hab
      have h0 : res0 (a : ℤ) (b : ℤ) (-((m + 1 : ℕ) : ℤ)) = 1 :=
        res0_of_sum_eq_zero (by omega)
      omega
    | succ t iht =>
      intro a b hab
      by_cases ha : 1 ≤ a
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
        have hrec := res0_rec_a (a := (a' : ℤ)) (b := (b : ℤ)) (c := -((m + 1 : ℕ) : ℤ)) (by omega)
        have hshift : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
        rw [Nat.cast_add, Nat.cast_one, hrec, hshift]
        have h1 := ih a' b (by omega)
        have h2 := iht a' b (by omega)
        omega
      · have hb : 1 ≤ b := by omega
        obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
        have hrec := res0_rec_b (a := (a : ℤ)) (b := (b' : ℤ)) (c := -((m + 1 : ℕ) : ℤ)) (by omega)
        have hshift : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
        rw [Nat.cast_add, Nat.cast_one, hrec, hshift]
        have h1 := ih a b' (by omega)
        have h2 := iht a b' (by omega)
        omega

private theorem res0_pos_of_neg_a_neg_c :
    ∀ p : ℕ, ∀ q b : ℕ, 1 ≤ q → p + q ≤ b → 0 < res0 (-(p : ℤ)) (b : ℤ) (-(q : ℤ)) := by
  intro p
  induction p with
  | zero =>
    intro q b hq hle
    simpa using res0_pos_of_neg_c q hq 0 b (by omega)
  | succ p ihp =>
    intro q b hq hle
    suffices ∀ t : ℕ, ∀ b : ℕ, b = p + 1 + q + t → 0 < res0 (-((p + 1 : ℕ) : ℤ)) (b : ℤ) (-(q : ℤ)) from
      this (b - (p + 1 + q)) b (by omega)
    intro t
    induction t with
    | zero =>
      intro b hb
      have h0 : res0 (-((p + 1 : ℕ) : ℤ)) (b : ℤ) (-(q : ℤ)) = 1 :=
        res0_of_sum_eq_zero (by omega)
      omega
    | succ t iht =>
      intro b hb
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hrec := res0_rec_ab (a := -((p + 1 : ℕ) : ℤ)) (b := (b' : ℤ)) (c := -(q : ℤ)) (by omega)
      have hshift : -((p + 1 : ℕ) : ℤ) + 1 = -(p : ℤ) := by push_cast; ring
      rw [Nat.cast_add b' 1, Nat.cast_one, hrec, hshift]
      have h1 := ihp q b' hq (by omega)
      have h2 := iht b' (by omega)
      omega

private theorem neg3_contra {a b c : ℤ} (ha : a < 0) (hb : 0 ≤ b) (hc : c < 0)
    (hd : -(a + b + c + 1) < 0) (hprim : hasPrim (integrand a b c)) : False := by
  have hr : res0 a b c = 0 := res0_eq_zero_of_hasPrim (by omega) hprim
  lift b to ℕ using hb
  let p : ℕ := (-a).toNat
  let q : ℕ := (-c).toNat
  have hp_eq : a = -(p : ℤ) := by dsimp only [p]; omega
  have hq_eq : c = -(q : ℤ) := by dsimp only [q]; omega
  have hpos := res0_pos_of_neg_a_neg_c p q b (by dsimp only [q]; omega) (by dsimp only [p, q]; omega)
  rw [← hp_eq, ← hq_eq] at hpos
  omega

private theorem neg2_cd_contra {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c < 0)
    (hd : -(a + b + c + 1) < 0) (hprim : hasPrim (integrand a b c)) : False := by
  have hr : res0 a b c = 0 := res0_eq_zero_of_hasPrim (by omega) hprim
  lift a to ℕ using ha
  lift b to ℕ using hb
  let m : ℕ := (-c).toNat
  have hm_eq : c = -(m : ℤ) := by dsimp only [m]; omega
  have hpos := res0_pos_of_neg_c m (by dsimp only [m]; omega) a b (by dsimp only [m]; omega)
  rw [← hm_eq] at hpos
  omega

/- Section 6: Public hypotheses and final assembly -/

/-- Nonnegative octant polynomial constant-term classification (`a, b, c : ℕ` with `c ≠ 0` or
both `a ≠ 0` and `b ≠ 0`; the `b = c = 0` and `a = c = 0` axes are proved unconditionally):
the `(a + b + c)`-th coefficient of `(1 - X^2)^a * (1 + X - X^2)^b * (1 - 4*X - X^2)^c` in `ℤ[X]`
vanishes only for `(0, 2, 1)` and `(1, 3, 0)`. -/
def H1 : Prop :=
  ∀ a b c : ℕ, (c ≠ 0 ∨ (a ≠ 0 ∧ b ≠ 0)) →
    (((1 - Polynomial.X ^ 2 : Polynomial ℤ) ^ a *
      (1 + Polynomial.X - Polynomial.X ^ 2) ^ b *
      (1 - 4 * Polynomial.X - Polynomial.X ^ 2) ^ c).coeff (a + b + c) = 0) →
    (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 0)

/-- Two-negative orbit `{b ≤ -2, d ≤ -2}` (equivalently `{a ≤ -2, c ≤ -2}` under `V_4`):
for all `a c p q : ℕ` with `2 ≤ p`, `2 ≤ q`, `a + c + 1 = p + q`, the `(q - 1)`-th coefficient of
`(1 - X^2)^a * (1 + X - X^2)^{-p} * (1 - 4*X - X^2)^c` and the `(p - 1)`-th coefficient of
`(1 - X^2)^c * (1 + X - X^2)^{-q} * (1 - 4*X - X^2)^a` in `PowerSeries ℤ` cannot both vanish. -/
def H2 : Prop :=
  ∀ a c p q : ℕ, 2 ≤ p → 2 ≤ q → a + c + 1 = p + q →
    let U₁ : PowerSeries ℤ := 1 - PowerSeries.X ^ 2
    let U₂inv : PowerSeries ℤ := PowerSeries.invOfUnit (1 + PowerSeries.X - PowerSeries.X ^ 2) 1
    let U₃ : PowerSeries ℤ := 1 - 4 * PowerSeries.X - PowerSeries.X ^ 2
    PowerSeries.coeff (q - 1) (U₁ ^ a * U₂inv ^ p * U₃ ^ c) = 0 →
    PowerSeries.coeff (p - 1) (U₁ ^ c * U₂inv ^ q * U₃ ^ a) ≠ 0

/-- Two-negative orbit `{a ≤ -2, d ≤ -2}` (equivalently `{b ≤ -2, c ≤ -2}` under `V_4`):
for all `b c p q : ℕ` with `2 ≤ p`, `2 ≤ q`, `b + c + 1 = p + q`, the `(q - 1)`-th coefficient of
`(1 - X^2)^{-p} * (1 + X - X^2)^b * (1 - 4*X - X^2)^c` and the `(p - 1)`-th coefficient of
`(1 - X^2)^{-q} * (1 + X - X^2)^c * (1 - 4*X - X^2)^b` in `PowerSeries ℤ` cannot both vanish. -/
def H3 : Prop :=
  ∀ b c p q : ℕ, 2 ≤ p → 2 ≤ q → b + c + 1 = p + q →
    let U₁inv : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.X ^ 2) 1
    let U₂ : PowerSeries ℤ := 1 + PowerSeries.X - PowerSeries.X ^ 2
    let U₃ : PowerSeries ℤ := 1 - 4 * PowerSeries.X - PowerSeries.X ^ 2
    PowerSeries.coeff (q - 1) (U₁inv ^ p * U₂ ^ b * U₃ ^ c) = 0 →
    PowerSeries.coeff (p - 1) (U₁inv ^ q * U₂ ^ c * U₃ ^ b) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2410_19186_R1.H2 := by
  intro h1 h2 h3 a b c
  dsimp only
  intro hprim
  have nonneg_case : ∀ {a b c : ℤ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      hasPrim (integrand a b c) → isListed a b c := by
    intro a b c ha hb hc hp
    lift a to ℕ using ha
    lift b to ℕ using hb
    lift c to ℕ using hc
    have hr : res0 (a : ℤ) (b : ℤ) (c : ℤ) = 0 := res0_eq_zero_of_hasPrim (by omega) hp
    by_cases hcond : c ≠ 0 ∨ (a ≠ 0 ∧ b ≠ 0)
    · rw [res0_nonneg] at hr
      rcases h1 a b c hcond hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · left; simp
      · left; simp
    · push Not at hcond
      obtain ⟨rfl, hab⟩ := hcond
      by_cases hb0 : b = 0
      · subst hb0
        obtain ⟨m, rfl⟩ := res0_axis_a hr
        right
        refine ⟨m, Or.inr (Or.inl ?_)⟩
        change (((2 * m + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) = (2 * (m : ℤ) + 1, 0, 0)
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
      · have ha0 : a = 0 := by
          by_contra hane
          exact hb0 (hab hane)
        subst ha0
        exact absurd hr (res0_axis_b_ne_zero b)
  have orbit_bd_contra : ∀ {a b c : ℤ}, 0 ≤ a → b < 0 → 0 ≤ c → -(a + b + c + 1) < 0 →
      hasPrim (integrand a b c) → False := by
    intro a b c ha hb hc hd hp
    let d : ℤ := -(a + b + c + 1)
    have hr1 : res0 a b c = 0 := res0_eq_zero_of_hasPrim (by omega) hp
    have hr2 : res0 c d a = 0 := res0_eq_zero_of_hasPrim (by dsimp only [d]; omega) (hasPrim_sigma2 hp)
    have hd_ne : d ≠ -1 := by
      intro h
      have h0 : a + b + c = 0 := by dsimp only [d] at h; omega
      have := res0_of_sum_eq_zero h0
      omega
    have hb_ne : b ≠ -1 := by
      intro h
      have h0 : c + d + a = 0 := by dsimp only [d]; omega
      have := res0_of_sum_eq_zero h0
      omega
    lift a to ℕ using ha
    lift c to ℕ using hc
    let p : ℕ := (-b).toNat
    let q : ℕ := (-d).toNat
    have hp_eq : b = -(p : ℤ) := by dsimp only [p]; omega
    have hq_eq : d = -(q : ℤ) := by dsimp only [q]; omega
    have hp2 : 2 ≤ p := by dsimp only [p]; omega
    have hq2 : 2 ≤ q := by dsimp only [q]; omega
    have hsum : a + c + 1 = p + q := by dsimp only [p, q, d] at *; omega
    have hkey1 : PowerSeries.coeff (q - 1)
        (psU1 ^ a * PowerSeries.invOfUnit psU2 1 ^ p * psU3 ^ c) = 0 := by
      have hidx : ((a : ℤ) + b + (c : ℤ)).toNat = q - 1 := by dsimp only [q, d]; omega
      unfold res0 psProd at hr1
      rw [hidx, hp_eq, zpow_natCast, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hr1
      simpa [u1_val, u2_inv_val, u3_val] using hr1
    have hkey2 : PowerSeries.coeff (p - 1)
        (psU1 ^ c * PowerSeries.invOfUnit psU2 1 ^ q * psU3 ^ a) = 0 := by
      have hidx : ((c : ℤ) + d + (a : ℤ)).toNat = p - 1 := by dsimp only [p, d]; omega
      unfold res0 psProd at hr2
      rw [hidx, hq_eq, zpow_natCast, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hr2
      simpa [u1_val, u2_inv_val, u3_val] using hr2
    exact h2 a c p q hp2 hq2 hsum hkey1 hkey2
  have orbit_ad_contra : ∀ {a b c : ℤ}, a < 0 → 0 ≤ b → 0 ≤ c → -(a + b + c + 1) < 0 →
      hasPrim (integrand a b c) → False := by
    intro a b c ha hb hc hd hp
    let d : ℤ := -(a + b + c + 1)
    have hr1 : res0 a b c = 0 := res0_eq_zero_of_hasPrim (by omega) hp
    have hr2 : res0 d c b = 0 := res0_eq_zero_of_hasPrim (by dsimp only [d]; omega) (hasPrim_sigma1 hp)
    have hd_ne : d ≠ -1 := by
      intro h
      have h0 : a + b + c = 0 := by dsimp only [d] at h; omega
      have := res0_of_sum_eq_zero h0
      omega
    have ha_ne : a ≠ -1 := by
      intro h
      have h0 : d + c + b = 0 := by dsimp only [d]; omega
      have := res0_of_sum_eq_zero h0
      omega
    lift b to ℕ using hb
    lift c to ℕ using hc
    let p : ℕ := (-a).toNat
    let q : ℕ := (-d).toNat
    have hp_eq : a = -(p : ℤ) := by dsimp only [p]; omega
    have hq_eq : d = -(q : ℤ) := by dsimp only [q]; omega
    have hp2 : 2 ≤ p := by dsimp only [p]; omega
    have hq2 : 2 ≤ q := by dsimp only [q]; omega
    have hsum : b + c + 1 = p + q := by dsimp only [p, q, d] at *; omega
    have hkey1 : PowerSeries.coeff (q - 1)
        (PowerSeries.invOfUnit psU1 1 ^ p * psU2 ^ b * psU3 ^ c) = 0 := by
      have hidx : (a + (b : ℤ) + (c : ℤ)).toNat = q - 1 := by dsimp only [q, d]; omega
      unfold res0 psProd at hr1
      rw [hidx, hp_eq, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hr1
      simpa [u1_inv_val, u2_val, u3_val] using hr1
    have hkey2 : PowerSeries.coeff (p - 1)
        (PowerSeries.invOfUnit psU1 1 ^ q * psU2 ^ c * psU3 ^ b) = 0 := by
      have hidx : (d + (c : ℤ) + (b : ℤ)).toNat = p - 1 := by dsimp only [p, d]; omega
      unfold res0 psProd at hr2
      rw [hidx, hq_eq, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hr2
      simpa [u1_inv_val, u2_val, u3_val] using hr2
    exact h3 b c p q hp2 hq2 hsum hkey1 hkey2
  change hasPrim (integrand a b c) at hprim
  change isListed a b c
  set d : ℤ := -(a + b + c + 1)
  have hp1 : hasPrim (integrand d c b) := hasPrim_sigma1 hprim
  have hp2 : hasPrim (integrand c d a) := hasPrim_sigma2 hprim
  have hp3 : hasPrim (integrand b a d) := hasPrim_sigma3 hprim
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hc : 0 ≤ c <;> by_cases hd : 0 ≤ d
  · omega
  · exact nonneg_case ha hb hc hprim
  · exact isListed_sigma3 (nonneg_case hb ha hd hp3)
  · exact False.elim (neg2_cd_contra (a := a) (b := b) (c := c) ha hb (by omega) (by omega) hprim)
  · exact isListed_sigma2 (nonneg_case hc hd ha hp2)
  · exact False.elim (orbit_bd_contra (a := a) (b := b) (c := c) ha (by omega) hc (by omega) hprim)
  · exact False.elim (orbit_ad_contra (a := b) (b := a) (c := d) (by omega) ha hd (by omega) hp3)
  · exact False.elim (neg3_contra (a := b) (b := a) (c := d) (by omega) ha (by omega) (by omega) hp3)
  · exact isListed_sigma1 (nonneg_case hd hc hb hp1)
  · exact False.elim (orbit_ad_contra (a := a) (b := b) (c := c) (by omega) hb hc (by omega) hprim)
  · exact False.elim (orbit_bd_contra (a := b) (b := a) (c := d) hb (by omega) hd (by omega) hp3)
  · exact False.elim (neg3_contra (a := a) (b := b) (c := c) (by omega) hb (by omega) (by omega) hprim)
  · exact False.elim (neg2_cd_contra (a := d) (b := c) (c := b) hd hc (by omega) (by omega) hp1)
  · exact False.elim (neg3_contra (a := d) (b := c) (c := b) (by omega) hc (by omega) (by omega) hp1)
  · exact False.elim (neg3_contra (a := c) (b := d) (c := a) (by omega) hd (by omega) (by omega) hp2)
  · omega

end OMA.R_arxiv_2410_19186_R1_H2_R2
