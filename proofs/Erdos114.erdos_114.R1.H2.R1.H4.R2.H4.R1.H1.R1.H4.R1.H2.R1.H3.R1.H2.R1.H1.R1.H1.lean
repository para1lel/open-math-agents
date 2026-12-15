import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @para1lel
/-
Let T be the series variable. For every z put F = G - zT. A divided
difference gives F Q = 1 - q(z) T^9. Since every monomial in Q has
degree eight in G,T, the ninth coefficient of (G - T G') Q vanishes.
Consequently the ninth coefficient of T F'/F equals -q(z).
At the eight roots of q' these F satisfy H² ∏ F = 1. Summing proves
the moment identity, then only the expansion of T H'/H remains.
The centering hypothesis is unnecessary for this coefficient identity.
-/

open Polynomial Filter Metric Set
open scoped Topology BigOperators
noncomputable section
namespace NinthMoment

/- Normalized Taylor coefficients and their convolution. Adapted from Jet114 at
https://github.com/lefttosolve2/open-math-agents/blob/0fb2378a7802556daa5e27631ebd99891498866c/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.lean#L30-L120 -/
private theorem iteratedDeriv_id_mul_deriv_zero (n : ℕ)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t * deriv f t) 0 =
      (n : ℂ) * iteratedDeriv n f 0 := by
  by_cases hn : n = 0
  · subst n; simp
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.deriv.contDiffAt]
  rw [Finset.sum_eq_single 1]
  · simp only [iteratedDeriv_fun_id_zero, ite_true, mul_one, Nat.choose_one_right]
    rw [← iteratedDeriv_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  · intro i hi hi1
    simp only [iteratedDeriv_fun_id_zero, if_neg hi1, mul_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

private def jet (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

@[simp] private theorem jet_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (jet f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk n _

@[simp] private theorem jet_coeff_zero (f : ℂ → ℂ) :
    PowerSeries.coeff 0 (jet f) = f 0 := by simp

private theorem jet_congr (f g : ℂ → ℂ) (he : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jet f = jet g := by
  ext n
  simp only [jet_coeff, he.iteratedDeriv_eq n]

@[simp] private theorem jet_const (c : ℂ) :
    jet (fun _ => c) = PowerSeries.C c := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · simp [jet_coeff, iteratedDeriv_const, hn, PowerSeries.coeff_C]

@[simp] private theorem jet_id :
    jet (fun t : ℂ => t) = PowerSeries.X := by
  ext n
  simp only [jet_coeff, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst n; norm_num
  · simp [hn]

private theorem jet_add (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun t => f t + g t) = jet f + jet g := by
  ext n
  simp only [jet_coeff, map_add,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem jet_sub (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun t => f t - g t) = jet f - jet g := by
  ext n
  simp only [jet_coeff, map_sub,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

private theorem jet_mul (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (fun t => f t * g t) = jet f * jet g := by
  ext n
  rw [jet_coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [jet_coeff]
  rw [Nat.cast_choose ℂ (by have := Finset.mem_range.mp hi; omega)]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

private theorem jet_pow (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    jet (fun t => f t ^ k) = jet f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    have hk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    rw [jet_mul (fun t => f t ^ k) f hk hf, ih]

private theorem jet_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    jet (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, jet (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum : AnalyticAt ℂ (fun t => ∑ j ∈ s, f j t) 0 := by
      convert Finset.analyticAt_sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 1
      ext t; simp
    rw [jet_add _ _ (hf i (Finset.mem_insert_self _ _)) hsum]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private abbrev Series := PowerSeries ℂ
private abbrev T : Series := PowerSeries.X
private abbrev constSeries : ℂ →+* Series := PowerSeries.C
private abbrev coeffAt := PowerSeries.coeff (R := ℂ)
private abbrev value : Series →+* ℂ := PowerSeries.constantCoeff

private def euler (F : Series) := T * PowerSeries.derivative ℂ F

private theorem euler_coeff (F : Series) (n : ℕ) : coeffAt n (euler F) = n * coeffAt n F := by
  cases n with
  | zero => simp [euler, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    unfold euler
    rw [← pow_one T, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

private theorem euler_mul (F G : Series) : euler (F * G) = F * euler G + G * euler F := by
  unfold euler
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private theorem euler_pow (F : Series) (n : ℕ) : euler (F^n) = n * F^(n-1) * euler F := by
  unfold euler
  rw [PowerSeries.derivative_pow]
  ring

private theorem euler_monomial (n : ℕ) : euler (T^n) = n * T^n := by
  cases n with
  | zero => simp [euler]
  | succ n => rw [euler_pow, Nat.add_sub_cancel, pow_succ]; simp [euler, mul_assoc]

private def slope (F : Series) := euler F * F⁻¹

private theorem slope_mul (F G : Series) (hf : value F = 1) (hg : value G = 1) :
    slope (F * G) = slope F + slope G := by
  apply mul_right_cancel₀ (show F * G ≠ 0 by intro h; simpa [hf, hg] using congrArg value h)
  have hfg : value (F * G) = 1 := by simp [hf, hg]
  have aux (S : Series) (hs : value S = 1) : slope S * S = euler S := by
    rw [slope, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [hs]), mul_one]
  rw [aux _ hfg, euler_mul, add_mul]
  linear_combination - G * aux F hf - F * aux G hg

private theorem slope_prod {ι : Type*} (s : Finset ι) (F : ι → Series) (hf : ∀ i, value (F i) = 1) :
    slope (∏ i ∈ s, F i) = ∑ i ∈ s, slope (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slope, euler]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, slope_mul _ _ (hf i) (by simp [hf]), ih]


private theorem critical_points (q : ℂ[X]) (hq : q.Monic) (hd : q.natDegree = 9) :
    ∃ ζ : Fin 8 → ℂ, (∀ i, q.derivative.IsRoot (ζ i)) ∧
      q.derivative = C 9 * ∏ i, (X - C (ζ i)) := by
  have hs := IsAlgClosed.splits q.derivative
  have hlen : q.derivative.roots.toList.length = 8 := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, natDegree_derivative, hd]
  obtain ⟨ζ,hζ⟩ : ∃ ζ : Fin 8 → ℂ, List.ofFn ζ = q.derivative.roots.toList := by
    rw [← hlen]
    exact ⟨_, List.ofFn_get _⟩
  refine ⟨ζ, ?_, ?_⟩
  · intro i
    apply (mem_roots (derivative_ne_zero.mpr (by omega : q.natDegree ≠ 0))).mp
    rw [← Multiset.mem_toList, ← hζ, List.mem_ofFn]
    exact ⟨i, rfl⟩
  · have h := hs.eq_prod_roots
    rw [leadingCoeff_derivative, hq.leadingCoeff, hd, one_mul,
      ← Multiset.coe_toList q.derivative.roots, ← hζ, Multiset.map_coe,
      Multiset.prod_coe, List.map_ofFn, List.prod_ofFn] at h
    simpa using h

private def homogenize : Polynomial Series →* Polynomial Series where
  toFun p := p.scaleRoots T
  map_one' := by simp
  map_mul' p q := by
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    simpa [natDegree_mul hp hq] using mul_scaleRoots p q T

private theorem homogenize_linear (z : ℂ) :
    homogenize (X - C (constSeries z)) = X - C (constSeries z * T) := by
  change scaleRoots _ _ = _
  ext i
  rw [coeff_scaleRoots, natDegree_X_sub_C]
  by_cases hi : i = 0
  · subst i; simp
  · simp [coeff_sub, coeff_C, hi, Nat.sub_eq_zero_of_le (by omega : 1 ≤ i)]

private theorem scaled_derivative (q : ℂ[X]) (hd : q.natDegree = 9) (ζ : Fin 8 → ℂ)
    (hf : q.derivative = C 9 * ∏ i, (X - C (ζ i))) (G : Series) :
    ∑ j ∈ Finset.range 9, constSeries (q.derivative.coeff j) * T^(8-j) * G^j =
      9 * ∏ i, (G - constSeries (ζ i) * T) := by
  let P := Polynomial.map constSeries q.derivative
  have hd' : P.natDegree = 8 := by
    unfold P
    rw [natDegree_map_eq_of_injective PowerSeries.C_injective,
      natDegree_derivative, hd]
  calc
    _ = (P.scaleRoots T).eval G := by
      rw [eval_eq_sum_range, natDegree_scaleRoots, hd']
      simp only [coeff_scaleRoots, hd']
      simp only [P, coeff_map]
    _ = _ := by
      change (homogenize P).eval G = _
      unfold P
      rw [hf, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_C,
        map_mul, map_prod, eval_mul, eval_prod]
      have hconst (z : Series) : homogenize (C z) = C z := scaleRoots_C _ _
      rw [hconst, eval_C]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        homogenize_linear, eval_sub, eval_C, eval_X, map_ofNat]


private def term (q : ℂ[X]) (G : Series) (j : ℕ) := constSeries (q.coeff j) * T^(9-j) * G^j

private theorem euler_term (q : ℂ[X]) (G : Series) (j : ℕ) (hj : j < 9) :
    9 * term q G (j+1) - euler (term q G (j+1)) =
      (G - euler G) * (constSeries (q.derivative.coeff j) * T^(8-j) * G^j) := by
  have he (w : ℂ) : euler (constSeries w) = 0 := by simp [euler]
  unfold term
  rw [euler_mul, euler_mul, he, euler_monomial, euler_pow,
    Nat.add_sub_cancel, pow_succ G, coeff_derivative, map_mul, map_add, map_natCast,
    map_one, show 9-(j+1) = 8-j by omega, Nat.cast_sub (by omega : j ≤ 8)]
  push_cast
  ring

private theorem factor_identity (q : ℂ[X]) (hd : q.natDegree = 9) (ζ : Fin 8 → ℂ)
    (hf : q.derivative = C 9 * ∏ i, (X - C (ζ i))) (G H : Series)
    (hs : ∑ j ∈ Finset.range 10, term q G j = 1) (hh : H^2 = G - euler G) :
    H^2 * ∏ i, (G - constSeries (ζ i) * T) = 1 := by
  have hz : 9 * term q G 0 - euler (term q G 0) = 0 := by
    simp only [term, Nat.sub_zero, pow_zero, mul_one, euler_mul, euler_monomial]
    rw [show euler (constSeries (q.coeff 0)) = 0 by simp [euler]]
    push_cast
    ring
  have ht : ∑ j ∈ Finset.range 10, (9 * term q G j - euler (term q G j)) = 9 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    unfold euler
    rw [← Finset.mul_sum, ← map_sum, hs]
    simp
  rw [Finset.sum_range_succ', hz, add_zero] at ht
  apply mul_left_cancel₀ (by intro h; have := congrArg value h; rw [map_ofNat, map_zero] at this; norm_num at this : (9:Series) ≠ 0)
  calc
    _ = (G - euler G) * (9 * ∏ i, (G - constSeries (ζ i) * T)) := by rw [hh]; ring
    _ = _ := by
      rw [← scaled_derivative q hd ζ hf G, Finset.mul_sum, mul_one, ← ht]
      exact Finset.sum_congr rfl fun j hj => (euler_term q G j (Finset.mem_range.mp hj)).symm


/- The cancellation is the vanishing of a derivative's residue. The coefficient of
   order i+1 in (G - T G') G^i vanishes, by differentiating G^(i+1). -/
private theorem cancel_coeff (G : Series) (i : ℕ) : coeffAt (i+1) ((G - euler G) * G^i) = 0 := by
  apply mul_left_cancel₀ (show (i:ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero i)
  have hd := euler_coeff (G^(i+1)) (i+1)
  rw [euler_pow, Nat.add_sub_cancel, pow_succ', mul_right_comm] at hd
  rw [sub_mul, map_sub]
  push_cast at hd
  rw [show coeffAt (i+1) (((i:Series) + 1) * euler G * G^i) = ((i:ℂ)+1) * coeffAt (i+1) (euler G * G^i) by
    rw [mul_assoc, ← map_natCast constSeries, ← map_one constSeries, ← map_add constSeries, PowerSeries.coeff_C_mul]] at hd
  linear_combination -hd

private def quotient (q : ℂ[X]) (G : Series) (z : ℂ) :=
  ∑ j ∈ Finset.range 10, (constSeries (q.coeff j) * T^(9-j)) *
    ∑ i ∈ Finset.range j, G^i * (constSeries z * T)^(j-1-i)

private theorem quotient_coeff (q : ℂ[X]) (G : Series) (z : ℂ) :
    coeffAt 9 ((G - euler G) * quotient q G z) = 0 := by
  rw [quotient, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mul_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hij := Finset.mem_range.mp hi
  have hj9 := Finset.mem_range.mp hj
  have eq : 9-j + (j-1-i) = 9-(i+1) := by omega
  rw [mul_pow]
  have step : (G - euler G) * (constSeries (q.coeff j) * T^(9-j) *
      (G^i * (constSeries z^(j-1-i) * T^(j-1-i)))) =
      constSeries (q.coeff j * z^(j-1-i)) * (T^(9-(i+1)) * ((G - euler G) * G^i)) := by
    rw [map_mul, map_pow, ← eq, pow_add]
    ring
  rw [step, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    if_pos (by omega), show 9 - (9-(i+1)) = i+1 by omega, cancel_coeff, mul_zero]

private theorem quotient_mul (q : ℂ[X]) (hd : q.natDegree = 9) (G : Series) (z : ℂ)
    (hs : ∑ j ∈ Finset.range 10, term q G j = 1) :
    quotient q G z * (G - constSeries z * T) = 1 - constSeries (q.eval z) * T^9 := by
  rw [quotient, Finset.sum_mul, eval_eq_sum_range, hd, map_sum, Finset.sum_mul, ← hs,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj9 : j ≤ 9 := by have := Finset.mem_range.mp hj; omega
  rw [mul_assoc _ (∑ _ ∈ _, _), geom_sum₂_mul, mul_pow, map_mul, map_pow, term]
  have hpow : T^9 = T^(9-j) * T^j := by rw [← pow_add, Nat.sub_add_cancel hj9]
  rw [hpow]
  ring


private theorem slope_coeff (q : ℂ[X]) (hd : q.natDegree = 9) (G : Series) (z : ℂ)
    (hg : value G = 1) (hs : ∑ j ∈ Finset.range 10, term q G j = 1) :
    coeffAt 9 (slope (G - constSeries z * T)) = -q.eval z := by
  let F := G - constSeries z * T
  have hf : value F = 1 := by simp [F,hg]
  have he : euler F = F - (G - euler G) := by
    simp only [F, euler, map_sub, Derivation.leibniz, smul_eq_mul,
      PowerSeries.derivative_X, PowerSeries.derivative_C]
    ring
  have h0 : coeffAt 0 (slope F) = 0 := by
    simp [slope, euler, PowerSeries.coeff_zero_eq_constantCoeff]
  have idQ := quotient_mul q hd G z hs
  have hv : slope F * (1 - constSeries (q.eval z) * T^9) =
      (1 - constSeries (q.eval z) * T^9) - (G - euler G) * quotient q G z := by
    rw [← idQ]
    calc
      _ = euler F * quotient q G z := by
        change slope F * (_ * F) = _
        rw [slope, mul_comm _ F, ← mul_assoc, mul_assoc (euler F),
          PowerSeries.inv_mul_cancel _ (by simp [hf]), mul_one]
      _ = _ := by rw [he]; unfold F; ring
  have hh := congrArg (coeffAt 9) hv
  have hh' (S : Series) : coeffAt 9 (S*T^9) = coeffAt 0 S := PowerSeries.coeff_mul_X_pow S 9 0
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, hh', PowerSeries.coeff_mul_C, h0,
    map_sub, quotient_coeff, map_sub, hh', PowerSeries.coeff_C, PowerSeries.coeff_one] at hh
  simpa using hh

private theorem trace_identity (q : ℂ[X]) (hd : q.natDegree = 9) (ζ : Fin 8 → ℂ)
    (hf : q.derivative = C 9 * ∏ i, (X - C (ζ i))) (G H : Series)
    (hg : value G = 1) (hh : value H = 1) (hs : ∑ j ∈ Finset.range 10, term q G j = 1)
    (hH : H^2 = G - euler G) :
    2 * coeffAt 9 (slope H) = ∑ i, q.eval (ζ i) := by
  have h := congrArg slope (factor_identity q hd ζ hf G H hs hH)
  have hF (i : Fin 8) : value (G - constSeries (ζ i) * T) = 1 := by simp [hg]
  rw [slope_mul _ _ (by simp [hh]) (by simp [hF]), slope_prod _ _ hF,
    pow_two, slope_mul _ _ hh hh, show slope 1 = 0 by simp [slope, euler]] at h
  have h' := congrArg (coeffAt 9) h
  simp only [map_add, map_sum, slope_coeff q hd G _ hg hs, Finset.sum_neg_distrib, map_zero] at h'
  linear_combination h'


/- Solve (slope H) * H = T H' through degree nine. The term of degree
   eight in slope H drops out because the linear coefficient of H vanishes. -/
private theorem expand_ninth (H G : Series) (hh : value H = 1) (hH : H^2 = G - euler G) :
    let h := fun j => coeffAt j H
    coeffAt 9 (slope H) = 9 * (h 9 -
      (h 2*h 7 + h 3*h 6 + h 4*h 5 - h 2^2*h 5 - 2*h 2*h 3*h 4 - h 3^3/3 + h 2^3*h 3)) := by
  have h0 : coeffAt 0 H = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, hh]
  have h1 : coeffAt 1 H = 0 := by
    have h := congrArg (coeffAt 1) hH
    rw [map_sub, euler_coeff, pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    norm_num [Finset.sum_range_succ,h0] at h
    exact h
  have hs : slope H * H = euler H := by
    rw [slope, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [hh]), mul_one]
  let b (j : ℕ) := coeffAt j (slope H)
  let h (j : ℕ) := coeffAt j H
  have eq (n : ℕ) : ∑ i ∈ Finset.range (n+1), b i * h (n-i) = n * h n := by
    have e := congrArg (coeffAt n) hs
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, euler_coeff] at e
    exact e
  change h 0 = 1 at h0
  change h 1 = 0 at h1
  have b0 : b 0 = 0 := by simp [b,slope,euler,PowerSeries.coeff_zero_eq_constantCoeff]
  have b1 : b 1 = 0 := by simpa [Finset.sum_range_succ,h0,h1] using eq 1
  have e2 := eq 2
  have e3 := eq 3
  have e4 := eq 4
  have e5 := eq 5
  have e6 := eq 6
  have e7 := eq 7
  have e9 := eq 9
  norm_num [Finset.sum_range_succ,h0,h1,b0,b1] at e2 e3 e4 e5 e6 e7 e9
  change b 9 = 9 * (h 9 - (h 2*h 7 + h 3*h 6 + h 4*h 5 - h 2^2*h 5 -
     2*h 2*h 3*h 4 - h 3^3/3 + h 2^3*h 3))
  linear_combination e9 - h 2 * e7 - h 3 * e6 + (h 2 ^ 2 - h 4) * e5 +
    (2*h 2*h 3 - h 5) * e4 + (2*h 2*h 4 + h 3^2 - h 2^3 - h 6) * e3 +
    (2*h 2*h 5 + 2*h 3*h 4 - 3*h 2^2*h 3 - h 7) * e2

end NinthMoment
end

open NinthMoment

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro q hq hd _ g H hg0 hga hge hH0 hHa hHe
  obtain ⟨ζ, hζ, hf⟩ := critical_points q hq hd
  refine ⟨ζ, hζ, ?_⟩
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hg := hga 0 h0
  have hH := hHa 0 h0
  have hs : ∑ j ∈ Finset.range 10, term q (jet g) j = 1 := by
    let f : ℕ → ℂ → ℂ := fun j t => q.coeff j * t^(9-j) * g t^j
    have hj (j : ℕ) : AnalyticAt ℂ (f j) 0 :=
      (analyticAt_const.mul (analyticAt_id.pow _)).mul (hg.pow _)
    have he : (fun t => ∑ j ∈ Finset.range 10, f j t) =ᶠ[𝓝 (0:ℂ)] fun _ => 1 :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hge
    have eq := jet_congr _ _ he
    rw [jet_sum _ f (fun j _ => hj j), jet_const, map_one] at eq
    rw [← eq]
    apply Finset.sum_congr rfl
    intro j _
    unfold f term
    have ht : AnalyticAt ℂ (fun t : ℂ => t^(9-j)) 0 := analyticAt_id.pow _
    have hp : AnalyticAt ℂ (fun t : ℂ => g t^j) 0 := hg.pow _
    rw [jet_mul (fun t => q.coeff j * t^(9-j)) _ (analyticAt_const.mul ht) hp,
      jet_mul (fun _ => q.coeff j) _ analyticAt_const ht,
      jet_const, jet_pow (fun t : ℂ => t) analyticAt_id, jet_id, jet_pow g hg]
  have hsq : jet H ^ 2 = jet g - euler (jet g) := by
    have he : (fun t => H t^2) =ᶠ[𝓝 (0:ℂ)] (fun t => g t - t * deriv g t) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hHe
    have eq := jet_congr _ _ he
    rw [jet_pow _ hH, jet_sub _ _ hg
      (show AnalyticAt ℂ (fun t => t * deriv g t) 0 from analyticAt_id.mul hg.deriv)] at eq
    rw [eq]
    congr 1
    ext n
    rw [euler_coeff, jet_coeff, jet_coeff, iteratedDeriv_id_mul_deriv_zero n g hg]
    ring
  have hvG : PowerSeries.constantCoeff (jet g) = 1 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [hg0]
  have hvH : PowerSeries.constantCoeff (jet H) = 1 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [hH0]
  have ht := trace_identity q hd ζ hf (jet g) (jet H) hvG hvH hs hsq
  rw [expand_ninth (jet H) (jet g) hvH hsq] at ht
  simp only [jet_coeff] at ht
  dsimp only
  linear_combination ht / 18

