import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @para1lel
/-
A normalized nonnegative cofactor of 1 + b X² + X⁹ cannot produce a binary
polynomial. Neither the degree bound on Q nor the gap condition is needed.

The idea of branching on the product coefficients and using homogeneous
Bernstein signs comes from @devallibus:
https://github.com/lefttosolve2/open-math-agents/blob/5e20da29b1371604f55bb92c0075a6d45949d0bf/proofs/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H1.lean#L30-L473

Here an orientation switch allows finite certificates even as b tends to
zero. For b below 3/20, reverse both factors, replacing the lag 2 by 7.
For larger b use twelve overlapping intervals in the forward orientation.

On l/d < b < u/d write b = (l + u x) / D where D = d(1+x) and x > 0.
Store D^(n/k) q_n as an integer polynomial in x, where division in the
exponent means floor and k is the shorter lag. At a step the two shifted
terms contribute s after scaling. A positive predecessor excludes a zero
product coefficient. If the product coefficient is one, q_n is represented
by D^(n/k) - s, so strict positivity of s - D^(n/k) excludes that branch.
No assumption is made about the sign of a polynomial with mixed coefficients.
-/

open Polynomial
namespace NonnegativeNine

private def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | z :: zs, x => z + x * ev zs x

private def plus : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y) :: plus xs ys

private def diff : List ℤ → List ℤ → List ℤ
  | [], ys => ys.map (fun y => -y)
  | xs, [] => xs
  | x :: xs, y :: ys => (x-y) :: diff xs ys

private def scale (l u : ℤ) : List ℤ → ℤ → List ℤ
  | [], v => [v]
  | z :: zs, v => (v+l*z) :: scale l u zs (u*z)

private def raise (d : ℤ) : ℕ → List ℤ → List ℤ
  | 0, zs => zs
  | j+1, zs => scale d d (raise d j zs) 0

private def nonneg : List ℤ → Bool
  | [] => true
  | z :: zs => decide (0 ≤ z) && nonneg zs

private def positive : List ℤ → Bool
  | [] => false
  | z :: zs => if z = 0 then positive zs else decide (0 < z) && nonneg zs

private def check (k : ℕ) (l u d : ℤ) : ℕ → ℕ → List (List ℤ) → Bool
  | 0, _, _ => false
  | fuel + 1, n, h =>
    let y := h.getD (k-1) []
    let z := h.getD 8 []
    let s := plus (scale l u y 0) (raise d (n/k - (n-9)/k) z)
    let t := raise d (n/k) [1]
    (positive y || positive z || check k l u d fuel (n+1) ([] :: h)) &&
    (positive (diff s t) || check k l u d fuel (n+1) (diff t s :: h))


private lemma ev_plus (xs ys : List ℤ) (x : ℝ) : ev (plus xs ys) x = ev xs x + ev ys x := by
  induction xs generalizing ys with
  | nil => simp [plus,ev]
  | cons a xs ih =>
    cases ys with
    | nil => simp [ev,plus]
    | cons b ys => simp only [ev,plus,Int.cast_add,ih]; ring

private lemma ev_diff (xs ys : List ℤ) (x : ℝ) : ev (diff xs ys) x = ev xs x - ev ys x := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [ev,diff]
    | cons b ys ih => simp [ev,diff] at ih ⊢; rw [ih]; ring
  | cons a xs ih =>
    cases ys with
    | nil => simp [ev,diff]
    | cons b ys => simp only [ev,diff,Int.cast_sub,ih]; ring

private lemma ev_scale (l u : ℤ) (xs : List ℤ) (t : ℤ) (x : ℝ) :
    ev (scale l u xs t) x = t + (l+u*x) * ev xs x := by
  induction xs generalizing t with
  | nil => simp [scale,ev]
  | cons a xs ih => simp only [scale,ev,Int.cast_mul,Int.cast_add,ih]; ring

private lemma ev_raise (d : ℤ) (j : ℕ) (xs : List ℤ) (x : ℝ) :
    ev (raise d j xs) x = (d + d*x)^j * ev xs x := by
  induction j with
  | zero => simp [raise]
  | succ j ih => rw [raise, ev_scale, ih, pow_succ]; push_cast; ring

private lemma ev_nonneg (xs : List ℤ) (x : ℝ) (hx : 0 < x) (h : nonneg xs = true) :
    0 ≤ ev xs x := by
  induction xs with
  | nil => simp [ev]
  | cons c xs ih =>
    simp only [nonneg,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1 : (0:ℝ) ≤ c) (mul_nonneg hx.le (ih h.2))

private lemma ev_pos (xs : List ℤ) (x : ℝ) (hx : 0 < x) (h : positive xs = true) :
    0 < ev xs x := by
  induction xs with
  | nil => simp [positive] at h
  | cons c xs ih =>
    rw [ev]
    by_cases hc : c = 0
    · subst c
      simp [positive] at h
      simpa using mul_pos hx (ih h)
    · simp [positive,hc] at h
      exact add_pos_of_pos_of_nonneg (by exact_mod_cast h.1) (mul_nonneg hx.le (ev_nonneg xs x hx h.2))

private def prev (q : ℕ → ℝ) (n i : ℕ) := if i ≤ n then q (n-i) else 0

private def Law (k : ℕ) (b : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ n, q n + b * prev q n k + prev q n 9 = 0 ∨ q n + b * prev q n k + prev q n 9 = 1


private def Represents (k : ℕ) (x D : ℝ) (q : ℕ → ℝ) (n : ℕ) (h : List (List ℤ)) :=
  ∀ j, ev (h.getD j []) x = D^((n-(j+1))/k) * prev q n (j+1)

private lemma next_rep {k n : ℕ} {x D : ℝ} {q : ℕ → ℝ} {h : List (List ℤ)}
    (rep : Represents k x D q n h) (zs : List ℤ) (hz : ev zs x = D^(n/k) * q n) :
    Represents k x D q (n+1) (zs :: h) := by
  intro j
  cases j with
  | zero => simpa [List.getD,prev] using hz
  | succ j => simpa [List.getD,prev] using rep j

private lemma nonneg_prev {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) (n j : ℕ) : 0 ≤ prev q n j := by
  simp only [prev]; split; exact hq _; exact le_rfl

private lemma check_sound {k : ℕ} {l u d : ℤ} {x b : ℝ} {q : ℕ → ℝ}
    (hk : 0 < k) (hb : 0 < b) (hq : ∀ i, 0 ≤ q i) (hr : Law k b q)
    (hx : 0 < x) (hd : 0 < (d:ℝ) + d*x) (he : l + u*x = ((d:ℝ) + d*x) * b)
    (fuel n : ℕ) (h : List (List ℤ))
    (rep : Represents k x (d+d*x) q n h) (ok : check k l u d fuel n h = true) : False := by
  induction fuel generalizing n h with
  | zero => simp [check] at ok
  | succ fuel ih =>
    let D : ℝ := d + d*x
    let y := h.getD (k-1) []
    let z := h.getD 8 []
    let s := plus (scale l u y 0) (raise d (n/k - (n-9)/k) z)
    let t := raise d (n/k) [1]
    have hy : ev y x = D^((n-k)/k) * prev q n k := by
      have h1 := rep (k-1)
      rw [Nat.sub_add_cancel hk] at h1
      exact h1
    have hz : ev z x = D^((n-9)/k) * prev q n 9 := rep 8
    have ht : ev t x = D^(n/k) := by simp [t,ev_raise,ev,D]
    have hmul : D * ev y x = D^(n/k) * prev q n k := by
      rw [hy]
      by_cases h : k ≤ n
      · have e : (n-k)/k + 1 = n/k := by
          have hh := Nat.add_div_right (n-k) hk
          rw [Nat.sub_add_cancel h] at hh
          exact hh.symm
        rw [← mul_assoc, ← pow_succ', e]
      · simp [prev,h]
    have hs : ev s x = D^(n/k) * (b * prev q n k + prev q n 9) := by
      have h9 : (n-9)/k ≤ n/k := Nat.div_le_div_right (by omega)
      rw [ev_plus, ev_scale, ev_raise, Int.cast_zero, zero_add, he, hz]
      change D*b*ev y x + D^(n/k-(n-9)/k) * (D^((n-9)/k) * prev q n 9) = _
      rw [← mul_assoc _ (D^((n-9)/k)), ← pow_add, Nat.sub_add_cancel h9]
      linear_combination b * hmul
    rw [check, Bool.and_eq_true] at ok
    have hp : 0 < D^(n/k) := pow_pos hd _
    rcases hr n with hrel | hrel
    · have hn := nonneg_prev hq n k
      have h9 := nonneg_prev hq n 9
      have hn' := mul_nonneg hb.le hn
      have hyz : prev q n k = 0 := (mul_eq_zero.mp (by linarith [hq n] : b * prev q n k = 0)).resolve_left hb.ne'
      have hzz : prev q n 9 = 0 := by linarith [hq n]
      have hqn : q n = 0 := by linarith [hq n]
      have ok0 := ok.1
      simp only [Bool.or_eq_true] at ok0
      rcases ok0 with (h1 | h1) | h1
      · have hpos := ev_pos y x hx h1
        simp [hy,hyz] at hpos
      · have hpos := ev_pos z x hx h1
        simp [hz,hzz] at hpos
      · exact ih _ _ (next_rep rep [] (by simp [ev,hqn])) h1
    · have ok1 := ok.2
      rw [Bool.or_eq_true] at ok1
      rcases ok1 with h1 | h1
      · have hpos := ev_pos (diff s t) x hx h1
        rw [ev_diff,hs,ht] at hpos
        have hle : b * prev q n k + prev q n 9 ≤ 1 := by linarith [hq n]
        linarith [mul_le_mul_of_nonneg_left hle hp.le]
      · refine ih _ _ (next_rep rep (diff t s) ?_) h1
        rw [ev_diff, ht, hs]
        change _ = D^(n/k) * q n
        linear_combination -D^(n/k) * hrel


private lemma interval {k fuel : ℕ} {l u d : ℤ} {b : ℝ} {q : ℕ → ℝ}
    (hk : 0 < k) (hd : 0 < d) (hb : 0 < b) (hq : ∀ i, 0 ≤ q i) (h0 : q 0 = 1)
    (hr : Law k b q) (ok : check k l u d fuel 1 [[1]] = true)
    (hl : l < d * b) (hu : d * b < u) : False := by
  let x := ((d:ℝ)*b - l)/(u - (d:ℝ)*b)
  have hx : 0 < x := div_pos (sub_pos.mpr hl) (sub_pos.mpr hu)
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : l + u*x = ((d:ℝ)+d*x)*b := by
    have h := div_mul_cancel₀ ((d:ℝ)*b - l) (sub_pos.mpr hu).ne'
    change x * (u - (d:ℝ)*b) = _ at h
    linear_combination h
  refine check_sound hk hb hq hr hx (by positivity) he fuel 1 [[1]] ?_ ok
  intro j
  cases j with
  | zero => simp [List.getD, prev, ev, h0]
  | succ j => simp [List.getD, prev, ev]


private lemma law_of_trinom (k : ℕ) {b : ℝ} {Q : ℝ[X]}
    (h : ∀ n, ((1 + C b * X ^ k + X ^ 9)*Q).coeff n = 0 ∨
      ((1 + C b * X ^ k + X ^ 9)*Q).coeff n = 1) : Law k b Q.coeff := by
  intro n
  simpa only [prev,add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul'] using h n

private lemma reversed_trinom (b : ℝ) :
    (1 + C b * X ^ 2 + X ^ 9).reverse = 1 + C b * X ^ 7 + X ^ 9 := by
  have hlow : (1 + C b * X ^ 2).natDegree < 9 := by compute_degree!
  have hd : (1 + C b * X ^ 2 + X ^ 9).natDegree = 9 := by
    rw [natDegree_add_eq_right_of_natDegree_lt (by simpa using hlow), natDegree_X_pow]
  ext n
  rw [coeff_reverse, hd]
  change (1 + C b * X ^ 2 + X ^ 9).coeff (if n ≤ 9 then 9 - n else n) = _
  by_cases hn : n ≤ 9
  · interval_cases n <;> norm_num [coeff_add,coeff_X_pow,coeff_C_mul,coeff_one]
  · have h9 : 9 < n := by omega
    simp [hn,coeff_add,coeff_X_pow,coeff_C_mul,coeff_one, show n ≠ 0 by omega,
       show n ≠ 7 by omega,show n ≠ 9 by omega,show n ≠ 2 by omega]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_7_0_3_20 : check 7 0 3 20 179 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_7_8_48 : check 2 7 8 48 205 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_10_11_64 : check 2 10 11 64 187 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_9_10_54 : check 2 9 10 54 169 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_10_11_55 : check 2 10 11 55 176 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_9_10_46 : check 2 9 10 46 158 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_10_11_47 : check 2 10 11 47 122 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_7_8_30 : check 2 7 8 30 104 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_3_4_12 : check 2 3 4 12 86 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_3_4_10 : check 2 3 4 10 68 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_3_4_8 : check 2 3 4 8 50 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_2_3_5 : check 2 2 3 5 32 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_2_1_2_2 : check 2 1 2 2 14 1 [[1]] = true := by decide +kernel

end NonnegativeNine

open NonnegativeNine

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro b hb hb' Q hQ hq h0 _ hprod _
  have hr := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hprod
  have hfor := law_of_trinom 2 hr
  have hrev : Law 7 b Q.reverse.coeff := by
    apply law_of_trinom
    rw [← reversed_trinom, ← reverse_mul_of_domain]
    intro n
    rw [coeff_reverse]
    exact hr _
  have hqr : ∀ j, 0 ≤ Q.reverse.coeff j := fun j => by rw [coeff_reverse]; exact hq _
  have h0r : Q.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse, hQ.leadingCoeff]
  have h1 : (3:ℝ) ≤ 20 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hqr h0r hrev checked_7_0_3_20
      (by norm_num; linarith only [hb]) (by exact_mod_cast hu)
  have h2 : (8:ℝ) ≤ 48 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_7_8_48
      (by norm_num; linarith only [h1]) (by exact_mod_cast hu)
  have h3 : (11:ℝ) ≤ 64 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_10_11_64
      (by norm_num; linarith only [h2]) (by exact_mod_cast hu)
  have h4 : (10:ℝ) ≤ 54 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_9_10_54
      (by norm_num; linarith only [h3]) (by exact_mod_cast hu)
  have h5 : (11:ℝ) ≤ 55 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_10_11_55
      (by norm_num; linarith only [h4]) (by exact_mod_cast hu)
  have h6 : (10:ℝ) ≤ 46 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_9_10_46
      (by norm_num; linarith only [h5]) (by exact_mod_cast hu)
  have h7 : (11:ℝ) ≤ 47 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_10_11_47
      (by norm_num; linarith only [h6]) (by exact_mod_cast hu)
  have h8 : (8:ℝ) ≤ 30 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_7_8_30
      (by norm_num; linarith only [h7]) (by exact_mod_cast hu)
  have h9 : (4:ℝ) ≤ 12 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_3_4_12
      (by norm_num; linarith only [h8]) (by exact_mod_cast hu)
  have h10 : (4:ℝ) ≤ 10 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_3_4_10
      (by norm_num; linarith only [h9]) (by exact_mod_cast hu)
  have h11 : (4:ℝ) ≤ 8 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_3_4_8
      (by norm_num; linarith only [h10]) (by exact_mod_cast hu)
  have h12 : (3:ℝ) ≤ 5 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_2_3_5
      (by norm_num; linarith only [h11]) (by exact_mod_cast hu)
  have h13 : (2:ℝ) ≤ 2 * b := by
    by_contra! hu
    exact interval (by decide) (by decide) hb hq h0 hfor checked_2_1_2_2
      (by norm_num; linarith only [h12]) (by exact_mod_cast hu)
  linarith only [h13,hb']

