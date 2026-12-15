import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @para1lel
/-!
# Binary coefficients for the interior of a normalized degree-nine factor

Saturation at degree nine pairs each nonzero coefficient with a zero of
the other factor. If the cubic coefficient is fractional, degrees through
six alone give a contradiction. For a fractional quartic, the only possible
additional unit terms have degrees 2, 3, 6 and 7. Their sixteen supports
are ruled out by finite sign certificates, using either orientation.

The homogeneous sign method follows the degree-eight proof by @devallibus:
https://github.com/lefttosolve2/open-math-agents/blob/5e20da29b1371604f55bb92c0075a6d45949d0bf/proofs/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H1.lean#L30-L473
Here it allows any list of positive shifts carrying unit coefficients.
The convolution identities are from @adammcarter's merged reduction:
https://github.com/lefttosolve2/open-math-agents/blob/718f646b877514e260b55f139c8bf2132c732dfd/reductions/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.lean#L2520-L2579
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

-- A shift by j+1 accesses history entry j. Raise its denominator to the
-- common power floor(n/k) before combining the preceding coefficients.
private def shifted (k n : ℕ) (d : ℤ) (h : List (List ℤ)) : List ℕ → List ℤ
  | [] => []
  | j :: is => plus (raise d (n/k - (n-(j+1))/k) (h.getD j [])) (shifted k n d h is)

private def somePos (h : List (List ℤ)) : List ℕ → Bool
  | [] => false
  | j :: is => positive (h.getD j []) || somePos h is

-- Reject the zero digit if a summand is positive. Reject the one digit
-- if the existing sum exceeds one. Recurse on every remaining digit.
private def check (ks : List ℕ) (k : ℕ) (l u d : ℤ) : ℕ → ℕ → List (List ℤ) → Bool
  | 0, _, _ => false
  | fuel + 1, n, h =>
    let y := h.getD (k-1) []
    let s := plus (scale l u y 0) (shifted k n d h ks)
    let t := raise d (n/k) [1]
    (positive y || somePos h ks || check ks k l u d fuel (n+1) ([] :: h)) &&
    (positive (diff s t) || check ks k l u d fuel (n+1) (diff t s :: h))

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

private def offs (q : ℕ → ℝ) (n : ℕ) : List ℕ → ℝ
  | [] => 0
  | j :: is => prev q n (j+1) + offs q n is

private def Law (ks : List ℕ) (k : ℕ) (b : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ n, q n + (b * prev q n k + offs q n ks) = 0 ∨ q n + (b * prev q n k + offs q n ks) = 1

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

private lemma ev_shifted {k n : ℕ} {x : ℝ} {d : ℤ} {q : ℕ → ℝ} {h : List (List ℤ)}
    (rep : Represents k x (d+d*x) q n h) (ks : List ℕ) :
    ev (shifted k n d h ks) x = (d + d*x)^(n/k) * offs q n ks := by
  induction ks with
  | nil => simp [shifted,ev,offs]
  | cons j js ih =>
    have hle : (n-(j+1))/k ≤ n/k := Nat.div_le_div_right (by omega)
    rw [shifted, offs, ev_plus, ev_raise, rep, ih, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hle, mul_add]

private lemma offs_nn {q : ℕ → ℝ} (hq : ∀ i, 0 ≤ q i) (n : ℕ) (ks : List ℕ) :
    0 ≤ offs q n ks := by
  induction ks with
  | nil => exact le_rfl
  | cons j js ih => exact add_nonneg (nonneg_prev hq n _) ih

private lemma offs_pos {k n : ℕ} {x D : ℝ} {q : ℕ → ℝ} {h : List (List ℤ)}
    (rep : Represents k x D q n h) (hq : ∀ i, 0 ≤ q i) (hx : 0 < x) (hd : 0 < D)
    (ks : List ℕ) (some : somePos h ks = true) : 0 < offs q n ks := by
  induction ks with
  | nil => simp [somePos] at some
  | cons j js ih =>
    rw [somePos, Bool.or_eq_true] at some
    rcases some with ht | ht
    · have p := ev_pos _ _ hx ht
      rw [rep] at p
      exact add_pos_of_pos_of_nonneg (pos_of_mul_pos_right p (pow_pos hd _).le) (offs_nn hq _ _)
    · exact add_pos_of_nonneg_of_pos (nonneg_prev hq _ _) (ih ht)

private lemma check_sound {ks : List ℕ} {k : ℕ} {l u d : ℤ} {x b : ℝ} {q : ℕ → ℝ}
    (hk : 0 < k) (hb : 0 < b) (hq : ∀ i, 0 ≤ q i) (hr : Law ks k b q)
    (hx : 0 < x) (hd : 0 < (d:ℝ) + d*x) (he : l + u*x = ((d:ℝ) + d*x) * b)
    (fuel n : ℕ) (h : List (List ℤ))
    (rep : Represents k x (d+d*x) q n h) (ok : check ks k l u d fuel n h = true) : False := by
  induction fuel generalizing n h with
  | zero => simp [check] at ok
  | succ fuel ih =>
    let D : ℝ := d + d*x
    let y := h.getD (k-1) []
    let s := plus (scale l u y 0) (shifted k n d h ks)
    let t := raise d (n/k) [1]
    have hy : ev y x = D^((n-k)/k) * prev q n k := by
      have h1 := rep (k-1)
      rw [Nat.sub_add_cancel hk] at h1
      exact h1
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
    have hs : ev s x = D^(n/k) * (b * prev q n k + offs q n ks) := by
      rw [ev_plus, ev_scale, Int.cast_zero, zero_add, he, ev_shifted rep]
      change D*b*ev y x + D^(n/k) * offs q n ks = _
      linear_combination b * hmul
    rw [check, Bool.and_eq_true] at ok
    have hp : 0 < D^(n/k) := pow_pos hd _
    rcases hr n with hrel | hrel
    · have hn := nonneg_prev hq n k
      have h9 := offs_nn hq n ks
      have hn' := mul_nonneg hb.le hn
      have hyz : prev q n k = 0 := (mul_eq_zero.mp (by linarith [hq n] : b * prev q n k = 0)).resolve_left hb.ne'
      have hzz : offs q n ks = 0 := by linarith [hq n]
      have hqn : q n = 0 := by linarith [hq n]
      have ok0 := ok.1
      simp only [Bool.or_eq_true] at ok0
      rcases ok0 with (h1 | h1) | h1
      · have hpos := ev_pos y x hx h1
        simp [hy,hyz] at hpos
      · exact (offs_pos rep hq hx hd ks h1).ne' hzz
      · exact ih _ _ (next_rep rep [] (by simp [ev,hqn])) h1
    · have ok1 := ok.2
      rw [Bool.or_eq_true] at ok1
      rcases ok1 with h1 | h1
      · have hpos := ev_pos (diff s t) x hx h1
        rw [ev_diff,hs,ht] at hpos
        have hle : b * prev q n k + offs q n ks ≤ 1 := by linarith [hq n]
        linarith [mul_le_mul_of_nonneg_left hle hp.le]
      · refine ih _ _ (next_rep rep (diff t s) ?_) h1
        rw [ev_diff, ht, hs]
        change _ = D^(n/k) * q n
        linear_combination -D^(n/k) * hrel


-- For l/d < b < u/d, put b = (l + ux)/(d + dx) with x positive.
private lemma interval {ks : List ℕ} {k fuel : ℕ} {l u d : ℤ} {b : ℝ} {q : ℕ → ℝ}
    (hk : 0 < k) (hd : 0 < d) (hb : 0 < b) (hq : ∀ i, 0 ≤ q i) (h0 : q 0 = 1)
    (hr : Law ks k b q) (ok : check ks k l u d fuel 1 [[1]] = true)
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

private def bit (a : Bool) : ℝ := if a then 1 else 0

private def addBit (a : Bool) (j : ℕ) (is : List ℕ) := if a then j :: is else is

private lemma ev_bit (q : ℕ → ℝ) (n : ℕ) (a : Bool) (j : ℕ) (is : List ℕ) :
    offs q n (addBit a j is) = bit a * prev q n (j+1) + offs q n is := by
  cases a <;> simp [addBit, bit, offs]

private def slots (a c d e : Bool) (i j r s : ℕ) :=
  8 :: addBit a i (addBit c j (addBit d r (addBit e s [])))

private lemma slots_law {Q : ℝ[X]} {b : ℝ} {a c d e : Bool} {i j r s k : ℕ}
    (h : ∀ n, ((1 + C b * X ^ k + X ^ 9 + C (bit a) * X ^ (i+1) + C (bit c) * X ^ (j+1) +
        C (bit d) * X ^ (r+1) + C (bit e) * X ^ (s+1)) * Q).coeff n = 0 ∨
      ((1 + C b * X ^ k + X ^ 9 + C (bit a) * X ^ (i+1) + C (bit c) * X ^ (j+1) +
        C (bit d) * X ^ (r+1) + C (bit e) * X ^ (s+1)) * Q).coeff n = 1) :
    Law (slots a c d e i j r s) k b Q.coeff := by
  intro n
  simpa only [slots, offs, ev_bit, prev, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul,
    coeff_X_pow_mul', add_zero, add_assoc] using h n


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_0_5_0_10_41 : check [8] 5 0 10 41 141 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_0_4_5_6_21 : check [8] 4 5 6 21 144 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_0_4_7_8_25 : check [8] 4 7 8 25 126 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_0_4_6_7_19 : check [8] 4 6 7 19 104 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_0_4_3_4_9 : check [8] 4 3 4 9 90 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_0_4_6_7_14 : check [8] 4 6 7 14 54 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_0_4_7_8_15 : check [8] 4 7 8 15 80 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_0_4_1_2_2 : check [8] 4 1 2 2 18 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_1_5_0_1_1 : check [8,6] 5 0 1 1 20 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_2_4_0_1_1 : check [8,2] 4 0 1 1 18 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_3_4_0_1_1 : check [8,1,2] 4 0 1 1 10 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_5_0_1_2 : check [8,2] 5 0 1 2 15 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_4_5_1_3_3 : check [8,2] 5 1 3 3 20 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_5_4_0_1_1 : check [8,1,5] 4 0 1 1 7 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_6_5_0_2_5 : check [8,5,2] 5 0 2 5 33 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_6_4_1_3_3 : check [8,2,5] 4 1 3 3 19 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_7_4_0_1_1 : check [8,1,2,5] 4 0 1 1 7 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_8_5_0_1_1 : check [8,1] 5 0 1 1 10 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_9_5_0_1_1 : check [8,6,1] 5 0 1 1 8 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_10_5_0_1_1 : check [8,5,1] 5 0 1 1 10 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_11_5_0_1_1 : check [8,6,5,1] 5 0 1 1 8 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_12_5_0_1_1 : check [8,2,1] 5 0 1 1 10 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_13_5_0_1_1 : check [8,6,2,1] 5 0 1 1 8 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_14_5_0_1_1 : check [8,5,2,1] 5 0 1 1 10 1 [[1]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cert_15_5_0_1_1 : check [8,6,5,2,1] 5 0 1 1 8 1 [[1]] = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private lemma no_mask {q r : ℕ → ℝ} {b : ℝ} {a c d e : Bool}
    (hb : 0 < b) (hb1 : b < 1) (hq : ∀ i, 0 ≤ q i) (hq0 : q 0 = 1)
    (hr : ∀ i, 0 ≤ r i) (hr0 : r 0 = 1)
    (hf : Law (slots a c d e 1 2 5 6) 4 b q) (hg : Law (slots a c d e 6 5 2 1) 5 b r) : False := by
  cases e <;> cases d <;> cases c <;> cases a
  · have h1 : (10 : ℝ) ≤ 41 * b := by
      by_contra! h
      exact interval (by decide) (by decide) hb hr hr0 hg cert_0_5_0_10_41
        (by norm_num; linarith only [hb]) (by exact_mod_cast h)
    have h2 : (6 : ℝ) ≤ 21 * b := by
      by_contra! h
      exact interval (by decide) (by decide) hb hq hq0 hf cert_0_4_5_6_21
        (by norm_num; linarith only [h1]) (by exact_mod_cast h)
    have h3 : (8 : ℝ) ≤ 25 * b := by
      by_contra! h
      exact interval (by decide) (by decide) hb hq hq0 hf cert_0_4_7_8_25
        (by norm_num; linarith only [h2]) (by exact_mod_cast h)
    have h4 : (7 : ℝ) ≤ 19 * b := by
      by_contra! h
      exact interval (by decide) (by decide) hb hq hq0 hf cert_0_4_6_7_19
        (by norm_num; linarith only [h3]) (by exact_mod_cast h)
    have h5 : (4 : ℝ) ≤ 9 * b := by
      by_contra! h
      exact interval (by decide) (by decide) hb hq hq0 hf cert_0_4_3_4_9
        (by norm_num; linarith only [h4]) (by exact_mod_cast h)
    have h6 : (7 : ℝ) ≤ 14 * b := by
      by_contra! h
      exact interval (by decide) (by decide) hb hq hq0 hf cert_0_4_6_7_14
        (by norm_num; linarith only [h5]) (by exact_mod_cast h)
    have h7 : (8 : ℝ) ≤ 15 * b := by
      by_contra! h
      exact interval (by decide) (by decide) hb hq hq0 hf cert_0_4_7_8_15
        (by norm_num; linarith only [h6]) (by exact_mod_cast h)
    exact interval (by decide) (by decide) hb hq hq0 hf cert_0_4_1_2_2
      (by norm_num; linarith only [h7]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hr hr0 hg cert_1_5_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hq hq0 hf cert_2_4_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hq hq0 hf cert_3_4_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · have h1 : (1 : ℝ) ≤ 2 * b := by
      by_contra! h
      exact interval (by decide) (by decide) hb hr hr0 hg cert_4_5_0_1_2
        (by norm_num; linarith only [hb]) (by exact_mod_cast h)
    exact interval (by decide) (by decide) hb hr hr0 hg cert_4_5_1_3_3
      (by norm_num; linarith only [h1]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hq hq0 hf cert_5_4_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · have h1 : (2 : ℝ) ≤ 5 * b := by
      by_contra! h
      exact interval (by decide) (by decide) hb hr hr0 hg cert_6_5_0_2_5
        (by norm_num; linarith only [hb]) (by exact_mod_cast h)
    exact interval (by decide) (by decide) hb hq hq0 hf cert_6_4_1_3_3
      (by norm_num; linarith only [h1]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hq hq0 hf cert_7_4_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hr hr0 hg cert_8_5_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hr hr0 hg cert_9_5_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hr hr0 hg cert_10_5_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hr hr0 hg cert_11_5_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hr hr0 hg cert_12_5_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hr hr0 hg cert_13_5_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hr hr0 hg cert_14_5_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])
  · exact interval (by decide) (by decide) hb hr hr0 hg cert_15_5_0_1_1
      (by norm_num; linarith only [hb]) (by norm_num; linarith only [hb1])

open OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

private lemma cubic_side {r s b u d f t v : ℝ}
    (hr : r = 0 ∨ r = 1) (hs : s = 0 ∨ s = 1)
    (hb : 0 < b) (hu : 0 < u) (hbu : b + u = 1)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (h4 : d + t + r * u = 0 ∨ d + t + r * u = 1)
    (h5 : f + v + r * t + s * u = 0 ∨ f + v + r * t + s * u = 1)
    (h6 : b * u + r * v + s * t = 1) (hdv : d * v = 0) (hft : f * t = 0) : False := by
  have hlt : b * u < u := mul_lt_of_lt_one_left hu (by linarith)
  have hlt' : b * u < b := mul_lt_of_lt_one_right hb (by linarith)
  rcases hr with h | h <;> rw [h] at h4 h5 h6 <;> rcases hs with j | j <;> rw [j] at h5 h6
  · linarith
  · have htp : 0 < t := by linarith
    have fp := (mul_eq_zero.mp hft).resolve_right htp.ne'
    have hdp : 0 < d := by rcases h4 with h4 | h4 <;> linarith [mul_pos hb hu]
    have vp := (mul_eq_zero.mp hdv).resolve_left hdp.ne'
    rcases h5 with h5 | h5 <;> linarith
  · have hvp : 0 < v := by linarith
    have dp := (mul_eq_zero.mp hdv).resolve_right hvp.ne'
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> linarith
  · rcases h5 with h5 | h5 <;> linarith

private lemma binary_pair {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : 0 ≤ b)
    (h : b + a = 0 ∨ b + a = 1) : (b = 0 ∨ b = 1) ∧ a * b = 0 := by
  rcases ha with ha | ha
  · simp_all
  · have hz : b = 0 := by rcases h with h | h <;> linarith
    exact ⟨Or.inl hz, by rw [hz, mul_zero]⟩

private lemma binary_prod {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 0 ∨ a * b = 1 := by
  rcases ha with h | h <;> simp [h, hb]

private lemma isolate {x a b : ℝ} (hx : 0 < x) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : x + a + b = 0 ∨ x + a + b = 1) : a = 0 ∧ b = 0 ∧ x = 1 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases h with h | h <;>
    first | (exfalso; linarith) | exact ⟨ha, hb, by linarith⟩

private lemma cubic {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1)
    (hq0 : Q.coeff 0 = 1) (hd : P.natDegree = 9)
    (hr : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (p1 : P.coeff 1 = 0 ∨ P.coeff 1 = 1) (p2 : P.coeff 2 = 0 ∨ P.coeff 2 = 1) :
    P.coeff 3 = 0 ∨ P.coeff 3 = 1 := by
  by_contra! h
  have hb := lt_of_le_of_ne (hp 3) (Ne.symm h.1)
  have hb1 := lt_of_le_of_ne (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hr 3) h.2
  obtain ⟨e1, e2, e3, e4, e5, e6, -, -, e9, _⟩ := nine_eqs hP hp0 hq0 hd hr
  obtain ⟨q1, z11⟩ := binary_pair p1 (hq 1) e1
  rw [z11, add_zero] at e2
  obtain ⟨q2, z22⟩ := binary_pair p2 (hq 2) e2
  have e3' : Q.coeff 3 + P.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 = 0 ∨
      Q.coeff 3 + P.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 = 1 := by
    simpa only [add_assoc, add_left_comm, add_comm] using e3
  obtain ⟨z12,z21,hbu⟩ := isolate (add_pos_of_nonneg_of_pos (hq 3) hb)
    (binary_prod p1 q2) (binary_prod p2 q1) e3'
  have hu : 0 < Q.coeff 3 := by linarith only [hbu,hb1]
  have h9 : P.coeff 3 * Q.coeff 6 + P.coeff 4 * Q.coeff 5 + P.coeff 5 * Q.coeff 4 +
      P.coeff 6 * Q.coeff 3 ≤ 0 := by
    rcases e9 with h | h <;> linarith only [h, hq 9, mul_nonneg (hp 1) (hq 8),
      mul_nonneg (hp 2) (hq 7), mul_nonneg (hp 7) (hq 2), mul_nonneg (hp 8) (hq 1)]
  have n3 := mul_nonneg (hp 3) (hq 6)
  have n4 := mul_nonneg (hp 4) (hq 5)
  have n5 := mul_nonneg (hp 5) (hq 4)
  have n6 := mul_nonneg (hp 6) (hq 3)
  have h45 : P.coeff 4 * Q.coeff 5 = 0 := by linarith only [h9,n3,n4,n5,n6]
  have h54 : P.coeff 5 * Q.coeff 4 = 0 := by linarith only [h9,n3,n4,n5,n6]
  have q6 := (mul_eq_zero.mp (show P.coeff 3 * Q.coeff 6 = 0 by
    linarith only [h9,n3,n4,n5,n6])).resolve_left hb.ne'
  have p6 := (mul_eq_zero.mp (show P.coeff 6 * Q.coeff 3 = 0 by
    linarith only [h9,n3,n4,n5,n6])).resolve_right hu.ne'
  have h6 := e6.resolve_left (by
    linarith only [hq 6, hp 6, mul_pos hb hu, mul_nonneg (hp 1) (hq 5),
      mul_nonneg (hp 2) (hq 4), mul_nonneg (hp 4) (hq 2), mul_nonneg (hp 5) (hq 1)])
  have sides : (Q.coeff 1 = 0 ∧ Q.coeff 2 = 0) ∨ (P.coeff 1 = 0 ∧ P.coeff 2 = 0) := by
    by_cases a : P.coeff 1 = 0
    · by_cases b : P.coeff 2 = 0
      · exact .inr ⟨a,b⟩
      · exact .inl ⟨(mul_eq_zero.mp z21).resolve_left b,(mul_eq_zero.mp z22).resolve_left b⟩
    · exact .inl ⟨(mul_eq_zero.mp z11).resolve_left a,(mul_eq_zero.mp z12).resolve_left a⟩
  rcases sides with ⟨a,b⟩ | ⟨a,b⟩
  · refine cubic_side p1 p2 hb hu (by linarith only [hbu]) (hp 4) (hp 5) (hq 4) (hq 5)
      ?_ ?_ ?_ h45 h54
    · simpa only [a,b,p6,q6,zero_mul,mul_zero,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using e4
    · simpa only [a,b,p6,q6,zero_mul,mul_zero,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using e5
    · simpa only [a,b,p6,q6,zero_mul,mul_zero,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using h6
  · refine cubic_side q1 q2 hu hb hbu (hq 4) (hq 5) (hp 4) (hp 5)
      ?_ ?_ ?_ (by rw [mul_comm,h54]) (by rw [mul_comm,h45])
    · simpa only [a,b,p6,q6,zero_mul,mul_zero,zero_add,add_zero,add_assoc,add_left_comm,add_comm,mul_comm] using e4
    · simpa only [a,b,p6,q6,zero_mul,mul_zero,zero_add,add_zero,add_assoc,add_left_comm,add_comm,mul_comm] using e5
    · simpa only [a,b,p6,q6,zero_mul,mul_zero,zero_add,add_zero,add_assoc,add_left_comm,add_comm,mul_comm] using h6

private lemma choose_bit {x : ℝ} (h : x = 0 ∨ x = 1) : ∃ b : Bool, x = bit b := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private lemma no_unit {r s b u t v : ℝ} (hr : r = 0 ∨ r = 1) (hs : s = 0 ∨ s = 1)
    (hrs : r * s = 0) (hb : 0 < b) (hu : 0 < u) (hbu : u + b = 1)
    (ht : t = 0 ∨ t = 1) (hv : v = 0 ∨ v = 1)
    (h : r * u + t + v + b * s = 0 ∨ r * u + t + v + b * s = 1) : r = 0 ∧ s = 0 := by
  rcases hr with hr | hr <;> rcases hs with hs | hs <;> simp only [hr,hs,mul_zero,mul_one,
    zero_mul,one_mul] at hrs h ⊢
  · exact ⟨trivial, trivial⟩
  · rcases ht with ht | ht <;> rcases hv with hv | hv <;> rcases h with h | h <;> linarith
  · rcases ht with ht | ht <;> rcases hv with hv | hv <;> rcases h with h | h <;> linarith
  · linarith

private lemma shape {P Q : ℝ[X]} (hP : P.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1)
    (hq0 : Q.coeff 0 = 1) (hd : P.natDegree = 9)
    (hr : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (p1 : P.coeff 1 = 0 ∨ P.coeff 1 = 1) (p2 : P.coeff 2 = 0 ∨ P.coeff 2 = 1)
    (p3 : P.coeff 3 = 0 ∨ P.coeff 3 = 1) (p8 : P.coeff 8 = 0 ∨ P.coeff 8 = 1)
    (hb : 0 < P.coeff 4) (hb1 : P.coeff 4 < 1) :
    P.coeff 1 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 8 = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, -, -, e8, e9, _⟩ := nine_eqs hP hp0 hq0 hd hr
  obtain ⟨q1, z11⟩ := binary_pair p1 (hq 1) e1
  rw [z11, add_zero] at e2
  obtain ⟨q2, z22⟩ := binary_pair p2 (hq 2) e2
  have q3 : Q.coeff 3 = 0 ∨ Q.coeff 3 = 1 := by
    have a := (binary_pair p3 (add_nonneg (add_nonneg (hq 3) (mul_nonneg (hp 1) (hq 2)))
      (mul_nonneg (hp 2) (hq 1))) e3).1
    have b := (binary_pair (binary_prod p2 q1) (add_nonneg (hq 3) (mul_nonneg (hp 1) (hq 2))) a).1
    exact (binary_pair (binary_prod p1 q2) (hq 3) b).1
  rw [z22, add_zero] at e4
  have h4 : Q.coeff 4 + P.coeff 4 + P.coeff 1 * Q.coeff 3 + P.coeff 3 * Q.coeff 1 = 0 ∨
      Q.coeff 4 + P.coeff 4 + P.coeff 1 * Q.coeff 3 + P.coeff 3 * Q.coeff 1 = 1 := by
    simpa only [add_assoc, add_left_comm, add_comm] using e4
  obtain ⟨-, -, hbu⟩ := isolate (add_pos_of_nonneg_of_pos (hq 4) hb)
    (binary_prod p1 q3) (binary_prod p3 q1) h4
  have hu : 0 < Q.coeff 4 := by linarith only [hbu,hb1]
  have h9 : P.coeff 3 * Q.coeff 6 + P.coeff 4 * Q.coeff 5 + P.coeff 5 * Q.coeff 4 +
      P.coeff 6 * Q.coeff 3 ≤ 0 := by
    rcases e9 with h | h <;> linarith only [h, hq 9, mul_nonneg (hp 1) (hq 8),
      mul_nonneg (hp 2) (hq 7), mul_nonneg (hp 7) (hq 2), mul_nonneg (hp 8) (hq 1)]
  have n3 := mul_nonneg (hp 3) (hq 6)
  have n4 := mul_nonneg (hp 4) (hq 5)
  have n5 := mul_nonneg (hp 5) (hq 4)
  have n6 := mul_nonneg (hp 6) (hq 3)
  have h45 : P.coeff 4 * Q.coeff 5 = 0 := by linarith only [h9,n3,n4,n5,n6]
  have h54 : P.coeff 5 * Q.coeff 4 = 0 := by linarith only [h9,n3,n4,n5,n6]
  have q5 := (mul_eq_zero.mp h45).resolve_left hb.ne'
  have p5 := (mul_eq_zero.mp h54).resolve_right hu.ne'
  rw [q5, zero_add, p5, add_zero] at e5
  obtain ⟨z1, -⟩ := no_unit p1 q1 z11 hb hu hbu (binary_prod p2 q3) (binary_prod p3 q2) e5
  refine ⟨z1,p5,p8.resolve_right ?_⟩
  intro h
  rcases e8 with e | e <;> linarith only [e, h, hq 8, mul_pos hb hu, mul_nonneg (hp 1) (hq 7),
    mul_nonneg (hp 2) (hq 6), mul_nonneg (hp 3) (hq 5), mul_nonneg (hp 5) (hq 3),
    mul_nonneg (hp 6) (hq 2), mul_nonneg (hp 7) (hq 1)]

private lemma expand {P : ℝ[X]} (hP : P.Monic) (hp0 : P.coeff 0 = 1) (hd : P.natDegree = 9)
    (z1 : P.coeff 1 = 0) (z8 : P.coeff 8 = 0) :
    P = 1 + C (P.coeff 2) * X ^ 2 + C (P.coeff 3) * X ^ 3 + C (P.coeff 4) * X ^ 4 +
      C (P.coeff 5) * X ^ 5 + C (P.coeff 6) * X ^ 6 + C (P.coeff 7) * X ^ 7 + X ^ 9 := by
  have hp9 : P.coeff 9 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  ext n
  rcases Nat.lt_or_ge 9 n with hn | hn
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n)]
    simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, show n ≠ 0 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
      show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 9 by omega]
  · interval_cases n <;> norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, hp0, z1, z8, hp9]

private lemma quartic {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1)
    (hq0 : Q.coeff 0 = 1) (hd : P.natDegree = 9)
    (hr : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (p1 : P.coeff 1 = 0 ∨ P.coeff 1 = 1) (p2 : P.coeff 2 = 0 ∨ P.coeff 2 = 1)
    (p3 : P.coeff 3 = 0 ∨ P.coeff 3 = 1) (p6 : P.coeff 6 = 0 ∨ P.coeff 6 = 1)
    (p7 : P.coeff 7 = 0 ∨ P.coeff 7 = 1) (p8 : P.coeff 8 = 0 ∨ P.coeff 8 = 1) :
    P.coeff 4 = 0 ∨ P.coeff 4 = 1 := by
  by_contra! h
  have hb := lt_of_le_of_ne (hp 4) (Ne.symm h.1)
  have hb1 := lt_of_le_of_ne (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hr 4) h.2
  obtain ⟨z1,z5,z8⟩ := shape hP hp hq hp0 hq0 hd hr p1 p2 p3 p8 hb hb1
  obtain ⟨a,ha⟩ := choose_bit p2
  obtain ⟨c,hc⟩ := choose_bit p3
  obtain ⟨d,hd'⟩ := choose_bit p6
  obtain ⟨e,he⟩ := choose_bit p7
  obtain ⟨hPr,hpr0,hdr,hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
  have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
  have hqr0 : Q.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse, hQ.leadingCoeff]
  have hRr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨ (P.reverse * Q.reverse).coeff n = 1 := by
    intro n
    rw [← reverse_mul_of_domain, coeff_reverse]
    exact hr _
  rw [hd] at hcr
  have z1' : P.reverse.coeff 1 = 0 := (hcr 1 (by decide)).trans z8
  have z8' : P.reverse.coeff 8 = 0 := (hcr 8 (by decide)).trans z1
  refine no_mask (a:=a) (c:=c) (d:=d) (e:=e) hb hb1 hq hq0 hqr hqr0 ?_ ?_
  · have eq := expand hP hp0 hd z1 z8
    simp only [ha,hc,z5,hd',he,map_zero,zero_mul,add_zero] at eq
    rw [eq] at hr
    apply slots_law
    simpa only [Nat.reduceAdd, add_assoc, add_left_comm, add_comm] using hr
  · have eq := expand hPr hpr0 (hdr.trans hd) z1' z8'
    simp only [hcr 2 (by decide), hcr 3 (by decide), hcr 4 (by decide), hcr 5 (by decide),
      hcr 6 (by decide), hcr 7 (by decide), Nat.reduceSub, ha, hc, z5, hd', he,
      map_zero, zero_mul, add_zero] at eq
    rw [eq] at hRr
    apply slots_law
    simpa only [Nat.reduceAdd, add_assoc, add_left_comm, add_comm] using hRr

end NonnegativeNine

open NonnegativeNine

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro P Q hP hQ hp hq hp0 hq0 hd _ hR _ _ _ _ p1 p8 p2 p7
  have hr := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hR
  obtain ⟨hPr,hpr0,hdr,hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
  obtain ⟨hQr,hqr0,-,-⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
  have hpr : ∀ n, 0 ≤ P.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hp _
  have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
  have hRr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨ (P.reverse * Q.reverse).coeff n = 1 := by
    intro n
    rw [← reverse_mul_of_domain, coeff_reverse]
    exact hr _
  rw [hd] at hcr
  have r1 : P.reverse.coeff 1 = 0 ∨ P.reverse.coeff 1 = 1 := by rw [hcr 1 (by decide)]; exact p8
  have r2 : P.reverse.coeff 2 = 0 ∨ P.reverse.coeff 2 = 1 := by rw [hcr 2 (by decide)]; exact p7
  have r7 : P.reverse.coeff 7 = 0 ∨ P.reverse.coeff 7 = 1 := by rw [hcr 7 (by decide)]; exact p2
  have r8 : P.reverse.coeff 8 = 0 ∨ P.reverse.coeff 8 = 1 := by rw [hcr 8 (by decide)]; exact p1
  have p3 := cubic hP hQ hp hq hp0 hq0 hd hr p1 p2
  have r3 := cubic hPr hQr hpr hqr hpr0 hqr0 (hdr.trans hd) hRr r1 r2
  have p6 : P.coeff 6 = 0 ∨ P.coeff 6 = 1 := by rw [hcr 3 (by decide)] at r3; exact r3
  have r6 : P.reverse.coeff 6 = 0 ∨ P.reverse.coeff 6 = 1 := by rw [hcr 6 (by decide)]; exact p3
  have p4 := quartic hP hQ hp hq hp0 hq0 hd hr p1 p2 p3 p6 p7 p8
  have r4 := quartic hPr hQr hpr hqr hpr0 hqr0 (hdr.trans hd) hRr r1 r2 r3 r6 r7 r8
  have p5 : P.coeff 5 = 0 ∨ P.coeff 5 = 1 := by rw [hcr 4 (by decide)] at r4; exact r4
  have p9 : P.coeff 9 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  refine (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mpr ?_
  intro n
  rcases Nat.lt_or_ge 9 n with hn | hn
  · left; exact coeff_eq_zero_of_natDegree_lt (by omega)
  · interval_cases n
    · right; exact hp0
    · exact p1
    · exact p2
    · exact p3
    · exact p4
    · exact p5
    · exact p6
    · exact p7
    · exact p8
    · right; exact p9

