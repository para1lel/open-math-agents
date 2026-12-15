import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @para1lel
/-!
# Exclusion of the degree-nine family with two fractional coefficients

After reversal, the only shifts are 5, 7 and 9. In a rectangle of possible
coefficients let a=(l+ux)/(d+dx) and b=(r+sy)/(e+ey), with x,y positive.
Put D=(d+dx)(e+ey). At degree n each choice of binary digit determines
D^⌊n/5⌋ times the new cofactor coefficient as an integer polynomial in x,y.
Both digit choices can be rejected by strict signs. Twelve overlapping
rectangles suffice, and no step uses the cofactor degree or a gap.

This extends @devallibus's univariate homogeneous sign method to two variables:
https://github.com/lefttosolve2/open-math-agents/blob/5e20da29b1371604f55bb92c0075a6d45949d0bf/proofs/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H1.lean#L30-L473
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

private def nonneg : List ℤ → Bool
  | [] => true
  | z :: zs => decide (0 ≤ z) && nonneg zs

private def positive : List ℤ → Bool
  | [] => false
  | z :: zs => if z = 0 then positive zs else decide (0 < z) && nonneg zs

-- Rows encode polynomials in x, in order of increasing y-degree.
private abbrev Box := List (List ℤ)

private def eval : Box → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | z :: zs, x, y => ev z x + y * eval zs x y

private def add : Box → Box → Box
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => plus x y :: add xs ys

private def sub : Box → Box → Box
  | [], ys => ys.map (fun y => diff [] y)
  | xs, [] => xs
  | x :: xs, y :: ys => diff x y :: sub xs ys

-- Multiply by (l+u*x)(r+s*y), with t carried from the previous row.
private def mul (l u r s : ℤ) : Box → List ℤ → Box
  | [], t => [t]
  | z :: zs, t => plus t (scale (l*r) (u*r) z 0) :: mul l u r s zs (scale (l*s) (u*s) z 0)

private def boost (d e : ℤ) : ℕ → Box → Box
  | 0, p => p
  | j+1, p => mul d d e e (boost d e j p) []

private def nn : Box → Bool
  | [] => true
  | z :: zs => nonneg z && nn zs

private def pos : Box → Bool
  | [] => false
  | z :: zs => if positive z then nn zs else nonneg z && pos zs

private def check (l u d r s e : ℤ) : ℕ → ℕ → List Box → Bool
  | 0, _, _ => false
  | fuel+1, n, h =>
    let v := h.getD 4 []
    let w := h.getD 6 []
    let z := h.getD 8 []
    let a := mul l u e e (boost d e ((n-5)/5 - (n-7)/5) w) []
    let b := mul d d r s v []
    let p := add (add a b) (boost d e (n/5 - (n-9)/5) z)
    let t := boost d e (n/5) [[1]]
    (pos v || pos w || pos z || check l u d r s e fuel (n+1) ([] :: h)) &&
    (pos (sub p t) || check l u d r s e fuel (n+1) (sub t p :: h))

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

private lemma eval_add (us vs : Box) (x y : ℝ) :
    eval (add us vs) x y = eval us x y + eval vs x y := by
  induction us generalizing vs with
  | nil => simp [add,eval]
  | cons a us ih =>
    cases vs with
    | nil => simp [eval,add]
    | cons b vs => simp only [eval,add,ev_plus,ih]; ring

private lemma eval_sub (us vs : Box) (x y : ℝ) :
    eval (sub us vs) x y = eval us x y - eval vs x y := by
  induction us generalizing vs with
  | nil =>
    induction vs with
    | nil => simp [eval,sub]
    | cons b vs ih => simp [eval,sub,ev_diff,ev] at ih ⊢; rw [ih]; ring
  | cons a us ih =>
    cases vs with
    | nil => simp [eval,sub]
    | cons b vs => simp only [eval,sub,ev_diff,ih]; ring

private lemma eval_mul (l u r s : ℤ) (us : Box) (t : List ℤ) (x y : ℝ) :
    eval (mul l u r s us t) x y = ev t x + (l+u*x)*(r+s*y)*eval us x y := by
  induction us generalizing t with
  | nil => simp [mul,eval]
  | cons z zs ih =>
    simp only [mul,eval,ih,ev_plus,ev_scale,Int.cast_mul,Int.cast_zero]
    ring

private lemma eval_boost (d e : ℤ) (j : ℕ) (us : Box) (x y : ℝ) :
    eval (boost d e j us) x y = ((d+d*x)*(e+e*y))^j * eval us x y := by
  induction j with
  | zero => simp [boost]
  | succ j ih => rw [boost,eval_mul,ev,zero_add,ih,pow_succ']; simp only [mul_assoc]

private lemma eval_nn (us : Box) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : nn us = true) :
    0 ≤ eval us x y := by
  induction us with
  | nil => simp [eval]
  | cons z zs ih =>
    rw [nn,Bool.and_eq_true] at h
    exact add_nonneg (ev_nonneg z x hx h.1) (mul_nonneg hy.le (ih h.2))

private lemma eval_pos (us : Box) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : pos us = true) :
    0 < eval us x y := by
  induction us with
  | nil => simp [pos] at h
  | cons z zs ih =>
    rw [pos] at h
    split at h
    · exact add_pos_of_pos_of_nonneg (ev_pos _ _ hx (by assumption))
        (mul_nonneg hy.le (eval_nn _ hx hy h))
    · rw [Bool.and_eq_true] at h
      exact add_pos_of_nonneg_of_pos (ev_nonneg _ _ hx h.1) (mul_pos hy (ih h.2))

private def Law (a b : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ n, q n + a * prev q n 7 + b * prev q n 5 + prev q n 9 = 0 ∨
       q n + a * prev q n 7 + b * prev q n 5 + prev q n 9 = 1

private def Represents (x y D : ℝ) (q : ℕ → ℝ) (n : ℕ) (h : List Box) :=
  ∀ j, eval (h.getD j []) x y = D^((n-(j+1))/5) * prev q n (j+1)

private lemma next_rep {n : ℕ} {x y D : ℝ} {q : ℕ → ℝ} {h : List Box}
    (rep : Represents x y D q n h) (zs : Box) (hz : eval zs x y = D^(n/5) * q n) :
    Represents x y D q (n+1) (zs :: h) := by
  intro j
  cases j with
  | zero => simpa [List.getD,prev] using hz
  | succ j => simpa [List.getD,prev] using rep j

private lemma nonneg_prev {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) (n j : ℕ) : 0 ≤ prev q n j := by
  simp only [prev]; split; exact hq _; exact le_rfl

private lemma check_sound {l u d r s e : ℤ} {x y a b : ℝ} {q : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : ∀ i, 0 ≤ q i) (hr : Law a b q)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < ((d:ℝ)+d*x)*((e:ℝ)+e*y))
    (hax : l + u*x = ((d:ℝ)+d*x) * a) (hby : r + s*y = ((e:ℝ)+e*y) * b)
    (fuel n : ℕ) (h : List Box)
    (rep : Represents x y ((d+d*x)*(e+e*y)) q n h) (ok : check l u d r s e fuel n h = true) : False := by
  induction fuel generalizing n h with
  | zero => simp [check] at ok
  | succ fuel ih =>
    let D : ℝ := (d+d*x)*(e+e*y)
    let v := h.getD 4 []
    let w := h.getD 6 []
    let z := h.getD 8 []
    let A := mul l u e e (boost d e ((n-5)/5 - (n-7)/5) w) []
    let B := mul d d r s v []
    let p := add (add A B) (boost d e (n/5 - (n-9)/5) z)
    let t := boost d e (n/5) [[1]]
    have hv : eval v x y = D^((n-5)/5) * prev q n 5 := rep 4
    have hw : eval w x y = D^((n-7)/5) * prev q n 7 := rep 6
    have hz : eval z x y = D^((n-9)/5) * prev q n 9 := rep 8
    have ht : eval t x y = D^(n/5) := by simp [t,eval_boost,eval,ev,D]
    have step (i : ℕ) (hi : 5 ≤ i) : D * (D^((n-5)/5) * prev q n i) = D^(n/5) * prev q n i := by
      by_cases h5 : 5 ≤ n
      · rw [← mul_assoc, ← pow_succ', show (n-5)/5 + 1 = n/5 by omega]
      · simp [prev, show ¬i ≤ n by omega]
    have ha' : eval A x y = D^(n/5) * (a * prev q n 7) := by
      have hm : ((d:ℝ)+d*x)*a*(e+e*y) = a*D := by unfold D; ring
      rw [eval_mul,ev,zero_add,hax,hm,eval_boost,hw]
      change a*D*(D^_ * (D^_ * prev q n 7)) = _
      rw [← mul_assoc (D^_) (D^_), ← pow_add, Nat.sub_add_cancel (show (n-7)/5 ≤ (n-5)/5 by omega),
        mul_assoc a D, step 7 (by decide)]
      ring
    have hb' : eval B x y = D^(n/5) * (b * prev q n 5) := by
      have hm : ((d:ℝ)+d*x)*((e+e*y)*b) = b*D := by unfold D; ring
      rw [eval_mul,ev,zero_add,hby,hm,hv,mul_assoc b D,step 5 le_rfl]
      ring
    have hs : eval p x y = D^(n/5) * (a * prev q n 7 + b * prev q n 5 + prev q n 9) := by
      rw [eval_add,eval_add,ha',hb',eval_boost,hz]
      change _ + D^_ * (D^_ * prev q n 9) = _
      rw [← mul_assoc (D^_) (D^_), ← pow_add, Nat.sub_add_cancel (show (n-9)/5 ≤ n/5 by omega)]
      ring
    rw [check, Bool.and_eq_true] at ok
    have hp : 0 < D^(n/5) := pow_pos hd _
    rcases hr n with hrel | hrel
    · have hn := mul_nonneg ha.le (nonneg_prev hq n 7)
      have hm := mul_nonneg hb.le (nonneg_prev hq n 5)
      have h9 := nonneg_prev hq n 9
      have hyz : prev q n 5 = 0 := (mul_eq_zero.mp (by linarith [hq n] : b * prev q n 5 = 0)).resolve_left hb.ne'
      have hwz : prev q n 7 = 0 := (mul_eq_zero.mp (by linarith [hq n] : a * prev q n 7 = 0)).resolve_left ha.ne'
      have hzz : prev q n 9 = 0 := by linarith [hq n]
      have hqn : q n = 0 := by linarith [hq n]
      have ok0 := ok.1
      simp only [Bool.or_eq_true] at ok0
      rcases ok0 with ((h1 | h1) | h1) | h1
      · have hpos := eval_pos v hx hy h1
        simp [hv,hyz] at hpos
      · have hpos := eval_pos w hx hy h1
        simp [hw,hwz] at hpos
      · have hpos := eval_pos z hx hy h1
        simp [hz,hzz] at hpos
      · exact ih _ _ (next_rep rep [] (by simp [eval,hqn])) h1
    · have ok1 := ok.2
      rw [Bool.or_eq_true] at ok1
      rcases ok1 with h1 | h1
      · have hpos := eval_pos (sub p t) hx hy h1
        rw [eval_sub,hs,ht] at hpos
        have hle : a * prev q n 7 + b * prev q n 5 + prev q n 9 ≤ 1 := by linarith [hq n]
        linarith [mul_le_mul_of_nonneg_left hle hp.le]
      · refine ih _ _ (next_rep rep (sub t p) ?_) h1
        rw [eval_sub, ht, hs]
        change _ = D^(n/5) * q n
        linear_combination -D^(n/5) * hrel

private lemma ratio {l u d : ℤ} {a : ℝ} (hl : l < d * a) (hu : d * a < u) :
    ∃ x : ℝ, 0 < x ∧ l + u*x = ((d:ℝ)+d*x)*a := by
  let x := ((d:ℝ)*a - l)/(u - (d:ℝ)*a)
  refine ⟨x, div_pos (sub_pos.mpr hl) (sub_pos.mpr hu), ?_⟩
  have h := div_mul_cancel₀ ((d:ℝ)*a - l) (sub_pos.mpr hu).ne'
  change x * (u - (d:ℝ)*a) = _ at h
  linear_combination h

private lemma rect {l u r s : ℤ} {fuel : ℕ} {a b : ℝ} {q : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : ∀ i, 0 ≤ q i) (h0 : q 0 = 1)
    (hr : Law a b q) (ok : check l u 90 r s 90 fuel 1 [[[1]]] = true)
    (hl : l < 90 * a) (hu : 90 * a < u) (hm : r < 90*b) (hn : 90*b < s) : False := by
  obtain ⟨x,hx,hax⟩ := ratio (d:=90) (by push_cast; exact hl) (by push_cast; exact hu)
    (a:=a) (l:=l) (u:=u)
  obtain ⟨y,hy,hby⟩ := ratio (d:=90) (by push_cast; exact hm) (by push_cast; exact hn)
    (a:=b) (l:=r) (u:=s)
  refine check_sound ha hb hq hr hx hy (by positivity) hax hby fuel 1 [[[1]]] ?_ ok
  intro j
  cases j with
  | zero => simp [List.getD, prev, eval, ev, h0]
  | succ j => simp [List.getD, prev, eval]

private lemma reverse_quad (a b : ℝ) :
    (1 + C a * X ^ 2 + C b * X ^ 4 + X ^ 9).reverse = 1 + C a * X ^ 7 + C b * X ^ 5 + X ^ 9 := by
  have hlow : (1 + C a * X ^ 2 + C b * X ^ 4).natDegree < 9 := by compute_degree!
  have hd : (1 + C a * X ^ 2 + C b * X ^ 4 + X ^ 9).natDegree = 9 := by
    rw [natDegree_add_eq_right_of_natDegree_lt (by simpa using hlow), natDegree_X_pow]
  ext n
  rw [coeff_reverse, hd]
  change (1 + C a * X ^ 2 + C b * X ^ 4 + X ^ 9).coeff (if n ≤ 9 then 9 - n else n) = _
  by_cases hn : n ≤ 9
  · interval_cases n <;> norm_num [coeff_add,coeff_X_pow,coeff_C_mul,coeff_one]
  · have h9 : 9 < n := by omega
    simp [hn,coeff_add,coeff_X_pow,coeff_C_mul,coeff_one, show n ≠ 0 by omega,
      show n ≠ 7 by omega,show n ≠ 9 by omega,show n ≠ 2 by omega,
      show n ≠ 4 by omega,show n ≠ 5 by omega]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_0_0 : check 0 16 90 0 46 90 51 1 [[[1]]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_0_1 : check 0 16 90 45 90 90 20 1 [[[1]]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_1_0 : check 15 17 90 0 45 90 51 1 [[[1]]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_1_1 : check 15 17 90 44 90 90 20 1 [[[1]]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_2_0 : check 16 25 90 0 44 90 33 1 [[[1]]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_2_1 : check 16 25 90 43 90 90 20 1 [[[1]]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_3_0 : check 24 31 90 0 41 90 33 1 [[[1]]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_3_1 : check 24 31 90 40 90 90 20 1 [[[1]]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_4_0 : check 30 40 90 0 31 90 33 1 [[[1]]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_4_1 : check 30 40 90 30 90 90 20 1 [[[1]]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_5_0 : check 39 90 90 0 37 90 20 1 [[[1]]] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rect_5_1 : check 39 90 90 36 90 90 20 1 [[[1]]] = true := by decide +kernel

private lemma impossible {q : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (hq : ∀ i, 0 ≤ q i) (h0 : q 0 = 1)
    (hr : Law a b q) : False := by
  have a1 : 16 ≤ 90 * a := by
    by_contra! hu
    by_cases hv : 90 * b < 46
    · apply rect ha hb hq h0 hr rect_0_0 <;> norm_num <;> linarith only [ha, hu, hb, hv]
    · apply rect ha hb hq h0 hr rect_0_1 <;> norm_num <;> linarith only [ha, hu, hb1, hv]
  have a2 : 17 ≤ 90 * a := by
    by_contra! hu
    by_cases hv : 90 * b < 45
    · apply rect ha hb hq h0 hr rect_1_0 <;> norm_num <;> linarith only [a1, hu, hb, hv]
    · apply rect ha hb hq h0 hr rect_1_1 <;> norm_num <;> linarith only [a1, hu, hb1, hv]
  have a3 : 25 ≤ 90 * a := by
    by_contra! hu
    by_cases hv : 90 * b < 44
    · apply rect ha hb hq h0 hr rect_2_0 <;> norm_num <;> linarith only [a2, hu, hb, hv]
    · apply rect ha hb hq h0 hr rect_2_1 <;> norm_num <;> linarith only [a2, hu, hb1, hv]
  have a4 : 31 ≤ 90 * a := by
    by_contra! hu
    by_cases hv : 90 * b < 41
    · apply rect ha hb hq h0 hr rect_3_0 <;> norm_num <;> linarith only [a3, hu, hb, hv]
    · apply rect ha hb hq h0 hr rect_3_1 <;> norm_num <;> linarith only [a3, hu, hb1, hv]
  have a5 : 40 ≤ 90 * a := by
    by_contra! hu
    by_cases hv : 90 * b < 31
    · apply rect ha hb hq h0 hr rect_4_0 <;> norm_num <;> linarith only [a4, hu, hb, hv]
    · apply rect ha hb hq h0 hr rect_4_1 <;> norm_num <;> linarith only [a4, hu, hb1, hv]
  have hu : 90 * a < 90 := by linarith
  by_cases hv : 90 * b < 37
  · apply rect ha hb hq h0 hr rect_5_0 <;> norm_num <;> linarith only [a5, hu, hb, hv]
  · apply rect ha hb hq h0 hr rect_5_1 <;> norm_num <;> linarith only [a5, hu, hb1, hv]

end NonnegativeNine

open NonnegativeNine

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro a b ha ha1 hb hb1 Q hQ hq _ _ hprod _
  have hr := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hprod
  have hrev : ∀ n, ((1 + C a * X ^ 7 + C b * X ^ 5 + X ^ 9) * Q.reverse).coeff n = 0 ∨
      ((1 + C a * X ^ 7 + C b * X ^ 5 + X ^ 9) * Q.reverse).coeff n = 1 := by
    rw [← reverse_quad a b, ← reverse_mul_of_domain]
    intro n
    rw [coeff_reverse]
    exact hr _
  have hqr : ∀ j, 0 ≤ Q.reverse.coeff j := fun j => by rw [coeff_reverse]; exact hq _
  have h0r : Q.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse,hQ.leadingCoeff]
  apply impossible ha ha1 hb hb1 hqr h0r
  intro n
  simpa only [prev,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul'] using hrev n

