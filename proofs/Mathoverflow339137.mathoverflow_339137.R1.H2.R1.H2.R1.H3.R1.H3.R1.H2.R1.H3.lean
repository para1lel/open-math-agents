import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @para1lel
/-!
# Excluding a fractional linear coefficient at degree ten

Classify a coefficient as zero, strictly fractional or one. In a column
through degree nine, score a fractional product by 1 and a unit product
by 10. A score of 1 is strictly fractional and above 10 the column
exceeds one. At degree ten the leading term alone contributes one, so
all complementary pairs vanish. Reversal supplies a second obstruction.
If Pᵢ is positive and P₁₀₋ᵢ fractional, a further reversed product must
contribute to column i. Its Q-index must be a zero of P.

The checked scan leaves nine supports of P. On two supports one product
digit may also be missing. For the two sparsest supports interpolate the
additional coefficient between the bounds from columns 9 and 3 or 4.
Homogeneous positive expansions then contradict the saturated columns.
For the others each displayed positive polynomial is a linear combination
of column equations, with polynomial multipliers. These identities were
found by linear programming and are checked by exact arithmetic here.

The degree-nine saturation and linear programming argument and the
coefficient bounds and reversal facts are in the merged reductions
https://github.com/lefttosolve2/open-math-agents/blob/ec4f91a7d4537efa1e24147363ee81d6fa05a34e/reductions/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/ec4f91a7d4537efa1e24147363ee81d6fa05a34e/reductions/Mathoverflow339137.mathoverflow_339137.R1.lean
-/

open Polynomial Finset
namespace DecimalSupport

-- Label zero by 0, a number strictly between zero and one by 1, and one by 2.
-- In a column a unit product scores 10, a strict fraction scores 1.
private def weight (u v : ℕ) : ℕ :=
  if u == 0 || v == 0 then 0 else if u == 2 && v == 2 then 10 else 1

private def score (p q : List ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => score p q n j + weight (p.getD j 0) (q.getD (n-j) 0)

private def reverseOK (p : List ℕ) (i : ℕ) : Bool :=
  p.getD i 0 == 0 || p.getD (10-i) 0 != 1 ||
  (List.range i).any (fun j => p.getD (10-j) 0 != 0 && p.getD (i-j) 0 == 0)

private def shapes : List (List ℕ × List Bool) :=
  [([2,1,0,1,0,0,0,0,0,0], [true,true,true,true,true,true,true,true,true,true]),
   ([2,1,0,0,1,0,0,0,0,0], [true,true,true,true,true,true,true,true,true,true]),
   ([2,1,1,0,1,0,0,0,0,0], [true,true,true,true,true,true,true,true,true,true]),
   ([2,1,0,1,1,0,0,0,0,0], [true,true,true,true,true,true,true,true,true,true]),
   ([2,1,1,0,0,0,1,0,0,0], [true,true,true,true,true,true,true,true,true,true]),
   ([2,1,0,1,0,0,1,0,0,0], [true,true,true,true,true,true,true,true,true,true]),
   ([2,1,1,1,0,0,1,0,0,0], [true,true,true,true,true,true,true,true,true,true]),
   ([2,1,1,0,0,0,0,1,0,0], [true,true,true,true,true,true,true,true,true,true]),
   ([2,1,1,0,1,0,0,1,0,0], [true,true,true,true,true,true,true,true,true,true]),
   ([2,1,0,1,1,0,0,0,0,0], [true,true,true,true,true,true,true,false,true,true]),
   ([2,1,1,1,0,0,1,0,0,0], [true,true,true,true,true,true,true,true,true,false])]

private def scan (p q : List ℕ) (bits : List Bool) : ℕ → Bool
  | 0 => !([2,3,4,5,6,7].all (reverseOK p)) || shapes.contains (p,bits)
  | k + 1 =>
    let i := 9-k
    [0,1,2].all fun x => [0,1,2].all fun y =>
      let u := p ++ [x]
      let v := q ++ [y]
      let val := score u v i (i+1)
      val == 1 || val > 10 || (x != 0 && v.getD (10-i) 0 != 0) ||
        (y != 0 && u.getD (10-i) 0 != 0) || scan u v (bits ++ [val != 0]) k

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private lemma verified : scan [2,1] [2,1] [true,true] 8 = true := by decide +kernel


private noncomputable def tag (x : ℝ) : ℕ := if x = 0 then 0 else if x = 1 then 2 else 1

private noncomputable def tags (P : ℝ[X]) (n : ℕ) := (List.range n).map fun j => tag (P.coeff j)
private noncomputable def digits (R : ℝ[X]) (n : ℕ) := (List.range n).map fun j => decide (R.coeff j ≠ 0)

private lemma at_tag (P : ℝ[X]) {k n : ℕ} (hk : k < n) :
    (tags P n).getD k 0 = tag (P.coeff k) := by
  simp [tags,List.getD_eq_getElem?_getD,List.getElem?_range hk]

private lemma tag_zero {x : ℝ} : tag x = 0 ↔ x = 0 := by
  unfold tag
  split_ifs <;> simp_all

private lemma tag_one {x : ℝ} : tag x = 1 ↔ x ≠ 0 ∧ x ≠ 1 := by
  unfold tag
  split_ifs <;> simp_all

private def Bound (k s : ℕ) (x : ℝ) : Prop :=
  0 ≤ x ∧ (s = 0 ↔ x = 0) ∧ (s = 1 → x < 1) ∧ (k < s → 1 ≤ x) ∧ (10 < s → 1 < x)

set_option maxHeartbeats 800000 in
private lemma add_weight {k s : ℕ} {z x y : ℝ}
    (h : Bound k s z) (hk : k ≤ 9)
    (hx : 0 ≤ x) (hX : x ≤ 1) (hy : 0 ≤ y) (hY : y ≤ 1) :
    Bound (k+1) (s + weight (tag x) (tag y)) (z + x*y) := by
  rcases h with ⟨hz, hz0, hz1, hbig, hlarge⟩
  by_cases he : x = 0 ∨ y = 0
  · have hw : weight (tag x) (tag y) = 0 := by
      rcases he with h|h <;> simp [weight,tag,h]
    rw [hw, mul_eq_zero.mpr he, add_zero, add_zero]
    exact ⟨hz,hz0,hz1, fun h => hbig (by omega), hlarge⟩
  push Not at he
  have hx' := hx.lt_of_ne he.1.symm
  have hy' := hy.lt_of_ne he.2.symm
  by_cases hu : x = 1 ∧ y = 1
  · rw [hu.1,hu.2,one_mul]
    have hw : weight (tag 1) (tag 1) = 10 := by norm_num [weight,tag]
    rw [hw]
    refine ⟨by linarith,iff_of_false (by omega) (by linarith),by omega,fun _ => by linarith,?_⟩
    intro hs
    have hn := mt hz0.mpr (show s ≠ 0 by omega)
    linarith [hz.lt_of_ne (Ne.symm hn)]
  have hw : weight (tag x) (tag y) = 1 := by
    by_cases h : x = 1 <;> by_cases h' : y = 1
    · exact (hu ⟨h,h'⟩).elim
    all_goals simp [weight,tag,h,h',he.1,he.2]
  have hxy := mul_pos hx' hy'
  have hu' : x * y < 1 := by
    rcases hX.eq_or_lt with h|h
    · rw [h,one_mul]; exact hY.lt_of_ne fun h' => hu ⟨h,h'⟩
    exact lt_of_le_of_lt (by nlinarith : x*y ≤ x) h
  rw [hw]
  refine ⟨by linarith,iff_of_false (by omega) (by linarith),?_,?_,?_⟩
  · intro h
    rw [hz0.mp (by omega),zero_add]
    exact hu'
  · intro h; linarith [hbig (by omega)]
  · intro h; linarith [hbig (by omega)]

private lemma diagonal (P Q : ℝ[X]) (n : ℕ) :
    (P*Q).coeff n = ∑ j ∈ range (n+1), P.coeff j * Q.coeff (n-j) := by
  rw [coeff_mul]
  exact Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j) n

private lemma score_bound {P Q : ℝ[X]} (hp : ∀ i, 0 ≤ P.coeff i)
    (hP : ∀ i, P.coeff i ≤ 1) (hq : ∀ i, 0 ≤ Q.coeff i) (hQ : ∀ i, Q.coeff i ≤ 1)
    (n : ℕ) (hn : n ≤ 9) :
    Bound (n+1) (score (tags P (n+1)) (tags Q (n+1)) n (n+1)) ((P*Q).coeff n) := by
  rw [diagonal]
  suffices ∀ k, k ≤ n+1 → Bound k (score (tags P (n+1)) (tags Q (n+1)) n k)
    (∑ j ∈ range k, P.coeff j * Q.coeff (n-j)) from this _ le_rfl
  intro k
  induction k with
  | zero => simp [Bound, score]
  | succ k ih =>
    intro h
    rw [score, at_tag P (by omega : k < n+1), at_tag Q (by omega : n-k < n+1), sum_range_succ]
    exact add_weight (ih (by omega)) (by omega) (hp _) (hP _) (hq _) (hQ _)

private lemma saturated {P Q : ℝ[X]} (hp : ∀ j, 0 ≤ P.coeff j) (hq : ∀ j, 0 ≤ Q.coeff j)
    (h10 : P.coeff 10 = 1) (h0 : Q.coeff 0 = 1)
    (hr : ∀ j, (P*Q).coeff j = 0 ∨ (P*Q).coeff j = 1) (i : ℕ) (hi : i < 10) :
    P.coeff i = 0 ∨ Q.coeff (10-i) = 0 := by
  let f := fun j => P.coeff j * Q.coeff (10-j)
  have hle : ∑ j ∈ range (10+1), f j ≤ 1 := by
    change ∑ j ∈ range (10+1), P.coeff j * Q.coeff (10-j) ≤ 1
    rw [← diagonal]
    rcases hr 10 with h|h <;> rw [h]; norm_num
  have hn : ∀ j ∈ (range (10+1)).erase 10, 0 ≤ f j := fun j _ => mul_nonneg (hp _) (hq _)
  have hlast : f 10 = 1 := by simp [f,h10,h0]
  rw [← sum_erase_add _ f (by decide : 10 ∈ range (10+1)), hlast] at hle
  have hn0 := sum_nonneg hn
  have hz : ∑ j ∈ (range (10+1)).erase 10, f j = 0 := by linarith
  exact mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hz i (by simp; omega))

set_option maxHeartbeats 800000 in
private lemma reverse_ok {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ j, 0 ≤ P.coeff j) (hq : ∀ j, 0 ≤ Q.coeff j)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1) (hd : P.natDegree = 10)
    (hr : ∀ j, (P*Q).coeff j = 0 ∨ (P*Q).coeff j = 1) (i : ℕ) (hi : i ∈ [2,3,4,5,6,7]) :
    reverseOK (tags P 10) i = true := by
  have hi' : 0 < i ∧ i < 10 := by simp at hi; omega
  obtain ⟨_, _, _, hvr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
  rw [hd] at hvr
  have hr0 := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0).2.1
  have hr' : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨ (P.reverse * Q.reverse).coeff n = 1 := by
    intro n; rw [← reverse_mul_of_domain, coeff_reverse]; exact hr _
  have kill (j : ℕ) (hj : 0 < j) (hij : j ≤ i) (hu : P.coeff j ≠ 0) : Q.reverse.coeff j = 0 := by
    have h := saturated (P := P.reverse) (Q := Q.reverse)
      (fun n => by rw [coeff_reverse]; exact hp _) (fun n => by rw [coeff_reverse]; exact hq _)
      (by rw [hvr 10 le_rfl];exact hp0) hr0 hr' (10-j) (by omega)
    rw [hvr (10-j) (by omega),show 10-(10-j) = j by omega] at h
    exact h.resolve_left hu
  unfold reverseOK
  rw [at_tag P hi'.2, at_tag P (by omega : 10-i < 10)]
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,List.any_eq_true,List.mem_range,Bool.and_eq_true,tag_zero]
  by_cases hz : P.coeff i = 0
  · exact Or.inl (Or.inl hz)
  by_cases hu : tag (P.coeff (10-i)) = 1
  · right
    by_contra hem
    have ht : (P.reverse*Q.reverse).coeff i = P.coeff (10-i) := by
      rw [diagonal, sum_range_succ, Nat.sub_self, hr0, mul_one, hvr i (by omega)]
      suffices ∑ j ∈ range i, P.reverse.coeff j * Q.reverse.coeff (i-j) = 0 by rw [this,zero_add]
      apply sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      by_cases hj0 : j = 0
      · rw [hj0, Nat.sub_zero, kill i hi'.1 le_rfl hz,mul_zero]
      rw [hvr j (by omega)]
      by_cases hh : P.coeff (10-j) = 0
      · rw [hh,zero_mul]
      have hne : P.coeff (i-j) ≠ 0 := by
        intro h
        apply hem
        refine ⟨j,hj,?_⟩
        rw [at_tag P (by omega : 10-j < 10), at_tag P (by omega : i-j < 10)]
        exact ⟨mt tag_zero.mp hh, tag_zero.mpr h⟩
      rw [kill (i-j) (by omega) (by omega) hne, mul_zero]
    have h := hr' i
    rw [ht] at h
    exact h.elim (tag_one.mp hu).1 (tag_one.mp hu).2
  exact Or.inl (Or.inr hu)

private lemma tag_mem (x : ℝ) : tag x ∈ [0,1,2] := by
  unfold tag; split_ifs <;> simp

private lemma separate {P Q : ℝ[X]} (i : ℕ)
    (h : P.coeff i = 0 ∨ Q.coeff (10-i) = 0) :
    (tag (P.coeff i) != 0 && (tags Q (i+1)).getD (10-i) 0 != 0) = false := by
  rcases h with h | h
  · simp [tag_zero.mpr h]
  by_cases ht : 10-i < i+1
  · rw [at_tag Q ht,tag_zero.mpr h]; simp
  rw [List.getD_eq_default _ _ (by simp [tags];omega : (tags Q (i+1)).length ≤ 10-i)]
  simp

set_option maxHeartbeats 800000 in
private lemma extend_scan {P Q : ℝ[X]} (hp : ∀ i, 0 ≤ P.coeff i) (hp' : ∀ i, P.coeff i ≤ 1)
    (hq : ∀ i, 0 ≤ Q.coeff i) (hq' : ∀ i, Q.coeff i ≤ 1)
    (hs : ∀ i, i < 10 → P.coeff i = 0 ∨ Q.coeff (10-i) = 0)
    (hr : ∀ j, (P*Q).coeff j = 0 ∨ (P*Q).coeff j = 1)
    (k i : ℕ) (hik : i+k = 9) (hi : 2 ≤ i)
    (h : scan (tags P i) (tags Q i) (digits (P*Q) i) (k+1) = true) :
    scan (tags P (i+1)) (tags Q (i+1)) (digits (P*Q) (i+1)) k = true := by
  have hl : i ≤ 9 := by omega
  have hu := separate i (hs i (by omega))
  have hv := separate (P := Q) (Q := P) i (by
    have hh := hs (10-i) (by omega)
    rw [show 10-(10-i) = i by omega] at hh
    exact hh.symm)
  have ht (R : ℝ[X]) : tags R i ++ [tag (R.coeff i)] = tags R (i+1) := by
    simp [tags,List.range_succ]
  rw [scan, show 9-k = i by omega] at h
  have step := List.all_eq_true.mp (List.all_eq_true.mp h _ (tag_mem (P.coeff i))) _ (tag_mem (Q.coeff i))
  dsimp only at step
  rw [ht,ht,hu,hv] at step
  let s := score (tags P (i+1)) (tags Q (i+1)) i (i+1)
  rcases score_bound hp hp' hq hq' i hl with ⟨_,hz,h1,_,hb⟩
  have hne : s ≠ 1 := by
    intro h
    rcases hr i with a|a
    · have he : s = 0 := hz.mpr a
      omega
    · exact (h1 h).ne a
  have hle : ¬ s > 10 := fun h => by
    have hb' := hb h
    rcases hr i with a|a <;> linarith
  have heq : (s != 0) = decide ((P*Q).coeff i ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne,decide_eq_true_eq]
    exact not_congr hz
  have hb' : digits (P*Q) i ++ [decide ((P*Q).coeff i ≠ 0)] = digits (P*Q) (i+1) := by
    simp [digits,List.range_succ]
  rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false hle, heq,hb'] at step
  simpa using step

set_option maxHeartbeats 800000 in
private lemma classify {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ j, 0 ≤ P.coeff j) (hq : ∀ j, 0 ≤ Q.coeff j)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1) (hd : P.natDegree = 10)
    (hr : ∀ j, (P*Q).coeff j = 0 ∨ (P*Q).coeff j = 1)
    (ha : 0 < P.coeff 1) (ha1 : P.coeff 1 < 1) :
    (tags P 10, digits (P*Q) 10) ∈ shapes := by
  have hp' := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hr
  have hq' := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hP hq hp (by rw [mul_comm]; exact hr)
  have h10 : P.coeff 10 = 1 := by rw [← hd]; exact hP.leadingCoeff
  have hs := saturated hp hq h10 hq0 hr
  have h0 : (P*Q).coeff 0 = 1 := by rw [mul_coeff_zero,hp0,hq0,one_mul]
  have h1 : (P*Q).coeff 1 = 1 := (hr 1).resolve_left (by
    have h := hq 1; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c1,hp0,hq0]; linarith)
  have hq1 : tag (Q.coeff 1) = 1 := by
    rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c1,hp0,hq0] at h1
    exact tag_one.mpr ⟨by linarith,by linarith⟩
  have hstart : scan (tags P 2) (tags Q 2) (digits (P*Q) 2) 8 = true := by
    have hp1 := tag_one.mpr ⟨ha.ne',ha1.ne⟩
    have ht : tag 1 = 2 := by norm_num [tag]
    simpa only [tags,digits,show List.range 2 = [0,1] by rfl,List.map_cons,List.map_nil,
      h0,h1,hp0,hq0,hq1,hp1,ht,decide_eq_true one_ne_zero] using verified
  have hscan (i : ℕ) (hi : i ≤ 8) : scan (tags P (2+i)) (tags Q (2+i))
      (digits (P*Q) (2+i)) (8-i) = true := by
    induction i with
    | zero => exact hstart
    | succ i ih =>
      apply extend_scan hp hp' hq hq' hs hr (8-(i+1)) (2+i) (by omega) (by omega)
      rw [show 8-(i+1)+1 = 8-i by omega]
      exact ih (by omega)
  have he : scan (tags P 10) (tags Q 10) (digits (P*Q) 10) 0 = true := hscan 8 le_rfl
  rw [scan, List.all_eq_true.mpr (reverse_ok hP hQ hp hq hp0 hq0 hd hr)] at he
  simpa only [Bool.not_true,Bool.false_or,List.contains_iff_mem] using he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private lemma bound3 {a b : ℝ} (ha : 0 < a) (hA : a < 1) (hl : 1 - a ≤ b)
    (hu : b ≤ -a^3 + a^2 - a + 1) : 0 < 4*a^7*b - a^7 - 4*a^6*b + a^6 + 4*a^5*b - a^5 + 14*a^4*b^2 - 9*a^4*b + a^4 - 10*a^3*b^2 + 8*a^3*b - a^3 + 6*a^2*b^2 - 7*a^2*b + 3*a^2 + 2*a*b^3 - 5*a*b^2 + 4*a*b - 3*a + b^2 - b + 1 := by
  have h : 0 < 1-a := by linarith
  have hlen : 0 < (-a^3 + a^2 - a + 1) - (1-a) := by
    rw [show (-a^3 + a^2 - a + 1) - (1-a) = a^2 * (1-a) by ring]
    positivity
  let t := (b - (1-a)) / ((-a^3 + a^2 - a + 1) - (1-a))
  have ht : 0 ≤ t := div_nonneg (by linarith) hlen.le
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hlen).mpr (by linarith))
  have he : b = 1-a + ((-a^3 + a^2 - a + 1) - (1-a)) * t := by
    unfold t
    rw [mul_div_cancel₀ _ hlen.ne']
    ring
  rw [he]
  suffices 0 < (1-a)^10 +
      t^0 * (1-t)^3 * (7*a^1*(1-a)^9 + 21*a^2*(1-a)^8 + 29*a^3*(1-a)^7 + 15*a^4*(1-a)^6 + 1*a^5*(1-a)^5 + 4*a^6*(1-a)^4 + 6*a^7*(1-a)^3 + 3*a^8*(1-a)^2 + 1*a^9*(1-a)^1) +
      t^1 * (1-t)^2 * (21*a^1*(1-a)^9 + 64*a^2*(1-a)^8 + 92*a^3*(1-a)^7 + 57*a^4*(1-a)^6 + 5*a^5*(1-a)^5 + 4*a^6*(1-a)^4 + 24*a^7*(1-a)^3 + 12*a^8*(1-a)^2 + 2*a^9*(1-a)^1) +
      t^2 * (1-t)^1 * (21*a^1*(1-a)^9 + 65*a^2*(1-a)^8 + 97*a^3*(1-a)^7 + 70*a^4*(1-a)^6 + 12*a^5*(1-a)^5 + 5*a^6*(1-a)^4 + 27*a^7*(1-a)^3 + 21*a^8*(1-a)^2 + 1*a^9*(1-a)^1) +
      t^3 * (1-t)^0 * (7*a^1*(1-a)^9 + 22*a^2*(1-a)^8 + 34*a^3*(1-a)^7 + 28*a^4*(1-a)^6 + 8*a^5*(1-a)^5 + 5*a^6*(1-a)^4 + 11*a^7*(1-a)^3 + 12*a^8*(1-a)^2) by
    convert this using 1
    ring
  positivity

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private lemma bound4 {a b : ℝ} (ha : 0 < a) (hA : a < 1) (hl : 1 - a ≤ b)
    (hu : b ≤ a^4 - a^3 + a^2 - a + 1) : 0 < 3*a^5*b - 3*a^4*b + 3*a^3*b - 3*a^2*b + a^2 - 3*a*b^2 + 2*a*b - a + b^2 - b + 1 := by
  have h : 0 < 1-a := by linarith
  have hlen : 0 < (a^4 - a^3 + a^2 - a + 1) - (1-a) := by
    rw [show (a^4 - a^3 + a^2 - a + 1) - (1-a) = a^2 * (1-a + a^2) by ring]
    positivity
  let t := (b - (1-a)) / ((a^4 - a^3 + a^2 - a + 1) - (1-a))
  have ht : 0 ≤ t := div_nonneg (by linarith) hlen.le
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hlen).mpr (by linarith))
  have he : b = 1-a + ((a^4 - a^3 + a^2 - a + 1) - (1-a)) * t := by
    unfold t
    rw [mul_div_cancel₀ _ hlen.ne']
    ring
  rw [he]
  suffices 0 < (1-a)^9 +
      t^0 * (1-t)^2 * (6*a^1*(1-a)^8 + 15*a^2*(1-a)^7 + 24*a^3*(1-a)^6 + 33*a^4*(1-a)^5 + 42*a^5*(1-a)^4 + 42*a^6*(1-a)^3 + 27*a^7*(1-a)^2 + 9*a^8*(1-a)^1 + 1*a^9*(1-a)^0) +
      t^1 * (1-t)^1 * (12*a^1*(1-a)^8 + 31*a^2*(1-a)^7 + 48*a^3*(1-a)^6 + 55*a^4*(1-a)^5 + 58*a^5*(1-a)^4 + 52*a^6*(1-a)^3 + 34*a^7*(1-a)^2 + 12*a^8*(1-a)^1 + 3*a^9*(1-a)^0) +
      t^2 * (1-t)^0 * (6*a^1*(1-a)^8 + 16*a^2*(1-a)^7 + 24*a^3*(1-a)^6 + 23*a^4*(1-a)^5 + 16*a^5*(1-a)^4 + 9*a^6*(1-a)^3 + 3*a^7*(1-a)^2) by
    convert this using 1
    ring
  positivity

set_option maxHeartbeats 800000 in
private lemma exclude3 {p1 p3 q1 q2 q3 q4 q5 q6 q8 : ℝ}
    (hp1 : 0 < p1) (hp1u : p1 < 1) (hp3 : 0 < p3) (hq8u : q8 ≤ 1) (hq6u : q6 ≤ 1) (hq3 : 0 ≤ q3)
    (r1 : q1 + p1 = 1)
    (r2 : q2 + p1*q1 = 1)
    (r3 : q3 + p1*q2 + p3 = 1)
    (r4 : q4 + p1*q3 + p3*q1 = 1)
    (r5 : q5 + p1*q4 + p3*q2 = 1)
    (r6 : q6 + p1*q5 + p3*q3 = 1)
    (r7 : p1*q6 + p3*q4 = 1)
    (r8 : q8 + p3*q5 = 1)
    (r9 : p1*q8 + p3*q6 = 1) : False := by
  have hlo : 1-p1 ≤ p3 := by
    linarith only [r9, mul_le_mul_of_nonneg_left hq8u hp1.le,
      mul_le_mul_of_nonneg_left hq6u hp3.le]
  have hmax : p3 ≤ -p1^3 + p1^2 - p1 + 1 := by
    have he : q3 + p3 = -p1^3 + p1^2 - p1 + 1 := by
      linear_combination (-p1)^2 * r1 + (-p1)^1 * r2 + (-p1)^0 * r3
    linarith only [he,hq3]
  apply (bound3 hp1 hp1u hlo hmax).ne
  have f8 : q8 = 1 - (p3*q5) := by linear_combination r8
  subst q8
  have f6 : q6 = 1 - (p1*q5 + p3*q3) := by linear_combination r6
  subst q6
  have f5 : q5 = 1 - (p1*q4 + p3*q2) := by linear_combination r5
  subst q5
  have f4 : q4 = 1 - (p1*q3 + p3*q1) := by linear_combination r4
  subst q4
  have f3 : q3 = 1 - (p1*q2 + p3) := by linear_combination r3
  subst q3
  have f2 : q2 = 1 - (p1*q1) := by linear_combination r2
  subst q2
  have f1 : q1 = 1 - (p1) := by linear_combination r1
  subst q1
  linear_combination r7 - 2*p1*r9

set_option maxHeartbeats 800000 in
private lemma exclude4 {p1 p4 q1 q2 q3 q4 q5 q7 q8 : ℝ}
    (hp1 : 0 < p1) (hp1u : p1 < 1) (hp4 : 0 < p4) (hq8u : q8 ≤ 1) (hq5u : q5 ≤ 1) (hq4 : 0 ≤ q4)
    (r1 : q1 + p1 = 1)
    (r2 : q2 + p1*q1 = 1)
    (r3 : q3 + p1*q2 = 1)
    (r4 : q4 + p1*q3 + p4 = 1)
    (r5 : q5 + p1*q4 + p4*q1 = 1)
    (r6 : p1*q5 + p4*q2 = 1)
    (r7 : q7 + p4*q3 = 1)
    (r8 : q8 + p1*q7 + p4*q4 = 1)
    (r9 : p1*q8 + p4*q5 = 1) : False := by
  have hlo : 1-p1 ≤ p4 := by
    linarith only [r9, mul_le_mul_of_nonneg_left hq8u hp1.le,
      mul_le_mul_of_nonneg_left hq5u hp4.le]
  have hmax : p4 ≤ p1^4 - p1^3 + p1^2 - p1 + 1 := by
    have he : q4 + p4 = p1^4 - p1^3 + p1^2 - p1 + 1 := by
      linear_combination (-p1)^3 * r1 + (-p1)^2 * r2 + (-p1)^1 * r3 + (-p1)^0 * r4
    linarith only [he,hq4]
  apply (bound4 hp1 hp1u hlo hmax).ne
  have f8 : q8 = 1 - (p1*q7 + p4*q4) := by linear_combination r8
  subst q8
  have f7 : q7 = 1 - (p4*q3) := by linear_combination r7
  subst q7
  have f5 : q5 = 1 - (p1*q4 + p4*q1) := by linear_combination r5
  subst q5
  have f4 : q4 = 1 - (p1*q3 + p4) := by linear_combination r4
  subst q4
  have f3 : q3 = 1 - (p1*q2) := by linear_combination r3
  subst q3
  have f2 : q2 = 1 - (p1*q1) := by linear_combination r2
  subst q2
  have f1 : q1 = 1 - (p1) := by linear_combination r1
  subst q1
  linear_combination r9

set_option maxHeartbeats 800000 in
private lemma exclude24 {p1 p2 p4 q1 q2 q3 q4 q5 q7 : ℝ}
    (hp2 : 0 < p2) (hp4 : 0 < p4) (hq2 : 0 ≤ q2) (hq4 : 0 ≤ q4) (hp1u : p1 < 1) (hp2u : p2 < 1) (hp4u : p4 < 1) (hq1u : q1 < 1) (hq2u : q2 ≤ 1) (hq5u : q5 ≤ 1) (hq7u : q7 ≤ 1)
    (r1 : q1 + p1 = 1)
    (r2 : q2 + p1*q1 + p2 = 1)
    (r3 : q3 + p1*q2 + p2*q1 = 1)
    (r4 : q4 + p1*q3 + p2*q2 + p4 = 1)
    (r8 : p1*q7 + p4*q4 = 1)
    (r9 : p2*q7 + p4*q5 = 1) : False := by
  have hp1d := sub_pos.mpr hp1u
  have hp2d := sub_pos.mpr hp2u
  have hp4d := sub_pos.mpr hp4u
  have hq1d := sub_pos.mpr hq1u
  have hq2d := sub_nonneg.mpr hq2u
  have hq5d := sub_nonneg.mpr hq5u
  have hq7d := sub_nonneg.mpr hq7u
  have h : 0 < p2*(1-q7) + p4*(1-q5) + q2*(1-p1) + q2*(1-q2) + q4*(1-p4) + (1-q1)*(1-q7) + (1-p1)*(1-p2)*(1-q1) := by positivity
  apply h.ne
  linear_combination (1 + q2 - q7 + p1*q1 - p1*q2) * r1 +
      (-p1 - q1 + q2) * r2 +
      (p1) * r3 +
      (-1) * r4 +
      (1) * r8 +
      (1) * r9

private lemma exclude34 {p1 p3 p4 q1 q3 q4 : ℝ}
    (hp1 : 0 < p1) (hp3 : 0 < p3) (hp4 : 0 < p4) (hq1 : 0 < q1) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hp3u : p3 < 1) (hp4u : p4 < 1) (hq3u : q3 ≤ 1) (hq4u : q4 ≤ 1)
    (r1 : q1 + p1 = 1)
    (r4 : q4 + p1*q3 + p3*q1 + p4 = 1)
    (r7 : p3*q4 + p4*q3 = 1) : False := by
  have hp3d := sub_pos.mpr hp3u
  have hp4d := sub_pos.mpr hp4u
  have hq3d := sub_nonneg.mpr hq3u
  have hq4d := sub_nonneg.mpr hq4u
  have h : 0 < p1*(1-p3) + p3*(1-q4) + p4*(1-q3) + q1*(1-q3) + q3*(1-p4) + q4*(1-p3) := by positivity
  apply h.ne
  linear_combination (-1 + p3 + q3) * r1 +
      (-1) * r4 +
      (2) * r7

private lemma exclude26 {p1 p2 q1 q2 q3 q5 : ℝ}
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hp1u : p1 < 1) (hp2u : p2 < 1) (hq2u : q2 ≤ 1) (hq3u : q3 ≤ 1) (hq5u : q5 ≤ 1)
    (r1 : q1 + p1 = 1)
    (r2 : q2 + p1*q1 + p2 = 1)
    (r3 : q3 + p1*q2 + p2*q1 = 1)
    (r4 : p1*q3 + p2*q2 = 1)
    (r5 : q5 + p2*q3 = 1) : False := by
  have hp1d := sub_pos.mpr hp1u
  have hp2d := sub_pos.mpr hp2u
  have hq2d := sub_nonneg.mpr hq2u
  have hq3d := sub_nonneg.mpr hq3u
  have hq5d := sub_nonneg.mpr hq5u
  have h : 0 < q1*(1-q5) + q2*(1-p2) + q3*(1-p1) + (1-p1)*(1-q2) + (1-q3)*(1-q3) + p1*p2*q1 + q2*q2*(1-p2) := by positivity
  apply h.ne
  linear_combination (p1*q2) * r1 +
      (-q2) * r2 +
      (-p1 - q3) * r3 +
      (2 + q2) * r4 +
      (q1) * r5

private lemma exclude36 {p1 p3 q1 q2 q3 : ℝ}
    (hp1 : 0 < p1) (hp3 : 0 < p3) (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3)
    (r1 : q1 + p1 = 1)
    (r3 : q3 + p1*q2 + p3 = 1)
    (r4 : p1*q3 + p3*q1 = 1) : False := by
  have h : 0 < p1*p3 + p1*q2 + q1*q3 := by positivity
  apply h.ne
  linear_combination (-p3 - q3) * r1 +
      (-1) * r3 +
      (1) * r4

private lemma exclude236 {p1 p2 p3 p6 q1 q2 q3 q6 : ℝ}
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hp6u : p6 < 1) (hq6u : q6 ≤ 1)
    (r3 : q3 + p1*q2 + p2*q1 + p3 = 1)
    (r9 : p3*q6 + p6*q3 = 1) : False := by
  have hp6d := sub_pos.mpr hp6u
  have hq6d := sub_nonneg.mpr hq6u
  have h : 0 < p1*q2 + p2*q1 + p3*(1-q6) + q3*(1-p6) := by positivity
  apply h.ne
  linear_combination (-1) * r3 +
      (1) * r9

private lemma exclude27 {p1 p2 p7 q1 q2 q7 : ℝ}
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hq1 : 0 < q1) (hq2 : 0 ≤ q2) (hp7u : p7 < 1) (hq7u : q7 ≤ 1)
    (r2 : q2 + p1*q1 + p2 = 1)
    (r9 : p2*q7 + p7*q2 = 1) : False := by
  have hp7d := sub_pos.mpr hp7u
  have hq7d := sub_nonneg.mpr hq7u
  have h : 0 < p1*q1 + p2*(1-q7) + q2*(1-p7) := by positivity
  apply h.ne
  linear_combination (-1) * r2 +
      (1) * r9

private lemma exclude247 {p1 p2 q1 q2 : ℝ}
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hq1 : 0 < q1) (hq2 : 0 ≤ q2)
    (r1 : q1 + p1 = 1)
    (r2 : q2 + p1*q1 + p2 = 1)
    (r3 : p1*q2 + p2*q1 = 1) : False := by
  have h : 0 < p1*p2 + p1*q1 + q1*q2 := by positivity
  apply h.ne
  linear_combination (-p2 - q2) * r1 +
      (-1) * r2 +
      (1) * r3

set_option maxHeartbeats 800000 in
private lemma exclude34Gap {p1 p3 p4 q1 q2 q5 q8 : ℝ}
    (hq2 : 0 ≤ q2) (hp4u : p4 < 1) (hq2u : q2 < 1)
    (r1 : q1 + p1 = 1)
    (r2 : q2 + p1*q1 = 1)
    (r3 : p1*q2 + p3 = 1)
    (r4 : p3*q1 + p4 = 1)
    (r6 : p1*q5 + p4*q2 = 1)
    (r8 : q8 + p3*q5 = 1)
    (r9 : p1*q8 + p4*q5 = 1) : False := by
  have hp4d := sub_pos.mpr hp4u
  have hq2d := sub_pos.mpr hq2u
  have h : 0 < (1-p4)*(1-q2) + q2*(1-p4)*(1-q2) := by positivity
  apply h.ne
  linear_combination (-p1*q8 + p3*q5 - p4*q5) * r1 +
      (q2) * r2 +
      (-q1 + q5) * r3 +
      (1 - q5) * r4 +
      (-q2) * r6 +
      (-p1) * r8 +
      (p1 + q1) * r9

set_option maxHeartbeats 800000 in
private lemma exclude236Gap {p1 p2 p3 p6 q1 q2 q5 : ℝ}
    (hp2 : 0 < p2) (hp3 : 0 < p3) (hq2 : 0 ≤ q2) (hp1u : p1 < 1) (hp2u : p2 < 1) (hp6u : p6 < 1) (hq1u : q1 < 1) (hq2u : q2 ≤ 1) (hq5u : q5 ≤ 1)
    (r1 : q1 + p1 = 1)
    (r2 : q2 + p1*q1 + p2 = 1)
    (r3 : p1*q2 + p2*q1 + p3 = 1)
    (r4 : p2*q2 + p3*q1 = 1)
    (r5 : q5 + p3*q2 = 1)
    (r6 : p1*q5 + p6 = 1)
    (r7 : p2*q5 + p6*q1 = 1)
    (r8 : p3*q5 + p6*q2 = 1) : False := by
  have hp1d := sub_pos.mpr hp1u
  have hp2d := sub_pos.mpr hp2u
  have hp6d := sub_pos.mpr hp6u
  have hq1d := sub_pos.mpr hq1u
  have hq2d := sub_nonneg.mpr hq2u
  have hq5d := sub_nonneg.mpr hq5u
  have h : 0 < (1-p6) + p2*(1-q2) + p3*(1-q1) + (1-p1)*(1-p6) + (1-p2)*(1-p6) + (1-p2)*(1-q1) + (1-q1)*(1-q5) + p2*p2*(1-q5) + q2*(1-p1)*(1-q1) := by positivity
  apply h.ne
  linear_combination (-2*p6 + q2 - p1*q5 + p2*q1 + p3*q2 + p3*q5 - p6*q1 + 3*p6*q2) * r1 +
      (-p2) * r2 +
      (-p6 - q1 - q5) * r3 +
      (2 + q5) * r4 +
      (1 - p1 - q1) * r5 +
      (p1 - p2 + p3 + q1 + q2) * r6 +
      (p1 + p2 + q1 - q2) * r7 +
      (2 - 2*p1 - 2*q1) * r8

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private lemma conclude {P Q : ℝ[X]} (hs : ∀ i, i < 10 → P.coeff i = 0 ∨ Q.coeff (10-i) = 0)
    (hp : ∀ j, 0 ≤ P.coeff j) (hq : ∀ j, 0 ≤ Q.coeff j)
    (hp' : ∀ j, P.coeff j ≤ 1) (hq' : ∀ j, Q.coeff j ≤ 1)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hr : ∀ j, (P*Q).coeff j = 0 ∨ (P*Q).coeff j = 1)
    (h : (tags P 10, digits (P*Q) 10) ∈ shapes) : False := by
  have open_tag (i : ℕ) : tag (P.coeff i) = 1 ↔ 0 < P.coeff i ∧ P.coeff i < 1 := by
    rw [tag_one]
    exact ⟨fun ⟨a,b⟩ => ⟨(hp i).lt_of_ne a.symm,(hp' i).lt_of_ne b⟩,
      fun ⟨a,b⟩ => ⟨a.ne',b.ne⟩⟩
  have yes (i : ℕ) : decide ((P*Q).coeff i ≠ 0) = true ↔ (P*Q).coeff i = 1 := by
    rcases hr i with hh|hh <;> simp [hh]
  have no (i : ℕ) : decide ((P*Q).coeff i ≠ 0) = false ↔ (P*Q).coeff i = 0 := by simp
  have p0 : tag (P.coeff 0) = 2 := by norm_num [hp0,tag]
  have r0 : (P*Q).coeff 0 = 1 := by rw [mul_coeff_zero,hp0,hq0,mul_one]
  have c1 : (P*Q).coeff 1 = Q.coeff 1 + P.coeff 1 := by
    rw [diagonal]; norm_num [sum_range_succ,hp0,hq0]
  have c2 : (P*Q).coeff 2 = Q.coeff 2 + P.coeff 1*Q.coeff 1 + P.coeff 2 := by
    rw [diagonal]; norm_num [sum_range_succ,hp0,hq0]
  have c3 : (P*Q).coeff 3 = Q.coeff 3 + P.coeff 1*Q.coeff 2 + P.coeff 2*Q.coeff 1 + P.coeff 3 := by
    rw [diagonal]; norm_num [sum_range_succ,hp0,hq0]
  have c4 : (P*Q).coeff 4 = Q.coeff 4 + P.coeff 1*Q.coeff 3 + P.coeff 2*Q.coeff 2 + P.coeff 3*Q.coeff 1 + P.coeff 4 := by
    rw [diagonal]; norm_num [sum_range_succ,hp0,hq0]
  have c5 : (P*Q).coeff 5 = Q.coeff 5 + P.coeff 1*Q.coeff 4 + P.coeff 2*Q.coeff 3 + P.coeff 3*Q.coeff 2 + P.coeff 4*Q.coeff 1 + P.coeff 5 := by
    rw [diagonal]; norm_num [sum_range_succ,hp0,hq0]
  have c6 : (P*Q).coeff 6 = Q.coeff 6 + P.coeff 1*Q.coeff 5 + P.coeff 2*Q.coeff 4 + P.coeff 3*Q.coeff 3 + P.coeff 4*Q.coeff 2 + P.coeff 5*Q.coeff 1 + P.coeff 6 := by
    rw [diagonal]; norm_num [sum_range_succ,hp0,hq0]
  have c7 : (P*Q).coeff 7 = Q.coeff 7 + P.coeff 1*Q.coeff 6 + P.coeff 2*Q.coeff 5 + P.coeff 3*Q.coeff 4 + P.coeff 4*Q.coeff 3 + P.coeff 5*Q.coeff 2 + P.coeff 6*Q.coeff 1 + P.coeff 7 := by
    rw [diagonal]; norm_num [sum_range_succ,hp0,hq0]
  have c8 : (P*Q).coeff 8 = Q.coeff 8 + P.coeff 1*Q.coeff 7 + P.coeff 2*Q.coeff 6 + P.coeff 3*Q.coeff 5 + P.coeff 4*Q.coeff 4 + P.coeff 5*Q.coeff 3 + P.coeff 6*Q.coeff 2 + P.coeff 7*Q.coeff 1 + P.coeff 8 := by
    rw [diagonal]; norm_num [sum_range_succ,hp0,hq0]
  have c9 : (P*Q).coeff 9 = Q.coeff 9 + P.coeff 1*Q.coeff 8 + P.coeff 2*Q.coeff 7 + P.coeff 3*Q.coeff 6 + P.coeff 4*Q.coeff 5 + P.coeff 5*Q.coeff 4 + P.coeff 6*Q.coeff 3 + P.coeff 7*Q.coeff 2 + P.coeff 8*Q.coeff 1 + P.coeff 9 := by
    rw [diagonal]; norm_num [sum_range_succ,hp0,hq0]
  simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  all_goals
    simp only [Prod.mk.injEq, tags, digits, show List.range 10 = [0,1,2,3,4,5,6,7,8,9] by rfl,
      List.map_cons, List.map_nil, List.cons.injEq, open_tag, tag_zero, yes, no, p0, r0,decide_eq_true (one_ne_zero : (1 : ℝ) ≠ 0),
      true_and, and_true, eq_self] at h
    rcases h with ⟨⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩,r1,r2,r3,r4,r5,r6,r7,r8,r9⟩
    have q1 : 0 < Q.coeff 1 ∧ Q.coeff 1 < 1 := by rw [c1] at r1; constructor <;> linarith [p1.1,p1.2]
  · have z7 : Q.coeff 7 = 0 := (hs 3 (by decide)).resolve_left p3.1.ne'
    have z9 : Q.coeff 9 = 0 := (hs 1 (by decide)).resolve_left p1.1.ne'
    simp only [c1,c2,c3,c4,c5,c6,c7,c8,c9,p2,p4,p5,p6,p7,p8,p9,z7,z9,mul_zero,zero_mul,zero_add,add_zero] at r1 r2 r3 r4 r5 r6 r7 r8 r9
    exact exclude3 p1.1 p1.2 p3.1 (hq' 8) (hq' 6) (hq 3) r1 r2 r3 r4 r5 r6 r7 r8 r9
  · have z6 : Q.coeff 6 = 0 := (hs 4 (by decide)).resolve_left p4.1.ne'
    have z9 : Q.coeff 9 = 0 := (hs 1 (by decide)).resolve_left p1.1.ne'
    simp only [c1,c2,c3,c4,c5,c6,c7,c8,c9,p2,p3,p5,p6,p7,p8,p9,z6,z9,mul_zero,zero_mul,zero_add,add_zero] at r1 r2 r3 r4 r5 r6 r7 r8 r9
    exact exclude4 p1.1 p1.2 p4.1 (hq' 8) (hq' 5) (hq 4) r1 r2 r3 r4 r5 r6 r7 r8 r9
  · have z6 : Q.coeff 6 = 0 := (hs 4 (by decide)).resolve_left p4.1.ne'
    have z8 : Q.coeff 8 = 0 := (hs 2 (by decide)).resolve_left p2.1.ne'
    have z9 : Q.coeff 9 = 0 := (hs 1 (by decide)).resolve_left p1.1.ne'
    simp only [c1,c2,c3,c4,c8,c9,p3,p5,p6,p7,p8,p9,z6,z8,z9,mul_zero,zero_mul,zero_add,add_zero] at r1 r2 r3 r4 r8 r9
    exact exclude24 p2.1 p4.1 (hq 2) (hq 4) p1.2 p2.2 p4.2 q1.2 (hq' 2) (hq' 5) (hq' 7) r1 r2 r3 r4 r8 r9
  · have z6 : Q.coeff 6 = 0 := (hs 4 (by decide)).resolve_left p4.1.ne'
    have z7 : Q.coeff 7 = 0 := (hs 3 (by decide)).resolve_left p3.1.ne'
    simp only [c1,c4,c7,p2,p5,p6,p7,z6,z7,mul_zero,zero_mul,zero_add,add_zero] at r1 r4 r7
    exact exclude34 p1.1 p3.1 p4.1 q1.1 (hq 3) (hq 4) p3.2 p4.2 (hq' 3) (hq' 4) r1 r4 r7
  · have z4 : Q.coeff 4 = 0 := (hs 6 (by decide)).resolve_left p6.1.ne'
    simp only [c1,c2,c3,c4,c5,p3,p4,p5,z4,mul_zero,zero_mul,zero_add,add_zero] at r1 r2 r3 r4 r5
    exact exclude26 p1.1 p2.1 q1.1 (hq 2) (hq 3) p1.2 p2.2 (hq' 2) (hq' 3) (hq' 5) r1 r2 r3 r4 r5
  · have z4 : Q.coeff 4 = 0 := (hs 6 (by decide)).resolve_left p6.1.ne'
    simp only [c1,c3,c4,p2,p4,z4,zero_mul,zero_add,add_zero] at r1 r3 r4
    exact exclude36 p1.1 p3.1 q1.1 (hq 2) (hq 3) r1 r3 r4
  · have z4 : Q.coeff 4 = 0 := (hs 6 (by decide)).resolve_left p6.1.ne'
    have z7 : Q.coeff 7 = 0 := (hs 3 (by decide)).resolve_left p3.1.ne'
    have z8 : Q.coeff 8 = 0 := (hs 2 (by decide)).resolve_left p2.1.ne'
    have z9 : Q.coeff 9 = 0 := (hs 1 (by decide)).resolve_left p1.1.ne'
    simp only [c3,c9,p4,p5,p7,p8,p9,z4,z7,z8,z9,mul_zero,zero_mul,zero_add,add_zero] at r3 r9
    exact exclude236 p1.1 p2.1 p3.1 q1.1 (hq 2) (hq 3) p6.2 (hq' 6) r3 r9
  · have z3 : Q.coeff 3 = 0 := (hs 7 (by decide)).resolve_left p7.1.ne'
    have z8 : Q.coeff 8 = 0 := (hs 2 (by decide)).resolve_left p2.1.ne'
    have z9 : Q.coeff 9 = 0 := (hs 1 (by decide)).resolve_left p1.1.ne'
    simp only [c2,c9,p3,p4,p5,p6,p8,p9,z3,z8,z9,mul_zero,zero_mul,zero_add,add_zero] at r2 r9
    exact exclude27 p1.1 p2.1 q1.1 (hq 2) p7.2 (hq' 7) r2 r9
  · have z3 : Q.coeff 3 = 0 := (hs 7 (by decide)).resolve_left p7.1.ne'
    simp only [c1,c2,c3,p3,z3,zero_add,add_zero] at r1 r2 r3
    exact exclude247 p1.1 p2.1 q1.1 (hq 2) r1 r2 r3
  · have z6 : Q.coeff 6 = 0 := (hs 4 (by decide)).resolve_left p4.1.ne'
    have z7 : Q.coeff 7 = 0 := (hs 3 (by decide)).resolve_left p3.1.ne'
    have z9 : Q.coeff 9 = 0 := (hs 1 (by decide)).resolve_left p1.1.ne'
    simp only [c1,c2,c3,c4,c6,c8,c9,c7,p2,p5,p6,p7,p8,p9,z6,z7,z9,mul_zero,zero_mul,zero_add,add_zero] at r1 r2 r3 r4 r6 r8 r9 r7
    have z3 : Q.coeff 3 = 0 := (hq 3).eq_or_lt.elim Eq.symm fun hh =>
      (by linarith only [r7, mul_pos p4.1 hh, mul_nonneg (hp 3) (hq 4)])
    have z4 : Q.coeff 4 = 0 := (hq 4).eq_or_lt.elim Eq.symm fun hh =>
      (by linarith only [r7, mul_pos p3.1 hh, mul_nonneg (hp 4) (hq 3)])
    simp only [z3,z4,mul_zero,zero_add,add_zero] at r1 r2 r3 r4 r6 r8 r9
    have uq2 : Q.coeff 2 < 1 := by linarith only [r2,mul_pos p1.1 q1.1]
    exact exclude34Gap (hq 2) p4.2 uq2 r1 r2 r3 r4 r6 r8 r9
  · have z4 : Q.coeff 4 = 0 := (hs 6 (by decide)).resolve_left p6.1.ne'
    have z7 : Q.coeff 7 = 0 := (hs 3 (by decide)).resolve_left p3.1.ne'
    have z8 : Q.coeff 8 = 0 := (hs 2 (by decide)).resolve_left p2.1.ne'
    have z9 : Q.coeff 9 = 0 := (hs 1 (by decide)).resolve_left p1.1.ne'
    simp only [c1,c2,c3,c4,c5,c6,c7,c8,c9,p4,p5,p7,p8,p9,z4,z7,z8,z9,mul_zero,zero_mul,zero_add,add_zero] at r1 r2 r3 r4 r5 r6 r7 r8 r9
    have z3 : Q.coeff 3 = 0 := (hq 3).eq_or_lt.elim Eq.symm fun hh =>
      (by linarith only [r9, mul_pos p6.1 hh, mul_nonneg (hp 3) (hq 6)])
    have z6 : Q.coeff 6 = 0 := (hq 6).eq_or_lt.elim Eq.symm fun hh =>
      (by linarith only [r9, mul_pos p3.1 hh, mul_nonneg (hp 6) (hq 3)])
    simp only [z3,z6,mul_zero,zero_add,add_zero] at r1 r2 r3 r4 r5 r6 r7 r8
    exact exclude236Gap p2.1 p3.1 (hq 2) p1.2 p2.2 p6.2 q1.2 (hq' 2) (hq' 5) r1 r2 r3 r4 r5 r6 r7 r8

end DecimalSupport

open DecimalSupport

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro P Q hP hQ hp hq hp0 hq0 hd hr ha ha1 _
  have h10 : P.coeff 10 = 1 := by rw [← hd]; exact hP.leadingCoeff
  exact conclude (saturated hp hq h10 hq0 hr) hp hq
    (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hr)
    (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hP hq hp (by rw [mul_comm]; exact hr)) hp0 hq0 hr
    (classify hP hQ hp hq hp0 hq0 hd hr ha ha1)

