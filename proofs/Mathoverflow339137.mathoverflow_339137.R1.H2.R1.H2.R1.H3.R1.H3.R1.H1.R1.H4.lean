import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @para1lel
/- The coefficient identities come from @adammcarter's reduction:
https://github.com/lefttosolve2/open-math-agents/blob/718f646b877514e260b55f139c8bf2132c732dfd/reductions/Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.lean#L2520-L2579
We use both ends of the binary convolution to rule out the odd support
at degrees three, five and seven. -/

namespace NonnegativeNine

private lemma saturated {x y z a b c d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : x + y + z + a + b + c + d + 1 = 0 ∨ x + y + z + a + b + c + d + 1 = 1) :
    x = 0 ∧ z = 0 ∧ a = 0 ∧ b = 0 ∧ d = 0 := by
  have u : x + y + z + a + b + c + d ≤ 0 := by rcases h with h | h <;> linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma fourth {b c d t u v w : ℝ} (hb : 0 < b) (hb1 : b < 1) (hc : 0 ≤ c)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hu : u + b = 1) (ht : t = 0 ∨ t = 1)
    (h3 : v + b * t + c = 0 ∨ v + b * t + c = 1)
    (h4 : w + b * u + c * t + d = 1) : d < 1 ∧ 0 < w + d ∧ 0 ≤ c * t := by
  have hu0 : 0 < u := by linarith
  have hct : 0 ≤ c * t := mul_nonneg hc (by rcases ht with h | h <;> linarith)
  have hct1 : c * t ≤ u := by
    rcases ht with h | h
    · rw [h, mul_zero]; exact hu0.le
    · rw [h, mul_one] at h3 ⊢
      rcases h3 with h3 | h3 <;> linarith
  exact ⟨by linarith [mul_pos hb hu0], by nlinarith [sq_pos_of_pos hb], hct⟩

/-- The fifth coefficient vanishes. If positive, complementary zeros force
    Q₄ = 0 and Q′₅ = 0, so the reversed fifth coefficient gives d + e = 1. -/
private lemma fifth {b c d e t u v w a t' a' : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hv : 0 ≤ v) (hu : u + b = 1) (ht : t = 0 ∨ t = 1) (ht' : t' = 0 ∨ t' = 1)
    (h3 : v + b * t + c = 0 ∨ v + b * t + c = 1)
    (h4 : w + b * u + c * t + d = 1)
    (h5 : a + b * v + c * u + d * t + e = 0 ∨ a + b * v + c * u + d * t + e = 1)
    (r5 : a' + e * t' + d = 0 ∨ a' + e * t' + d = 1)
    (hew : e * w = 0) (hda : d * a = 0) (hea : e * a' = 0) : e = 0 := by
  by_contra ne
  have he0 := lt_of_le_of_ne he (Ne.symm ne)
  have hu0 : 0 < u := by linarith
  have hw := (mul_eq_zero.mp hew).resolve_left ne
  obtain ⟨hd1, hwd, -⟩ := fourth hb hb1 hc hv (le_of_eq hw.symm) hu ht h3 h4
  have hd0 : 0 < d := by linarith
  have ha := (mul_eq_zero.mp hda).resolve_left hd0.ne'
  have ha' := (mul_eq_zero.mp hea).resolve_left ne
  have hed : e + d = 1 := by
    rw [ha', zero_add] at r5
    rcases ht' with h | h
    · rw [h, mul_zero, zero_add] at r5
      exact (r5.elim hd0.ne' hd1.ne).elim
    · rw [h, mul_one] at r5
      exact r5.resolve_left (add_pos he0 hd0).ne'
  rw [ha, zero_add] at h5
  have ht0 : 0 ≤ t := by rcases ht with h | h <;> linarith
  have hs := h5.resolve_left (by
    linarith [mul_nonneg hb.le hv, mul_nonneg hc hu0.le, mul_nonneg hd ht0])
  rcases ht with h | h
  · rw [h, mul_zero, add_zero] at h3 h4 hs
    have heq : e = b * u := by linarith
    have hvc : v + c ≤ 1 := by rcases h3 with h3 | h3 <;> linarith
    rcases le_total b u with h | h
    · nlinarith only [hs, heq, mul_le_mul_of_nonneg_right h hv,
        mul_le_mul_of_nonneg_left hvc hu0.le, congrArg (fun z => b * z) hu,
        hu, sq_pos_of_pos hb]
    · nlinarith [mul_le_mul_of_nonneg_left h hc, mul_le_mul_of_nonneg_left hvc hb.le,
        sq_pos_of_pos hu0]
  · rw [h, mul_one] at hs h3
    have hv0 : v = 0 := (mul_eq_zero.mp (show b * v = 0 by
      linarith [mul_nonneg hc hu0.le, mul_nonneg hb.le hv])).resolve_left hb.ne'
    have hc0 : c = 0 := (mul_eq_zero.mp (show c * u = 0 by
      linarith [mul_nonneg hc hu0.le, mul_nonneg hb.le hv])).resolve_right hu0.ne'
    rcases h3 with h3 | h3 <;> linarith

private lemma fourth_zero {b c d t u v w a : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hu : u + b = 1) (ht : t = 0 ∨ t = 1) (h3 : v + b * t + c = 1)
    (h4 : w + b * u + c * t + d = 1) (h5 : a + b * v + c * u + d * t = 1)
    (hda : d * a = 0) : d = 0 := by
  apply (mul_eq_zero.mp hda).resolve_right
  intro ha
  rcases ht with h | h
  · rw [h, mul_zero, add_zero] at h3 h5
    linarith [mul_le_of_le_one_left hv hb1.le,
      mul_lt_of_lt_one_right hc (show u < 1 by linarith)]
  · rw [h, mul_one] at h3 h4 h5
    nlinarith only [ha, h3, h4, h5, hw, mul_pos hb hc,
      congrArg (fun z => b * z) h3, congrArg (fun z => b * z) hu,
      congrArg (fun z => c * z) hu]

/-- With c > 0, degree six and Q₁ = 0 give c(1-c) = (1-b)(1+b²).
    In particular c < b and then 1-c > 2(1-b). Degree eleven now forces
    Q₁₁ > 1-b, contrary to degree thirteen. -/
private lemma last {b c t u v w y z : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hv : 0 ≤ v) (hy : y ≤ 1)
    (hu : u + b = 1) (ht : t = 0 ∨ t = 1) (h3 : v + b * t + c = 1)
    (h4 : w + b * u + c * t = 1) (h6 : b * w + c * v = 1)
    (h11 : z + c * y + u = 1) (h13 : b * z + w ≤ 1) : False := by
  have hu0 : 0 < u := by linarith
  rcases ht with h | h
  · rw [h, mul_zero, add_zero] at h3 h4
    have heq : c * (1 - c) = u * (1 + b ^ 2) := by
      linear_combination h6 - b * h4 - c * h3 - hu
    have cb : c < b := by
      by_contra! hbc
      have sl : c * (1 - c) ≤ u := by
        have cl : c ≤ 1 := by linarith
        nlinarith only [mul_le_mul_of_nonneg_left (show 1 - c ≤ u by linarith) hc.le,
          mul_le_of_le_one_left hu0.le cl]
      nlinarith only [sl, heq, mul_pos hu0 (sq_pos_of_pos hb)]
    have c2 : 2 * c < 1 + b ^ 2 := by nlinarith [sq_nonneg (1-b)]
    have cl : 2 * u < 1 - c := by
      apply lt_of_mul_lt_mul_left _ hc.le
      nlinarith only [heq, mul_lt_mul_of_pos_left c2 hu0]
    have uz : u < z := by linarith [mul_le_of_le_one_right hc.le hy]
    linarith [mul_lt_mul_of_pos_left uz hb]
  · rw [h, mul_one] at h3 h4
    have vu : v ≤ u := by linarith
    have bw := mul_lt_of_lt_one_right hb (show w < 1 by linarith [mul_pos hb hu0])
    linarith [mul_le_of_le_one_left hv (show c ≤ 1 by linarith)]

end NonnegativeNine

open Polynomial NonnegativeNine
open OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro P Q hP hQ hp hq hp0 hq0 hd hR z1 z8 hb hb1
  obtain ⟨e1, e2, e3, e4, e5, e6, -, -, e9, -, e11, -, e13⟩ :=
    nine_eqs hP hp0 hq0 hd hR
  simp only [z1, z8, zero_mul, add_zero] at e1 e2 e3 e4 e5 e6 e9 e11 e13
  have hu := e2.resolve_left (add_pos_of_nonneg_of_pos (hq 2) hb).ne'
  have hu0 : 0 < Q.coeff 2 := by linarith only [hu, hb1]
  obtain ⟨q9, cs, da, ew, gu⟩ := saturated (hq 9) (mul_nonneg hb.le (hq 7))
    (mul_nonneg (hp 3) (hq 6)) (mul_nonneg (hp 4) (hq 5)) (mul_nonneg (hp 5) (hq 4))
    (mul_nonneg (hp 6) (hq 3)) (mul_nonneg (hp 7) (hq 2)) e9
  have z7 := (mul_eq_zero.mp gu).resolve_right hu0.ne'
  have h4 := e4.resolve_left (by
    linarith only [mul_pos hb hu0, hq 4, mul_nonneg (hp 3) (hq 1), hp 4])
  obtain ⟨hd1, hwd, -⟩ := fourth hb hb1 (hp 3) (hq 3) (hq 4) hu e1 e3 h4
  -- Apply the same coefficient identities at the leading end of the product.
  obtain ⟨hPr, hpr0, hdr, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
  obtain ⟨-, hqr0, -, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
  have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
  have hRr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨ (P.reverse * Q.reverse).coeff n = 1 := by
    intro n
    rw [← reverse_mul_of_domain, coeff_reverse]
    exact hR _
  obtain ⟨r1, -, r3, -, r5, -, -, -, r9, -, -, -, -⟩ :=
    nine_eqs hPr hpr0 hqr0 (hdr.trans hd) hRr
  rw [hd] at hcr
  simp only [hcr 1 (by decide), hcr 2 (by decide), hcr 3 (by decide),
    hcr 4 (by decide), hcr 5 (by decide), hcr 6 (by decide),
    hcr 7 (by decide), hcr 8 (by decide),
    Nat.reduceSub, z1, z7, z8, zero_mul, add_zero] at r1 r3 r5 r9
  obtain ⟨-, ea', -, cv', bu'⟩ := saturated (hqr 9) (mul_nonneg (hp 6) (hqr 6))
    (mul_nonneg (hp 5) (hqr 5)) (mul_nonneg (hp 4) (hqr 4)) (mul_nonneg (hp 3) (hqr 3))
    (le_refl 0) (mul_nonneg hb.le (hqr 2)) (by simpa only [add_zero] using r9)
  have qu' := (mul_eq_zero.mp bu').resolve_left hb.ne'
  rw [qu', mul_zero, add_zero] at r5
  have z5 := fifth hb hb1 (hp 3) (hp 4) (hp 5) (hq 3) hu e1 r1 e3 h4 e5 r5 ew da ea'
  simp only [z5, z7, zero_mul, add_zero] at e5 e6 e11 e13
  have pos : 0 < P.coeff 2 * Q.coeff 4 + P.coeff 4 * Q.coeff 2 := by
    rcases lt_or_eq_of_le (hq 4) with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos hb h) (mul_nonneg (hp 4) hu0.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hb.le (hq 4))
        (mul_pos (by linarith only [h, hwd]) hu0)
  have h6 := e6.resolve_left (by linarith only [pos, hq 6, hp 6, mul_nonneg (hp 3) (hq 3)])
  have hf1 : P.coeff 6 < 1 := by linarith only [pos, hq 6, h6, mul_nonneg (hp 3) (hq 3)]
  have z3 : P.coeff 3 = 0 := by
    by_contra ne
    have hc := lt_of_le_of_ne (hp 3) (Ne.symm ne)
    have qv' := (mul_eq_zero.mp cv').resolve_left ne
    have qs := (mul_eq_zero.mp cs).resolve_left ne
    have z6 : P.coeff 6 = 0 := by
      rw [qv', zero_add] at r3
      exact r3.resolve_right hf1.ne
    have h3 := e3.resolve_left (by linarith only [hc, hq 3, mul_nonneg hb.le (hq 1)])
    have h5 := e5.resolve_left (by
      linarith only [mul_pos hc hu0, hq 5, mul_nonneg hb.le (hq 3), mul_nonneg (hp 4) (hq 1)])
    have z4 := fourth_zero hb hb1 hc (hq 3) (hq 4) hu e1 h3 h4 h5 da
    simp only [qs, q9, z4, z6, zero_mul, mul_zero, zero_add, add_zero] at h4 h6 e11 e13
    have h11 := e11.resolve_left (by linarith only [hu0, hq 11, mul_nonneg hc.le (hq 8)])
    have h13 : P.coeff 2 * Q.coeff 11 + Q.coeff 4 ≤ 1 := by
      rcases e13 with h | h <;> linarith only [h, hq 13, mul_nonneg hc.le (hq 10)]
    have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by rw [mul_comm]; exact hR
    have hq8 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hP hq hp hRQ 8
    exact last hb hb1 hc (hq 3) hq8 hu e1 h3 h4 h6 h11 h13
  rcases lt_or_eq_of_le (hp 6) with h | h
  · exact Or.inr ⟨z1, z3, z5, z7, z8, h, hf1⟩
  · exact Or.inl ⟨z1, z3, z5, h.symm, z7, z8, hd1⟩

