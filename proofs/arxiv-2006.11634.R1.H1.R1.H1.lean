import OMAReductions.R_arxiv_2006_11634_R1_H1_R1

-- Step arxiv-2006.11634.R1.H1.R1.H1: hypothesis H1 of reduction arxiv-2006.11634.R1.H1.R1
-- Credit: @para1lel
-- We propagate intervals forward, as in the interval method of Brier,
-- Géraud-Stewart and Naccache, arXiv:2006.11634. To certify a return it
-- suffices to stop at the first image contained below 4.

namespace FractionalDescent

open OMA.S_arxiv_2006_11634 OMA.R_arxiv_2006_11634_R1

-- The interval is l ≤ 2*d*x < u. Its first piece ends at the next
-- half-integer boundary t or at u. The next iterate on the piece has
-- denominator 4*d. If the interval continues beyond t, check its tail too.
private def cover : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | n+1, d, l, u =>
    if u ≤ 8*d then true else
      let m := l / (2*d) * (2*d) + d
      let t := if l < m then m else m + d
      let image := fun a => if l < m then a else 3*a + 2*d
      cover n (2*d) (image l) (image (min u t)) &&
        (decide (u ≤ t) || cover n d t u)

private lemma sound (n d l u : ℕ) (hd : 0 < d) (h : cover n d l u = true)
    (x : ℝ) (hl : l ≤ 2*(d:ℝ)*x) (hu : 2*(d:ℝ)*x < u) :
    ∃ k : ℕ, step^[k] x ≤ 4 := by
  induction n generalizing d l u x with
  | zero => simp [cover] at h
  | succ n ih =>
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [cover] at h
    split at h
    · rename_i stop
      have bound : (u : ℝ) ≤ 8*d := by exact_mod_cast stop
      refine ⟨0, le_of_mul_le_mul_left ?_ hd'⟩
      rw [Function.iterate_zero_apply]
      linarith
    let z := l / (2*d)
    let m := z * (2*d) + d
    let t := if l < m then m else m + d
    let image := fun a => if l < m then a else 3*a + 2*d
    change (cover n (2*d) (image l) (image (min u t)) &&
      (decide (u ≤ t) || cover n d t u)) = true at h
    obtain ⟨first, tail⟩ := Bool.and_eq_true_iff.mp h
    by_cases ht : 2*(d:ℝ)*x < t
    · have both : 2*(d:ℝ)*x < (min u t : ℕ) := by
        rw [Nat.cast_min]
        exact lt_min hu ht
      have base : (z:ℝ) * (2*d) ≤ l := by exact_mod_cast Nat.div_mul_le_self l (2*d)
      have stepBounds : (image l : ℝ) ≤ 2*((2*d : ℕ):ℝ)*step x ∧
          2*((2*d : ℕ):ℝ)*step x < image (min u t) := by
        have hm : (m:ℝ) = z * (2*(d:ℝ)) + d := by simp [m]
        by_cases low : l < m
        · have top : 2*(d:ℝ)*x < m := by simpa [t, low] using ht
          have he : step x = x/2 := by
            apply lower_branch (z : ℤ) <;> push_cast
            · apply le_of_mul_le_mul_left _ hd'
              linarith
            · apply lt_of_mul_lt_mul_left _ hd'.le
              linarith
          simp only [image, if_pos low, he, Nat.cast_mul, Nat.cast_ofNat]
          constructor <;> linarith
        · have mid : (m:ℝ) ≤ l := by exact_mod_cast le_of_not_gt low
          have top : 2*(d:ℝ)*x < (m:ℝ) + d := by simpa [t, low] using ht
          have he : step x = (3*x+1)/2 := by
            apply upper_branch (z : ℤ) <;> push_cast
            · apply le_of_mul_le_mul_left _ hd'
              linarith
            · apply lt_of_mul_lt_mul_left _ hd'.le
              linarith
          simp only [image, if_neg low, he, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
          constructor <;> linarith
      obtain ⟨k, hk⟩ := ih _ _ _ (by positivity) first (step x) stepBounds.1 stepBounds.2
      exact ⟨k+1, by rw [Function.iterate_succ_apply]; exact hk⟩
    · have htu : t < u := by exact_mod_cast lt_of_le_of_lt (le_of_not_gt ht) hu
      have rest : cover n d t u = true := by simpa [htu.not_ge] using tail
      exact ih _ _ _ hd rest x (le_of_not_gt ht) hu

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma checked : cover 801 1 10 104 = true := by decide +kernel

theorem bounded (x : ℝ) (hl : 5 ≤ x) (hu : x < 52) : ∃ k : ℕ, step^[k] x ≤ 4 :=
  sound _ _ _ _ (by decide) checked x (by norm_num; linarith) (by norm_num; linarith)

end FractionalDescent

theorem OMA.solution : OMA.R_arxiv_2006_11634_R1_H1_R1.H1 := by
  intro x hl hu _ _
  exact FractionalDescent.bounded x hl hu

