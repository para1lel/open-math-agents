import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1

-- Credit: @para1lel
/-!
A node represents a whole progression a + b*k whose images are c + d*k.
One even/odd split of k lets us apply a shortcut step to both children.
We can prune a node as soon as the image has both smaller constant term
and no larger slope. After thirteen splits there are just eight values
left per unpruned node, checked individually in the kernel.
-/

open CollatzConjecture

namespace Progression

private def drops (target x : ℕ) : Prop := ∃ i : ℕ, collatzStep^[i] x < target

private def step (x : ℕ) : ℕ := x / 2 + x % 2 * (x + 1)

private theorem back {a x : ℕ} (h : drops a (step x)) : drops a x := by
  obtain ⟨i, hi⟩ := h
  by_cases hx : Even x
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply, collatzStep, if_pos hx]
    simpa only [step, Nat.even_iff.mp hx, zero_mul, add_zero] using hi
  · have ho : x % 2 = 1 := by rw [Nat.even_iff] at hx; omega
    have he : Even (3*x + 1) := Nat.even_iff.mpr (by omega)
    have hs : step x = (3*x + 1)/2 := by unfold step; rw [ho, one_mul]; omega
    refine ⟨i + 2, ?_⟩
    rw [Function.iterate_succ_apply, collatzStep, if_neg hx,
      Function.iterate_succ_apply, collatzStep, if_pos he, ← hs]
    exact hi

private def slope (x d : ℕ) : ℕ := (1 + 2 * (x % 2)) * d

private theorem affine (c d k : ℕ) : step (c + d*(2*k)) = step c + slope c d*k := by
  have e : c + d*(2*k) = c + 2*(d*k) := by ring
  rw [e, step, step, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.add_mul_mod_self_left]
  unfold slope
  ring

private def follow (a : ℕ) : ℕ → ℕ → Bool
  | 0, c => Nat.blt c a
  | t+1, c => Nat.blt c a || follow a t (step c)

private theorem follow_sound (a t c : ℕ) (h : follow a t c = true) : drops a c := by
  induction t generalizing c with
  | zero => exact ⟨0, Nat.blt_eq.mp h⟩
  | succ t ih =>
    rw [follow, Bool.or_eq_true] at h
    exact h.elim (fun e => ⟨0, Nat.blt_eq.mp e⟩) (fun e => back (ih _ e))

private def row : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n+1, a, b, c, d => follow a 200 c && row n (a+b) b (c+d) d

private theorem row_sound (n a b c d : ℕ) (h : row n a b c d = true) (k : ℕ) (hk : k < n) :
    drops (a+b*k) (c+d*k) := by
  induction n generalizing k a c with
  | zero => omega
  | succ n ih =>
    rw [row, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using follow_sound a 200 c h.1
    | succ k =>
      convert ih (a+b) (c+d) h.2 k (by omega) using 1 <;> ring

private def tree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, c, d => row 8 a b c d
  | n+1, a, b, c, d =>
    (Nat.blt c a && Nat.ble d b) ||
    (tree n a (2*b) (step c) (slope c d) &&
     tree n (a+b) (2*b) (step (c+d)) (slope (c+d) d))

private theorem tree_sound (n a b c d : ℕ) (h : tree n a b c d = true)
    (k : ℕ) (hk : k < 2^n * 8) : drops (a+b*k) (c+d*k) := by
  induction n generalizing a b c d k with
  | zero => exact row_sound 8 a b c d h k (by simpa using hk)
  | succ n ih =>
    rw [tree, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hac,hdb⟩ | ⟨he,ho⟩
    · exact ⟨0, Nat.add_lt_add_of_lt_of_le (Nat.blt_eq.mp hac)
        (Nat.mul_le_mul_right _ (Nat.ble_eq.mp hdb))⟩
    rw [pow_succ] at hk
    apply back
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul, affine, show a+b*(2*j) = a+2*b*j by ring]
      exact ih _ _ _ _ he j (by omega)
    · rw [show c+d*(2*j+1) = c+d+d*(2*j) by ring, affine,
          show a+b*(2*j+1) = a+b+2*b*j by ring]
      exact ih _ _ _ _ ho j (by omega)

private theorem block {a n : ℕ} (h : tree 13 a 1 a 1 = true)
    (h₁ : a ≤ n) (h₂ : n < a + 65536) : drops n n := by
  have e : a+1*(n-a) = n := by omega
  have hk : n-a < 2^13 * 8 := by norm_num; omega
  have h' := tree_sound 13 a 1 a 1 h (n-a) hk
  rwa [e] at h'

set_option maxHeartbeats 3000000 in
private theorem c0 : tree 13 2735000 1 2735000 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c1 : tree 13 2800536 1 2800536 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c2 : tree 13 2866072 1 2866072 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c3 : tree 13 2931608 1 2931608 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c4 : tree 13 2997144 1 2997144 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c5 : tree 13 3062680 1 3062680 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c6 : tree 13 3128216 1 3128216 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c7 : tree 13 3193752 1 3193752 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c8 : tree 13 3259288 1 3259288 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c9 : tree 13 3324824 1 3324824 1 = true := by decide +kernel

private theorem interval (n : ℕ) (hl : 2735000 ≤ n) (hu : n < 3350000) : drops n n := by
  by_cases h0 : n < 2800536
  · exact block c0 (by omega) h0
  by_cases h1 : n < 2866072
  · exact block c1 (by omega) h1
  by_cases h2 : n < 2931608
  · exact block c2 (by omega) h2
  by_cases h3 : n < 2997144
  · exact block c3 (by omega) h3
  by_cases h4 : n < 3062680
  · exact block c4 (by omega) h4
  by_cases h5 : n < 3128216
  · exact block c5 (by omega) h5
  by_cases h6 : n < 3193752
  · exact block c6 (by omega) h6
  by_cases h7 : n < 3259288
  · exact block c7 (by omega) h7
  by_cases h8 : n < 3324824
  · exact block c8 (by omega) h8
  exact block c9 (by omega) (by omega)

end Progression

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro n hl hu _
  exact Progression.interval n hl hu

