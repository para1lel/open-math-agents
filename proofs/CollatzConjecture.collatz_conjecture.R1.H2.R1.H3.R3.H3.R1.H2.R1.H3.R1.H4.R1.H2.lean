import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1

-- Credit: @para1lel
/-!
A node represents a whole progression a + b*k whose images are c + d*k.
One even/odd split of k lets us apply a shortcut step to both children.
We can prune a node as soon as the image has both smaller constant term
and no larger slope. After fourteen splits ten values remain
per unpruned node. For those values we progress six shortcut steps
at a time with a table of verified affine coefficients, indexed by the
low six bits of the current value. The kernel checks up to 35 such jumps.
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

private theorem back_iter {a x : ℕ} (t : ℕ) (h : drops a (step^[t] x)) : drops a x := by
  induction t generalizing x with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    exact back (ih h)

private def scale : ℕ → ℕ → ℕ → ℕ
  | 0, _, d => d
  | n+1, c, d => scale n (step c) (slope c d)

private theorem composed (t c d k : ℕ) :
    step^[t] (c + d*(2^t*k)) = step^[t] c + scale t c d*k := by
  induction t generalizing c d with
  | zero => simp [scale]
  | succ t ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply, affine,
        Function.iterate_succ_apply, ih, scale]

-- Each residue contributes a packed intercept and multiplier, both checked below.
private def table : ℕ :=
  14833563229522384648192733038039091554955230652623994157248870434551670962303070407427612770957276008444860130588764362555486752328113845989675161364550857762039857013045208535599902871547466776173800820248131917351320877578254749858303345160245616485233756742563948618528558879370874113735469490777513476550295570426665586038916454750715445450203049311063215757041135040549340924871680

private def chunk (r : ℕ) : ℕ := table >>> (20*r)

private theorem checked : ∀ r : Fin 64,
    chunk r % 1024 = step^[6] r.val ∧ (chunk r / 1024) % 1024 = scale 6 r 1 := by decide +kernel

private def jump (x : ℕ) : ℕ :=
  let p := chunk (x % 64)
  p % 1024 + p / 1024 % 1024 * (x / 64)

private theorem jump_eq (x : ℕ) : jump x = step^[6] x := by
  have h := checked ⟨x % 64, Nat.mod_lt _ (by decide)⟩
  have e := composed 6 (x % 64) 1 (x / 64)
  rw [one_mul, show 2^6 = (64 : ℕ) by decide, Nat.mod_add_div] at e
  unfold jump
  exact (congrArg₂ (· + ·) h.1 (congrArg (· * (x / 64)) h.2)).trans e.symm

private def follow (a : ℕ) : ℕ → ℕ → Bool
  | 0, c => Nat.blt c a
  | t+1, c => Nat.blt c a || follow a t (jump c)

private theorem follow_sound (a t c : ℕ) (h : follow a t c = true) : drops a c := by
  induction t generalizing c with
  | zero => exact ⟨0, Nat.blt_eq.mp h⟩
  | succ t ih =>
    rw [follow, Bool.or_eq_true] at h
    exact h.elim (fun e => ⟨0, Nat.blt_eq.mp e⟩) (fun e => back_iter 6 (by rw [← jump_eq]; exact ih _ e))

private def row : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n+1, a, b, c, d => follow a 35 c && row n (a+b) b (c+d) d

private theorem row_sound (n a b c d : ℕ) (h : row n a b c d = true) (k : ℕ) (hk : k < n) :
    drops (a+b*k) (c+d*k) := by
  induction n generalizing k a c with
  | zero => omega
  | succ n ih =>
    rw [row, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using follow_sound a _ c h.1
    | succ k =>
      convert ih (a+b) (c+d) h.2 k (by omega) using 1 <;> ring

private def tree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, c, d => row 10 a b c d
  | n+1, a, b, c, d =>
    (Nat.blt c a && Nat.ble d b) ||
    (tree n a (2*b) (step c) (slope c d) &&
     tree n (a+b) (2*b) (step (c+d)) (slope (c+d) d))

private theorem tree_sound (n a b c d : ℕ) (h : tree n a b c d = true)
    (k : ℕ) (hk : k < 2^n * 10) : drops (a+b*k) (c+d*k) := by
  induction n generalizing a b c d k with
  | zero => exact row_sound 10 a b c d h k (by simpa using hk)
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

private theorem block {a n : ℕ} (h : tree 14 a 1 a 1 = true)
    (h₁ : a ≤ n) (h₂ : n < a + 163840) : drops n n := by
  have e : a+1*(n-a) = n := by omega
  have hk : n-a < 2^14 * 10 := by norm_num; omega
  have h' := tree_sound 14 a 1 a 1 h (n-a) hk
  rwa [e] at h'

set_option maxHeartbeats 3000000 in
private theorem c0 : tree 14 2120000 1 2120000 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c1 : tree 14 2283840 1 2283840 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c2 : tree 14 2447680 1 2447680 1 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem c3 : tree 14 2571160 1 2571160 1 = true := by decide +kernel

private theorem interval (n : ℕ) (hl : 2120000 ≤ n) (hu : n < 2735000) : drops n n := by
  by_cases h0 : n < 2283840
  · exact block c0 (by omega) h0
  by_cases h1 : n < 2447680
  · exact block c1 (by omega) h1
  by_cases h2 : n < 2611520
  · exact block c2 (by omega) h2
  exact block c3 (by omega) hu

end Progression

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro n hl hu _
  exact Progression.interval n hl hu

