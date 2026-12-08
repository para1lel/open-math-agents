import OMAReductions.R_oeis_a337020_R2

namespace OMA.R_oeis_a337020_R2_H2_R1

open OMA.S_oeis_a337020

private def squareClose (k : ℕ) (d : ℝ) : Prop :=
  ∀ (x y : Fin k → Set.Icc (0 : ℝ) 1), ∃ i j, i ≠ j ∧
    ((x i : ℝ) - x j)^2 + ((y i : ℝ) - y j)^2 ≤ d^2

private noncomputable def centerSide (n : ℕ) : ℝ := Real.sqrt (3141593 * (n : ℝ) / 1000000) - 2

private theorem expandedBound {u v q r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (h : u^2 + v^2 ≤ q^2) (hr : q + 2 ≤ r) : (u + 1)^2 + (v + 1)^2 ≤ r^2 := by
  have huq : u ≤ q := (sq_le_sq₀ hu hq).mp (by nlinarith [sq_nonneg v])
  have hvq : v ≤ q := (sq_le_sq₀ hv hq).mp (by nlinarith [sq_nonneg u])
  calc
    (u + 1)^2 + (v + 1)^2 ≤ (q + 2)^2 := by nlinarith
    _ ≤ r^2 := (sq_le_sq₀ (by positivity) (by linarith)).mpr hr

private theorem fromSquare {n k : ℕ} (hn : 40 ≤ n) {d : ℝ} (hd : 0 ≤ d)
    (hstrict : d * centerSide n < 2) (hclose : squareClose k d) :
    ∃ m B : ℕ, 0 < m ∧ 3141593*n*m^2 < 1000000*(B+1+2*m)^2 ∧
      ∀ g : Fin k → Fin (B+1) × Fin (B+1), ∃ i j, i ≠ j ∧
        (|((g i).1.val:ℤ)-(g j).1.val|+1)^2 +
        (|((g i).2.val:ℤ)-(g j).2.val|+1)^2 ≤ (2*(m:ℤ))^2 := by
  have hnr : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hsquare := Real.sq_sqrt (show 0 ≤ 3141593 * (n : ℝ) / 1000000 by positivity)
  have hs : 0 ≤ centerSide n := by
    unfold centerSide
    have hsq : (2 : ℝ)^2 ≤ Real.sqrt (3141593 * (n : ℝ) / 1000000)^2 := by
      rw [hsquare]
      linarith
    exact sub_nonneg.mpr ((sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp hsq)
  have hmargin : 0 < 2 - d * centerSide n := sub_pos.mpr hstrict
  obtain ⟨m, hm⟩ := exists_nat_gt ((d + 2) / (2 - d * centerSide n))
  have hmreal : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hbudget := (div_lt_iff₀ hmargin).mp hm
  let B := ⌊(m : ℝ) * centerSide n⌋₊
  let T : ℝ := (B : ℝ) + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hupper : (m : ℝ) * centerSide n < T := Nat.lt_floor_add_one _
  have hlower : T ≤ (m : ℝ) * centerSide n + 1 := by
    change (B : ℝ) + 1 ≤ (m : ℝ) * centerSide n + 1
    have hf : (B : ℝ) ≤ (m : ℝ) * centerSide n :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hs)
    linarith
  have hfit : 3141593*n*m^2 < 1000000*(B+1+2*m)^2 := by
    have hleft : 0 ≤ (m : ℝ) * Real.sqrt (3141593 * (n : ℝ) / 1000000) := by positivity
    have hright : (m : ℝ) * Real.sqrt (3141593 * (n : ℝ) / 1000000) < T + 2*m := by
      dsimp [centerSide] at hupper
      linarith
    have hw := (sq_lt_sq₀ hleft (lt_of_le_of_lt hleft hright).le).mpr hright
    rw [mul_pow, hsquare] at hw
    change (m : ℝ)^2 * (3141593 * n / 1000000) < ((B : ℝ) + 1 + 2*m)^2 at hw
    exact_mod_cast (show 3141593 * (n : ℝ) * (m : ℝ)^2 <
      1000000 * ((B : ℝ) + 1 + 2*m)^2 by linarith)
  refine ⟨m, B, by exact_mod_cast hmreal, hfit, ?_⟩
  intro g
  let scale (v : Fin (B+1)) : Set.Icc (0 : ℝ) 1 :=
    ⟨(v.val : ℝ) / T, by
      have hv : (v.val : ℝ) < T := by dsimp [T]; exact_mod_cast v.isLt
      exact ⟨by positivity, (div_le_one hT).mpr hv.le⟩⟩
  obtain ⟨i, j, hij, hdij⟩ := hclose (fun i => scale (g i).1) (fun i => scale (g i).2)
  let u : ℝ := |((g i).1.val : ℝ) - (g j).1.val|
  let v : ℝ := |((g i).2.val : ℝ) - (g j).2.val|
  have hdist : u^2 + v^2 ≤ (d*T)^2 := by
    change (((g i).1.val : ℝ) / T - ((g j).1.val : ℝ) / T)^2 +
      (((g i).2.val : ℝ) / T - ((g j).2.val : ℝ) / T)^2 ≤ d^2 at hdij
    rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div,
      div_le_iff₀ (pow_pos hT 2)] at hdij
    simpa only [u, v, sq_abs, mul_pow] using hdij
  have hround : d*T + 2 ≤ 2*m := by
    have hw := mul_le_mul_of_nonneg_left hlower hd
    linarith
  have hout := expandedBound (u := u) (v := v) (abs_nonneg _) (abs_nonneg _)
    (mul_nonneg hd hT.le) hdist hround
  refine ⟨i, j, hij, ?_⟩
  dsimp only [u, v] at hout
  exact_mod_cast hout

/-- Markót's rigorous upper bound for 32 points in the unit square. -/
def H1 : Prop := squareClose 32 (2132 / 10000)

/-- Strict upper bounds on the minimum pair distance for the next fifteen instances. -/
def H2 : Prop := ∀ n : ℕ, 42 ≤ n → n ≤ 56 →
  ∃ d : ℝ, 0 ≤ d ∧ d * centerSide n < 2 ∧ squareClose (vals.getD (n - 40) 0 + 1) d

/-- Strict upper bounds on the minimum pair distance for the final fourteen instances. -/
def H3 : Prop := ∀ n : ℕ, 57 ≤ n → n ≤ 70 →
  ∃ d : ℝ, 0 ≤ d ∧ d * centerSide n < 2 ∧ squareClose (vals.getD (n - 40) 0 + 1) d

theorem main : H1 → H2 → H3 → OMA.R_oeis_a337020_R2.H2 := by
  intro h1 h2 h3 n hn h70
  suffices ∃ d : ℝ, 0 ≤ d ∧ d * centerSide n < 2 ∧ squareClose (vals.getD (n - 40) 0 + 1) d by
    obtain ⟨d, hd, hstrict, hclose⟩ := this
    exact fromSquare hn hd hstrict hclose
  by_cases h41 : n ≤ 41
  · refine ⟨2132 / 10000, by norm_num, ?_, ?_⟩
    · have hnr : (n : ℝ) ≤ 41 := by exact_mod_cast h41
      have hsq := Real.sq_sqrt (show 0 ≤ 3141593 * (n : ℝ) / 1000000 by positivity)
      have hx : Real.sqrt (3141593 * (n : ℝ) / 1000000) < 1138 / 100 := by
        have hlt : 3141593 * (n : ℝ) / 1000000 < (1138 / 100 : ℝ)^2 := by linarith
        exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rwa [hsq])
      unfold centerSide
      linarith
    · interval_cases n <;> exact h1
  · by_cases h56 : n ≤ 56
    · exact h2 n (by omega) h56
    · exact h3 n (by omega) h70

end OMA.R_oeis_a337020_R2_H2_R1
