import OMAStatements.S_oeis_a004825
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

-- Reduction oeis-a004825.R1 of A004825: Numbers that are the sum of at most 3 positive cubes.
-- Credit: @para1lel

namespace OMA.R_oeis_a004825_R1

open Filter Topology
open OMA.S_oeis_a004825 (rho cConst lcmUpTo dhlApprox sumAtMost3PosCubes)

/-- Reducing a triple modulo `M` gives exactly `q ^ 3` lifts modulo `M * q`. -/
def H1 : Prop := ∀ M q k : ℕ, 0 < M → 0 < q → k ∈ Finset.Icc 1 M →
  (∑ t ∈ Finset.range q, rho (k + M * t) (M * q)) = q ^ 3 * rho k M

open Classical in
/-- The finite-modulus Poisson model approximates the complementary observed density. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
  |1 - (((Finset.Icc 1 N).filter (fun n => n ∈ sumAtMost3PosCubes)).card : ℝ) / N -
    dhlApprox m| < ε

theorem sum_consecutive_blocks (f : ℕ → ℝ) (M q : ℕ) :
    (∑ k ∈ Finset.Icc 1 (M * q), f k) =
      ∑ t ∈ Finset.range q, ∑ k ∈ Finset.Icc 1 M, f (k + M * t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [← Finset.Ico_add_one_right_eq_Icc]
    rw [Finset.sum_Ico_add' f 1 (M + 1) (M * q)]
    rw [show M * (q + 1) + 1 = M + 1 + M * q by rw [Nat.mul_succ]; omega]
    rw [Nat.add_comm 1 (M * q)]
    exact (Finset.sum_Ico_consecutive f (by omega) (by omega)).symm

theorem exp_of_mean_le_mean_exp {q : ℕ} (hq : 0 < q) (g : ℕ → ℝ) :
    Real.exp ((∑ t ∈ Finset.range q, g t) / q) ≤
      (∑ t ∈ Finset.range q, Real.exp (g t)) / q := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hw : (∑ _ ∈ Finset.range q, (q : ℝ)⁻¹) = 1 := by
    simp [hq']
  have hj := ConvexOn.map_sum_le convexOn_exp (t := Finset.range q) (p := g)
    (w := fun _ => (q : ℝ)⁻¹) (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
  rw [div_eq_inv_mul, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
  simpa only [smul_eq_mul] using hj

theorem lcmUpTo_pos (m : ℕ) : 0 < lcmUpTo m := by
  refine Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun k hk => ?_)
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hk).1

theorem local_refinement (hcount : H1) {M q : ℕ} (hM : 0 < M) (hq : 0 < q) :
    (∑ k ∈ Finset.Icc 1 M, Real.exp (cConst * (rho k M : ℝ) / (M : ℝ)^2)) / M ≤
      (∑ j ∈ Finset.Icc 1 (M * q), Real.exp (cConst * (rho j (M * q) : ℝ) /
        ((M * q : ℕ) : ℝ)^2)) / (M * q : ℕ) := by
  let x (j : ℕ) := cConst * (rho j (M * q) : ℝ) / ((M * q : ℕ) : ℝ)^2
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hlocal (k : ℕ) (hk : k ∈ Finset.Icc 1 M) :
      Real.exp (cConst * (rho k M : ℝ) / (M : ℝ)^2) ≤
        (∑ t ∈ Finset.range q, Real.exp (x (k + M * t))) / q := by
    have h := exp_of_mean_le_mean_exp hq (fun t => x (k + M * t))
    have havg : (∑ t ∈ Finset.range q, x (k + M * t)) / q =
        cConst * (rho k M : ℝ) / (M : ℝ)^2 := by
      have hcast : (∑ t ∈ Finset.range q, (rho (k + M * t) (M * q) : ℝ)) =
          (q : ℝ)^3 * (rho k M : ℝ) := by exact_mod_cast hcount M q k hM hq hk
      simp only [x, Nat.cast_mul, ← Finset.sum_div, ← Finset.mul_sum, hcast]
      field_simp [hM'.ne', hq'.ne']
    rw [havg] at h
    exact h
  change (∑ k ∈ Finset.Icc 1 M, _) / M ≤ (∑ j ∈ Finset.Icc 1 (M * q), Real.exp (x j)) / _
  calc
    _ ≤ (∑ k ∈ Finset.Icc 1 M, (∑ t ∈ Finset.range q, Real.exp (x (k + M * t))) / q) / M :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hlocal) hM'.le
    _ = _ := by
      rw [← Finset.sum_div, div_div, Nat.cast_mul, mul_comm (q : ℝ),
        sum_consecutive_blocks (fun j => Real.exp (x j)) M q, Finset.sum_comm]

theorem dhlApprox_le_one (m : ℕ) : dhlApprox m ≤ 1 := by
  have hpos : 0 < lcmUpTo m := lcmUpTo_pos m
  have hpos' : (0 : ℝ) < lcmUpTo m := by exact_mod_cast hpos
  have hc : cConst ≤ 0 := by
    unfold cConst
    have hGamma := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hGamma.le _)) (by norm_num)
  unfold dhlApprox
  apply (div_le_iff₀ hpos').2
  rw [one_mul]
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 (lcmUpTo m), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg _)) (sq_nonneg _))
    _ = _ := by simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004825.main := by
  classical
  intro hcount happ
  have hmono : Monotone dhlApprox := by
    intro m n hmn
    obtain ⟨q, hq⟩ : lcmUpTo m ∣ lcmUpTo n :=
      Finset.lcm_mono (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans hmn⟩)
    have hqpos : 0 < q := by
      by_contra! hz
      have h := lcmUpTo_pos n
      rw [hq, Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at h
      omega
    unfold dhlApprox
    rw [hq]
    exact local_refinement hcount (lcmUpTo_pos m) hqpos
  let L := ⨆ m : ℕ, dhlApprox m
  have hL : Tendsto dhlApprox atTop (𝓝 L) :=
    tendsto_atTop_ciSup hmono ⟨1, by rintro _ ⟨m, rfl⟩; exact dhlApprox_le_one m⟩
  refine ⟨L, hL, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨m, hm, hclose⟩ := ((happ (ε / 2) (by positivity)).and
    (Metric.tendsto_nhds.1 hL (ε / 2) (by positivity))).exists
  filter_upwards [hm] with N hN
  rw [Real.dist_eq, abs_lt] at hclose ⊢
  rw [abs_lt] at hN
  constructor <;> linarith [hN.1, hN.2, hclose.1, hclose.2]

end OMA.R_oeis_a004825_R1
