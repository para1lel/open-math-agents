import OMAStatements.S_mo_365805

open Real Set OMA.S_mo_365805

namespace OMA.R_mo_365805_R1

private theorem angular_periodic (R s r : ℝ) : Function.Periodic (A R s r) (2 * π) := by
  intro a
  unfold A
  rw [show a + 2 * π + s = (a + s) + 2 * π by ring]
  simp only [cos_add_two_pi, sin_add_two_pi]

private theorem radial_even (R s : ℝ) : G (-R) s = G R s := by
  have h (r : ℝ) : (∫ a in (0 : ℝ)..(2 * π), A (-R) s r a) =
      ∫ a in (0 : ℝ)..(2 * π), A R s r a := by
    have he (a : ℝ) : A (-R) s r a = A R s r (a + π) := by
      unfold A
      rw [show a + π + s = (a + s) + π by ring]
      simp only [cos_add_pi, sin_add_pi, neg_sq]
      congr 2 <;> ring
    simp_rw [he]
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (2 * π) π] using (angular_periodic R s r).intervalIntegral_add_eq π 0
  simp only [G, neg_sq, h]

private theorem phase_periodic (R : ℝ) : Function.Periodic (G R) π := by
  intro s
  have h (r a : ℝ) : A R (s + π) r a = A R s r a := by
    unfold A
    rw [← add_assoc]
    simp only [cos_add_pi, sin_add_pi, neg_sq]
    congr 2
    ring
  simp only [G, h]

private theorem phase_even (R s : ℝ) : G R (-s) = G R s := by
  have h (r : ℝ) : (∫ a in (0 : ℝ)..(2 * π), A R (-s) r a) =
      ∫ a in (0 : ℝ)..(2 * π), A R s r a := by
    have he (a : ℝ) : A R (-s) r a = A R s r (2 * π - a) := by
      unfold A
      rw [show 2 * π - a + s = 2 * π - (a + -s) by ring]
      simp only [cos_neg, cos_two_pi_sub, sin_two_pi_sub, neg_sq]
    simp_rw [he]
    rw [intervalIntegral.integral_comp_sub_left]
    simp
  simp only [G, h]

private theorem center_phase (s : ℝ) : G 0 s = G 0 0 := by
  have h (r : ℝ) : (∫ a in (0 : ℝ)..(2 * π), A 0 s r a) =
      ∫ a in (0 : ℝ)..(2 * π), A 0 0 r a := by
    have he (a : ℝ) : A 0 s r a = A 0 0 r (a + s) := by simp [A]
    simp_rw [he]
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (2 * π) s] using (angular_periodic 0 0 r).intervalIntegral_add_eq s 0
  simp only [G, h]

private theorem quadrant_phase (s : ℝ) : ∃ t ∈ Icc (0 : ℝ) (π / 2), ∀ R : ℝ, G R s = G R t := by
  let u := toIcoMod pi_pos (-(π / 2)) s
  have hu := toIcoMod_mem_Ico pi_pos (-(π / 2)) s
  have he := toIcoMod_add_toIcoDiv_zsmul pi_pos (-(π / 2)) s
  have hu' : u ∈ Icc (-(π / 2)) (π / 2) := by
    constructor
    · exact hu.1
    · change u ≤ π / 2
      have hh := hu.2
      change u < -(π / 2) + π at hh
      linarith
  refine ⟨|u|, ⟨abs_nonneg _, abs_le.mpr hu'⟩, fun R => ?_⟩
  have hperiod : G R s = G R u := by
    nth_rw 1 [← he]
    exact ((phase_periodic R).zsmul (toIcoDiv pi_pos (-(π / 2)) s)) u
  rw [hperiod]
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, phase_even]

/-- Local concavity on a symmetric radius interval, for phases in one quadrant. -/
def H1 : Prop :=
  ∀ s ∈ Icc (0 : ℝ) (π / 2), ConcaveOn ℝ (Icc (-(1 / 16 : ℝ)) (1 / 16)) (fun R => G R s)

/-- A rational upper bound in the middle radius range. -/
def H2 : Prop :=
  ∀ s ∈ Icc (0 : ℝ) (π / 2), ∀ R ∈ Icc (1 / 16 : ℝ) (29 / 50), G R s ≤ 330559 / 50000

/-- The same rational upper bound in the outer radius range. -/
def H3 : Prop :=
  ∀ s ∈ Icc (0 : ℝ) (π / 2), ∀ R ∈ Ico (29 / 50 : ℝ) 1, G R s ≤ 330559 / 50000

/-- The center value dominates the rational threshold. -/
def H4 : Prop := 330559 / 50000 ≤ G 0 0

/-- The radius thresholds and rational certificate bound are from @jdnsjxhbsjdhj’s
notes on the problem desk. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_365805.main := by
  intro hlocal hmiddle houter hcenter R s hR₀ hR₁
  obtain ⟨t, ht, ht'⟩ := quadrant_phase s
  rw [ht' R, center_phase]
  by_cases hsmall : R ≤ 1 / 16
  · have hm : -R ∈ Icc (-(1 / 16 : ℝ)) (1 / 16) := ⟨by linarith, by linarith⟩
    have hp : R ∈ Icc (-(1 / 16 : ℝ)) (1 / 16) := ⟨by linarith, hsmall⟩
    have hconc : ConcaveOn ℝ (Icc (-(1 / 16 : ℝ)) (1 / 16)) (fun x => G x t) := hlocal t ht
    have hc : (1 / 2 : ℝ) • G (-R) t + (1 / 2 : ℝ) • G R t ≤
        G ((1 / 2 : ℝ) • (-R) + (1 / 2 : ℝ) • R) t :=
      hconc.2 hm hp (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul, radial_even, show (1 / 2 : ℝ) * -R + 1 / 2 * R = 0 by ring] at hc
    rw [center_phase] at hc
    linarith
  · by_cases hmid : R ≤ 29 / 50
    · exact (hmiddle t ht R ⟨(lt_of_not_ge hsmall).le, hmid⟩).trans hcenter
    · rcases hR₁.eq_or_lt with rfl | hR₁'
      · have hg : G 1 t = 0 := by simp [G]
        rw [hg]
        exact (by norm_num : (0 : ℝ) ≤ 330559 / 50000).trans hcenter
      · exact (houter t ht R ⟨(lt_of_not_ge hmid).le, hR₁'⟩).trans hcenter

end OMA.R_mo_365805_R1
