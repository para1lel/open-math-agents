import OMAStatements.S_mo_440253

-- Reduction mo-440253.R1 of Can every homeomorphism of the 4-ball fixing the boundary be approximated by diffeomorphisms smoothly isotopic to the identity?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_440253_R1

open Set OMA.S_mo_440253
open scoped ContDiff

/-- Cancel the initial, small dilation conjugate to obtain a smooth isotopy starting at the
identity. The correction moves each point by at most twice the dilation radius. -/
private theorem isotope_approximation (f g : E → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgf : Function.LeftInverse g f) (hfg : Function.LeftInverse f g)
    (hfix : ∀ x : E, 1 ≤ ‖x‖ → f x = x) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ F G : ℝ × E → E, IsRelativeIsotopy F G ∧
      ∀ x : ball, dist (F (1, (x : E))) (f x) ≤ 2 * a := by
  let scale (u : ℝ) (k : E → E) (x : E) : E := u • k (u⁻¹ • x)
  have hgfix (x : E) (hx : 1 ≤ ‖x‖) : g x = x := by
    simpa only [hfix x hx] using hgf x
  have scale_inv (u : ℝ) (hu : u ≠ 0) (k l : E → E) (h : Function.LeftInverse l k) :
      Function.LeftInverse (scale u l) (scale u k) := by
    intro x
    simp only [scale, smul_smul, inv_mul_cancel₀ hu, one_smul]
    rw [h (u⁻¹ • x), smul_smul, mul_inv_cancel₀ hu, one_smul]
  have scale_fix (u : ℝ) (hu : 0 < u) (k : E → E)
      (hk : ∀ x : E, 1 ≤ ‖x‖ → k x = x) (x : E) (hx : u ≤ ‖x‖) :
      scale u k x = x := by
    have hy : 1 ≤ ‖u⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), le_inv_mul_iff₀ hu, mul_one]
      exact hx
    simp only [scale, hk _ hy, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
  have mem_ball (x : E) : x ∈ ball ↔ ‖x‖ ≤ 1 := by
    simp only [ball, Metric.mem_closedBall, dist_zero_right]
  have scale_maps (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (k l : E → E)
      (hl : ∀ x : E, 1 ≤ ‖x‖ → l x = x) (h : Function.LeftInverse l k) :
      MapsTo (scale u k) ball ball := by
    intro x hx
    rw [mem_ball] at hx ⊢
    by_contra! big
    have heq := scale_fix u hu l hl (scale u k x) (hu1.trans big.le)
    rw [scale_inv u hu.ne' k l h x] at heq
    rw [← heq] at big
    exact (not_lt_of_ge hx) big
  let radius (t : ℝ) := a + (1 - a) * t
  have radius_pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < radius t :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg (sub_nonneg.mpr ha1) ht.1)
  have radius_le (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : radius t ≤ 1 := by
    dsimp [radius]
    have h := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr ha1)
    linarith
  have radius_zero : radius 0 = a := by simp [radius]
  have radius_one : radius 1 = 1 := by simp [radius]
  let F (z : ℝ × E) : E := scale a g (scale (radius z.1) f z.2)
  let G (z : ℝ × E) : E := scale (radius z.1) g (scale a f z.2)
  let domain := Icc (0 : ℝ) 1 ×ˢ ball
  have hr : ContDiffOn ℝ ∞ (fun z : ℝ × E => radius z.1) domain :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).contDiffOn
  have hrInv : ContDiffOn ℝ ∞ (fun z : ℝ × E => (radius z.1)⁻¹) domain :=
    hr.inv fun z hz => (radius_pos z.1 hz.1).ne'
  have scaled_smooth (k : E → E) (hk : ContDiff ℝ ∞ k) :
      ContDiff ℝ ∞ (scale a k) := by
    change ContDiff ℝ ∞ (fun x : E => a • k (a⁻¹ • x))
    have hIn : ContDiff ℝ ∞ (fun x : E => a⁻¹ • x) := contDiff_id.const_smul a⁻¹
    exact (hk.comp hIn).const_smul a
  have hF : ContDiffOn ℝ ∞ F domain := by
    exact (scaled_smooth g hg).comp_contDiffOn
      (hr.smul (hf.comp_contDiffOn (hrInv.smul contDiff_snd.contDiffOn)))
  have hG : ContDiffOn ℝ ∞ G domain := by
    exact hr.smul (hg.comp_contDiffOn
      (hrInv.smul ((scaled_smooth f hf).comp contDiff_snd).contDiffOn))
  refine ⟨F, G, ⟨hF, hG, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht x hx
    have hp := radius_pos t ht
    have hl := radius_le t ht
    refine ⟨scale_maps a ha ha1 g f hfix hfg (scale_maps _ hp hl f g hgfix hgf hx),
      scale_maps _ hp hl g f hfix hfg (scale_maps a ha ha1 f g hgfix hgf hx), ?_, ?_⟩
    · dsimp only [F, G]
      rw [scale_inv a ha.ne' g f hfg, scale_inv _ hp.ne' f g hgf]
    · dsimp only [F, G]
      rw [scale_inv _ hp.ne' g f hfg, scale_inv a ha.ne' f g hgf]
  · intro t ht x hx
    have hx1 : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
    dsimp only [F]
    rw [scale_fix _ (radius_pos t ht) f hfix x (hx1 ▸ radius_le t ht),
      scale_fix a ha g hgfix x (hx1 ▸ ha1)]
  · intro x _
    dsimp only [F]
    rw [radius_zero, scale_inv a ha.ne' f g hgf]
  · intro x
    have scale_one (y : E) : scale 1 f y = f y := by simp [scale]
    dsimp only [F]
    rw [radius_one, scale_one]
    set y := f (x : E)
    by_cases hlarge : a ≤ ‖y‖
    · rw [scale_fix a ha g hgfix y hlarge, dist_self]
      positivity
    · have hy : ‖y‖ ≤ a := le_of_lt (lt_of_not_ge hlarge)
      have hz : a⁻¹ • y ∈ ball := by
        rw [mem_ball, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
          inv_mul_le_iff₀ ha, mul_one]
        exact hy
      have hgy : ‖g (a⁻¹ • y)‖ ≤ 1 := by
        have hz' := (mem_ball _).mp (scale_maps 1 zero_lt_one le_rfl g f hfix hfg hz)
        simpa [scale] using hz'
      have hs : ‖scale a g y‖ ≤ a := by
        change ‖a • g (a⁻¹ • y)‖ ≤ a
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hgy ha.le
      calc
        dist (scale a g y) y ≤ ‖scale a g y‖ + ‖y‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * a := by linarith

/-- A relative homeomorphism can be uniformly approximated by an ambient homeomorphism
whose support lies in a smaller ball. -/
def H1 : Prop :=
  ∀ h : ball ≃ₜ ball, (∀ x : ball, ‖(x : E)‖ = 1 → h x = x) →
    ∀ δ : ℝ, 0 < δ → ∃ (k : E ≃ₜ E) (r : ℝ), 0 < r ∧ r < 1 ∧
      (∀ x : E, r ≤ ‖x‖ → k x = x) ∧
        ∀ x : ball, dist (k x) (h x : E) < δ

/-- An interior-supported homeomorphism admits smooth ambient approximants with smooth
inverses that fix the exterior of the unit ball pointwise. -/
def H2 : Prop :=
  ∀ (k : E ≃ₜ E) (r : ℝ), 0 < r → r < 1 → (∀ x : E, r ≤ ‖x‖ → k x = x) →
    ∀ δ : ℝ, 0 < δ → ∃ f g : E → E,
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ Function.LeftInverse g f ∧
        Function.LeftInverse f g ∧ (∀ x : E, 1 ≤ ‖x‖ → f x = x) ∧
          ∀ x : ball, dist (f x) (k x) < δ

theorem main : H1 → H2 → type_of% @OMA.S_mo_440253.main := by
  intro hLocalize hSmooth h hBoundary ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨k, r, hr, hr1, hFixed, hNear⟩ := hLocalize h hBoundary (ε / 3) hδ
  obtain ⟨f, g, hf, hg, hgf, hfg, hfix, hApprox⟩ := hSmooth k r hr hr1 hFixed (ε / 3) hδ
  let a := min 1 (ε / 8)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have haε : a ≤ ε / 8 := min_le_right _ _
  obtain ⟨F, G, hIsotopy, hTimeOne⟩ := isotope_approximation f g hf hg hgf hfg hfix a ha ha1
  refine ⟨F, G, hIsotopy, fun x => ?_⟩
  calc
    dist (F (1, (x : E))) (h x : E) ≤
        dist (F (1, (x : E))) (f x) + dist (f x) (h x : E) := dist_triangle _ _ _
    _ ≤ dist (F (1, (x : E))) (f x) + (dist (f x) (k x) + dist (k x) (h x : E)) :=
      add_le_add (le_refl _) (dist_triangle _ _ _)
    _ < ε := by linarith [hTimeOne x, hApprox x, hNear x]

end OMA.R_mo_440253_R1
