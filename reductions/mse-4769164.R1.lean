import OMAStatements.S_mse_4769164

/-!
A closed symmetric relation separated from the diagonal can be realized as
unit distance by capping a scaled metric using distance to the relation.
The cap lies between three quarters and one. Short distances are ordinary
scaled distances, and two longer legs always dominate the cap.
-/

namespace OMA.R_mse_4769164_R1

open OMA.S_mse_4769164 Set Metric

private theorem capped_metric {X : Type} [MetricSpace X] (R : Set (X × X))
    (hclosed : IsClosed R) (hne : R.Nonempty) (hswap : ∀ x y, (x, y) ∈ R ↔ (y, x) ∈ R)
    (hsep : ∀ x y, (x, y) ∈ R → 1 ≤ dist x y) :
    ∃ d : X → X → ℝ,
      (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ ε > 0, ∀ y, d x y < ε → y ∈ U) ∧
      ∀ x y, d x y = 1 ↔ (x, y) ∈ R := by
  let cap (x y : X) := 1 - min (1 / 4 : ℝ) (infDist (x, y) R)
  let d (x y : X) := min (2 * dist x y) (cap x y)
  have hcaplow (x y : X) : 3 / 4 ≤ cap x y := by
    dsimp [cap]
    linarith [min_le_left (1 / 4 : ℝ) (infDist (x, y) R)]
  have hcaphigh (x y : X) : cap x y ≤ 1 := by
    dsimp [cap]
    linarith [le_min (by norm_num : (0 : ℝ) ≤ 1 / 4) (infDist_nonneg (x := (x, y)) (s := R))]
  have hcap1 (x y : X) : cap x y = 1 ↔ (x, y) ∈ R := by
    rw [hclosed.mem_iff_infDist_zero hne]
    constructor
    · intro h
      by_contra hzero
      have hpos : 0 < infDist (x, y) R := lt_of_le_of_ne infDist_nonneg (Ne.symm hzero)
      have hmin := lt_min (by norm_num : (0 : ℝ) < 1 / 4) hpos
      dsimp [cap] at h
      linarith
    · intro h
      simp [cap, h]
  have hcap_symm (x y : X) : cap x y = cap y x := by
    have hiso : Isometry (Prod.swap : X × X → X × X) :=
      Isometry.of_dist_eq fun a b => by simp [Prod.dist_eq, max_comm]
    have hR : Prod.swap '' R = R := by
      ext p
      rcases p with ⟨a, b⟩
      constructor
      · rintro ⟨⟨u, v⟩, huv, hpair⟩
        cases hpair
        exact (hswap u v).mp huv
      · intro hab
        exact ⟨(b, a), (hswap a b).mp hab, rfl⟩
    have heq := Metric.infDist_image (x := (x, y)) (t := R) hiso
    rw [hR] at heq
    change infDist (y, x) R = infDist (x, y) R at heq
    simp only [cap, heq]
  have hsymm (x y : X) : d x y = d y x := by simp only [d, hcap_symm x y, dist_comm x y]
  have hshort (x y : X) (h : d x y < 3 / 4) : d x y = 2 * dist x y := by
    have hlt : d x y < cap x y := h.trans_le (hcaplow x y)
    dsimp [d] at hlt ⊢
    rcases le_total (2 * dist x y) (cap x y) with hle | hle
    · exact min_eq_left hle
    · rw [min_eq_right hle] at hlt
      exact (lt_irrefl _ hlt).elim
  have hstep (x y z : X) : d x z ≤ 2 * dist x y + d y z := by
    have hd : infDist (y, z) R ≤ infDist (x, z) R + dist x y := by
      simpa [Prod.dist_eq, dist_comm y x, dist_nonneg] using
        (infDist_le_infDist_add_dist (x := (y, z)) (y := (x, z)) (s := R))
    have hmin : min (1 / 4 : ℝ) (infDist (y, z) R) ≤
        min (1 / 4 : ℝ) (infDist (x, z) R) + dist x y := by
      rcases le_total (1 / 4 : ℝ) (infDist (x, z) R) with h | h
      · rw [min_eq_left h]
        linarith [min_le_left (1 / 4 : ℝ) (infDist (y, z) R), dist_nonneg (x := x) (y := y)]
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans hd
    dsimp [d]
    rcases le_total (2 * dist y z) (cap y z) with h | h
    · rw [min_eq_left h]
      linarith [min_le_left (2 * dist x z) (cap x z), dist_triangle x y z]
    · rw [min_eq_right h]
      dsimp [cap] at hmin ⊢
      linarith [min_le_right (2 * dist x z) (cap x z), dist_nonneg (x := x) (y := y)]
  refine ⟨d, ?_, hsymm, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have hs := hshort x y (by rw [h]; norm_num)
      exact dist_eq_zero.mp (by linarith)
    · rintro rfl
      dsimp [d]
      rw [dist_self, mul_zero, min_eq_left (by linarith [hcaplow x x])]
  · intro x y z
    by_cases hxy : d x y < 3 / 4
    · rw [hshort x y hxy]
      exact hstep x y z
    by_cases hyz : d y z < 3 / 4
    · rw [hsymm x z, hsymm x y, hshort y z hyz, dist_comm y z, add_comm]
      exact hstep z y x
    · linarith [min_le_right (2 * dist x z) (cap x z), hcaphigh x z,
        le_of_not_gt hxy, le_of_not_gt hyz, show d x z = _ by rfl]
  · intro U
    constructor
    · intro hU x hx
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
      refine ⟨min (1 / 2) (2 * r), lt_min (by norm_num) (by linarith), fun y hy => hrU ?_⟩
      have hs := hshort x y (hy.trans_le ((min_le_left _ _).trans (by norm_num)))
      have hyr := hy.trans_le (min_le_right _ _)
      rw [Metric.mem_ball, dist_comm]
      linarith
    · intro hU
      refine Metric.isOpen_iff.mpr fun x hx => ?_
      obtain ⟨ε, hε, hsub⟩ := hU x hx
      refine ⟨ε / 2, by positivity, fun y hy => hsub y ?_⟩
      rw [Metric.mem_ball, dist_comm] at hy
      exact (min_le_left _ _).trans_lt (by linarith)
  · intro x y
    constructor
    · intro h
      have hcap := (min_le_right (2 * dist x y) (cap x y))
      change d x y ≤ _ at hcap
      exact (hcap1 x y).1 (by linarith [hcaphigh x y])
    · intro h
      dsimp [d]
      rw [(hcap1 x y).2 h, min_eq_right (by linarith [hsep x y h])]

/-- Construct a closed symmetric incidence relation with triangular sections and no diagonal pairs.
The relation formulation is due to the earlier desk work by @LDJAI. -/
def H1 : Prop :=
  ∃ F : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsClosed F ∧
    (∀ x y, (x, y) ∈ F ↔ (y, x) ∈ F) ∧ (∀ x, (x, x) ∉ F) ∧
    ∀ x, IsTriangle {y | (x, y) ∈ F}

/-- Stretch the plane by a homeomorphism so that pairs in a closed diagonal-free
relation are separated by at least one in the usual metric. -/
def H2 : Prop :=
  ∀ F : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsClosed F → (∀ x, (x, x) ∉ F) →
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ∀ x y, (x, y) ∈ F → 1 ≤ dist (e x) (e y)

theorem main : H1 → H2 → type_of% @OMA.S_mse_4769164.main := by
  rintro ⟨F, hF, hsymm, hdiag, htri⟩ hstretch
  obtain ⟨e, he⟩ := hstretch F hF hdiag
  let R : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (e.prodCongr e).symm ⁻¹' F
  have hmem (x y : ℝ × ℝ) : (e x, e y) ∈ R ↔ (x, y) ∈ F := by
    change (e.symm (e x), e.symm (e y)) ∈ F ↔ (x, y) ∈ F
    simp
  have hnonempty : R.Nonempty := by
    obtain ⟨a, b, c, _, h⟩ := htri 0
    have ha : (0, a) ∈ F := by
      change a ∈ {y | ((0 : ℝ × ℝ), y) ∈ F}
      rw [h]
      exact Or.inl (Or.inl (left_mem_segment ℝ a b))
    exact ⟨(e 0, e a), (hmem 0 a).2 ha⟩
  have hs (x y : ℝ × ℝ) : (x, y) ∈ R ↔ (y, x) ∈ R :=
    hsymm (e.symm x) (e.symm y)
  have hsep (x y : ℝ × ℝ) (h : (x, y) ∈ R) : 1 ≤ dist x y := by
    simpa using he (e.symm x) (e.symm y) h
  obtain ⟨d, hzero, hd_symm, htriangle, hopen, hone⟩ :=
    capped_metric R (hF.preimage (e.prodCongr e).symm.continuous) hnonempty hs hsep
  refine ⟨fun x y => d (e x) (e y), ⟨?_, fun x y => hd_symm _ _, fun x y z => htriangle _ _ _⟩, ?_, ?_⟩
  · intro x y
    exact (hzero (e x) (e y)).trans e.injective.eq_iff
  · intro U
    rw [← e.isOpen_image, hopen]
    constructor
    · intro h x hx
      obtain ⟨ε, hε, hball⟩ := h (e x) (mem_image_of_mem e hx)
      exact ⟨ε, hε, fun y hy => by simpa using hball (e y) hy⟩
    · intro h x hx
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨ε, hε, hball⟩ := h u hu
      refine ⟨ε, hε, fun y hy => ⟨e.symm y, hball (e.symm y) (by simpa using hy), e.apply_symm_apply y⟩⟩
  · intro x
    convert htri x using 1
    ext y
    exact (hone (e x) (e y)).trans (hmem x y)

end OMA.R_mse_4769164_R1
