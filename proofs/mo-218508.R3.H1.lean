import OMAReductions.R_mo_218508_R3

-- Step mo-218508.R3.H1: hypothesis H1 of reduction mo-218508.R3
-- Credit: @para1lel

open Set Real MeasureTheory
open scoped ENNReal

namespace OMA_mo_218508_R3_H1

private noncomputable def rotLin (θ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (z.1 * cos θ - z.2 * sin θ, z.1 * sin θ + z.2 * cos θ)
  invFun z := (z.1 * cos θ + z.2 * sin θ, -z.1 * sin θ + z.2 * cos θ)
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' c x := by ext <;> dsimp <;> ring
  left_inv z := by
    ext <;> dsimp
    · calc (z.1 * cos θ - z.2 * sin θ) * cos θ + (z.1 * sin θ + z.2 * cos θ) * sin θ
          = z.1 * (cos θ ^ 2 + sin θ ^ 2) := by ring
        _ = z.1 := by rw [cos_sq_add_sin_sq, mul_one]
    · calc -(z.1 * cos θ - z.2 * sin θ) * sin θ + (z.1 * sin θ + z.2 * cos θ) * cos θ
          = z.2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
        _ = z.2 := by rw [cos_sq_add_sin_sq, mul_one]
  right_inv z := by
    ext <;> dsimp
    · calc (z.1 * cos θ + z.2 * sin θ) * cos θ - (-z.1 * sin θ + z.2 * cos θ) * sin θ
          = z.1 * (cos θ ^ 2 + sin θ ^ 2) := by ring
        _ = z.1 := by rw [cos_sq_add_sin_sq, mul_one]
    · calc (z.1 * cos θ + z.2 * sin θ) * sin θ + (-z.1 * sin θ + z.2 * cos θ) * cos θ
          = z.2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
        _ = z.2 := by rw [cos_sq_add_sin_sq, mul_one]

private lemma rotLin_det (θ : ℝ) : LinearMap.det (rotLin θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
  have hmat : (rotLin θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        !![cos θ, -sin θ; sin θ, cos θ] := by
    apply (Module.Basis.finTwoProd ℝ).ext
    intro i
    rw [Matrix.toLin_self, Fin.sum_univ_two]
    fin_cases i <;> simp [rotLin, Module.Basis.finTwoProd]
  rw [hmat, LinearMap.det_toLin, Matrix.det_fin_two_of]
  calc cos θ * cos θ - -sin θ * sin θ = cos θ ^ 2 + sin θ ^ 2 := by ring
    _ = 1 := cos_sq_add_sin_sq θ

private lemma rotLin_symm_det (θ : ℝ) :
    LinearMap.det ((rotLin θ).symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
  have h := LinearEquiv.det_coe_symm (rotLin θ)
  rw [h, rotLin_det, inv_one]

private lemma continuous_rotLin (θ : ℝ) : Continuous (rotLin θ) := by
  change Continuous fun z : ℝ × ℝ => (z.1 * cos θ - z.2 * sin θ, z.1 * sin θ + z.2 * cos θ)
  fun_prop

private lemma measurePreserving_rotLin (θ : ℝ) : MeasurePreserving (rotLin θ) volume volume := by
  refine ⟨(continuous_rotLin θ).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_rotLin θ).measurable hs]
  have h := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure (ℝ × ℝ))) (rotLin θ) s
  rw [rotLin_symm_det, abs_one, ENNReal.ofReal_one, one_mul] at h
  exact h

private lemma lintegral_comp_rotLin (θ : ℝ) (h : ℝ × ℝ → ℝ≥0∞) (hm : Measurable h) :
    ∫⁻ z : ℝ × ℝ, h (rotLin θ z) = ∫⁻ x : ℝ × ℝ, h x := by
  have hmp := measurePreserving_rotLin θ
  simpa using hmp.lintegral_comp hm

private lemma polar_chord_lintegral (h : ℝ × ℝ → ℝ≥0∞) (hm : Measurable h) :
    ∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ d : ℝ, ENNReal.ofReal |d| * h (-d * sin θ, d * cos θ) =
      ∫⁻ v : ℝ × ℝ, h v := by
  have hsplit : ∀ θ : ℝ,
      ∫⁻ d : ℝ, ENNReal.ofReal |d| * h (-d * sin θ, d * cos θ) =
        (∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal d * h (-d * sin θ, d * cos θ)) +
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * h (r * sin θ, -r * cos θ)) := by
    intro θ
    have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio (0 : ℝ)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [mem_Ioi.mp hx1, mem_Iio.mp hx2]
    have hunion : ((Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] univ) := by
      have hcompl : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
        ext x
        simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, mem_singleton_iff, not_or, not_lt]
        exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun hx => ⟨hx.le, hx.ge⟩⟩
      rw [ae_eq_univ, hcompl]
      exact measure_singleton 0
    rw [← setLIntegral_univ, ← setLIntegral_congr hunion,
      lintegral_union measurableSet_Iio hdisj]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioi fun d hd => ?_
      rw [abs_of_pos hd]
    · have hneg : MeasurePreserving (fun r : ℝ => -r) volume volume := Measure.measurePreserving_neg volume
      have hpre : (fun r : ℝ => -r) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by
        ext r; simp
      have hmp : MeasurePreserving (fun r : ℝ => -r) (volume.restrict (Ioi (0 : ℝ)))
          (volume.restrict (Iio (0 : ℝ))) := by
        have := hneg.restrict_preimage (s := Iio (0 : ℝ)) measurableSet_Iio
        rwa [hpre] at this
      have hm1 : Measurable fun d : ℝ => ENNReal.ofReal |d| * h (-d * sin θ, d * cos θ) := by
        refine (ENNReal.measurable_ofReal.comp measurable_abs).mul ?_
        exact hm.comp ((measurable_neg.mul measurable_const).prodMk (measurable_id.mul measurable_const))
      rw [← hmp.lintegral_comp hm1]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      simp [abs_neg, abs_of_pos (mem_Ioi.mp hr)]
  simp_rw [hsplit]
  have hm_pos : Measurable fun θ : ℝ =>
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * h (-r * sin θ, r * cos θ) := by
    have hjoint : Measurable fun p : ℝ × ℝ =>
        ENNReal.ofReal p.2 * h (-p.2 * sin p.1, p.2 * cos p.1) := by
      refine (ENNReal.measurable_ofReal.comp measurable_snd).mul ?_
      exact hm.comp (((measurable_neg.comp measurable_snd).mul (continuous_sin.measurable.comp measurable_fst)).prodMk
        (measurable_snd.mul (continuous_cos.measurable.comp measurable_fst)))
    exact hjoint.lintegral_prod_right'
  rw [lintegral_add_left hm_pos]
  rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  have hshift :
      (∫⁻ θ in Ioo (0 : ℝ) π, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * h (r * sin θ, -r * cos θ)) =
      (∫⁻ φ in Ioo (-π) (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * h (-r * sin φ, r * cos φ)) := by
    have hadd : MeasurePreserving (fun φ : ℝ => φ + π) volume volume :=
      measurePreserving_add_right volume π
    have hpre : (fun φ : ℝ => φ + π) ⁻¹' Ioo (0 : ℝ) π = Ioo (-π) (0 : ℝ) := by
      ext φ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp : MeasurePreserving (fun φ : ℝ => φ + π) (volume.restrict (Ioo (-π) (0 : ℝ)))
        (volume.restrict (Ioo (0 : ℝ) π)) := by
      have := hadd.restrict_preimage (s := Ioo (0 : ℝ) π) measurableSet_Ioo
      rwa [hpre] at this
    have hm_neg : Measurable fun θ : ℝ =>
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * h (r * sin θ, -r * cos θ) := by
      have hjoint : Measurable fun p : ℝ × ℝ =>
          ENNReal.ofReal p.2 * h (p.2 * sin p.1, -p.2 * cos p.1) := by
        refine (ENNReal.measurable_ofReal.comp measurable_snd).mul ?_
        exact hm.comp ((measurable_snd.mul (continuous_sin.measurable.comp measurable_fst)).prodMk
          ((measurable_neg.comp measurable_snd).mul (continuous_cos.measurable.comp measurable_fst)))
      exact hjoint.lintegral_prod_right'
    rw [← hmp.lintegral_comp hm_neg]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [Real.sin_add_pi, Real.cos_add_pi]
    ring_nf
  rw [hshift, add_comm]
  have hdisj2 : Disjoint (Ioo (-π) (0 : ℝ)) (Ioo (0 : ℝ) π) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr (le_of_lt hx2.1) hx1.2
  have hunion2 : ((Ioo (-π) (0 : ℝ) ∪ Ioo (0 : ℝ) π : Set ℝ) =ᵐ[volume] Ioo (-π) π) := by
    have hdiff : Ioo (-π) π \ (Ioo (-π) (0 : ℝ) ∪ Ioo (0 : ℝ) π) ⊆ ({0} : Set ℝ) := by
      intro x hx
      simp only [mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt] at hx
      simp only [mem_singleton_iff]
      have h1 : 0 ≤ x := hx.2.1 hx.1.1
      have h2 : x ≤ 0 := by
        by_contra hlt
        exact not_lt.mpr (hx.2.2 (lt_of_not_ge hlt)) hx.1.2
      exact le_antisymm h2 h1
    have hsub : Ioo (-π) (0 : ℝ) ∪ Ioo (0 : ℝ) π ⊆ Ioo (-π) π := by
      rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans pi_pos⟩
      · exact ⟨(neg_lt_zero.mpr pi_pos).trans h1, h2⟩
    refine Filter.EventuallyEq.symm ?_
    rw [MeasureTheory.ae_eq_set]
    constructor
    · exact measure_mono_null hdiff (measure_singleton 0)
    · rw [sdiff_eq_empty.mpr hsub, measure_empty]
  rw [← lintegral_union measurableSet_Ioo hdisj2, setLIntegral_congr hunion2]
  have hjoint2 : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.2 * h (-p.2 * sin p.1, p.2 * cos p.1) := by
    refine (ENNReal.measurable_ofReal.comp measurable_snd).mul ?_
    exact hm.comp (((measurable_neg.comp measurable_snd).mul (continuous_sin.measurable.comp measurable_fst)).prodMk
      (measurable_snd.mul (continuous_cos.measurable.comp measurable_fst)))
  rw [lintegral_lintegral_swap hjoint2.aemeasurable]
  have hjoint3 : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * h (-p.1 * sin p.2, p.1 * cos p.2) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact hm.comp (((measurable_neg.comp measurable_fst).mul (continuous_sin.measurable.comp measurable_snd)).prodMk
      (measurable_fst.mul (continuous_cos.measurable.comp measurable_snd)))
  rw [← setLIntegral_prod _ hjoint3.aemeasurable]
  have hrot : ∀ p : ℝ × ℝ, (-p.1 * sin p.2, p.1 * cos p.2) = rotLin (π / 2) (polarCoord.symm p) := by
    intro p
    simp [rotLin, polarCoord, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have heq :
      (∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 * h (-p.1 * sin p.2, p.1 * cos p.2)) =
      (∫⁻ p : ℝ × ℝ in polarCoord.target,
          ENNReal.ofReal p.1 • (fun v => h (rotLin (π / 2) v)) (polarCoord.symm p)) := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
    rw [hrot p, smul_eq_mul]
  rw [← Measure.volume_eq_prod, heq, lintegral_comp_polarCoord_symm (fun v => h (rotLin (π / 2) v))]
  exact lintegral_comp_rotLin (π / 2) h hm

end OMA_mo_218508_R3_H1

theorem OMA.solution : OMA.R_mo_218508_R3.H1 := by
  intro K hK
  dsimp only
  set p := fun (θ s u : ℝ) => (s * cos θ - u * sin θ, s * sin θ + u * cos θ)
  set f := fun (θ s u : ℝ) => K.indicator (fun _ => (1 : ℝ)) (p θ s u)
  set g := fun (θ s d : ℝ) => ∫ u : ℝ, f θ s u * f θ s (u + d)
  set F := fun (θ s u : ℝ) => K.indicator (fun _ => (1 : ℝ≥0∞)) (p θ s u)
  set G := fun (θ s d : ℝ) => ∫⁻ u : ℝ, F θ s u * F θ s (u + d)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set M : ℝ := 2 * max 0 R
  have hM0 : 0 ≤ M := by positivity
  have hnorm_bound : ∀ θ s u : ℝ, p θ s u ∈ K → s ∈ Icc (-M) M ∧ u ∈ Icc (-M) M := by
    intro θ s u hmem
    have hball : dist (p θ s u) (0 : ℝ × ℝ) ≤ R := hKR hmem
    rw [dist_zero_right, Prod.norm_def] at hball
    have h1 : |(p θ s u).1| ≤ max 0 R := (le_max_left _ _).trans (hball.trans (le_max_right 0 R))
    have h2 : |(p θ s u).2| ≤ max 0 R := (le_max_right _ _).trans (hball.trans (le_max_right 0 R))
    have hsq : s ^ 2 + u ^ 2 = (p θ s u).1 ^ 2 + (p θ s u).2 ^ 2 := by
      calc s ^ 2 + u ^ 2 = (s ^ 2 + u ^ 2) * (cos θ ^ 2 + sin θ ^ 2) := by
              rw [cos_sq_add_sin_sq, mul_one]
        _ = (p θ s u).1 ^ 2 + (p θ s u).2 ^ 2 := by dsimp [p]; ring
    have hle1 : (p θ s u).1 ^ 2 ≤ (max 0 R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hle2 : (p θ s u).2 ^ 2 ≤ (max 0 R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hsum : s ^ 2 + u ^ 2 ≤ M ^ 2 := by
      rw [hsq]
      dsimp [M]
      nlinarith [sq_nonneg (max 0 R)]
    have hs_sq : s ^ 2 ≤ M ^ 2 := by linarith [sq_nonneg u]
    have hu_sq : u ^ 2 ≤ M ^ 2 := by linarith [sq_nonneg s]
    have hs_abs : |s| ≤ M := by
      have := (sq_le_sq₀ (abs_nonneg s) hM0).mp (by simpa [sq_abs] using hs_sq)
      exact this
    have hu_abs : |u| ≤ M := by
      have := (sq_le_sq₀ (abs_nonneg u) hM0).mp (by simpa [sq_abs] using hu_sq)
      exact this
    exact ⟨abs_le.mp hs_abs, abs_le.mp hu_abs⟩
  have hF_le_one : ∀ θ s u : ℝ, F θ s u ≤ 1 := by
    intro θ s u
    by_cases h : p θ s u ∈ K <;> simp [F, h]
  have hF_zero_of_u : ∀ θ s u : ℝ, u ∉ Icc (-M) M → F θ s u = 0 := by
    intro θ s u hu
    have hnot : p θ s u ∉ K := fun h => hu (hnorm_bound θ s u h).2
    simp [F, hnot]
  have hF_zero_of_s : ∀ θ s u : ℝ, s ∉ Icc (-M) M → F θ s u = 0 := by
    intro θ s u hs
    have hnot : p θ s u ∉ K := fun h => hs (hnorm_bound θ s u h).1
    simp [F, hnot]
  have hF_prod_zero_of_d : ∀ θ s d u : ℝ, d ∉ Icc (-(2 * M)) (2 * M) →
      F θ s u * F θ s (u + d) = 0 := by
    intro θ s d u hd
    by_cases h1 : p θ s u ∈ K
    · by_cases h2 : p θ s (u + d) ∈ K
      · exfalso
        have hu1 := (hnorm_bound θ s u h1).2
        have hu2 := (hnorm_bound θ s (u + d) h2).2
        exact hd ⟨by linarith [hu1.2, hu2.1], by linarith [hu1.1, hu2.2]⟩
      · simp [F, h2]
    · simp [F, h1]
  have hF_toReal : ∀ θ s u d : ℝ, (F θ s u * F θ s (u + d)).toReal = f θ s u * f θ s (u + d) := by
    intro θ s u d
    by_cases h1 : p θ s u ∈ K <;> by_cases h2 : p θ s (u + d) ∈ K <;> simp [F, f, h1, h2]
  have hF_meas_all : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      F q.1.1.1 q.1.1.2 q.2 * F q.1.1.1 q.1.1.2 (q.2 + q.1.2) := by
    have hp1 : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ => p q.1.1.1 q.1.1.2 q.2 := by
      dsimp only [p]; fun_prop
    have hp2 : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ => p q.1.1.1 q.1.1.2 (q.2 + q.1.2) := by
      dsimp only [p]; fun_prop
    exact (measurable_const.indicator hKm |>.comp hp1).mul
      (measurable_const.indicator hKm |>.comp hp2)
  have hG_meas_all : Measurable fun q : (ℝ × ℝ) × ℝ => G q.1.1 q.1.2 q.2 := by
    exact hF_meas_all.lintegral_prod_right'
  have hG_le : ∀ θ s d : ℝ, G θ s d ≤ volume (Icc (-M) M) := by
    intro θ s d
    calc G θ s d
        ≤ ∫⁻ u : ℝ, (Icc (-M) M).indicator (fun _ => (1 : ℝ≥0∞)) u := by
          refine lintegral_mono fun u => ?_
          by_cases hu : u ∈ Icc (-M) M
          · simp only [indicator_of_mem hu]
            exact (mul_le_mul' (hF_le_one θ s u) (hF_le_one θ s (u + d))).trans_eq (mul_one 1)
          · simp only [indicator_of_notMem hu, hF_zero_of_u θ s u hu, zero_mul, le_refl]
      _ = volume (Icc (-M) M) := lintegral_indicator_one measurableSet_Icc
  have hG_lt_top : ∀ θ s d : ℝ, G θ s d < ⊤ := fun θ s d =>
    (hG_le θ s d).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hG_zero_of_d : ∀ θ s d : ℝ, d ∉ Icc (-(2 * M)) (2 * M) → G θ s d = 0 := by
    intro θ s d hd
    dsimp only [G]
    simp_rw [hF_prod_zero_of_d θ s d _ hd]
    simp
  have hG_zero_of_s : ∀ θ s d : ℝ, s ∉ Icc (-M) M → G θ s d = 0 := by
    intro θ s d hs
    dsimp only [G]
    have : ∀ u, F θ s u * F θ s (u + d) = 0 := fun u => by rw [hF_zero_of_s θ s u hs, zero_mul]
    simp_rw [this]
    simp
  have hg_eq : ∀ θ s d : ℝ, g θ s d = (G θ s d).toReal := by
    intro θ s d
    dsimp only [g, G]
    have hmeas_u : Measurable fun u : ℝ => F θ s u * F θ s (u + d) := by
      have hp1 : Measurable fun u : ℝ => p θ s u := by dsimp only [p]; fun_prop
      have hp2 : Measurable fun u : ℝ => p θ s (u + d) := by dsimp only [p]; fun_prop
      exact (measurable_const.indicator hKm |>.comp hp1).mul
        (measurable_const.indicator hKm |>.comp hp2)
    have hlt : ∀ u : ℝ, F θ s u * F θ s (u + d) < ⊤ := fun u =>
      ((mul_le_mul' (hF_le_one θ s u) (hF_le_one θ s (u + d))).trans_eq (mul_one 1)).trans_lt
        ENNReal.one_lt_top
    rw [← integral_toReal hmeas_u.aemeasurable (Filter.Eventually.of_forall hlt)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact (hF_toReal θ s u d).symm
  set H := fun (θ s : ℝ) => ∫⁻ d : ℝ, ENNReal.ofReal |d| * G θ s d
  have hH_le : ∀ θ s : ℝ, H θ s ≤ ENNReal.ofReal (2 * M) * volume (Icc (-M) M) *
      volume (Icc (-(2 * M)) (2 * M)) := by
    intro θ s
    calc H θ s
        ≤ ∫⁻ d : ℝ, (Icc (-(2 * M)) (2 * M)).indicator
            (fun _ => ENNReal.ofReal (2 * M) * volume (Icc (-M) M)) d := by
          refine lintegral_mono fun d => ?_
          by_cases hd : d ∈ Icc (-(2 * M)) (2 * M)
          · simp only [indicator_of_mem hd]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal (abs_le.mpr hd)) (hG_le θ s d)
          · simp only [indicator_of_notMem hd, hG_zero_of_d θ s d hd, mul_zero, le_refl]
      _ = ENNReal.ofReal (2 * M) * volume (Icc (-M) M) * volume (Icc (-(2 * M)) (2 * M)) := by
          rw [lintegral_indicator_const measurableSet_Icc]
  have hH_lt_top : ∀ θ s : ℝ, H θ s < ⊤ := by
    intro θ s
    refine (hH_le θ s).trans_lt ?_
    rw [Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top
  have hH_zero_of_s : ∀ θ s : ℝ, s ∉ Icc (-M) M → H θ s = 0 := by
    intro θ s hs
    dsimp only [H]
    simp_rw [hG_zero_of_s θ s _ hs, mul_zero]
    simp
  have hH_meas : Measurable fun q : ℝ × ℝ => H q.1 q.2 := by
    have hjoint : Measurable fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal |q.2| * G q.1.1 q.1.2 q.2 :=
      (ENNReal.measurable_ofReal.comp (measurable_abs.comp measurable_snd)).mul hG_meas_all
    exact hjoint.lintegral_prod_right'
  have hint_d : ∀ θ s : ℝ, (∫ d : ℝ, |d| * g θ s d) = (H θ s).toReal := by
    intro θ s
    dsimp only [H]
    have hmeas_d : Measurable fun d : ℝ => ENNReal.ofReal |d| * G θ s d := by
      have hG_d : Measurable fun d : ℝ => G θ s d :=
        hG_meas_all.comp (show Measurable fun d : ℝ => ((θ, s), d) by fun_prop)
      exact (ENNReal.measurable_ofReal.comp measurable_abs).mul hG_d
    have hlt : ∀ d : ℝ, ENNReal.ofReal |d| * G θ s d < ⊤ := fun d =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hG_lt_top θ s d)
    rw [← integral_toReal hmeas_d.aemeasurable (Filter.Eventually.of_forall hlt)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
    dsimp only
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg d), hg_eq]
  set I := fun (θ : ℝ) => ∫⁻ s : ℝ, H θ s
  have hI_lt_top : ∀ θ : ℝ, I θ < ⊤ := by
    intro θ
    set C := ENNReal.ofReal (2 * M) * volume (Icc (-M) M) * volume (Icc (-(2 * M)) (2 * M))
    have hC : C < ⊤ := by
      dsimp only [C]
      rw [Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        ENNReal.ofReal_lt_top
    have hle : I θ ≤ C * volume (Icc (-M) M) := by
      calc I θ ≤ ∫⁻ s : ℝ, (Icc (-M) M).indicator (fun _ => C) s := by
            refine lintegral_mono fun s => ?_
            by_cases hs : s ∈ Icc (-M) M
            · simp only [indicator_of_mem hs]; exact hH_le θ s
            · simp only [indicator_of_notMem hs, hH_zero_of_s θ s hs, le_refl]
        _ = C * volume (Icc (-M) M) := by rw [lintegral_indicator_const measurableSet_Icc]
    refine hle.trans_lt (ENNReal.mul_lt_top hC ?_)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hI_meas : Measurable I := hH_meas.lintegral_prod_right'
  have hint_s : ∀ θ : ℝ, (∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d) = (I θ).toReal := by
    intro θ
    simp_rw [hint_d θ]
    have hmeas_s : Measurable fun s : ℝ => H θ s :=
      hH_meas.comp (measurable_const.prodMk measurable_id)
    exact integral_toReal hmeas_s.aemeasurable (Filter.Eventually.of_forall (hH_lt_top θ))
  have hint_θ : (∫ θ in Ioc (0 : ℝ) π, ∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d) =
      (∫⁻ θ in Ioc (0 : ℝ) π, I θ).toReal := by
    simp_rw [hint_s]
    exact integral_toReal hI_meas.aemeasurable (Filter.Eventually.of_forall hI_lt_top)
  rw [hint_θ]
  have hmain_lintegral : (∫⁻ θ in Ioc (0 : ℝ) π, I θ) = volume K * volume K := by
    have hI_eq : ∀ θ : ℝ, I θ =
        ∫⁻ d : ℝ, ENNReal.ofReal |d| *
          ∫⁻ x : ℝ × ℝ, K.indicator (fun _ => (1 : ℝ≥0∞)) x *
            K.indicator (fun _ => (1 : ℝ≥0∞)) (x + (-d * sin θ, d * cos θ)) := by
      intro θ
      dsimp only [I, H]
      have hsd : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |q.2| * G θ q.1 q.2 := by
        have hG1 : Measurable fun q : ℝ × ℝ => G θ q.1 q.2 :=
          hG_meas_all.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        exact (ENNReal.measurable_ofReal.comp (measurable_abs.comp measurable_snd)).mul hG1
      rw [lintegral_lintegral_swap hsd.aemeasurable]
      refine lintegral_congr fun d => ?_
      have hG2 : Measurable fun s : ℝ => G θ s d :=
        hG_meas_all.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
      rw [lintegral_const_mul _ hG2]
      congr 1
      dsimp only [G, F]
      have hsu : Measurable fun z : ℝ × ℝ =>
          K.indicator (fun _ => (1 : ℝ≥0∞)) (p θ z.1 z.2) *
            K.indicator (fun _ => (1 : ℝ≥0∞)) (p θ z.1 (z.2 + d)) := by
        have hp1 : Measurable fun z : ℝ × ℝ => p θ z.1 z.2 := by dsimp only [p]; fun_prop
        have hp2 : Measurable fun z : ℝ × ℝ => p θ z.1 (z.2 + d) := by dsimp only [p]; fun_prop
        exact (measurable_const.indicator hKm |>.comp hp1).mul
          (measurable_const.indicator hKm |>.comp hp2)
      rw [← lintegral_prod _ hsu.aemeasurable]
      have hshift : ∀ z : ℝ × ℝ, p θ z.1 (z.2 + d) =
          OMA_mo_218508_R3_H1.rotLin θ z + (-d * sin θ, d * cos θ) := by
        intro z
        ext <;> dsimp [p, OMA_mo_218508_R3_H1.rotLin] <;> ring
      have hp_rot : ∀ z : ℝ × ℝ, p θ z.1 z.2 = OMA_mo_218508_R3_H1.rotLin θ z := fun _ => rfl
      simp_rw [hp_rot, hshift]
      have hxm : Measurable fun x : ℝ × ℝ =>
          K.indicator (fun _ => (1 : ℝ≥0∞)) x *
            K.indicator (fun _ => (1 : ℝ≥0∞)) (x + (-d * sin θ, d * cos θ)) := by
        exact (measurable_const.indicator hKm).mul
          ((measurable_const.indicator hKm).comp (measurable_id.add measurable_const))
      exact OMA_mo_218508_R3_H1.lintegral_comp_rotLin θ _ hxm
    simp_rw [hI_eq]
    have hstep1 : ∀ θ : ℝ,
        (∫⁻ d : ℝ, ENNReal.ofReal |d| *
          ∫⁻ x : ℝ × ℝ, K.indicator (fun _ => (1 : ℝ≥0∞)) x *
            K.indicator (fun _ => (1 : ℝ≥0∞)) (x + (-d * sin θ, d * cos θ))) =
        ∫⁻ x : ℝ × ℝ, K.indicator (fun _ => (1 : ℝ≥0∞)) x *
          ∫⁻ d : ℝ, ENNReal.ofReal |d| *
            K.indicator (fun _ => (1 : ℝ≥0∞)) (x + (-d * sin θ, d * cos θ)) := by
      intro θ
      have hdx : Measurable fun q : ℝ × (ℝ × ℝ) =>
          ENNReal.ofReal |q.1| *
            (K.indicator (fun _ => (1 : ℝ≥0∞)) q.2 *
              K.indicator (fun _ => (1 : ℝ≥0∞)) (q.2 + (-q.1 * sin θ, q.1 * cos θ))) := by
        refine (ENNReal.measurable_ofReal.comp (measurable_abs.comp measurable_fst)).mul ?_
        refine ((measurable_const.indicator hKm).comp measurable_snd).mul ?_
        have hv : Measurable fun q : ℝ × (ℝ × ℝ) => q.2 + (-q.1 * sin θ, q.1 * cos θ) := by
          fun_prop
        exact (measurable_const.indicator hKm).comp hv
      have hin : ∀ d : ℝ,
          ENNReal.ofReal |d| *
            (∫⁻ x : ℝ × ℝ, K.indicator (fun _ => (1 : ℝ≥0∞)) x *
              K.indicator (fun _ => (1 : ℝ≥0∞)) (x + (-d * sin θ, d * cos θ))) =
          ∫⁻ x : ℝ × ℝ, ENNReal.ofReal |d| *
            (K.indicator (fun _ => (1 : ℝ≥0∞)) x *
              K.indicator (fun _ => (1 : ℝ≥0∞)) (x + (-d * sin θ, d * cos θ))) := by
        intro d
        have hxm : Measurable fun x : ℝ × ℝ =>
            K.indicator (fun _ => (1 : ℝ≥0∞)) x *
              K.indicator (fun _ => (1 : ℝ≥0∞)) (x + (-d * sin θ, d * cos θ)) :=
          (measurable_const.indicator hKm).mul
            ((measurable_const.indicator hKm).comp (measurable_id.add measurable_const))
        rw [← lintegral_const_mul _ hxm]
      simp_rw [hin]
      rw [lintegral_lintegral_swap hdx.aemeasurable]
      refine lintegral_congr fun x => ?_
      have hdm : Measurable fun d : ℝ =>
          ENNReal.ofReal |d| * K.indicator (fun _ => (1 : ℝ≥0∞)) (x + (-d * sin θ, d * cos θ)) := by
        refine (ENNReal.measurable_ofReal.comp measurable_abs).mul ?_
        have hv : Measurable fun d : ℝ => x + (-d * sin θ, d * cos θ) := by fun_prop
        exact (measurable_const.indicator hKm).comp hv
      rw [← lintegral_const_mul _ hdm]
      refine lintegral_congr fun d => ?_
      rw [mul_left_comm]
    simp_rw [hstep1]
    have hθx : Measurable fun q : ℝ × (ℝ × ℝ) =>
        K.indicator (fun _ => (1 : ℝ≥0∞)) q.2 *
          ∫⁻ d : ℝ, ENNReal.ofReal |d| *
            K.indicator (fun _ => (1 : ℝ≥0∞)) (q.2 + (-d * sin q.1, d * cos q.1)) := by
      refine ((measurable_const.indicator hKm).comp measurable_snd).mul ?_
      have hjoint : Measurable fun r : (ℝ × (ℝ × ℝ)) × ℝ =>
          ENNReal.ofReal |r.2| *
            K.indicator (fun _ => (1 : ℝ≥0∞)) (r.1.2 + (-r.2 * sin r.1.1, r.2 * cos r.1.1)) := by
        refine (ENNReal.measurable_ofReal.comp (measurable_abs.comp measurable_snd)).mul ?_
        have hv : Measurable fun r : (ℝ × (ℝ × ℝ)) × ℝ =>
            r.1.2 + (-r.2 * sin r.1.1, r.2 * cos r.1.1) := by fun_prop
        exact (measurable_const.indicator hKm).comp hv
      exact hjoint.lintegral_prod_right'
    rw [lintegral_lintegral_swap hθx.aemeasurable]
    have hinner : ∀ x : ℝ × ℝ,
        (∫⁻ θ in Ioc (0 : ℝ) π, K.indicator (fun _ => (1 : ℝ≥0∞)) x *
          ∫⁻ d : ℝ, ENNReal.ofReal |d| *
            K.indicator (fun _ => (1 : ℝ≥0∞)) (x + (-d * sin θ, d * cos θ))) =
        K.indicator (fun _ => (1 : ℝ≥0∞)) x * volume K := by
      intro x
      have hθm : Measurable fun θ : ℝ =>
          ∫⁻ d : ℝ, ENNReal.ofReal |d| *
            K.indicator (fun _ => (1 : ℝ≥0∞)) (x + (-d * sin θ, d * cos θ)) := by
        have hjoint : Measurable fun q : ℝ × ℝ =>
            ENNReal.ofReal |q.2| *
              K.indicator (fun _ => (1 : ℝ≥0∞)) (x + (-q.2 * sin q.1, q.2 * cos q.1)) := by
          refine (ENNReal.measurable_ofReal.comp (measurable_abs.comp measurable_snd)).mul ?_
          have hv : Measurable fun q : ℝ × ℝ => x + (-q.2 * sin q.1, q.2 * cos q.1) := by fun_prop
          exact (measurable_const.indicator hKm).comp hv
        exact hjoint.lintegral_prod_right'
      rw [lintegral_const_mul _ hθm]
      congr 1
      have hvm : Measurable fun v : ℝ × ℝ => K.indicator (fun _ => (1 : ℝ≥0∞)) (x + v) :=
        (measurable_const.indicator hKm).comp (measurable_const.add measurable_id)
      rw [OMA_mo_218508_R3_H1.polar_chord_lintegral (fun v => K.indicator (fun _ => (1 : ℝ≥0∞)) (x + v)) hvm]
      rw [lintegral_add_left_eq_self (fun v => K.indicator (fun _ => (1 : ℝ≥0∞)) v) x]
      exact lintegral_indicator_one hKm
    simp_rw [hinner]
    rw [lintegral_mul_const _ (measurable_const.indicator hKm),
      lintegral_indicator_const hKm, one_mul]
  rw [hmain_lintegral, ENNReal.toReal_mul, sq]
  rfl
