import OMAStatements.S_mo_288563

namespace OMA.R_mo_288563_R1

open OMA.S_mo_288563 MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Balanced cuts are bounded by the one-coordinate transport cost of the canonical cut. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Set (Space n)), MeasurableSet A →
    stdGaussian (Space n) A = 1 / 2 →
    splitCost A ≤ sInf {c : ℝ≥0∞ | ∃ π : Measure (ℝ × ℝ),
      π.map Prod.fst = ((2 : ℝ≥0∞) • (stdGaussian (Space n)).restrict (halfSpace n)).map
        (fun x => x 0) ∧
      π.map Prod.snd = ((2 : ℝ≥0∞) • (stdGaussian (Space n)).restrict (halfSpace n)ᶜ).map
        (fun x => x 0) ∧
      c = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π}

/-- A bound on all balanced cuts extends to pairs of laws with Gaussian average. -/
def H2 : Prop :=
  ∀ (n : ℕ) (b : ℝ≥0∞),
    (∀ A : Set (Space n), MeasurableSet A →
      stdGaussian (Space n) A = 1 / 2 → splitCost A ≤ b) →
    ∀ μ ν : Measure (Space n), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ + ν = (2 : ℝ≥0∞) • stdGaussian (Space n) → transportCost μ ν ≤ b

/-- Projecting a coupling onto one coordinate can only lower its transport cost. -/
theorem coordinateTransport_le {n : ℕ} (μ ν : Measure (Space n)) :
    sInf {c : ℝ≥0∞ | ∃ π : Measure (ℝ × ℝ),
      π.map Prod.fst = μ.map (fun x => x 0) ∧ π.map Prod.snd = ν.map (fun x => x 0) ∧
      c = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π} ≤ transportCost μ ν := by
  let e : Space n → ℝ := fun x => x 0
  let p : Space n × Space n → ℝ × ℝ := fun z => (e z.1, e z.2)
  have he : Measurable e := (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) 0).measurable
  have hp : Measurable p := (he.comp measurable_fst).prodMk (he.comp measurable_snd)
  unfold transportCost
  refine le_sInf ?_
  rintro c ⟨π, hμ, hν, rfl⟩
  have hfst : (π.map p).map Prod.fst = μ.map e := by
    rw [Measure.map_map measurable_fst hp, ← hμ, Measure.map_map he measurable_fst]
    rfl
  have hsnd : (π.map p).map Prod.snd = ν.map e := by
    rw [Measure.map_map measurable_snd hp, ← hν, Measure.map_map he measurable_snd]
    rfl
  refine (sInf_le (a := ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ 2 ∂(π.map p)) ?_).trans ?_
  · exact ⟨π.map p, hfst, hsnd, rfl⟩
  calc
    _ = ∫⁻ z, edist (e z.1) (e z.2) ^ 2 ∂π :=
      lintegral_map (measurable_edist.pow_const 2) hp
    _ ≤ ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
      apply lintegral_mono
      intro z
      exact pow_le_pow_left' (PiLp.edist_apply_le z.1 z.2 0) 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_288563.main := by
  intro hcut hmix
  have hbalanced (n : ℕ) (A : Set (Space n)) (hA : MeasurableSet A)
      (hmass : stdGaussian (Space n) A = 1 / 2) : splitCost A ≤ splitCost (halfSpace n) :=
    (hcut n A hA hmass).trans (coordinateTransport_le _ _)
  exact ⟨hbalanced, fun n => hmix n (splitCost (halfSpace n)) (hbalanced n)⟩

end OMA.R_mo_288563_R1
