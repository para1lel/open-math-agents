import OMAStatements.S_mo_362013
import Mathlib

/-!
A fixed displacement of a hull packing can be tested on bounded windows of
translates of the original packing. If the hull packing has that period, every
marked disk in the window has an approximate translated partner, with error
less than twice the window matching error. A uniform obstruction rules this out.
-/

namespace OMA.R_mo_362013_R1

open OMA.S_mo_362013 Set Filter MeasureTheory
open scoped Topology

private def UniformObstructions (P : Configuration) : Prop :=
  ∀ t : Plane, t ≠ 0 → ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧
    ∀ s : Plane, ∃ d ∈ translate s P, ‖d.1‖ ≤ R ∧
      ∀ e ∈ translate s P, e.2 = d.2 → 2 * ε ≤ dist (t + d.1) e.1

private theorem approx_period {P Q : Configuration} {t : Plane}
    (hQ : InTranslationHull P Q) (ht : translate t Q = Q)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ s : Plane, ∀ d ∈ translate s P, ‖d.1‖ ≤ R →
      ∃ e ∈ translate s P, e.2 = d.2 ∧ dist (t + d.1) e.1 < 2 * ε := by
  let W := R + ‖t‖ + ε
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨s, hforward, hback⟩ := hQ W hW ε hε
  refine ⟨s, fun d hd hdR => ?_⟩
  have hdW : ‖d.1‖ ≤ W := by dsimp [W]; linarith [norm_nonneg t]
  obtain ⟨q, hq, hmark, hdist⟩ := hforward d hd hdW
  have hqt : (t + q.1, q.2) ∈ Q := by
    rw [← ht]
    exact ⟨q, hq, rfl⟩
  have hqnorm : ‖q.1‖ ≤ R + ε := by
    have h := dist_triangle q.1 d.1 (0 : Plane)
    rw [dist_comm q.1 d.1, dist_zero_right, dist_zero_right] at h
    linarith
  have hqtW : ‖t + q.1‖ ≤ W := by
    have h := norm_add_le t q.1
    dsimp [W]
    linarith
  obtain ⟨e, he, hmark', hdist'⟩ := hback (t + q.1, q.2) hqt hqtW
  refine ⟨e, he, hmark'.symm.trans hmark.symm, ?_⟩
  have h := dist_triangle (t + d.1) (t + q.1) e.1
  rw [dist_add_left] at h
  change dist (t + q.1) e.1 < ε at hdist'
  linarith

private theorem aperiodic_of_obstructions {P : Configuration} (hP : UniformObstructions P) :
    TopologicallyAperiodic P := by
  intro Q hQ t hper
  by_contra ht
  obtain ⟨R, ε, hR, hε, hobs⟩ := hP t ht
  obtain ⟨s, hs⟩ := approx_period hQ hper hR hε
  obtain ⟨d, hd, hdR, hgap⟩ := hobs s
  obtain ⟨e, he, hmark, hclose⟩ := hs d hd hdR
  exact (not_lt_of_ge (hgap e he hmark)) hclose

private theorem hull_not_doubly_periodic {P Q : Configuration} (hP : TopologicallyAperiodic P)
    (hQ : InTranslationHull P Q) : ¬ DoublyPeriodic Q := by
  rintro ⟨u, v, huv, hQper, _⟩
  exact huv.ne_zero (0 : Fin 2) (hP Q hQ u hQper)

private noncomputable def squareFraction (Q : Configuration) (r : ℝ) : ℝ :=
  let covered : Set Plane := {x | ∃ d ∈ Q, x ∈ Metric.closedBall d.1 d.2}
  let square : Set Plane := {x | ∀ i : Fin 2, |x i| ≤ r}
  (volume (square ∩ covered)).toReal / (2 * r) ^ 2

/-- Construct the packed model, certify density optimality, and exhibit a
deficit in arbitrarily large windows of each periodic competitor outside the hull. -/
def H1 : Prop :=
  ∃ radii : Finset ℝ, radii.Nonempty ∧ (∀ r ∈ radii, 0 < r) ∧
    ∃ P : Configuration, IsPacking radii P ∧ UniformObstructions P ∧
      (∀ Q, IsPacking radii Q → upperDensity Q ≤ upperDensity P) ∧
      (∀ Q, IsPacking radii Q → DoublyPeriodic Q → ¬ InTranslationHull P Q →
        ∃ δ > 0, ∃ᶠ r in atTop, squareFraction Q r ≤ upperDensity P - δ)

/-- The centered-square area fractions of a doubly periodic disk packing
converge to its upper density. -/
def H2 : Prop :=
  ∀ (radii : Finset ℝ) (Q : Configuration), (∀ r ∈ radii, 0 < r) →
    IsPacking radii Q → DoublyPeriodic Q → Tendsto (squareFraction Q) atTop (𝓝 (upperDensity Q))

theorem main : H1 → H2 → type_of% @OMA.S_mo_362013.main := by
  intro hbuild hconv
  obtain ⟨radii, hr, hpos, P, hpack, hobs, hbound, hdefect⟩ := hbuild
  have haperiodic := aperiodic_of_obstructions hobs
  refine ⟨radii, hr, hpos, P, hpack, haperiodic, hbound, fun Q hQ hp => ?_⟩
  have houtside : ¬ InTranslationHull P Q := fun hQ' => hull_not_doubly_periodic haperiodic hQ' hp
  obtain ⟨δ, hδ, hsmall⟩ := hdefect Q hQ hp houtside
  refine lt_of_le_of_ne (hbound Q hQ) fun heq => ?_
  have hlarge := (hconv radii Q hpos hQ hp).eventually
    (lt_mem_nhds (show upperDensity P - δ < upperDensity Q by rw [heq]; linarith))
  exact (hsmall.and_eventually hlarge) (Eventually.of_forall fun _ h => (not_lt_of_ge h.1) h.2)

end OMA.R_mo_362013_R1
