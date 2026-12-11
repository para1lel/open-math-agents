import OMAStatements.S_mo_434611
import Mathlib

/-!
A bounded space attains the extended distance to every unbounded space.
For bounded comparison spaces, compact pairs have optimal embeddings, and
an exact diameter bound can certify optimality of a correspondence gluing.
-/

namespace OMA.R_mo_434611_R1

open OMA.S_mo_434611 Set Metric Bornology
open scoped ENNReal

private noncomputable def sumEmbedding (X Z : Type) [MetricSpace X] [MetricSpace Z] : CommonEmbedding X Z :=
  ⟨X ⊕ Z, metricSpaceSum, Sum.inl, Sum.inr, isometry_inl, isometry_inr⟩

private theorem ediam_le_ediam_add_hausdorff {A : Type*} [EMetricSpace A] (s t : Set A) :
    ediam t ≤ ediam s + hausdorffEDist s t + hausdorffEDist s t := by
  apply ediam_le_iff.mpr
  intro a ha b hb
  have hdist : edist a b ≤ infEDist a s + ediam s + infEDist b s := by
    calc
      edist a b ≤ ⨅ z ∈ s, (infEDist a s + ediam s + edist b z) := by
        refine le_iInf₂ fun z hz => ?_
        rw [edist_comm b z]
        exact (edist_triangle a z b).trans (add_le_add (edist_le_infEDist_add_ediam hz) le_rfl)
      _ = _ := by simp only [infEDist, ENNReal.add_iInf]
  have ha' := infEDist_le_hausdorffEDist_of_mem (t := s) ha
  have hb' := infEDist_le_hausdorffEDist_of_mem (t := s) hb
  rw [hausdorffEDist_comm (s := t) (t := s)] at ha' hb'
  exact (hdist.trans (add_le_add (add_le_add ha' le_rfl) hb')).trans_eq
    (by rw [add_comm (hausdorffEDist s t) (ediam s)])

private theorem separation_diameter {X Z : Type} [MetricSpace X] [MetricSpace Z]
    (e : CommonEmbedding X Z) :
    ediam (univ : Set Z) ≤ ediam (univ : Set X) + separation e + separation e := by
  let _ := e.metric
  have heL : Isometry e.left := e.left_isometry
  have heR : Isometry e.right := e.right_isometry
  simpa only [separation, heL.ediam_range, heR.ediam_range] using
    ediam_le_ediam_add_hausdorff (range e.left) (range e.right)

private theorem achieves_unbounded {X Z : Type} [MetricSpace X] [MetricSpace Z]
    (hx : IsBounded (univ : Set X)) (hz : ¬ IsBounded (univ : Set Z)) :
    AchievesDistance X Z := by
  have htop (e : CommonEmbedding X Z) : separation e = ⊤ := by
    by_contra he
    exact hz (isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hx.ediam_ne_top, he⟩, he⟩)
      (separation_diameter e)))
  exact ⟨sumEmbedding X Z, fun e => by rw [htop e]; exact le_top⟩

private theorem achieves_empty_left (X Z : Type) [MetricSpace X] [MetricSpace Z] [IsEmpty X] :
    AchievesDistance X Z := by
  have heq (e : CommonEmbedding X Z) : separation e = separation (sumEmbedding X Z) := by
    cases isEmpty_or_nonempty Z with
    | inl hz => simp [separation, range_eq_empty]
    | inr hz =>
      have hr : ∀ f : CommonEmbedding X Z, separation f = ⊤ := by
        intro f
        let _ := f.metric
        change hausdorffEDist (range f.left) (range f.right) = ⊤
        rw [range_eq_empty, hausdorffEDist_comm, hausdorffEDist_empty (range_nonempty _)]
      rw [hr, hr]
  exact ⟨sumEmbedding X Z, fun e => (heq e).symm.le⟩

private theorem achieves_compact (X Z : Type) [MetricSpace X] [MetricSpace Z]
    [CompactSpace X] [CompactSpace Z] [Nonempty X] [Nonempty Z] : AchievesDistance X Z := by
  obtain ⟨f, g, hf, hg, hm⟩ := GromovHausdorff.ghDist_eq_hausdorffDist X Z
  let e : CommonEmbedding X Z := ⟨_, inferInstance, f, g, hf, hg⟩
  refine ⟨e, fun q => ?_⟩
  let _ := q.metric
  have hqL : Isometry q.left := q.left_isometry
  have hqR : Isometry q.right := q.right_isometry
  have hq : separation q ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (range_nonempty _) (range_nonempty _) (isCompact_range hqL.continuous).isBounded
    (isCompact_range hqR.continuous).isBounded
  have he : separation e ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (range_nonempty _) (range_nonempty _) (isCompact_range hf.continuous).isBounded
    (isCompact_range hg.continuous).isBounded
  apply (ENNReal.toReal_le_toReal he hq).mp
  change hausdorffDist (range f) (range g) ≤ hausdorffDist (range q.left) (range q.right)
  rw [← hm]
  exact GromovHausdorff.ghDist_le_hausdorffDist hqL hqR

private def DiameterCertificate (X Z : Type) [MetricSpace X] [MetricSpace Z] : Prop :=
  ∃ (I : Type) (f : I → X) (g : I → Z) (r : ℝ),
    Nonempty I ∧ 0 < r ∧ Function.Surjective f ∧ Function.Surjective g ∧
    (∀ a b, |dist (f a) (f b) - dist (g a) (g b)| ≤ 2 * r) ∧
    ediam (univ : Set Z) = ediam (univ : Set X) + ENNReal.ofReal r + ENNReal.ofReal r

private theorem achieves_certificate {X Z : Type} [MetricSpace X] [MetricSpace Z]
    (hx : IsBounded (univ : Set X)) (hc : DiameterCertificate X Z) : AchievesDistance X Z := by
  obtain ⟨I, f, g, r, hI, hr, hf, hg, hdist, hdiam⟩ := hc
  let m : MetricSpace (X ⊕ Z) := glueMetricApprox f g r hr hdist
  let e : CommonEmbedding X Z := ⟨X ⊕ Z, m, Sum.inl, Sum.inr,
    Isometry.of_dist_eq fun _ _ => rfl, Isometry.of_dist_eq fun _ _ => rfl⟩
  refine ⟨e, fun q => ?_⟩
  have he : separation e ≤ ENNReal.ofReal r := by
    let _ := m
    change hausdorffEDist (range (Sum.inl : X → X ⊕ Z)) (range (Sum.inr : Z → X ⊕ Z)) ≤ _
    apply hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨x, rfl⟩
      obtain ⟨i, rfl⟩ := hf x
      refine ⟨Sum.inr (g i), mem_range_self _, ?_⟩
      rw [edist_dist]
      change ENNReal.ofReal (glueDist f g r (.inl (f i)) (.inr (g i))) ≤ _
      rw [glueDist_glued_points]
    · rintro _ ⟨z, rfl⟩
      obtain ⟨i, rfl⟩ := hg z
      refine ⟨Sum.inl (f i), mem_range_self _, ?_⟩
      rw [edist_comm, edist_dist]
      change ENNReal.ofReal (glueDist f g r (.inl (f i)) (.inr (g i))) ≤ _
      rw [glueDist_glued_points]
  refine he.trans (le_of_not_gt fun hlt => ?_)
  have hlt' := ENNReal.add_lt_add (ENNReal.add_lt_add_left hx.ediam_ne_top hlt) hlt
  exact (not_lt_of_ge (separation_diameter q)) (hdiam ▸ hlt')

/-- For a bounded noncompact complete space and any nonempty compact space,
find a complete tester that fails attainment for the former. The tester may
be compact or admit an exact diameter certificate against the compact space. -/
def H1 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [Nonempty X]
    [CompleteSpace Y], IsBounded (univ : Set Y) → ¬ CompactSpace Y →
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : Nonempty Z),
        (CompactSpace Z ∨ DiameterCertificate X Z) ∧ ¬ AchievesDistance Y Z

/-- Find an unbounded complete tester against which a given unbounded complete
space fails to attain its extended distance. -/
def H2 : Prop :=
  ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y], ¬ IsBounded (univ : Set Y) →
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompleteSpace Z),
      ¬ IsBounded (univ : Set Z) ∧ ¬ AchievesDistance Y Z

theorem main : H1 → H2 → type_of% @OMA.S_mo_434611.main := by
  classical
  intro hbounded hunbounded X Y _ _ _ _ hX hXY
  by_contra hY
  have hx : IsBounded (univ : Set X) := isCompact_univ.isBounded
  by_cases hy : IsBounded (univ : Set Y)
  · cases isEmpty_or_nonempty X with
    | inl h =>
      obtain ⟨Z, _, _, _, _, hz⟩ := hbounded Unit Y hy hY
      exact hz (hXY Z (achieves_empty_left X Z))
    | inr h =>
      obtain ⟨Z, _, _, _, hc, hz⟩ := hbounded X Y hy hY
      rcases hc with hc | hc
      · exact hz (hXY Z (achieves_compact X Z))
      · exact hz (hXY Z (achieves_certificate hx hc))
  · obtain ⟨Z, _, _, hz, hYZ⟩ := hunbounded Y hy
    exact hYZ (hXY Z (achieves_unbounded hx hz))

end OMA.R_mo_434611_R1
