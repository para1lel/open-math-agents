import OMAStatements.S_mo_283228
import Mathlib

/-!
Subtract the image of each zero vector before lifting the rescaling homotopy
coordinatewise through the real covers of the circle. Each resulting fiber map
is bijective by lifting in the opposite direction through the given covering.
It remains to pass from a continuous fiberwise bijection to a topological
trivialization and to apply an obstruction to that trivialization.
-/

namespace OMA.R_mo_283228_R1

open OMA.S_mo_283228 Set

private theorem exists_normalized_lift {n : ℕ}
    (φ : TS n → Metric.sphere (0 : E n) 1 × Torus n) (hφ : Continuous φ) :
    ∃ L : TS n → (Fin n → ℝ), Continuous L ∧
      ∀ (p : TS n) (i : Fin n), (L p i : UnitAddCircle) =
        (φ p).2 i - (φ ⟨(p.1.1, 0), p.2.1, inner_zero_right p.1.1⟩).2 i := by
  let rescale (a : unitInterval × TS n) : TS n :=
    ⟨(a.2.1.1, (a.1 : ℝ) • a.2.1.2), a.2.2.1, by
      rw [inner_smul_right, a.2.2.2, mul_zero]⟩
  have hrescale : Continuous rescale := by
    apply Continuous.subtype_mk
    exact ((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).smul
        ((continuous_snd.comp continuous_subtype_val).comp continuous_snd))
  have hz (p : TS n) : rescale (0, p) =
      ⟨(p.1.1, 0), p.2.1, inner_zero_right p.1.1⟩ := by
    apply Subtype.ext
    change (p.1.1, (0 : ℝ) • p.1.2) = (p.1.1, 0)
    rw [zero_smul]
  have ho (p : TS n) : rescale (1, p) = p := by
    apply Subtype.ext
    change (p.1.1, (1 : ℝ) • p.1.2) = p.1
    rw [one_smul]
  let H (i : Fin n) : C(unitInterval × TS n, UnitAddCircle) :=
    ⟨fun a => (φ (rescale a)).2 i - (φ (rescale (0, a.2))).2 i, by
      exact (((continuous_apply i).comp continuous_snd).comp (hφ.comp hrescale)).sub
        (((continuous_apply i).comp continuous_snd).comp
          (hφ.comp (hrescale.comp (continuous_const.prodMk continuous_snd))))⟩
  have h₀ (i : Fin n) (p : TS n) : H i (0, p) = ((0 : ℝ) : UnitAddCircle) := by
    change (φ (rescale (0, p))).2 i - (φ (rescale (0, p))).2 i = _
    rw [sub_self, AddCircle.coe_zero]
  let lift (i : Fin n) := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy
    (H i) (ContinuousMap.const (TS n) (0 : ℝ)) (h₀ i)
  refine ⟨fun p i => lift i (1, p), continuous_pi (fun i =>
    (lift i).continuous.comp (continuous_const.prodMk continuous_id)), ?_⟩
  intro p i
  have h := congr_fun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_lifts
    (H i) (ContinuousMap.const (TS n) (0 : ℝ)) (h₀ i)) (1, p)
  change (lift i (1, p) : UnitAddCircle) =
    (φ (rescale (1, p))).2 i - (φ (rescale (0, p))).2 i at h
  rwa [ho p, hz p] at h

private theorem lift_bijective_on_fiber {n : ℕ}
    (φ : TS n → Metric.sphere (0 : E n) 1 × Torus n) (hφ : IsFiberwiseCovering φ)
    {L : TS n → (Fin n → ℝ)} (hL : Continuous L)
    (hproj : ∀ (p : TS n) (i : Fin n), (L p i : UnitAddCircle) =
      (φ p).2 i - (φ ⟨(p.1.1, 0), p.2.1, inner_zero_right p.1.1⟩).2 i)
    (x : E n) (hx : ‖x‖ = 1) :
    Function.Bijective fun v : {v : E n // inner ℝ x v = 0} => L ⟨(x, v.1), hx, v.2⟩ := by
  let F := {v : E n | inner ℝ x v = 0}
  let z : F := ⟨0, inner_zero_right x⟩
  have hconv : Convex ℝ F := by
    change Convex ℝ ((innerSL ℝ x).toLinearMap.ker : Set (E n))
    exact Submodule.convex _
  let _ : ContractibleSpace F := hconv.contractibleSpace ⟨z, z.property⟩
  let mk (v : F) : TS n := ⟨(x, v.1), hx, v.2⟩
  have hmk : Continuous mk :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  let f (v : F) := (φ (mk v)).2
  have hf : IsCoveringMap f := hφ.2.2 x hx
  let g (v : F) := L (mk v)
  have hg : Continuous g := hL.comp hmk
  let q (w : Fin n → ℝ) : Torus n := fun i => (w i : UnitAddCircle) + f z i
  have hq : Continuous q := continuous_pi fun i =>
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).continuous.comp (continuous_apply i)).add continuous_const
  have hqg (v : F) : q (g v) = f v := by
    funext i
    change (L (mk v) i : UnitAddCircle) + f z i = f v i
    rw [hproj (mk v) i]
    exact sub_add_cancel _ _
  obtain ⟨k, ⟨hkz, hk⟩, _⟩ := hf.existsUnique_continuousMap_lifts
    (⟨q, hq⟩ : C(Fin n → ℝ, Torus n)) (g z) z (hqg z).symm
  have hl : (fun v : F => k (g v)) = id := by
    apply hf.eq_of_comp_eq (k.continuous.comp hg) continuous_id _ z hkz
    funext v
    exact (congr_fun hk (g v)).trans (hqg v)
  have hr (w : Fin n → ℝ) : g (k w) = w := by
    funext i
    have heq := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      ((continuous_apply i).comp (hg.comp k.continuous)) (continuous_apply i)
      (g₁ := fun a => g (k a) i) (g₂ := fun a => a i) ?_ (g z)
      (congrArg (fun a => g a i) hkz)
    · exact congr_fun heq w
    · funext a
      change (g (k a) i : UnitAddCircle) = (a i : UnitAddCircle)
      have h : q (g (k a)) = q a := (hqg (k a)).trans (congr_fun hk a)
      exact add_right_cancel (congr_fun h i)
  exact ⟨(show Function.LeftInverse k g from congr_fun hl).injective,
    (show Function.RightInverse k g from hr).surjective⟩

/-- The openness conclusion of invariance of domain for a continuous
injection from the sphere tangent bundle into the trivial bundle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : TS n → Metric.sphere (0 : E n) 1 × (Fin n → ℝ)),
    Continuous f → Function.Injective f → IsOpenMap f

/-- A positive-dimensional sphere whose tangent bundle is topologically
trivial over the sphere has dimension one, three or seven. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∃ e : TS n ≃ₜ Metric.sphere (0 : E n) 1 × (Fin n → ℝ),
      ∀ p : TS n, ((e p).1 : E n) = p.1.1) → n = 1 ∨ n = 3 ∨ n = 7

theorem main : H1 → H2 → type_of% @OMA.S_mo_283228.main := by
  classical
  intro hopen hdim n hn ⟨φ, hφ⟩
  obtain ⟨L, hL, hproj⟩ := exists_normalized_lift φ hφ.1
  let base (p : TS n) : Metric.sphere (0 : E n) 1 :=
    ⟨p.1.1, by simpa [Metric.mem_sphere] using p.2.1⟩
  let F (p : TS n) := (base p, L p)
  have hF : Continuous F :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk hL
  have hbij (x : E n) (hx : ‖x‖ = 1) := lift_bijective_on_fiber φ hφ hL hproj x hx
  have hinj : Function.Injective F := by
    rintro ⟨⟨x, v⟩, hx, hv⟩ ⟨⟨y, w⟩, hy, hw⟩ heq
    have hxy : x = y := congrArg (fun p => p.1.val) heq
    subst y
    have hvw := (hbij x hx).1 (a₁ := ⟨v, hv⟩) (a₂ := ⟨w, hw⟩) (congrArg Prod.snd heq)
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val hvw))
  have hsurj : Function.Surjective F := by
    rintro ⟨x, w⟩
    have hx : ‖(x : E n)‖ = 1 := (dist_zero_right (x : E n)).symm.trans x.property
    obtain ⟨v, hv⟩ := (hbij x hx).2 w
    exact ⟨⟨(x, v.1), hx, v.2⟩, Prod.ext (Subtype.ext rfl) hv⟩
  let e := (Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hF
    (hopen n F hF hinj)
  exact hdim n hn ⟨e, fun _ => rfl⟩

end OMA.R_mo_283228_R1
