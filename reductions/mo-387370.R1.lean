import OMAStatements.S_mo_387370
import Mathlib

/-!
The finite tuple of orbit coordinates embeds the sphere in a finite product.
The identity coordinate recovers the point. Coordinate permutations implement
the action and make the graph metric invariant while retaining bi-Lipschitz
comparison with the round chordal metric. A smooth parametrized model of the
orbit graph with smooth recovery coordinates induces a smooth action.
-/

namespace OMA.R_mo_387370_R1

open OMA.S_mo_387370 Set Topology Manifold
open scoped Manifold ContDiff NNReal

private abbrev E := EuclideanSpace ℝ (Fin 4)

private def Orbit {G : Type} [Group G] (ρ : G →* (S3 ≃ₜ S3)) (x : S3) : G → E :=
  fun g => (ρ g x : E)

private def shift {G : Type} [Group G] (g : G) (u : G → E) : G → E :=
  fun k => u (k * g)

private theorem orbit_shift {G : Type} [Group G] (ρ : G →* (S3 ≃ₜ S3)) (g : G) (x : S3) :
    Orbit ρ (ρ g x) = shift g (Orbit ρ x) := by
  funext k
  simp only [Orbit, shift, map_mul, Homeomorph.mul_apply]

private theorem orbit_continuous {G : Type} [Group G] (ρ : G →* (S3 ≃ₜ S3)) :
    Continuous (Orbit ρ) :=
  continuous_pi fun g => continuous_subtype_val.comp (ρ g).continuous

private theorem orbit_injective {G : Type} [Group G] (ρ : G →* (S3 ≃ₜ S3)) :
    Function.Injective (Orbit ρ) := by
  intro x y h
  apply Subtype.ext
  simpa [Orbit, map_one] using congrFun h 1

private theorem orbit_lipschitz {G : Type} [Group G] [Fintype G] (ρ : G →* (S3 ≃ₜ S3))
    (hρ : ∀ g, ∃ K, LipschitzWith K (ρ g)) : ∃ K : ℝ≥0, LipschitzWith K (Orbit ρ) := by
  classical
  choose L hL using hρ
  refine ⟨Finset.univ.sup L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2
  intro g
  exact (hL g).dist_le_mul x y |>.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.le_sup (f := L) (Finset.mem_univ g)) dist_nonneg)

private theorem orbit_lower {G : Type} [Group G] [Fintype G] (ρ : G →* (S3 ≃ₜ S3)) (x y : S3) :
    dist x y ≤ dist (Orbit ρ x) (Orbit ρ y) := by
  change dist (x : E) (y : E) ≤ _
  simpa [Orbit, map_one] using (dist_le_pi_dist (Orbit ρ x) (Orbit ρ y) (1 : G))

private theorem shift_isometry {G : Type} [Group G] [Fintype G] (g : G) : Isometry (shift g) := by
  apply Isometry.of_dist_eq
  intro u v
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).2
    exact fun k => dist_le_pi_dist u v (k * g)
  · apply (dist_pi_le_iff dist_nonneg).2
    intro k
    simpa [shift, mul_assoc] using dist_le_pi_dist (shift g u) (shift g v) (k * g⁻¹)

private theorem shift_smooth {G : Type} [Group G] [Fintype G] (g : G) :
    ContDiff ℝ ∞ (shift g) :=
  contDiff_pi.mpr fun k => contDiff_apply ℝ E (k * g)

private def conjugate {G : Type} [Group G] (ρ : G →* (S3 ≃ₜ S3)) (h : S3 ≃ₜ S3) :
    G →* (S3 ≃ₜ S3) where
  toFun g := h * ρ g * h.symm
  map_one' := by
    apply Homeomorph.ext
    intro x
    change h (ρ 1 (h.symm x)) = x
    rw [map_one]
    exact h.apply_symm_apply x
  map_mul' g k := by
    apply Homeomorph.ext
    intro x
    change h (ρ (g * k) (h.symm x)) = h (ρ g (h.symm (h (ρ k (h.symm x)))))
    rw [map_mul, Homeomorph.mul_apply, h.symm_apply_apply]

/-- Replace the orbit graph with an equivariantly homeomorphic graph admitting
smooth parametrization and smooth recovery of the parameters. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (S3 ≃ₜ S3)),
    (∃ K : ℝ≥0, LipschitzWith K (Orbit ρ)) →
    (∀ x y : S3, dist x y ≤ dist (Orbit ρ x) (Orbit ρ y)) →
    (∀ g : G, Isometry (shift g)) →
    ∃ (j : S3 → G → E) (r : (G → E) → E),
      ContMDiff (𝓡 3) 𝓘(ℝ, G → E) ∞ j ∧ ContDiff ℝ ∞ r ∧
      (∀ x, r (j x) = (x : E)) ∧
      ∃ Φ : range (Orbit ρ) ≃ₜ range j,
        ∀ (g : G) (x : S3),
          (Φ ⟨Orbit ρ (ρ g x), mem_range_self _⟩ : G → E) =
            shift g (Φ ⟨Orbit ρ x, mem_range_self _⟩ : G → E)

/-- Linearize any finite action on the standard sphere whose action maps are smooth. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (η : G →* (S3 ≃ₜ S3)),
    (∀ g, ContMDiff (𝓡 3) (𝓡 3) ∞ (η g)) →
    ∃ (h : S3 ≃ₜ S3) (σ : G →* (E ≃ₗᵢ[ℝ] E)),
      ∀ (g : G) (x : S3), (h (η g x) : E) = σ g (h x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_387370.main := by
  intro hgraph hlin G _ _ ρ hρ
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fact (Module.finrank ℝ E = 3 + 1) := ⟨by simp [E]⟩
  obtain ⟨j, r, hj, hr, hrj, Φ, hΦ⟩ :=
    hgraph G ρ (orbit_lipschitz ρ hρ) (orbit_lower ρ) shift_isometry
  have hjinj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    rw [← hrj x, ← hrj y, h]
  let A := ((orbit_continuous ρ).isClosedEmbedding (orbit_injective ρ)).isEmbedding.toHomeomorph
  let B := (hj.continuous.isClosedEmbedding hjinj).isEmbedding.toHomeomorph
  let c : S3 ≃ₜ S3 := (A.trans Φ).trans B.symm
  have hc (g : G) (x : S3) : j (c (ρ g x)) = shift g (j (c x)) := by
    have hB (y : S3) : j (c y) = (Φ ⟨Orbit ρ y, mem_range_self _⟩ : G → E) := by
      exact congrArg Subtype.val (B.apply_symm_apply (Φ (A y)))
    rw [hB, hB]
    exact hΦ g x
  let η := conjugate ρ c
  have hη (g : G) (x : S3) : η g (c x) = c (ρ g x) := by
    change c (ρ g (c.symm (c x))) = _
    rw [c.symm_apply_apply]
  have hs (g : G) : ContMDiff (𝓡 3) (𝓡 3) ∞ (η g) := by
    have hform (x : S3) : (η g x : E) = r (shift g (j x)) := by
      obtain ⟨y, rfl⟩ := c.surjective x
      rw [hη, ← hc, hrj]
    have hs' : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ (fun x : S3 => r (shift g (j x))) :=
      (hr.comp (shift_smooth g)).contMDiff.comp hj
    have hs'' : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ (fun x : S3 => (η g x : E)) := by
      convert hs' using 1
      exact funext hform
    exact hs''.codRestrict_sphere (fun x => (η g x).2)
  obtain ⟨h, σ, hσ⟩ := hlin G η hs
  refine ⟨c.trans h, σ, fun g x => ?_⟩
  change (h (c (ρ g x)) : E) = σ g (h (c x))
  rw [← hη]
  exact hσ g (c x)

end OMA.R_mo_387370_R1
