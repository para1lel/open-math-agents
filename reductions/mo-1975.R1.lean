import OMAStatements.S_mo_1975

-- Reduction mo-1975.R1 of Is a smooth closed surface in Euclidean 3-space rigid?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_1975_R1

open Set OMA.S_mo_1975

/-- A time slice agrees locally with an orientation-preserving Euclidean motion. -/
def H1 : Prop :=
  ∀ (Φ : E3 → ℝ) (H : ℝ → E3 → E3),
    IsSmoothClosedSurface Φ → IsIsometricDeformation Φ H → ∀ (t : ℝ)
    (x : (Φ ⁻¹' {0} : Set E3)),
    ∃ (U : Set (Φ ⁻¹' {0} : Set E3)) (A : E3 ≃ᵃⁱ[ℝ] E3),
      IsOpen U ∧ x ∈ U ∧ LinearMap.det A.linear.toLinearMap = 1 ∧
        ∀ y ∈ U, H t y = A y

/-- Every nonempty relatively open patch of a smooth surface has a noncollinear triple. -/
def H2 : Prop :=
  ∀ (Φ : E3 → ℝ), IsSmoothClosedSurface Φ →
    ∀ U : Set (Φ ⁻¹' {0} : Set E3), IsOpen U → U.Nonempty →
      ∃ p : Fin 3 → (Φ ⁻¹' {0} : Set E3),
        (∀ i, p i ∈ U) ∧ AffineIndependent ℝ (fun i => (p i : E3))

/-- Two proper Euclidean motions in dimension three coincide if they agree on a noncollinear triple. -/
def H3 : Prop :=
  ∀ (A B : E3 ≃ᵃⁱ[ℝ] E3) (p : Fin 3 → E3),
    LinearMap.det A.linear.toLinearMap = 1 → LinearMap.det B.linear.toLinearMap = 1 →
    AffineIndependent ℝ p → (∀ i, A (p i) = B (p i)) → A = B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_1975.main := by
  intro hLocal hTriple hUnique Φ H hΦ hH t
  let S : Set E3 := Φ ⁻¹' {0}
  have hS : IsConnected S := hΦ.2.2.1
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  obtain ⟨U₀, A, hU₀, hxU₀, hA, hEq₀⟩ := hLocal Φ H hΦ hH t ⟨x₀, hx₀⟩
  let good : Set S := {x | ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, H t y = A y}
  have hGood : IsOpen good := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨U, hU, hx, hEq⟩
    exact Filter.mem_of_superset (hU.mem_nhds hx) (fun _ hy => ⟨U, hU, hy, hEq⟩)
  have hBad : IsOpen goodᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨V, B, hV, hxV, hB, hEqB⟩ := hLocal Φ H hΦ hH t x
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    intro y hyV
    change y ∉ good
    rintro ⟨U, hU, hyU, hEqA⟩
    obtain ⟨p, hp, hInd⟩ := hTriple Φ hΦ (U ∩ V) (hU.inter hV) ⟨y, hyU, hyV⟩
    have hAB : A = B := hUnique A B (fun i => (p i : E3)) hA hB hInd fun i =>
      (hEqA (p i) (hp i).1).symm.trans (hEqB (p i) (hp i).2)
    exact hx ⟨V, hV, hxV, fun z hz => (hEqB z hz).trans (congrArg (fun C => C z) hAB.symm)⟩
  have hAll : good = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hBad, hGood⟩ ⟨⟨x₀, hx₀⟩, U₀, hU₀, hxU₀, hEq₀⟩
  refine ⟨A, fun x hx => ?_⟩
  have hxGood : (⟨x, hx⟩ : S) ∈ good := hAll.symm ▸ mem_univ _
  obtain ⟨U, _, hxU, hEq⟩ := hxGood
  exact hEq ⟨x, hx⟩ hxU

end OMA.R_mo_1975_R1
