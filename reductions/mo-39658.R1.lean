import OMAStatements.S_mo_39658

namespace OMA.R_mo_39658_R1

open OMA.S_mo_39658
open scoped Pointwise

private abbrev Op := L2 Burnside →L[ℂ] L2 Burnside

private def IsLaplacian (Ua Va Ub Vb : Op) : Prop :=
  IsLeftTranslation (PresentedGroup.of 0 : Burnside) Ua ∧
    IsLeftTranslation (PresentedGroup.of 0 : Burnside)⁻¹ Va ∧
    IsLeftTranslation (PresentedGroup.of 1 : Burnside) Ub ∧
    IsLeftTranslation (PresentedGroup.of 1 : Burnside)⁻¹ Vb

/-- The four left translations exist and their sum is self-adjoint. -/
def H1 : Prop :=
  ∃ Ua Va Ub Vb : Op, IsLaplacian Ua Va Ub Vb ∧
    star (Ua + Va + Ub + Vb) = Ua + Va + Ub + Vb

/-- An operator in the Burnside group algebra commuting with the Laplacian is
    a pointwise norm limit of a sequence of polynomials in the Laplacian. -/
def H2 : Prop :=
  ∀ Ua Va Ub Vb : Op, IsLaplacian Ua Va Ub Vb →
    let T := Ua + Va + Ub + Vb
    ∀ X ∈ groupVN Burnside, Commute T X →
      ∃ p : ℕ → Polynomial ℂ,
        ∀ v : L2 Burnside, Filter.Tendsto (fun n => Polynomial.aeval T (p n) v)
          Filter.atTop (nhds (X v))

section

private theorem polynomialLimitMem {T X : Op} (p : ℕ → Polynomial ℂ)
    (hp : ∀ v : L2 Burnside, Filter.Tendsto (fun n => Polynomial.aeval T (p n) v)
      Filter.atTop (nhds (X v))) :
    X ∈ Set.centralizer (Set.centralizer ({T} : Set Op)) := by
  intro Y hY
  have hsub : Algebra.adjoin ℂ ({T} : Set Op) ≤ Subalgebra.centralizer ℂ ({Y} : Set Op) := by
    apply Algebra.adjoin_le
    intro U hU
    have hUT := Set.mem_singleton_iff.mp hU
    subst U
    change T ∈ Set.centralizer ({Y} : Set Op)
    intro V hV
    have hVY := Set.mem_singleton_iff.mp hV
    subst V
    exact (hY T (Set.mem_singleton T)).symm
  have hcomm (n : ℕ) : Y * Polynomial.aeval T (p n) = Polynomial.aeval T (p n) * Y := by
    have hh := hsub (Polynomial.aeval_mem_adjoin_singleton ℂ T (p := p n))
    exact hh Y (Set.mem_singleton Y)
  apply ContinuousLinearMap.ext
  intro v
  have h₁ := (Y.continuous.tendsto (X v)).comp (hp v)
  have h₂ := hp (Y v)
  have he : (fun n => Y (Polynomial.aeval T (p n) v)) =
      (fun n => Polynomial.aeval T (p n) (Y v)) := by
    funext n
    exact congrArg (fun A : Op => A v) (hcomm n)
  change Y (X v) = X (Y v)
  exact tendsto_nhds_unique (show Filter.Tendsto _ _ _ from he ▸ h₁) h₂

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_39658.main := by
  intro h1 h2
  obtain ⟨Ua, Va, Ub, Vb, hU, hstar⟩ := h1
  obtain ⟨ha, hia, hb, hib⟩ := hU
  have hU : IsLaplacian Ua Va Ub Vb := ⟨ha, hia, hb, hib⟩
  refine ⟨Ua, Va, Ub, Vb, ha, hia, hb, hib, ?_⟩
  let T := Ua + Va + Ub + Vb
  let S : Set Op := {U | ∃ g : Burnside, IsLeftTranslation g U}
  change IsMASA (Set.centralizer (Set.centralizer ({T} : Set Op))) (groupVN Burnside)
  have hT : T ∈ groupVN Burnside := by
    change T ∈ Subalgebra.centralizer ℂ (Set.centralizer S)
    exact add_mem (add_mem (add_mem
      (Set.subset_centralizer_centralizer ⟨_, ha⟩)
      (Set.subset_centralizer_centralizer ⟨_, hia⟩))
      (Set.subset_centralizer_centralizer ⟨_, hb⟩))
      (Set.subset_centralizer_centralizer ⟨_, hib⟩)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ ({T} : Set Op) : Set Op), ?_⟩
    rw [StarSubalgebra.coe_centralizer_centralizer, Set.star_singleton,
      show star T = T from hstar, Set.union_self]
  · apply Set.centralizer_centralizer_comm_of_comm
    intro X hX Y hY
    rw [Set.mem_singleton_iff.mp hX, Set.mem_singleton_iff.mp hY]
  · have hs : ({T} : Set Op) ⊆ S.centralizer.centralizer := by simpa [groupVN, S] using hT
    have h := Set.centralizer_subset (Set.centralizer_subset hs)
    simpa [groupVN, S, Set.centralizer_centralizer_centralizer] using h
  · intro B hB hAB hBM X hX
    have hTB : T ∈ B := hAB (Set.subset_centralizer_centralizer (Set.mem_singleton T))
    obtain ⟨p, hp⟩ := h2 Ua Va Ub Vb hU X (hBM hX) (hB.2 T hTB X hX)
    exact polynomialLimitMem p hp

end OMA.R_mo_39658_R1
