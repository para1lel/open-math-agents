import OMAStatements.S_mo_349703

-- Reduction mo-349703.R1 of How many steps on $S_n$ are required to span $V\wedge V$, $V = K^n$?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_349703_R1

open OMA.S_mo_349703
open scoped Pointwise

/-- Extending scalars preserves a spanning permutation orbit in the exterior square. -/
private theorem spanningBound_of_algebra (F K : Type*) [Field F] [Field K] [Algebra F K]
    {k : ℕ → ℕ} (h : SpanningBound F k) : SpanningBound K k := by
  classical
  intro n A hOne hInv hClosure
  obtain ⟨w, hw⟩ := h n A hOne hInv hClosure
  let W := RestrictScalars F K (⋀[K]^2 (Fin n → K))
  letI originalModule : Module K W := RestrictScalars.moduleOrig F K _
  -- The exterior-power lift and the scalar tower must use the same addition on W.
  letI wedgeAddGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  letI : AddCommMonoid W := wedgeAddGroup.toAddCommMonoid
  letI : Module K W := originalModule
  letI wedgeModule : Module F W := Module.restrictScalars F K W
  letI : IsScalarTower F K W := IsScalarTower.restrictScalars F K W
  let castVec : (Fin n → F) →ₗ[F] (Fin n → K) :=
    LinearMap.pi fun i => (Algebra.linearMap F K).comp (LinearMap.proj i)
  let wedgeK : AlternatingMap K (Fin n → K) W (Fin 2) := exteriorPower.ιMulti K 2
  let alt : AlternatingMap F (Fin n → K) W (Fin 2) :=
    { wedgeK.toMultilinearMap.restrictScalars F with
      map_eq_zero_of_eq' := fun v i j hij hne => wedgeK.map_eq_zero_of_eq v hij hne }
  let extend : (⋀[F]^2 (Fin n → F)) →ₗ[F] W :=
    (@exteriorPower.alternatingMapLinearEquiv F _ 2 (Fin n → F) W _ _ wedgeAddGroup wedgeModule)
      (alt.compLinearMap castVec)
  have extend_ιMulti (v : Fin 2 → Fin n → F) :
      extend (exteriorPower.ιMulti F 2 v) = wedgeK (castVec ∘ v) := by
    calc
      _ = (alt.compLinearMap castVec) v :=
        @exteriorPower.alternatingMapLinearEquiv_apply_ιMulti F _ 2 (Fin n → F) W _ _
          wedgeAddGroup wedgeModule (alt.compLinearMap castVec) v
      _ = _ := rfl
  let actK (g : Equiv.Perm (Fin n)) : W →ₗ[K] W := onWedge K g
  have actK_wedge (g : Equiv.Perm (Fin n)) (v : Fin 2 → Fin n → K) :
      actK g (wedgeK v) = wedgeK ((LinearEquiv.piCongrLeft' K (fun _ : Fin n => K) g) ∘ v) :=
    exteriorPower.map_apply_ιMulti _ v
  have equivariant (g : Equiv.Perm (Fin n)) (x : ⋀[F]^2 (Fin n → F)) :
      extend (onWedge F g x) = actK g (extend x) := by
    have comm : extend.comp (onWedge F g) = ((actK g).restrictScalars F).comp extend := by
      apply @exteriorPower.linearMap_ext F _ 2 (Fin n → F) W _ _ wedgeAddGroup wedgeModule
      apply AlternatingMap.ext
      intro v
      change extend (onWedge F g (exteriorPower.ιMulti F 2 v)) =
        actK g (extend (exteriorPower.ιMulti F 2 v))
      simp only [onWedge, exteriorPower.map_apply_ιMulti, extend_ιMulti, actK_wedge]
      rfl
    exact LinearMap.congr_fun comm x
  have cast_basis (i : Fin n) : castVec (Pi.basisFun F (Fin n) i) = Pi.basisFun K (Fin n) i := by
    funext j
    simp only [Pi.basisFun_apply]
    change algebraMap F K ((Pi.single i (1 : F) : Fin n → F) j) =
      (Pi.single i (1 : K) : Fin n → K) j
    by_cases hji : j = i <;> simp [Pi.single, hji]
  refine ⟨extend w, top_unique ?_⟩
  let P : Submodule K W := Submodule.span K ((fun g => actK g (extend w)) '' (A ^ k n))
  have hrange (x : ⋀[F]^2 (Fin n → F)) : extend x ∈ P := by
    change x ∈ (P.restrictScalars F).comap extend
    have hle : Submodule.span F ((fun g => onWedge F g w) '' (A ^ k n)) ≤
        (P.restrictScalars F).comap extend := by
      rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      change extend (onWedge F g w) ∈ P
      rw [equivariant]
      exact Submodule.subset_span ⟨g, hg, rfl⟩
    exact hle (hw.symm ▸ Submodule.mem_top)
  change (⊤ : Submodule K W) ≤ P
  have hspan : Submodule.span K (Set.range fun s =>
      (exteriorPower.ιMulti_family K 2 (Pi.basisFun K (Fin n)) s : W)) = ⊤ :=
    exteriorPower.ιMulti_family_span_of_span K (n := 2) (Pi.basisFun K (Fin n)).span_eq
  refine hspan.ge.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨s, rfl⟩
  have hext : extend (exteriorPower.ιMulti_family F 2 (Pi.basisFun F (Fin n)) s) =
      wedgeK (fun i => Pi.basisFun K (Fin n) (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
    simp only [exteriorPower.ιMulti_family, extend_ιMulti, Function.comp_def, cast_basis]
  change wedgeK (fun i => Pi.basisFun K (Fin n) (Set.powersetCard.ofFinEmbEquiv.symm s i)) ∈ P
  rw [← hext]
  exact hrange _

/-- The strongest growth bound over the characteristic-zero prime field. -/
def H1 : Prop :=
  ∃ k : ℕ → ℕ, SpanningBound ℚ k ∧ Asymptotics.IsBigO Filter.atTop
    (fun n => (k n : ℝ)) (fun n => (n : ℝ) * Real.log n)

/-- The strongest growth bound over each positive-characteristic prime field. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ k : ℕ → ℕ, SpanningBound (ZMod p) k ∧ Asymptotics.IsBigO Filter.atTop
      (fun n => (k n : ℝ)) (fun n => (n : ℝ) * Real.log n)

theorem main : H1 → H2 → type_of% @OMA.S_mo_349703.main := by
  intro hRat hPrime K _
  obtain ⟨k, hk, hgrowth⟩ : ∃ k : ℕ → ℕ, SpanningBound K k ∧ Asymptotics.IsBigO
      Filter.atTop (fun n => (k n : ℝ)) (fun n => (n : ℝ) * Real.log n) := by
    rcases CharP.exists' K with hZero | ⟨p, hFact, hChar⟩
    · have := hZero
      obtain ⟨k, hk, h⟩ := hRat
      exact ⟨k, spanningBound_of_algebra ℚ K hk, h⟩
    · have := hFact
      have := hChar
      let algebraOnK : Algebra (ZMod p) K := ZMod.algebra K p
      obtain ⟨k, hk, h⟩ := hPrime p
      exact ⟨k, spanningBound_of_algebra (ZMod p) K hk, h⟩
  have hSq : Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => (n : ℝ) * Real.log n) (fun n => (n : ℝ) ^ 2) := by
    have h := (Asymptotics.isBigO_refl (fun x : ℝ => x) Filter.atTop).mul_isLittleO
      Real.isLittleO_log_id_atTop
    exact (h.congr_right (fun x => (pow_two x).symm)).comp_tendsto tendsto_natCast_atTop_atTop
  have hThreeHalves : Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => (n : ℝ) * Real.log n) (fun n => (n : ℝ) ^ (3 / 2 : ℝ)) := by
    have h := (Asymptotics.isBigO_refl (fun x : ℝ => x) Filter.atTop).mul_isLittleO
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
    refine (h.comp_tendsto tendsto_natCast_atTop_atTop).congr_right fun n => ?_
    calc
      (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one]
      _ = (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num)]
        norm_num
  exact ⟨⟨k, hk, hgrowth.trans_isLittleO hSq⟩,
    ⟨k, hk, (hgrowth.trans_isLittleO hThreeHalves).isBigO⟩, ⟨k, hk, hgrowth⟩⟩

end OMA.R_mo_349703_R1
