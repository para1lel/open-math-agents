import OMAReductions.R_arxiv_1906_09614_R1
import Mathlib

/-
Reduction 1 of `arxiv-1906.09614.R1.H1` (Kolodziej-Tosatti Morse lower bound on compact
Hermitian manifolds, arXiv:1906.09614 Conjecture 1.2).

Proves unconditionally in `main`:
1. Smoothness, Hermitian symmetry (via Schwarz symmetry of second Frechet derivatives), and
   exact holomorphic overlap covariance `representative c A u i z = J^H * rep_j(phi z) * J`
   (via the first-order holomorphic chain rule and 1D Cauchy integral formula for partial
   derivatives of holomorphic transition maps), establishing `realForm c (representative c A u)`.
2. Finite Lebesgue integrability `IntegrableOn (fun z => (B i z).det.re) (c i).target` for
   every `realForm c B` on a compact complex manifold (including unbounded chart targets),
   proved via `LinearMap.det_restrictScalars`, `Algebra.norm_complex_apply`, and change of
   variables `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul` over a finite
   compact-ball atlas cover.
3. Closedness of the positive-semidefinite cone, Borel measurability of the positive locus on
   each `chartPiece`, and nonnegativity `0 <= positiveMass c B`, unconditionally discharging
   `totalMass c A <= 0` and `IsEmpty X`.
4. Continuity of smooth potentials and constant-shift gauge normalization (`min u = 0`).
5. Order-preserving empty-chart pruning forcing `∀ i, (c i).source.Nonempty`.
6. Full topological disconnected-to-connected component reduction (`ConnectedSpace X`) via
   local connectedness of complex manifolds, compactness, finite clopen component partition,
   and exact additivity of `totalMass` and `positiveMass`.

Splits the fully reduced compact connected nonempty Hermitian core orthogonally by complex
dimension into three pairwise-disjoint, non-vacuous hypotheses (each strictly implied by
`OMA.R_arxiv_1906_09614_R1.H1`):
- `H1`: complex curves (`n = 1`),
- `H2`: complex surfaces (`n = 2`),
- `H3`: higher-dimensional complex manifolds (`3 <= n`).
-/

namespace OMA.R_arxiv_1906_09614_R1_H1_R1

open Matrix MeasureTheory Set Complex OMA.S_arxiv_1906_09614
open scoped ContDiff ComplexOrder Classical

section

/- ============================================================================
   Part 1: Differential calculus of `directional`, `dz`, `dbar`, `representative`
   ============================================================================ -/

private lemma update_add_mul_eq {n : ℕ} (z : V n) (a : Fin n) (w : ℂ) (t : ℝ) :
    Function.update z a (z a + (t : ℂ) * w) = z + t • (Pi.single a w : V n) := by
  ext k
  by_cases hka : k = a
  · subst hka
    simp [Complex.real_smul]
  · simp [Function.update_of_ne hka, Pi.single_eq_of_ne hka]

private lemma hasDerivAt_update_line {n : ℕ} (z : V n) (a : Fin n) (w : ℂ) :
    HasDerivAt (fun t : ℝ => Function.update z a (z a + (t : ℂ) * w)) (Pi.single a w) 0 := by
  have heq : (fun t : ℝ => Function.update z a (z a + (t : ℂ) * w)) =
      fun t : ℝ => z + t • (Pi.single a w : V n) := funext (update_add_mul_eq z a w)
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => t • (Pi.single a w : V n)) (Pi.single a w) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a w : V n)
  simpa using h1.const_add z

private lemma directional_eq_fderiv {n : ℕ} {f : V n → ℂ} {z : V n}
    (hf : DifferentiableAt ℝ f z) (a : Fin n) (w : ℂ) :
    directional a w f z = fderiv ℝ f z (Pi.single a w) := by
  unfold directional
  have h0 : Function.update z a (z a + ((0 : ℝ) : ℂ) * w) = z := by
    simp
  have hcomp : HasDerivAt (fun t : ℝ => f (Function.update z a (z a + (t : ℂ) * w)))
      (fderiv ℝ f z (Pi.single a w)) 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f z) (Function.update z a (z a + ((0 : ℝ) : ℂ) * w)) := by
      simpa [h0] using hf.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_update_line z a w)
  exact hcomp.deriv

private lemma directional_congr_of_eventuallyEq {n : ℕ} {f g : V n → ℂ} {z : V n}
    (hfg : f =ᶠ[nhds z] g) (a : Fin n) (w : ℂ) :
    directional a w f z = directional a w g z := by
  unfold directional
  have hcont : ContinuousAt (fun t : ℝ => Function.update z a (z a + (t : ℂ) * w)) 0 :=
    (hasDerivAt_update_line z a w).continuousAt
  have h0 : Function.update z a (z a + ((0 : ℝ) : ℂ) * w) = z := by simp
  have hev : (fun t : ℝ => f (Function.update z a (z a + (t : ℂ) * w))) =ᶠ[nhds (0 : ℝ)]
      (fun t : ℝ => g (Function.update z a (z a + (t : ℂ) * w))) := by
    rw [← h0] at hfg
    exact hcont.eventually hfg
  exact hev.deriv_eq

private lemma dbar_congr_of_eventuallyEq {n : ℕ} {f g : V n → ℂ} {z : V n}
    (hfg : f =ᶠ[nhds z] g) (a : Fin n) :
    dbar a f z = dbar a g z := by
  unfold dbar
  rw [directional_congr_of_eventuallyEq hfg a 1, directional_congr_of_eventuallyEq hfg a I]

private lemma dz_congr_of_eventuallyEq {n : ℕ} {f g : V n → ℂ} {z : V n}
    (hfg : f =ᶠ[nhds z] g) (b : Fin n) :
    dz b f z = dz b g z := by
  unfold dz
  rw [directional_congr_of_eventuallyEq hfg b 1, directional_congr_of_eventuallyEq hfg b I]

private lemma contDiffOn_directional {n : ℕ} {U : Set (V n)} (hU : IsOpen U) {f : V n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (a : Fin n) (w : ℂ) :
    ContDiffOn ℝ ∞ (directional a w f) U := by
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ f U) U :=
    hf.fderivWithin hU.uniqueDiffOn (by simp)
  have happ : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ f U z (Pi.single a w)) U := by
    change ContDiffOn ℝ ∞ (⇑((ContinuousLinearMap.apply ℝ ℂ) (Pi.single a w)) ∘ fderivWithin ℝ f U) U
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single a w)).contDiff.comp_contDiffOn hfd
  refine happ.congr fun z hz => ?_
  have hdiff : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  rw [directional_eq_fderiv hdiff a w, fderivWithin_of_isOpen hU hz]

private lemma contDiffOn_dbar {n : ℕ} {U : Set (V n)} (hU : IsOpen U) {f : V n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (a : Fin n) :
    ContDiffOn ℝ ∞ (dbar a f) U := by
  unfold dbar
  exact ((contDiffOn_directional hU hf a 1).add
    (contDiffOn_const.mul (contDiffOn_directional hU hf a I))).div_const 2

private lemma contDiffOn_dz {n : ℕ} {U : Set (V n)} (hU : IsOpen U) {f : V n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (b : Fin n) :
    ContDiffOn ℝ ∞ (dz b f) U := by
  unfold dz
  exact ((contDiffOn_directional hU hf b 1).sub
    (contDiffOn_const.mul (contDiffOn_directional hU hf b I))).div_const 2

private lemma contDiffOn_representative {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {A : Coeff n k} (hrA : realForm c A)
    {u : X → ℝ} (hu : smoothPotential c u) (i : Fin k) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun z => representative c A u i z a b) (c i).target := by
  have h1 : ContDiffOn ℝ ∞ (fun z => A i z a b) (c i).target := hrA.1 i a b
  have h2 : ContDiffOn ℝ ∞ (fun w => (u ((c i).symm w) : ℂ)) (c i).target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hu i)
  have h3 : ContDiffOn ℝ ∞ (dz b (dbar a (fun w => (u ((c i).symm w) : ℂ)))) (c i).target :=
    contDiffOn_dz (c i).open_target (contDiffOn_dbar (c i).open_target h2 a) b
  exact h1.add h3

private lemma directional_add_const {n : ℕ} (f : V n → ℂ) (C : ℂ) (a : Fin n) (w : ℂ) (z : V n) :
    directional a w (fun y => f y + C) z = directional a w f z := by
  unfold directional
  exact deriv_add_const C

private lemma dbar_add_const {n : ℕ} (f : V n → ℂ) (C : ℂ) (a : Fin n) (z : V n) :
    dbar a (fun y => f y + C) z = dbar a f z := by
  unfold dbar
  rw [directional_add_const, directional_add_const]

private lemma representative_add_const {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (A : Coeff n k) (u : X → ℝ) (C : ℝ) :
    representative c A (fun x => u x + C) = representative c A u := by
  funext i z a b
  unfold representative
  have hdb : dbar a (fun w => ((u ((c i).symm w) + C : ℝ) : ℂ)) =
      dbar a (fun w => (u ((c i).symm w) : ℂ)) := by
    funext y
    have hfn : (fun w => ((u ((c i).symm w) + C : ℝ) : ℂ)) =
        fun w => (u ((c i).symm w) : ℂ) + (C : ℂ) := by
      funext w; push_cast; rfl
    rw [hfn, dbar_add_const]
  rw [hdb]

private lemma star_directional {n : ℕ} {f : V n → ℂ} {z : V n}
    (hf : DifferentiableAt ℝ f z) (a : Fin n) (w : ℂ) :
    star (directional a w f z) = directional a w (fun y => star (f y)) z := by
  have h0 : Function.update z a (z a + ((0 : ℝ) : ℂ) * w) = z := by simp
  have hcomp : HasDerivAt (fun t : ℝ => f (Function.update z a (z a + (t : ℂ) * w)))
      (fderiv ℝ f z (Pi.single a w)) 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f z) (Function.update z a (z a + ((0 : ℝ) : ℂ) * w)) := by
      simpa [h0] using hf.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_update_line z a w)
  have hstar : HasDerivAt (fun t : ℝ => star (f (Function.update z a (z a + (t : ℂ) * w))))
      (star (fderiv ℝ f z (Pi.single a w))) 0 := by
    have hc : HasDerivAt (fun t : ℝ => Complex.conjCLE (f (Function.update z a (z a + (t : ℂ) * w))))
        (Complex.conjCLE (fderiv ℝ f z (Pi.single a w))) 0 :=
      (Complex.conjCLE.hasFDerivAt).comp_hasDerivAt 0 hcomp
    simpa [Complex.conjCLE_apply] using hc
  rw [directional_eq_fderiv hf a w]
  exact hstar.deriv.symm

private lemma star_dbar {n : ℕ} {f : V n → ℂ} {z : V n}
    (hf : DifferentiableAt ℝ f z) (a : Fin n) :
    star (dbar a f z) = dz a (fun y => star (f y)) z := by
  unfold dbar dz
  rw [Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]
  rw [← Complex.star_def, star_directional hf a 1, star_directional hf a I]
  ring

private lemma star_dz {n : ℕ} {f : V n → ℂ} {z : V n}
    (hf : DifferentiableAt ℝ f z) (b : Fin n) :
    star (dz b f z) = dbar b (fun y => star (f y)) z := by
  unfold dz dbar
  rw [Complex.star_def, map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
  rw [← Complex.star_def, star_directional hf b 1, star_directional hf b I]
  ring

private lemma directional_comm {n : ℕ} {U : Set (V n)} (hU : IsOpen U) {f : V n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {z : V n} (hz : z ∈ U) (a b : Fin n) (w₁ w₂ : ℂ) :
    directional b w₂ (directional a w₁ f) z = directional a w₁ (directional b w₂ f) z := by
  have hev1 : directional a w₁ f =ᶠ[nhds z] fun y => fderiv ℝ f y (Pi.single a w₁) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact directional_eq_fderiv ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) a w₁
  have hev2 : directional b w₂ f =ᶠ[nhds z] fun y => fderiv ℝ f y (Pi.single b w₂) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact directional_eq_fderiv ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) b w₂
  rw [directional_congr_of_eventuallyEq hev1 b w₂, directional_congr_of_eventuallyEq hev2 a w₁]
  have hf_at : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hU.mem_nhds hz)
  have hfd_at : DifferentiableAt ℝ (fderiv ℝ f) z := by
    have hfd_on : ContDiffOn ℝ ∞ (fderivWithin ℝ f U) U :=
      hf.fderivWithin hU.uniqueDiffOn (by simp)
    have hfd_eq : fderivWithin ℝ f U =ᶠ[nhds z] fderiv ℝ f := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact fderivWithin_of_isOpen hU hy
    exact ((hfd_on.contDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq hfd_eq.symm).differentiableAt
      (by simp)
  let ev1 : (V n →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single a w₁)
  let ev2 : (V n →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single b w₂)
  have h1 : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single a w₁))
      (ev1.comp (fderiv ℝ (fderiv ℝ f) z)) z := by
    change HasFDerivAt (⇑ev1 ∘ fderiv ℝ f) _ z
    exact ev1.hasFDerivAt.comp z hfd_at.hasFDerivAt
  have h2 : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single b w₂))
      (ev2.comp (fderiv ℝ (fderiv ℝ f) z)) z := by
    change HasFDerivAt (⇑ev2 ∘ fderiv ℝ f) _ z
    exact ev2.hasFDerivAt.comp z hfd_at.hasFDerivAt
  rw [directional_eq_fderiv h1.differentiableAt b w₂, h1.fderiv,
      directional_eq_fderiv h2.differentiableAt a w₁, h2.fderiv]
  simp only [ev1, ev2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have h2le : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  exact hf_at.isSymmSndFDerivAt h2le (Pi.single b w₂) (Pi.single a w₁)

private lemma dbar_dz_comm {n : ℕ} {U : Set (V n)} (hU : IsOpen U) {f : V n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {z : V n} (hz : z ∈ U) (a b : Fin n) :
    dbar b (dz a f) z = dz a (dbar b f) z := by
  have hda1 : DifferentiableAt ℝ (directional a 1 f) z :=
    ((contDiffOn_directional hU hf a 1).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdaI : DifferentiableAt ℝ (directional a I f) z :=
    ((contDiffOn_directional hU hf a I).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdb1 : DifferentiableAt ℝ (directional b 1 f) z :=
    ((contDiffOn_directional hU hf b 1).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdbI : DifferentiableAt ℝ (directional b I f) z :=
    ((contDiffOn_directional hU hf b I).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hlin_dir : ∀ {g₁ g₂ : V n → ℂ} (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ z)
      (c₁ c₂ : ℂ) (idx : Fin n) (v : ℂ),
      directional idx v (fun y => (c₁ * g₁ y + c₂ * g₂ y) / 2) z =
        (c₁ * directional idx v g₁ z + c₂ * directional idx v g₂ z) / 2 := by
    intro g₁ g₂ hg₁ hg₂ c₁ c₂ idx v
    have h0 : Function.update z idx (z idx + ((0 : ℝ) : ℂ) * v) = z := by simp
    have hd1 : HasDerivAt (fun t : ℝ => g₁ (Function.update z idx (z idx + (t : ℂ) * v)))
        (directional idx v g₁ z) 0 := by
      rw [directional_eq_fderiv hg₁ idx v]
      have hfd : HasFDerivAt g₁ (fderiv ℝ g₁ z)
          (Function.update z idx (z idx + ((0 : ℝ) : ℂ) * v)) := by
        simpa [h0] using hg₁.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 (hasDerivAt_update_line z idx v)
    have hd2 : HasDerivAt (fun t : ℝ => g₂ (Function.update z idx (z idx + (t : ℂ) * v)))
        (directional idx v g₂ z) 0 := by
      rw [directional_eq_fderiv hg₂ idx v]
      have hfd : HasFDerivAt g₂ (fderiv ℝ g₂ z)
          (Function.update z idx (z idx + ((0 : ℝ) : ℂ) * v)) := by
        simpa [h0] using hg₂.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 (hasDerivAt_update_line z idx v)
    have hcomb := ((hd1.const_mul c₁).add (hd2.const_mul c₂)).div_const (2 : ℂ)
    exact hcomb.deriv
  have h1 := hlin_dir hda1 hdaI 1 (-I) b 1
  have h2 := hlin_dir hda1 hdaI 1 (-I) b I
  have h3 := hlin_dir hdb1 hdbI 1 I a 1
  have h4 := hlin_dir hdb1 hdbI 1 I a I
  have hdz_eq : dz a f = fun y => ((1 : ℂ) * directional a 1 f y + (-I) * directional a I f y) / 2 := by
    funext y; unfold dz; ring
  have hdb_eq : dbar b f = fun y => ((1 : ℂ) * directional b 1 f y + I * directional b I f y) / 2 := by
    funext y; unfold dbar; ring
  rw [hdz_eq, hdb_eq]
  unfold dbar dz
  rw [h1, h2, h3, h4]
  rw [directional_comm hU hf hz a b 1 1, directional_comm hU hf hz a b I 1,
      directional_comm hU hf hz a b 1 I, directional_comm hU hf hz a b I I]
  ring

private lemma isHermitian_representative {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {A : Coeff n k} (hrA : realForm c A)
    {u : X → ℝ} (hu : smoothPotential c u) (i : Fin k) {z : V n} (hz : z ∈ (c i).target) :
    (representative c A u i z).IsHermitian := by
  have hA : (A i z).IsHermitian := hrA.2.1 i z hz
  have hU : IsOpen (c i).target := (c i).open_target
  have hg : ContDiffOn ℝ ∞ (fun w => (u ((c i).symm w) : ℂ)) (c i).target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hu i)
  ext a b
  simp only [Matrix.conjTranspose_apply, representative, star_add]
  have hAab : star (A i z b a) = A i z a b := by
    have := congrFun (congrFun hA a) b
    simpa [Matrix.conjTranspose_apply] using this
  rw [hAab]
  congr 1
  have hdb_diff : DifferentiableAt ℝ (dbar b (fun w => (u ((c i).symm w) : ℂ))) z :=
    ((contDiffOn_dbar hU hg b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  rw [star_dz hdb_diff a]
  have hstar_db : (fun y => star (dbar b (fun w => (u ((c i).symm w) : ℂ)) y)) =ᶠ[nhds z]
      dz b (fun w => (u ((c i).symm w) : ℂ)) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    have hgy : DifferentiableAt ℝ (fun w => (u ((c i).symm w) : ℂ)) y :=
      (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    rw [star_dbar hgy b]
    have hreal : (fun w => star ((u ((c i).symm w) : ℂ))) = fun w => (u ((c i).symm w) : ℂ) := by
      funext w; simp
    rw [hreal]
  rw [dbar_congr_of_eventuallyEq hstar_db a]
  exact dbar_dz_comm hU hg hz b a

/- ============================================================================
   Part 2: Holomorphic chain rule & overlap invariance of `representative`
   ============================================================================ -/

private lemma fderiv_real_smul_single {n : ℕ} {g : V n → ℂ} {y : V n}
    (hg : DifferentiableAt ℝ g y) (α : ℂ) (p : Fin n) :
    fderiv ℝ g y (α • (Pi.single p (1 : ℂ) : V n)) = α * dz p g y + star α * dbar p g y := by
  have hdecomp : α • (Pi.single p (1 : ℂ) : V n) =
      α.re • (Pi.single p (1 : ℂ) : V n) + α.im • (Pi.single p I : V n) := by
    ext k
    by_cases hkp : k = p
    · subst hkp
      simp only [Pi.smul_apply, Pi.add_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Complex.real_smul]
      exact (Complex.re_add_im α).symm
    · simp [Pi.single_eq_of_ne hkp]
  rw [hdecomp, map_add, map_smul, map_smul,
      ← directional_eq_fderiv hg p 1, ← directional_eq_fderiv hg p I]
  unfold dz dbar
  simp only [Complex.real_smul, RCLike.star_def]
  apply Complex.ext <;> simp <;> ring

private lemma dbar_comp_holo {n : ℕ} {φ : V n → V n} {g : V n → ℂ} {w : V n}
    (hφ : DifferentiableAt ℂ φ w) (hg : DifferentiableAt ℝ g (φ w)) (a : Fin n) :
    dbar a (g ∘ φ) w = ∑ p : Fin n, star (fderiv ℂ φ w (Pi.single a 1) p) * dbar p g (φ w) := by
  have hφR : HasFDerivAt φ ((fderiv ℂ φ w).restrictScalars ℝ) w :=
    hφ.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (g ∘ φ) ((fderiv ℝ g (φ w)).comp ((fderiv ℂ φ w).restrictScalars ℝ)) w :=
    hg.hasFDerivAt.comp w hφR
  have hvec : ∀ v : V n, v = ∑ p : Fin n, v p • (Pi.single p (1 : ℂ) : V n) := by
    intro v; ext q
    simp [Finset.sum_apply, Pi.single_apply]
  have hD : ∀ u : ℂ, directional a u (g ∘ φ) w =
      ∑ p : Fin n, (u * fderiv ℂ φ w (Pi.single a 1) p) * dz p g (φ w) +
        ∑ p : Fin n, star (u * fderiv ℂ φ w (Pi.single a 1) p) * dbar p g (φ w) := by
    intro u
    rw [directional_eq_fderiv hcomp.differentiableAt a u, hcomp.fderiv]
    change fderiv ℝ g (φ w) (fderiv ℂ φ w (Pi.single a u)) = _
    have hsu : (Pi.single a u : V n) = u • (Pi.single a (1 : ℂ) : V n) := by
      ext q
      by_cases hqa : q = a
      · subst hqa; simp
      · simp [Pi.single_eq_of_ne hqa]
    rw [hsu, map_smul]
    rw [hvec (u • fderiv ℂ φ w (Pi.single a 1)), map_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simpa [Pi.smul_apply, smul_eq_mul] using
      fderiv_real_smul_single hg (u * fderiv ℂ φ w (Pi.single a 1) p) p
  unfold dbar
  rw [hD 1, hD I]
  simp only [one_mul, map_mul, Complex.star_def, Complex.conj_I, Finset.mul_sum,
    mul_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hI2 : I * I = -1 := Complex.I_mul_I
  calc
    (fderiv ℂ φ w (Pi.single a 1) p * dz p g (φ w) +
        (starRingEnd ℂ) (fderiv ℂ φ w (Pi.single a 1) p) * dbar p g (φ w) +
        (I * (I * fderiv ℂ φ w (Pi.single a 1) p * dz p g (φ w)) +
          I * (-I * (starRingEnd ℂ) (fderiv ℂ φ w (Pi.single a 1) p) * dbar p g (φ w)))) / 2
      = ((1 + I * I) * fderiv ℂ φ w (Pi.single a 1) p * dz p g (φ w) +
          (1 - I * I) * (starRingEnd ℂ) (fderiv ℂ φ w (Pi.single a 1) p) * dbar p g (φ w)) / 2 := by
        ring
    _ = (starRingEnd ℂ) (fderiv ℂ φ w (Pi.single a 1) p) * dbar p g (φ w) := by
        rw [hI2]; ring

private lemma dz_comp_holo {n : ℕ} {φ : V n → V n} {g : V n → ℂ} {w : V n}
    (hφ : DifferentiableAt ℂ φ w) (hg : DifferentiableAt ℝ g (φ w)) (b : Fin n) :
    dz b (g ∘ φ) w = ∑ q : Fin n, fderiv ℂ φ w (Pi.single b 1) q * dz q g (φ w) := by
  have hφR : HasFDerivAt φ ((fderiv ℂ φ w).restrictScalars ℝ) w :=
    hφ.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (g ∘ φ) ((fderiv ℝ g (φ w)).comp ((fderiv ℂ φ w).restrictScalars ℝ)) w :=
    hg.hasFDerivAt.comp w hφR
  have hvec : ∀ v : V n, v = ∑ q : Fin n, v q • (Pi.single q (1 : ℂ) : V n) := by
    intro v; ext r
    simp [Finset.sum_apply, Pi.single_apply]
  have hD : ∀ u : ℂ, directional b u (g ∘ φ) w =
      ∑ q : Fin n, (u * fderiv ℂ φ w (Pi.single b 1) q) * dz q g (φ w) +
        ∑ q : Fin n, star (u * fderiv ℂ φ w (Pi.single b 1) q) * dbar q g (φ w) := by
    intro u
    rw [directional_eq_fderiv hcomp.differentiableAt b u, hcomp.fderiv]
    change fderiv ℝ g (φ w) (fderiv ℂ φ w (Pi.single b u)) = _
    have hsu : (Pi.single b u : V n) = u • (Pi.single b (1 : ℂ) : V n) := by
      ext r
      by_cases hrb : r = b
      · subst hrb; simp
      · simp [Pi.single_eq_of_ne hrb]
    rw [hsu, map_smul]
    rw [hvec (u • fderiv ℂ φ w (Pi.single b 1)), map_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simpa [Pi.smul_apply, smul_eq_mul] using
      fderiv_real_smul_single hg (u * fderiv ℂ φ w (Pi.single b 1) q) q
  unfold dz
  rw [hD 1, hD I]
  simp only [one_mul, map_mul, Complex.star_def, Complex.conj_I, Finset.mul_sum,
    mul_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hI2 : I * I = -1 := Complex.I_mul_I
  calc
    (fderiv ℂ φ w (Pi.single b 1) q * dz q g (φ w) +
        (starRingEnd ℂ) (fderiv ℂ φ w (Pi.single b 1) q) * dbar q g (φ w) -
        (I * (I * fderiv ℂ φ w (Pi.single b 1) q * dz q g (φ w)) +
          I * (-I * (starRingEnd ℂ) (fderiv ℂ φ w (Pi.single b 1) q) * dbar q g (φ w)))) / 2
      = ((1 - I * I) * fderiv ℂ φ w (Pi.single b 1) q * dz q g (φ w) +
          (1 + I * I) * (starRingEnd ℂ) (fderiv ℂ φ w (Pi.single b 1) q) * dbar q g (φ w)) / 2 := by
        ring
    _ = fderiv ℂ φ w (Pi.single b 1) q * dz q g (φ w) := by
        rw [hI2]; ring

private lemma deriv_complex_slice_eq_fderiv {n : ℕ} {φ : V n → V n} {z : V n}
    (hφ : DifferentiableAt ℂ φ z) (a p : Fin n) :
    deriv (fun s : ℂ => φ (Function.update z a (z a + s)) p) 0 =
      fderiv ℂ φ z (Pi.single a 1) p := by
  have hline : HasDerivAt (fun s : ℂ => Function.update z a (z a + s)) (Pi.single a 1) 0 := by
    have heq : (fun s : ℂ => Function.update z a (z a + s)) =
        fun s : ℂ => z + s • (Pi.single a (1 : ℂ) : V n) := by
      funext s; ext k
      by_cases hka : k = a
      · subst hka; simp
      · simp [Function.update_of_ne hka, Pi.single_eq_of_ne hka]
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ) : V n)).const_add z
  have h0 : Function.update z a (z a + (0 : ℂ)) = z := by simp
  have hproj : HasFDerivAt (fun v : V n => v p)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) p) (φ z) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) p).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℂ => φ (Function.update z a (z a + s)) p)
      (fderiv ℂ φ z (Pi.single a 1) p) 0 := by
    have h1 : HasFDerivAt (fun v : V n => φ v p)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) p).comp (fderiv ℂ φ z))
        (Function.update z a (z a + (0 : ℂ))) := by
      rw [h0]
      change HasFDerivAt ((fun v : V n => v p) ∘ φ) _ z
      exact hproj.comp z hφ.hasFDerivAt
    change HasDerivAt ((fun v : V n => φ v p) ∘ fun s : ℂ => Function.update z a (z a + s)) _ 0
    exact h1.comp_hasDerivAt 0 hline
  exact hcomp.deriv

private lemma differentiableAt_jacobian_slice {n : ℕ} {U : Set (V n)} (hU : IsOpen U)
    {φ : V n → V n} (hφ : DifferentiableOn ℂ φ U) {z : V n} (hz : z ∈ U) (a b p : Fin n) :
    DifferentiableAt ℂ
      (fun t : ℂ => fderiv ℂ φ (Function.update z b (z b + t)) (Pi.single a 1) p) 0 := by
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hU z hz
  set r : ℝ := R / 4 with hr_def
  have hrpos : 0 < r := by positivity
  have hclosed_sub : Metric.closedBall z (3 * r) ⊆ U := by
    intro y hy
    apply hRsub
    simp only [Metric.mem_ball, Metric.mem_closedBall] at hy ⊢
    linarith
  by_cases hab : a = b
  · subst hab
    have hU1 : IsOpen (Metric.ball (0 : ℂ) (3 * r)) := Metric.isOpen_ball
    let ψ : ℂ → ℂ := fun s => φ (Function.update z a (z a + s)) p
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) (3 * r)) := by
      intro s hs
      have hmem : Function.update z a (z a + s) ∈ U := by
        apply hclosed_sub
        rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
        intro k
        by_cases hka : k = a
        · subst hka
          simpa [dist_eq_norm] using le_of_lt (mem_ball_zero_iff.mp hs)
        · simp [Function.update_of_ne hka, le_of_lt (by positivity : 0 < 3 * r)]
      have hline : DifferentiableAt ℂ (fun s' : ℂ => Function.update z a (z a + s')) s := by
        have heq : (fun s' : ℂ => Function.update z a (z a + s')) =
            fun s' : ℂ => z + s' • (Pi.single a (1 : ℂ) : V n) := by
          funext s'; ext k
          by_cases hka : k = a
          · subst hka; simp
          · simp [Function.update_of_ne hka, Pi.single_eq_of_ne hka]
        rw [heq]
        exact (differentiableAt_const z).add (differentiableAt_id.smul_const _)
      have hφs : DifferentiableAt ℂ φ (Function.update z a (z a + s)) :=
        hφ.differentiableAt (hU.mem_nhds hmem)
      exact (((ContinuousLinearMap.proj p).differentiableAt.comp _ hφs).comp s hline).differentiableWithinAt
    have hψ_smooth : ContDiffOn ℂ ∞ ψ (Metric.ball (0 : ℂ) (3 * r)) :=
      hψ_diff.contDiffOn hU1
    have hderiv_diff : DifferentiableAt ℂ (deriv ψ) 0 := by
      have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (3 * r) := by
        rw [mem_ball_zero_iff]; norm_num; positivity
      have hct : ContDiffAt ℂ ∞ (deriv ψ) 0 := by
        have h1 : ContDiffOn ℂ ∞ (derivWithin ψ (Metric.ball 0 (3 * r))) (Metric.ball 0 (3 * r)) :=
          hψ_smooth.derivWithin hU1.uniqueDiffOn (by simp)
        refine (h1.contDiffAt (hU1.mem_nhds h0mem)).congr_of_eventuallyEq ?_
        filter_upwards [hU1.mem_nhds h0mem] with s hs
        exact (derivWithin_of_isOpen hU1 hs).symm
      exact hct.differentiableAt (by simp)
    refine hderiv_diff.congr_of_eventuallyEq ?_
    filter_upwards [hU1.mem_nhds (by rw [mem_ball_zero_iff]; norm_num; positivity)] with t ht
    have hmem : Function.update z a (z a + t) ∈ U := by
      apply hclosed_sub
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      intro k
      by_cases hka : k = a
      · subst hka
        simpa [dist_eq_norm] using le_of_lt (mem_ball_zero_iff.mp ht)
      · simp [Function.update_of_ne hka, le_of_lt (by positivity : 0 < 3 * r)]
    have hφt : DifferentiableAt ℂ φ (Function.update z a (z a + t)) :=
      hφ.differentiableAt (hU.mem_nhds hmem)
    rw [← deriv_complex_slice_eq_fderiv hφt a p]
    have hshift : (fun s : ℂ => φ (Function.update (Function.update z a (z a + t)) a
        ((Function.update z a (z a + t)) a + s)) p) = fun s : ℂ => ψ (t + s) := by
      funext s; simp only [ψ, Function.update_self, Function.update_idem, add_assoc]
    rw [hshift]
    simpa using (deriv_comp_const_add ψ t 0)
  · -- Distinct coordinates `a ≠ b`: represent via 1D Cauchy derivative integral on `C(0, r)`
    have hupd_mem : ∀ t ζ : ℂ, ‖t‖ ≤ 2 * r → ‖ζ‖ ≤ 2 * r →
        Function.update (Function.update z b (z b + t)) a (z a + ζ) ∈ Metric.closedBall z (3 * r) := by
      intro t ζ ht hζ
      rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
      intro k
      by_cases hka : k = a
      · subst hka
        simp only [Function.update_self, dist_eq_norm, add_sub_cancel_left]
        linarith
      · by_cases hkb : k = b
        · subst hkb
          simp only [Function.update_of_ne hka, Function.update_self, dist_eq_norm, add_sub_cancel_left]
          linarith
        · simp [Function.update_of_ne hka, Function.update_of_ne hkb, le_of_lt (by positivity : 0 < 3 * r)]
    -- Compactness bound on `‖φ y p‖` on `closedBall z (3 * r)`
    have hcont_phi : ContinuousOn (fun y : V n => ‖φ y p‖) (Metric.closedBall z (3 * r)) := by
      have h1 : ContinuousOn φ (Metric.closedBall z (3 * r)) :=
        (hφ.mono hclosed_sub).continuousOn
      exact ((continuous_apply p).comp_continuousOn h1).norm
    obtain ⟨M, hM⟩ := (isCompact_closedBall z (3 * r)).exists_bound_of_continuousOn hcont_phi
    set C : ℝ := max M 1
    have hCpos : 0 < C := by positivity
    have hCbd : ∀ y ∈ Metric.closedBall z (3 * r), ‖φ y p‖ ≤ C := fun y hy => by
      have := hM y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_max_left _ _)
    -- Circle-integral representation on `t ∈ ball 0 r`
    let F : ℂ → ℝ → ℂ := fun t θ =>
      (2 * ↑Real.pi * I)⁻¹ * (circleMap 0 r θ ^ 2)⁻¹ *
        φ (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ)) p *
        deriv (circleMap 0 r) θ
    let F' : ℂ → ℝ → ℂ := fun t θ =>
      (2 * ↑Real.pi * I)⁻¹ * (circleMap 0 r θ ^ 2)⁻¹ *
        fderiv ℂ φ (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ))
          (Pi.single b 1) p *
        deriv (circleMap 0 r) θ
    have hrepr : ∀ t ∈ Metric.ball (0 : ℂ) r,
        fderiv ℂ φ (Function.update z b (z b + t)) (Pi.single a 1) p =
          ∫ θ in Set.Ioc 0 (2 * Real.pi), F t θ := by
      intro t ht
      have ht_le : ‖t‖ ≤ 2 * r := by
        have := mem_ball_zero_iff.mp ht; linarith
      have hzt_mem : Function.update z b (z b + t) ∈ U := by
        apply hclosed_sub
        have h0u := hupd_mem t 0 ht_le (by simp; positivity)
        have heq_u : Function.update (Function.update z b (z b + t)) a (z a + 0) =
            Function.update z b (z b + t) := by
          ext k
          by_cases hka : k = a
          · subst hka; simp [Function.update_of_ne hab]
          · simp [Function.update_of_ne hka]
        rwa [heq_u] at h0u
      have hφt : DifferentiableAt ℂ φ (Function.update z b (z b + t)) :=
        hφ.differentiableAt (hU.mem_nhds hzt_mem)
      rw [← deriv_complex_slice_eq_fderiv hφt a p]
      have hfn : (fun s : ℂ => φ (Function.update (Function.update z b (z b + t)) a
          ((Function.update z b (z b + t)) a + s)) p) =
          fun s : ℂ => φ (Function.update (Function.update z b (z b + t)) a (z a + s)) p := by
        funext s; rw [Function.update_of_ne hab]
      rw [hfn]
      have hdiff_s : DifferentiableOn ℂ
          (fun s : ℂ => φ (Function.update (Function.update z b (z b + t)) a (z a + s)) p)
          (Metric.ball (0 : ℂ) (2 * r)) := by
        intro s hs
        have hs_le : ‖s‖ ≤ 2 * r := le_of_lt (mem_ball_zero_iff.mp hs)
        have hmem : Function.update (Function.update z b (z b + t)) a (z a + s) ∈ U :=
          hclosed_sub (hupd_mem t s ht_le hs_le)
        have hφs : DifferentiableAt ℂ φ (Function.update (Function.update z b (z b + t)) a (z a + s)) :=
          hφ.differentiableAt (hU.mem_nhds hmem)
        have hline : DifferentiableAt ℂ
            (fun s' : ℂ => Function.update (Function.update z b (z b + t)) a (z a + s')) s := by
          have heq : (fun s' : ℂ => Function.update (Function.update z b (z b + t)) a (z a + s')) =
              fun s' : ℂ => Function.update z b (z b + t) + s' • (Pi.single a (1 : ℂ) : V n) := by
            funext s'; ext k
            by_cases hka : k = a
            · subst hka; simp [Function.update_of_ne hab]
            · simp [Function.update_of_ne hka, Pi.single_eq_of_ne hka]
          rw [heq]
          exact (differentiableAt_const _).add (differentiableAt_id.smul_const _)
        exact (((ContinuousLinearMap.proj p).differentiableAt.comp _ hφs).comp s hline).differentiableWithinAt
      have hcauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
        (U := Metric.ball (0 : ℂ) (2 * r)) Metric.isOpen_ball
        (c := (0 : ℂ)) (w₀ := (0 : ℂ)) (R := r)
        (Metric.closedBall_subset_ball (by linarith)) hdiff_s
        (by rw [mem_ball_zero_iff]; norm_num; positivity)
      rw [← hcauchy]
      simp only [circleIntegral, sub_zero, smul_eq_mul,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      simp only [F]; ring
    -- Apply differentiation under the integral sign on `ball 0 (r / 2)`
    have hF_deriv : ∀ θ : ℝ, ∀ t ∈ Metric.ball (0 : ℂ) (r / 2),
        HasDerivAt (fun t' => F t' θ) (F' t θ) t := by
      intro θ t ht
      have ht_le : ‖t‖ ≤ 2 * r := by
        have := mem_ball_zero_iff.mp ht; linarith
      have hζ_norm : ‖circleMap 0 r θ‖ = r := by
        simp [circleMap, abs_of_pos hrpos]
      have hmem : Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ) ∈ U :=
        hclosed_sub (hupd_mem t (circleMap 0 r θ) ht_le (by linarith))
      have hφ_at : DifferentiableAt ℂ φ
          (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ)) :=
        hφ.differentiableAt (hU.mem_nhds hmem)
      have hline_t : HasDerivAt
          (fun t' : ℂ => Function.update (Function.update z b (z b + t')) a (z a + circleMap 0 r θ))
          (Pi.single b 1) t := by
        have heq : (fun t' : ℂ => Function.update (Function.update z b (z b + t')) a (z a + circleMap 0 r θ)) =
            fun t' : ℂ => Function.update z a (z a + circleMap 0 r θ) + t' • (Pi.single b (1 : ℂ) : V n) := by
          funext t'; ext k
          by_cases hka : k = a
          · subst hka; simp [Pi.single_eq_of_ne hab]
          · by_cases hkb : k = b
            · subst hkb; simp [Function.update_of_ne hka]
            · simp [Function.update_of_ne hka, Function.update_of_ne hkb, Pi.single_eq_of_ne hkb]
        rw [heq]
        simpa using ((hasDerivAt_id t).smul_const (Pi.single b (1 : ℂ) : V n)).const_add
          (Function.update z a (z a + circleMap 0 r θ))
      have hcomp_t : HasDerivAt
          (fun t' : ℂ => φ (Function.update (Function.update z b (z b + t')) a (z a + circleMap 0 r θ)) p)
          (fderiv ℂ φ (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ))
            (Pi.single b 1) p) t := by
        have h1 : HasFDerivAt (fun v : V n => φ v p)
            ((ContinuousLinearMap.proj (R := ℂ) p).comp
              (fderiv ℂ φ (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ))))
            (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ)) := by
          change HasFDerivAt (⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) p) ∘ φ) _ _
          exact (ContinuousLinearMap.proj (R := ℂ) p).hasFDerivAt.comp _ hφ_at.hasFDerivAt
        change HasDerivAt ((fun v : V n => φ v p) ∘
          fun t' : ℂ => Function.update (Function.update z b (z b + t')) a (z a + circleMap 0 r θ)) _ t
        exact h1.comp_hasDerivAt t hline_t
      have hmul := (hcomp_t.const_mul ((2 * ↑Real.pi * I)⁻¹ * (circleMap 0 r θ ^ 2)⁻¹)).mul_const
        (deriv (circleMap 0 r) θ)
      simpa [F, F', mul_assoc] using hmul
    -- Uniform bound on `‖F' t θ‖` via Cauchy's derivative estimate
    set Bnd : ℝ := (2 * Real.pi)⁻¹ * (r ^ 2)⁻¹ * (C / (r / 2)) * r
    have hF'_bound : ∀ θ : ℝ, ∀ t ∈ Metric.ball (0 : ℂ) (r / 2), ‖F' t θ‖ ≤ Bnd := by
      intro θ t ht
      have ht_norm : ‖t‖ < r / 2 := mem_ball_zero_iff.mp ht
      have hζ_norm : ‖circleMap 0 r θ‖ = r := by simp [circleMap, abs_of_pos hrpos]
      -- Bound `‖fderiv ℂ φ (w_t) (Pi.single b 1) p‖ ≤ C / (r / 2)` by Cauchy estimate
      let g_b : ℂ → ℂ := fun s =>
        φ (Function.update (Function.update z b (z b + s)) a (z a + circleMap 0 r θ)) p
      have hg_diff : DiffContOnCl ℂ g_b (Metric.ball t (r / 2)) := by
        refine DifferentiableOn.diffContOnCl fun s hs => ?_
        have hs_norm : ‖s‖ ≤ 2 * r := by
          have hst : ‖s - t‖ ≤ r / 2 := by
            rw [← dist_eq_norm]
            exact Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hs)
          have htri := norm_le_insert' s t
          linarith
        have hmem : Function.update (Function.update z b (z b + s)) a (z a + circleMap 0 r θ) ∈ U :=
          hclosed_sub (hupd_mem s (circleMap 0 r θ) hs_norm (by linarith))
        have hφs : DifferentiableAt ℂ φ
            (Function.update (Function.update z b (z b + s)) a (z a + circleMap 0 r θ)) :=
          hφ.differentiableAt (hU.mem_nhds hmem)
        have hline_s : DifferentiableAt ℂ
            (fun s' : ℂ => Function.update (Function.update z b (z b + s')) a (z a + circleMap 0 r θ)) s := by
          have heq : (fun s' : ℂ => Function.update (Function.update z b (z b + s')) a (z a + circleMap 0 r θ)) =
              fun s' : ℂ => Function.update z a (z a + circleMap 0 r θ) + s' • (Pi.single b (1 : ℂ) : V n) := by
            funext s'; ext k
            by_cases hka : k = a
            · subst hka; simp [Pi.single_eq_of_ne hab]
            · by_cases hkb : k = b
              · subst hkb; simp [Function.update_of_ne hka]
              · simp [Function.update_of_ne hka, Function.update_of_ne hkb, Pi.single_eq_of_ne hkb]
          rw [heq]
          exact (differentiableAt_const _).add (differentiableAt_id.smul_const _)
        exact (((ContinuousLinearMap.proj p).differentiableAt.comp _ hφs).comp s hline_s).differentiableWithinAt
      have hg_bd : ∀ s ∈ Metric.sphere t (r / 2), ‖g_b s‖ ≤ C := by
        intro s hs
        have hst : ‖s - t‖ = r / 2 := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hs
        have hs_norm : ‖s‖ ≤ 2 * r := by
          have htri := norm_le_insert' s t
          linarith
        exact hCbd _ (hupd_mem s (circleMap 0 r θ) hs_norm (by linarith))
      have hcauchy_bd : ‖deriv g_b t‖ ≤ C / (r / 2) :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hg_diff hg_bd
      have hderiv_eq : deriv g_b t =
          fderiv ℂ φ (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ))
            (Pi.single b 1) p := by
        have hmem : Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ) ∈ U :=
          hclosed_sub (hupd_mem t (circleMap 0 r θ) (by linarith) (by linarith))
        have hφt : DifferentiableAt ℂ φ
            (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ)) :=
          hφ.differentiableAt (hU.mem_nhds hmem)
        have hline_t : HasDerivAt
            (fun t' : ℂ => Function.update (Function.update z b (z b + t')) a (z a + circleMap 0 r θ))
            (Pi.single b 1) t := by
          have heq : (fun t' : ℂ => Function.update (Function.update z b (z b + t')) a (z a + circleMap 0 r θ)) =
              fun t' : ℂ => Function.update z a (z a + circleMap 0 r θ) + t' • (Pi.single b (1 : ℂ) : V n) := by
            funext t'; ext k
            by_cases hka : k = a
            · subst hka; simp [Pi.single_eq_of_ne hab]
            · by_cases hkb : k = b
              · subst hkb; simp [Function.update_of_ne hka]
              · simp [Function.update_of_ne hka, Function.update_of_ne hkb, Pi.single_eq_of_ne hkb]
          rw [heq]
          simpa using ((hasDerivAt_id t).smul_const (Pi.single b (1 : ℂ) : V n)).const_add
            (Function.update z a (z a + circleMap 0 r θ))
        have h1 : HasFDerivAt (fun v : V n => φ v p)
            ((ContinuousLinearMap.proj (R := ℂ) p).comp
              (fderiv ℂ φ (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ))))
            (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ)) := by
          change HasFDerivAt (⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) p) ∘ φ) _ _
          exact (ContinuousLinearMap.proj (R := ℂ) p).hasFDerivAt.comp _ hφt.hasFDerivAt
        have hd_gb : HasDerivAt g_b
            (fderiv ℂ φ (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ))
              (Pi.single b 1) p) t := by
          change HasDerivAt ((fun v : V n => φ v p) ∘
            fun t' : ℂ => Function.update (Function.update z b (z b + t')) a (z a + circleMap 0 r θ)) _ t
          exact h1.comp_hasDerivAt t hline_t
        exact hd_gb.deriv
      have hderiv_cm : ‖deriv (circleMap 0 r) θ‖ = r := by
        rw [deriv_circleMap]
        simp [circleMap, abs_of_pos hrpos]
      have h1 : ‖(2 * ↑Real.pi * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
        simp [abs_of_pos Real.pi_pos]
      have h2 : ‖(circleMap 0 r θ ^ 2)⁻¹‖ = (r ^ 2)⁻¹ := by
        rw [norm_inv, norm_pow, hζ_norm]
      simp only [F', norm_mul, h1, h2, hderiv_cm, ← hderiv_eq]
      have hfac : 0 ≤ (2 * Real.pi)⁻¹ * (r ^ 2)⁻¹ := by positivity
      calc
        (2 * Real.pi)⁻¹ * (r ^ 2)⁻¹ * ‖deriv g_b t‖ * r
          ≤ (2 * Real.pi)⁻¹ * (r ^ 2)⁻¹ * (C / (r / 2)) * r := by
            have := mul_le_mul_of_nonneg_left hcauchy_bd hfac
            exact mul_le_mul_of_nonneg_right this (le_of_lt hrpos)
        _ = Bnd := rfl
    -- Continuity of `F t` in `θ`
    have hF_cont : ∀ t ∈ Metric.ball (0 : ℂ) r, Continuous (F t) := by
      intro t ht
      have ht_le : ‖t‖ ≤ 2 * r := by
        have := mem_ball_zero_iff.mp ht; linarith
      have hcm_cont : Continuous (circleMap 0 r) := continuous_circleMap 0 r
      have hcm_ne : ∀ θ, circleMap 0 r θ ^ 2 ≠ 0 := fun θ =>
        pow_ne_zero 2 (circleMap_ne_center (ne_of_gt hrpos))
      have hupd_cont : Continuous (fun θ : ℝ =>
          Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ)) := by
        have heq : (fun θ : ℝ => Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ)) =
            fun θ : ℝ => Function.update z b (z b + t) + circleMap 0 r θ • (Pi.single a (1 : ℂ) : V n) := by
          funext θ; ext k
          by_cases hka : k = a
          · subst hka; simp [Function.update_of_ne hab]
          · simp [Function.update_of_ne hka, Pi.single_eq_of_ne hka]
        rw [heq]
        exact continuous_const.add (hcm_cont.smul continuous_const)
      have hphi_cont : Continuous (fun θ : ℝ =>
          φ (Function.update (Function.update z b (z b + t)) a (z a + circleMap 0 r θ)) p) := by
        have h1 : ContinuousOn (fun y : V n => φ y p) (Metric.closedBall z (3 * r)) :=
          (continuous_apply p).comp_continuousOn ((hφ.mono hclosed_sub).continuousOn)
        exact h1.comp_continuous hupd_cont fun θ =>
          hupd_mem t (circleMap 0 r θ) ht_le (by simp [circleMap, abs_of_pos hrpos]; linarith)
      have hdcm_cont : Continuous (fun θ : ℝ => deriv (circleMap 0 r) θ) := by
        have heq : (fun θ : ℝ => deriv (circleMap 0 r) θ) = fun θ => circleMap 0 r θ * I := by
          funext θ; exact deriv_circleMap 0 r θ
        rw [heq]
        exact hcm_cont.mul continuous_const
      exact ((continuous_const.mul ((hcm_cont.pow 2).inv₀ hcm_ne)).mul hphi_cont).mul hdcm_cont
    -- Measurability of `F' 0` as a pointwise limit of difference quotients
    have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      have hseq_cont : ∀ m : ℕ, Continuous (fun θ : ℝ =>
          ((m + 1 : ℂ) * r⁻¹ * 2) * (F ((2 * ((m + 1 : ℂ) * r⁻¹))⁻¹) θ - F 0 θ)) := by
        intro m
        have htm : (2 * ((m + 1 : ℂ) * r⁻¹))⁻¹ ∈ Metric.ball (0 : ℂ) r := by
          simp only [mem_ball_zero_iff, norm_inv, norm_mul, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrpos)]
          have hm1 : (1 : ℝ) ≤ ‖(m + 1 : ℂ)‖ := by
            have : (m + 1 : ℂ) = ((m + 1 : ℕ) : ℂ) := by push_cast; rfl
            rw [this, Complex.norm_natCast]
            exact_mod_cast Nat.succ_pos m
          have hpos1 : 0 < 2 * (‖(m + 1 : ℂ)‖ * r⁻¹) := by positivity
          rw [inv_lt_comm₀ hpos1 hrpos]
          have : r⁻¹ < 2 * (‖(m + 1 : ℂ)‖ * r⁻¹) := by nlinarith [inv_pos.mpr hrpos]
          exact this
        have h0m : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff]; norm_num; positivity
        exact continuous_const.mul ((hF_cont _ htm).sub (hF_cont 0 h0m))
      have hlim : ∀ θ : ℝ, Filter.Tendsto
          (fun m : ℕ => ((m + 1 : ℂ) * r⁻¹ * 2) * (F ((2 * ((m + 1 : ℂ) * r⁻¹))⁻¹) θ - F 0 θ))
          Filter.atTop (nhds (F' 0 θ)) := by
        intro θ
        have hd := hF_deriv θ 0 (by rw [mem_ball_zero_iff]; norm_num; positivity)
        have hslope := hd.tendsto_slope_zero
        have hseq_tend : Filter.Tendsto (fun m : ℕ => (2 * (((m + 1 : ℕ) : ℂ) * (r : ℂ)⁻¹))⁻¹)
            Filter.atTop (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · rw [tendsto_zero_iff_norm_tendsto_zero]
            have hnorm_eq : (fun m : ℕ => ‖(2 * (((m + 1 : ℕ) : ℂ) * (r : ℂ)⁻¹))⁻¹‖) =
                fun m : ℕ => (r / 2) * ((m + 1 : ℝ))⁻¹ := by
              funext m
              rw [norm_inv, norm_mul, norm_mul, norm_inv, Complex.norm_ofNat,
                  Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrpos)]
              push_cast; field_simp
            rw [hnorm_eq]
            simpa using (tendsto_const_nhds (x := r / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
          · filter_upwards with m
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero]
            have h1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            have h2 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hrpos))
            exact mul_ne_zero two_ne_zero (mul_ne_zero h1 h2)
        have hcomp := hslope.comp hseq_tend
        refine hcomp.congr fun m => ?_
        simp only [Function.comp_apply, inv_inv]
        push_cast; ring
      exact (aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun m => (hseq_cont m).aestronglyMeasurable) (Filter.Eventually.of_forall hlim))
    have hF0_int : Integrable (F 0) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      (hF_cont 0 (by rw [mem_ball_zero_iff]; norm_num; positivity)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hBnd_int : Integrable (fun _ : ℝ => Bnd) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; norm_num; positivity : (0 : ℂ) ∈ Metric.ball 0 (r / 2)))
      (by
        filter_upwards [Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; norm_num; positivity : (0 : ℂ) ∈ Metric.ball 0 r)]
          with t ht
        exact (hF_cont t ht).aestronglyMeasurable)
      hF0_int
      hF'_meas
      (Filter.Eventually.of_forall hF'_bound)
      hBnd_int
      (Filter.Eventually.of_forall hF_deriv)
    have hdiff_int : DifferentiableAt ℂ (fun t : ℂ => ∫ θ in Set.Ioc 0 (2 * Real.pi), F t θ) 0 :=
      hres.2.differentiableAt
    refine hdiff_int.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; norm_num; positivity : (0 : ℂ) ∈ Metric.ball 0 r)]
      with t ht
    exact hrepr t ht

private lemma isOpen_overlap {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (i j : Fin k) : IsOpen (overlap c i j) :=
  (c i).continuousOn_invFun.isOpen_inter_preimage (c i).open_target (c j).open_source

private lemma hasDerivAt_jacobian_real_line {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (hatlas : isHolomorphicAtlas c)
    (i j : Fin k) {z : V n} (hz : z ∈ overlap c i j) (a b p : Fin n) (w : ℂ) :
    HasDerivAt (fun t : ℝ => jacobian c i j (Function.update z b (z b + (t : ℂ) * w)) p a)
      (w * deriv (fun s : ℂ => jacobian c i j (Function.update z b (z b + s)) p a) 0) 0 := by
  have hdiff_c : DifferentiableAt ℂ
      (fun s : ℂ => jacobian c i j (Function.update z b (z b + s)) p a) 0 :=
    differentiableAt_jacobian_slice (isOpen_overlap c i j) (hatlas.2 i j) hz a b p
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
  have h2 := hdiff_c.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h0w : ((0 : ℝ) : ℂ) * w = 0 := by simp
  rw [← h0w] at h2
  have hc := h2.comp_hasDerivAt 0 h1
  have hval : ((ContinuousLinearMap.toSpanSingleton ℂ
      (deriv (fun s : ℂ => jacobian c i j (Function.update z b (z b + s)) p a) ((0 : ℝ) * w))).restrictScalars ℝ) w =
      w * deriv (fun s : ℂ => jacobian c i j (Function.update z b (z b + s)) p a) 0 := by
    rw [h0w]
    change w • deriv (fun s : ℂ => jacobian c i j (Function.update z b (z b + s)) p a) 0 = _
    rfl
  rw [hval] at hc
  exact hc

private lemma dz_star_jacobian_eq_zero {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (hatlas : isHolomorphicAtlas c)
    (i j : Fin k) {z : V n} (hz : z ∈ overlap c i j) (a b p : Fin n) :
    dz b (fun w => star (jacobian c i j w p a)) z = 0 := by
  set L : ℂ := deriv (fun s : ℂ => jacobian c i j (Function.update z b (z b + s)) p a) 0
  have hdir1 : HasDerivAt (fun t : ℝ => jacobian c i j (Function.update z b (z b + (t : ℂ) * 1)) p a) L 0 := by
    simpa [one_mul] using hasDerivAt_jacobian_real_line c hatlas i j hz a b p 1
  have hdirI : HasDerivAt (fun t : ℝ => jacobian c i j (Function.update z b (z b + (t : ℂ) * I)) p a) (I * L) 0 :=
    hasDerivAt_jacobian_real_line c hatlas i j hz a b p I
  have hstar1 : HasDerivAt (fun t : ℝ => star (jacobian c i j (Function.update z b (z b + (t : ℂ) * 1)) p a))
      (star L) 0 := by
    change HasDerivAt (⇑Complex.conjCLE ∘
      fun t : ℝ => jacobian c i j (Function.update z b (z b + (t : ℂ) * 1)) p a) (Complex.conjCLE L) 0
    exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hdir1
  have hstarI : HasDerivAt (fun t : ℝ => star (jacobian c i j (Function.update z b (z b + (t : ℂ) * I)) p a))
      (star (I * L)) 0 := by
    change HasDerivAt (⇑Complex.conjCLE ∘
      fun t : ℝ => jacobian c i j (Function.update z b (z b + (t : ℂ) * I)) p a) (Complex.conjCLE (I * L)) 0
    exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hdirI
  unfold dz directional
  rw [hstar1.deriv, hstarI.deriv]
  simp only [map_mul, Complex.star_def, Complex.conj_I]
  have hI2 : I * I = -1 := Complex.I_mul_I
  calc
    ((starRingEnd ℂ) L - I * (-I * (starRingEnd ℂ) L)) / 2
      = ((1 + I * I) * (starRingEnd ℂ) L) / 2 := by ring
    _ = 0 := by rw [hI2]; ring

private lemma hasDerivAt_star_jacobian_line {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (hatlas : isHolomorphicAtlas c)
    (i j : Fin k) {z : V n} (hz : z ∈ overlap c i j) (a b p : Fin n) (w : ℂ) :
    DifferentiableAt ℝ (fun t : ℝ => star (jacobian c i j (Function.update z b (z b + (t : ℂ) * w)) p a)) 0 := by
  have hd := hasDerivAt_jacobian_real_line c hatlas i j hz a b p w
  have hs : HasDerivAt (fun t : ℝ => star (jacobian c i j (Function.update z b (z b + (t : ℂ) * w)) p a))
      (Complex.conjCLE (w * deriv (fun s : ℂ => jacobian c i j (Function.update z b (z b + s)) p a) 0)) 0 := by
    change HasDerivAt (⇑Complex.conjCLE ∘
      fun t : ℝ => jacobian c i j (Function.update z b (z b + (t : ℂ) * w)) p a) _ 0
    exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hd
  exact hs.differentiableAt

private lemma realForm_representative {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (hatlas : isHolomorphicAtlas c)
    {A : Coeff n k} (hrA : realForm c A)
    {u : X → ℝ} (hu : smoothPotential c u) :
    realForm c (representative c A u) := by
  refine ⟨fun i a b => contDiffOn_representative c hrA hu i a b,
          fun i z hz => isHermitian_representative c hrA hu i hz, ?_⟩
  intro i j z hz
  have hU : IsOpen (overlap c i j) := isOpen_overlap c i j
  let φ : V n → V n := transition c i j
  let g_i : V n → ℂ := fun w => (u ((c i).symm w) : ℂ)
  let g_j : V n → ℂ := fun w => (u ((c j).symm w) : ℂ)
  have hgj_smooth : ContDiffOn ℝ ∞ g_j (c j).target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hu j)
  -- Express `dbar a g_i` on the open neighborhood `overlap c i j` of `z`
  have hdbar_eq : ∀ a : Fin n, dbar a g_i =ᶠ[nhds z]
      fun w => ∑ p : Fin n, star (jacobian c i j w p a) * dbar p g_j (φ w) := by
    intro a
    filter_upwards [hU.mem_nhds hz] with w hw
    have hgi_eq : g_i =ᶠ[nhds w] (g_j ∘ φ) := by
      filter_upwards [hU.mem_nhds hw] with y hy
      simp only [g_i, g_j, φ, transition, Function.comp_apply]
      rw [(c j).left_inv hy.2]
    rw [dbar_congr_of_eventuallyEq hgi_eq a]
    have hφw : DifferentiableAt ℂ φ w := (hatlas.2 i j).differentiableAt (hU.mem_nhds hw)
    have hφw_mem : φ w ∈ (c j).target := (c j).map_source hw.2
    have hgjw : DifferentiableAt ℝ g_j (φ w) :=
      (hgj_smooth.contDiffAt ((c j).open_target.mem_nhds hφw_mem)).differentiableAt (by simp)
    simpa [jacobian, φ] using dbar_comp_holo hφw hgjw a
  -- Check matrix equality entrywise
  ext a b
  have hAov := congrFun (congrFun (hrA.2.2 i j z hz) a) b
  simp only [representative, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul] at hAov ⊢
  rw [hAov]
  have hsplit :
      (∑ x : Fin n, ∑ x_1 : Fin n,
          star (jacobian c i j z x_1 a) *
            (A j (transition c i j z) x_1 x +
              dz x (dbar x_1 fun w => (u ((c j).symm w) : ℂ)) (transition c i j z)) *
            jacobian c i j z x b) =
      (∑ x : Fin n, ∑ x_1 : Fin n,
          star (jacobian c i j z x_1 a) * A j (transition c i j z) x_1 x * jacobian c i j z x b) +
      (∑ x : Fin n, ∑ x_1 : Fin n,
          star (jacobian c i j z x_1 a) *
            dz x (dbar x_1 fun w => (u ((c j).symm w) : ℂ)) (transition c i j z) *
            jacobian c i j z x b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsplit]
  congr 1
  -- Show `dz b (dbar a g_i) z = ∑ q, ∑ p, star (J p a) * (dz q (dbar p g_j) (φ z)) * J q b`
  change dz b (dbar a g_i) z =
    ∑ q : Fin n, ∑ p : Fin n,
      star (jacobian c i j z p a) * dz q (dbar p g_j) (φ z) * jacobian c i j z q b
  rw [dz_congr_of_eventuallyEq (hdbar_eq a) b]
  have hφz : DifferentiableAt ℂ φ z := (hatlas.2 i j).differentiableAt (hU.mem_nhds hz)
  have hφz_mem : φ z ∈ (c j).target := (c j).map_source hz.2
  -- Differentiate each term `star (J w p a) * (dbar p g_j ∘ φ) w` along `b`
  have hterm_diff : ∀ (p : Fin n) (v : ℂ),
      DifferentiableAt ℝ (fun t : ℝ =>
        star (jacobian c i j (Function.update z b (z b + (t : ℂ) * v)) p a) *
          (dbar p g_j ∘ φ) (Function.update z b (z b + (t : ℂ) * v))) 0 := by
    intro p v
    have h1 := hasDerivAt_star_jacobian_line c hatlas i j hz a b p v
    have hdb_diff : DifferentiableAt ℝ (dbar p g_j) (φ z) :=
      ((contDiffOn_dbar (c j).open_target hgj_smooth p).contDiffAt
        ((c j).open_target.mem_nhds hφz_mem)).differentiableAt (by simp)
    have hcomp_diff : DifferentiableAt ℝ (dbar p g_j ∘ φ) z :=
      hdb_diff.comp z (hφz.restrictScalars ℝ)
    have h0 : Function.update z b (z b + ((0 : ℝ) : ℂ) * v) = z := by simp
    have h2 : DifferentiableAt ℝ (fun t : ℝ => (dbar p g_j ∘ φ) (Function.update z b (z b + (t : ℂ) * v))) 0 := by
      have hfd : DifferentiableAt ℝ (dbar p g_j ∘ φ) (Function.update z b (z b + ((0 : ℝ) : ℂ) * v)) := by
        simpa [h0] using hcomp_diff
      change DifferentiableAt ℝ ((dbar p g_j ∘ φ) ∘ fun t : ℝ => Function.update z b (z b + (t : ℂ) * v)) 0
      exact hfd.comp 0 (hasDerivAt_update_line z b v).differentiableAt
    exact h1.mul h2
  have hdir_sum : ∀ v : ℂ,
      directional b v (fun w => ∑ p : Fin n, star (jacobian c i j w p a) * (dbar p g_j ∘ φ) w) z =
        ∑ p : Fin n, directional b v (fun w => star (jacobian c i j w p a) * (dbar p g_j ∘ φ) w) z := by
    intro v
    unfold directional
    exact deriv_fun_sum fun p _ => hterm_diff p v
  have hdz_sum :
      dz b (fun w => ∑ p : Fin n, star (jacobian c i j w p a) * dbar p g_j (φ w)) z =
        ∑ p : Fin n, dz b (fun w => star (jacobian c i j w p a) * (dbar p g_j ∘ φ) w) z := by
    unfold dz
    change (directional b 1 (fun w => ∑ p : Fin n, star (jacobian c i j w p a) * (dbar p g_j ∘ φ) w) z -
      I * directional b I (fun w => ∑ p : Fin n, star (jacobian c i j w p a) * (dbar p g_j ∘ φ) w) z) / 2 = _
    rw [hdir_sum 1, hdir_sum I, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  rw [hdz_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hdb_diff : DifferentiableAt ℝ (dbar p g_j) (φ z) :=
    ((contDiffOn_dbar (c j).open_target hgj_smooth p).contDiffAt
      ((c j).open_target.mem_nhds hφz_mem)).differentiableAt (by simp)
  have hcomp_diff : DifferentiableAt ℝ (dbar p g_j ∘ φ) z :=
    hdb_diff.comp z (hφz.restrictScalars ℝ)
  have hprod : ∀ v : ℂ,
      directional b v (fun w => star (jacobian c i j w p a) * (dbar p g_j ∘ φ) w) z =
        directional b v (fun w => star (jacobian c i j w p a)) z * dbar p g_j (φ z) +
          star (jacobian c i j z p a) * directional b v (dbar p g_j ∘ φ) z := by
    intro v
    unfold directional
    have h1 := hasDerivAt_star_jacobian_line c hatlas i j hz a b p v
    have h0 : Function.update z b (z b + ((0 : ℝ) : ℂ) * v) = z := by simp
    have h2 : DifferentiableAt ℝ (fun t : ℝ => (dbar p g_j ∘ φ) (Function.update z b (z b + (t : ℂ) * v))) 0 := by
      have hfd : DifferentiableAt ℝ (dbar p g_j ∘ φ) (Function.update z b (z b + ((0 : ℝ) : ℂ) * v)) := by
        simpa [h0] using hcomp_diff
      change DifferentiableAt ℝ ((dbar p g_j ∘ φ) ∘ fun t : ℝ => Function.update z b (z b + (t : ℂ) * v)) 0
      exact hfd.comp 0 (hasDerivAt_update_line z b v).differentiableAt
    have hm := deriv_fun_mul h1 h2
    simpa [h0, Function.comp_apply] using hm
  have hdz_prod :
      dz b (fun w => star (jacobian c i j w p a) * (dbar p g_j ∘ φ) w) z =
        dz b (fun w => star (jacobian c i j w p a)) z * dbar p g_j (φ z) +
          star (jacobian c i j z p a) * dz b (dbar p g_j ∘ φ) z := by
    unfold dz
    rw [hprod 1, hprod I]
    ring
  rw [hdz_prod, dz_star_jacobian_eq_zero c hatlas i j hz a b p, zero_mul, zero_add]
  rw [dz_comp_holo hφz hdb_diff b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [jacobian, φ]; ring

/- ============================================================================
   Part 3: Positivity of `positiveMass`, measurability, and Lebesgue integrability
   ============================================================================ -/

private lemma posSemidef_det_re_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) : 0 ≤ M.det.re :=
  (Complex.le_def.mp hM.det_nonneg).1

private lemma isClosed_posSemidef (n : ℕ) :
    IsClosed {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef} := by
  have heq : {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef} =
      {M : Matrix (Fin n) (Fin n) ℂ | Mᴴ = M} ∩
        ⋂ x : Fin n → ℂ, {M : Matrix (Fin n) (Fin n) ℂ | 0 ≤ (star x ⬝ᵥ M *ᵥ x).re} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hH, hquad⟩
      exact ⟨hH, fun x => (Complex.le_def.mp (hquad x)).1⟩
    · rintro ⟨hH, hquad⟩
      refine ⟨hH, fun x => ?_⟩
      rw [Complex.le_def]
      refine ⟨hquad x, ?_⟩
      have hself : star (star x ⬝ᵥ M *ᵥ x) = star x ⬝ᵥ M *ᵥ x := by
        have hMij : ∀ a b, star (M a b) = M b a := fun a b => by
          have := congrFun (congrFun hH b) a
          simpa [Matrix.conjTranspose_apply] using this
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, hMij,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have him : (star x ⬝ᵥ M *ᵥ x).im = 0 :=
        Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hself)
      simp [him]
  rw [heq]
  have hentry_cont : ∀ a b : Fin n, Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M a b) :=
    fun a b => (continuous_apply b).comp (continuous_apply a)
  refine IsClosed.inter ?_ (isClosed_iInter fun x => ?_)
  · have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => Mᴴ) :=
      continuous_matrix fun a b => Complex.continuous_conj.comp (hentry_cont b a)
    exact isClosed_eq hcont continuous_id
  · have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => (star x ⬝ᵥ M *ᵥ x).re) := by
      have hlin : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => star x ⬝ᵥ M *ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finsetSum _ fun a _ =>
          continuous_const.mul (continuous_finsetSum _ fun b _ =>
            (hentry_cont a b).mul continuous_const)
      exact Complex.continuous_re.comp hlin
    exact isClosed_le continuous_const hcont

private lemma measurableSet_chartPiece {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (i : Fin k) : MeasurableSet (chartPiece c i) := by
  have heq : chartPiece c i =
      (c i).target ∩ ⋂ (j : Fin k) (_ : j < i),
        ((c i).target ∩ (c i).symm ⁻¹' (c j).source)ᶜ := by
    ext z
    simp only [chartPiece, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hzt, hmin⟩
      exact ⟨hzt, fun j hj ⟨_, hj'⟩ => hmin j hj hj'⟩
    · rintro ⟨hzt, hmin⟩
      exact ⟨hzt, fun j hj hj' => hmin j hj ⟨hzt, hj'⟩⟩
  rw [heq]
  refine (c i).open_target.measurableSet.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
  exact ((c i).continuousOn_invFun.isOpen_inter_preimage (c i).open_target (c j).open_source).measurableSet.compl

private lemma measurableSet_chartPiece_inter_posSemidef {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (B : Coeff n k) (i : Fin k)
    (hB : ContinuousOn (B i) (c i).target) :
    MeasurableSet (chartPiece c i ∩ {z | (B i z).PosSemidef}) := by
  have h1 : MeasurableSet (chartPiece c i) := measurableSet_chartPiece c i
  have h2 : MeasurableSet ((c i).target ∩ (B i) ⁻¹' {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef}) := by
    have hclosed_sub : IsClosed ((Subtype.val : ↥(c i).target → V n) ⁻¹'
        ((B i) ⁻¹' {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef})) :=
      (isClosed_posSemidef n).preimage (continuousOn_iff_continuous_domRestrict.mp hB)
    obtain ⟨F, hFclosed, hFeq⟩ := isClosed_induced_iff.mp hclosed_sub
    have hset : (c i).target ∩ (B i) ⁻¹' {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef} =
        (c i).target ∩ F := by
      ext z
      constructor
      · rintro ⟨hzt, hpsd⟩
        have hzmem : (⟨z, hzt⟩ : ↥(c i).target) ∈ Subtype.val ⁻¹' F := by
          rw [hFeq]; exact hpsd
        exact ⟨hzt, hzmem⟩
      · rintro ⟨hzt, hzF⟩
        have hzmem : (⟨z, hzt⟩ : ↥(c i).target) ∈
            Subtype.val ⁻¹' ((B i) ⁻¹' {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef}) := by
          rw [← hFeq]; exact hzF
        exact ⟨hzt, hzmem⟩
    rw [hset]
    exact (c i).open_target.measurableSet.inter hFclosed.measurableSet
  have heq : chartPiece c i ∩ {z | (B i z).PosSemidef} =
      chartPiece c i ∩ ((c i).target ∩ (B i) ⁻¹' {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef}) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨hcp, hpsd⟩; exact ⟨hcp, hcp.1, hpsd⟩
    · rintro ⟨hcp, _, hpsd⟩; exact ⟨hcp, hpsd⟩
  rw [heq]
  exact h1.inter h2

private lemma continuousOn_of_realForm {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {B : Coeff n k} (hrB : realForm c B) (i : Fin k) :
    ContinuousOn (B i) (c i).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_matrix fun a b =>
    continuousOn_iff_continuous_domRestrict.mp (hrB.1 i a b).continuousOn

private lemma positiveMass_nonneg {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {B : Coeff n k} (hrB : realForm c B) :
    0 ≤ positiveMass c B := by
  unfold positiveMass
  refine Finset.sum_nonneg fun i _ => ?_
  refine MeasureTheory.setIntegral_nonneg
    (measurableSet_chartPiece_inter_posSemidef c B i (continuousOn_of_realForm c hrB i)) ?_
  intro z hz
  exact posSemidef_det_re_nonneg hz.2

private lemma abs_det_fderiv_real_eq_normSq_det_jacobian {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (hatlas : isHolomorphicAtlas c)
    (i j : Fin k) {z : V n} (hz : z ∈ overlap c i j) :
    |(fderiv ℝ (transition c i j) z).det| = Complex.normSq (jacobian c i j z).det := by
  have hφ : DifferentiableAt ℂ (transition c i j) z :=
    (hatlas.2 i j).differentiableAt ((isOpen_overlap c i j).mem_nhds hz)
  have hR : fderiv ℝ (transition c i j) z = (fderiv ℂ (transition c i j) z).restrictScalars ℝ :=
    (hφ.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hR]
  have hdet_eq : ((fderiv ℂ (transition c i j) z).restrictScalars ℝ).det =
      Complex.normSq (jacobian c i j z).det := by
    change LinearMap.det (((fderiv ℂ (transition c i j) z).restrictScalars ℝ).toLinearMap) = _
    rw [ContinuousLinearMap.coe_restrictScalars, LinearMap.det_restrictScalars (R := ℝ),
        Algebra.norm_complex_apply]
    congr 1
    have hlin : (fderiv ℂ (transition c i j) z).toLinearMap = Matrix.toLin' (jacobian c i j z) := by
      apply (Pi.basisFun ℂ (Fin n)).ext
      intro b
      ext a
      simp [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, jacobian,
        Pi.single_apply]
    rw [hlin, LinearMap.det_toLin']
  rw [hdet_eq, abs_of_nonneg (Complex.normSq_nonneg _)]

private lemma norm_det_overlap {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (hatlas : isHolomorphicAtlas c)
    {B : Coeff n k} (hrB : realForm c B)
    (i j : Fin k) {z : V n} (hz : z ∈ overlap c i j) :
    ‖(B i z).det‖ =
      |(fderiv ℝ (transition c i j) z).det| * ‖(B j (transition c i j z)).det‖ := by
  have hov := hrB.2.2 i j z hz
  rw [hov, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hJ : ‖star (jacobian c i j z).det * (B j (transition c i j z)).det * (jacobian c i j z).det‖ =
      Complex.normSq (jacobian c i j z).det * ‖(B j (transition c i j z)).det‖ := by
    rw [norm_mul, norm_mul, norm_star, Complex.normSq_eq_norm_sq]
    ring
  rw [hJ, abs_det_fderiv_real_eq_normSq_det_jacobian c hatlas i j hz]

private lemma lintegral_biUnion_finset_le_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : Finset ι) (O : ι → Set α) (f : α → ENNReal) :
    ∫⁻ z in ⋃ x ∈ F, O x, f z ∂μ ≤ ∑ x ∈ F, ∫⁻ z in O x, f z ∂μ := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact le_trans (MeasureTheory.lintegral_union_le f (O a) (⋃ x ∈ s, O x)) (add_le_add le_rfl ih)

private lemma integrableOn_det_re_of_realForm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {n k : ℕ} (c : Charts X n k) (hatlas : isHolomorphicAtlas c)
    {B : Coeff n k} (hrB : realForm c B) (i : Fin k) :
    IntegrableOn (fun z => (B i z).det.re) (c i).target := by
  have hdet_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.det) :=
    continuous_id.matrix_det
  have hcont_det : ContinuousOn (fun z => (B i z).det) (c i).target :=
    hdet_cont.comp_continuousOn (continuousOn_of_realForm c hrB i)
  have hcont_re : ContinuousOn (fun z => (B i z).det.re) (c i).target :=
    Complex.continuous_re.comp_continuousOn hcont_det
  refine ⟨hcont_re.aestronglyMeasurable (c i).open_target.measurableSet, ?_⟩
  -- Build a finite compact-ball cover of compact `X`
  have hex : ∀ x : X, ∃ j : Fin k, ∃ r : ℝ, 0 < r ∧ x ∈ (c j).source ∧
      Metric.closedBall (c j x) r ⊆ (c j).target := by
    intro x
    obtain ⟨j, hj⟩ := hatlas.1 x
    obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp (c j).open_target (c j x) ((c j).map_source hj)
    exact ⟨j, R / 2, by positivity, hj, (Metric.closedBall_subset_ball (by linarith)).trans hRsub⟩
  choose j_of r_of hr_pos hx_src hball_sub using hex
  let W : X → Set X := fun x => (c (j_of x)).source ∩ (c (j_of x)) ⁻¹' Metric.ball (c (j_of x) x) (r_of x)
  have hW_open : ∀ x : X, IsOpen (W x) := fun x =>
    (c (j_of x)).continuousOn_toFun.isOpen_inter_preimage (c (j_of x)).open_source Metric.isOpen_ball
  have hW_cov : (Set.univ : Set X) ⊆ ⋃ x : X, W x := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, hx_src x, Metric.mem_ball_self (hr_pos x)⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover W hW_open hW_cov
  -- Decompose `(c i).target` into the finite union of open pieces `O x`
  let O : X → Set (V n) := fun x => (c i).target ∩ (c i).symm ⁻¹' W x
  have htarget_sub : (c i).target ⊆ ⋃ x ∈ F, O x := by
    intro z hz
    have hmem : (c i).symm z ∈ ⋃ x ∈ F, W x := hFcov (Set.mem_univ _)
    simp only [Set.mem_iUnion] at hmem ⊢
    obtain ⟨x, hxF, hxW⟩ := hmem
    exact ⟨x, hxF, hz, hxW⟩
  -- Bound `∫⁻ z in O x, ‖(B i z).det.re‖ₑ < ⊤` for each `x ∈ F`
  have hpiece_lt : ∀ x : X, ∫⁻ z in O x, ‖(B i z).det.re‖ₑ < ⊤ := by
    intro x
    set j := j_of x
    set K : Set (V n) := Metric.closedBall (c j x) (r_of x)
    have hO_open : IsOpen (O x) :=
      (c i).continuousOn_invFun.isOpen_inter_preimage (c i).open_target (hW_open x)
    have hO_ov : O x ⊆ overlap c i j := fun z ⟨hzt, hzW⟩ => ⟨hzt, hzW.1⟩
    have hO_img : transition c i j '' O x ⊆ K := by
      rintro w ⟨z, ⟨_, hzW⟩, rfl⟩
      exact Metric.ball_subset_closedBall hzW.2
    have hO_inj : Set.InjOn (transition c i j) (O x) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 : (c i).symm z₁ = (c i).symm z₂ :=
        (c j).injOn hz₁.2.1 hz₂.2.1 heq
      exact (c i).symm.injOn hz₁.1 hz₂.1 h1
    have hO_fderiv : ∀ z ∈ O x,
        HasFDerivWithinAt (transition c i j) (fderiv ℝ (transition c i j) z) (O x) z := by
      intro z hz
      have hφ : DifferentiableAt ℂ (transition c i j) z :=
        (hatlas.2 i j).differentiableAt ((isOpen_overlap c i j).mem_nhds (hO_ov hz))
      exact (hφ.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
    -- Continuous bound on `‖(B j w).det‖` on compact `K`
    have hBj_cont : ContinuousOn (fun w => ‖(B j w).det‖) K :=
      ((hdet_cont.comp_continuousOn (continuousOn_of_realForm c hrB j)).mono (hball_sub x)).norm
    obtain ⟨M, hM⟩ := (isCompact_closedBall (c j x) (r_of x)).exists_bound_of_continuousOn hBj_cont
    set C : ℝ := max M 0
    have hCbd : ∀ w ∈ K, ‖(B j w).det‖ ≤ C := fun w hw => by
      have := hM w hw
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_max_left _ _)
    have hcov_eq := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume hO_open.measurableSet hO_fderiv hO_inj (fun w => ‖(B j w).det‖ₑ)
    have hle1 : ∫⁻ z in O x, ‖(B i z).det.re‖ₑ ≤ ∫⁻ z in O x, ‖(B i z).det‖ₑ := by
      refine MeasureTheory.setLIntegral_mono' hO_open.measurableSet fun z _ => ?_
      rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
    have hle2 : ∫⁻ z in O x, ‖(B i z).det‖ₑ =
        ∫⁻ w in transition c i j '' O x, ‖(B j w).det‖ₑ := by
      rw [hcov_eq]
      refine MeasureTheory.setLIntegral_congr_fun hO_open.measurableSet fun z hz => ?_
      rw [← ofReal_norm, ← ofReal_norm,
          norm_det_overlap c hatlas hrB i j (hO_ov hz),
          ENNReal.ofReal_mul (abs_nonneg _)]
    have hle3 : ∫⁻ w in transition c i j '' O x, ‖(B j w).det‖ₑ ≤
        ENNReal.ofReal C * volume K := by
      calc
        ∫⁻ w in transition c i j '' O x, ‖(B j w).det‖ₑ
          ≤ ∫⁻ w in K, ‖(B j w).det‖ₑ := MeasureTheory.lintegral_mono_set hO_img
        _ ≤ ∫⁻ _ in K, ENNReal.ofReal C := by
            refine MeasureTheory.setLIntegral_mono' measurableSet_closedBall fun w hw => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hCbd w hw)
        _ = ENNReal.ofReal C * volume K := by
            rw [MeasureTheory.setLIntegral_const]
    have hfin : ENNReal.ofReal C * volume K < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall (c j x) (r_of x)).measure_lt_top
    exact lt_of_le_of_lt (le_trans hle1 (by rw [hle2]; exact hle3)) hfin
  -- Combine over the finite cover `F`
  have hfin_union : ∫⁻ z in (c i).target, ‖(B i z).det.re‖ₑ < ⊤ := by
    calc
      ∫⁻ z in (c i).target, ‖(B i z).det.re‖ₑ
        ≤ ∫⁻ z in ⋃ x ∈ F, O x, ‖(B i z).det.re‖ₑ := MeasureTheory.lintegral_mono_set htarget_sub
      _ ≤ ∑ x ∈ F, ∫⁻ z in O x, ‖(B i z).det.re‖ₑ :=
          lintegral_biUnion_finset_le_local F O _
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun x _ => hpiece_lt x
  exact hfin_union

/- ============================================================================
   Part 4: Potential continuity & min-zero gauge normalization
   ============================================================================ -/

private lemma continuous_of_smoothPotential {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (hatlas : isHolomorphicAtlas c)
    {u : X → ℝ} (hu : smoothPotential c u) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hi⟩ := hatlas.1 x
  have h1 : ContinuousAt (fun z => u ((c i).symm z)) (c i x) :=
    (hu i).continuousOn.continuousAt ((c i).open_target.mem_nhds ((c i).map_source hi))
  have h2 : ContinuousAt (c i) x :=
    (c i).continuousOn_toFun.continuousAt ((c i).open_source.mem_nhds hi)
  have hcomp : ContinuousAt (fun y => u ((c i).symm (c i y))) x := h1.comp h2
  refine hcomp.congr ?_
  filter_upwards [(c i).open_source.mem_nhds hi] with y hy
  rw [(c i).left_inv hy]

private lemma exists_min_zero_potential {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {n k : ℕ} (c : Charts X n k) (hatlas : isHolomorphicAtlas c)
    (A : Coeff n k) {u : X → ℝ} (hu : smoothPotential c u) :
    ∃ u' : X → ℝ, smoothPotential c u' ∧
      representative c A u' = representative c A u ∧
      (∀ x : X, 0 ≤ u' x) ∧ (∃ x : X, u' x = 0) := by
  have hcont : Continuous u := continuous_of_smoothPotential c hatlas hu
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨fun x => u x + (-u x₀), ?_, representative_add_const c A u (-u x₀), ?_, ⟨x₀, by ring⟩⟩
  · intro i
    exact (hu i).add contDiffOn_const
  · intro x
    have hle : u x₀ ≤ u x := hx₀ (Set.mem_univ x)
    linarith

/- ============================================================================
   Part 5: Order-preserving empty-chart pruning
   ============================================================================ -/

private lemma prune_empty_charts {X : Type} [TopologicalSpace X] [Nonempty X]
    {n k : ℕ} (c : Charts X n k) (hatlas : isHolomorphicAtlas c)
    (h A : Coeff n k) (hrh : realForm c h) (hpd : ∀ i z, z ∈ (c i).target → (h i z).PosDef)
    (hrA : realForm c A) (hclA : closedForm c A) (hnefA : nef c h A)
    (u : X → ℝ) (hu : smoothPotential c u) :
    ∃ (k' : ℕ) (_ : 1 ≤ k') (c' : Charts X n k') (h' A' : Coeff n k'),
      (∀ p : Fin k', (c' p).source.Nonempty) ∧
      isHolomorphicAtlas c' ∧
      realForm c' h' ∧ (∀ p z, z ∈ (c' p).target → (h' p z).PosDef) ∧
      realForm c' A' ∧ closedForm c' A' ∧ nef c' h' A' ∧
      smoothPotential c' u ∧
      totalMass c' A' = totalMass c A ∧
      positiveMass c' (representative c' A' u) = positiveMass c (representative c A u) := by
  set S : Finset (Fin k) := Finset.univ.filter fun i : Fin k => (c i).source.Nonempty
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨i, hi⟩ := hatlas.1 x₀
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, hi⟩⟩
  set k' : ℕ := S.card
  have hk' : 1 ≤ k' := Finset.Nonempty.card_pos hS_ne
  let e : Fin k' ≃o ↥S := S.orderIsoOfFin rfl
  let ι : Fin k' → Fin k := fun p => (e p).1
  have hι_strict : StrictMono ι := fun p q hpq => e.strictMono hpq
  have hι_mem : ∀ p, (c (ι p)).source.Nonempty := fun p => (Finset.mem_filter.mp (e p).2).2
  let c' : Charts X n k' := fun p => c (ι p)
  let h' : Coeff n k' := fun p => h (ι p)
  let A' : Coeff n k' := fun p => A (ι p)
  have hchartPiece : ∀ p : Fin k', chartPiece c' p = chartPiece c (ι p) := by
    intro p
    ext z
    simp only [chartPiece, Set.mem_ofPred_eq, c']
    constructor
    · rintro ⟨hzt, hmin⟩
      refine ⟨hzt, fun j hj hj_mem => ?_⟩
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c (ι p)).symm z, hj_mem⟩
      set q : Fin k' := e.symm ⟨j, hjS⟩
      have hιq : ι q = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hjS⟩)
      have hqp : q < p := hι_strict.lt_iff_lt.mp (by rw [hιq]; exact hj)
      exact hmin q hqp (by rwa [hιq])
    · rintro ⟨hzt, hmin⟩
      exact ⟨hzt, fun q hqp => hmin (ι q) (hι_strict hqp)⟩
  have hempty_target : ∀ i : Fin k, i ∉ S → (c i).target = ∅ := by
    intro i hi
    ext z
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hzt
    apply hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (c i).symm z, (c i).map_target hzt⟩
  have hrep_eq : ∀ (B : Coeff n k) (v : X → ℝ) (p : Fin k'),
      representative c' (fun q => B (ι q)) v p = representative c B v (ι p) := fun _ _ _ => rfl
  refine ⟨k', hk', c', h', A', hι_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x => ?_, fun p q => hatlas.2 (ι p) (ι q)⟩
    obtain ⟨i, hi⟩ := hatlas.1 x
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi⟩
    refine ⟨e.symm ⟨i, hiS⟩, ?_⟩
    have hιe : ι (e.symm ⟨i, hiS⟩) = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hiS⟩)
    simpa [c', hιe] using hi
  · exact ⟨fun p => hrh.1 (ι p), fun p => hrh.2.1 (ι p), fun p q => hrh.2.2 (ι p) (ι q)⟩
  · exact fun p => hpd (ι p)
  · exact ⟨fun p => hrA.1 (ι p), fun p => hrA.2.1 (ι p), fun p q => hrA.2.2 (ι p) (ι q)⟩
  · exact fun p => hclA (ι p)
  · intro ε hε
    obtain ⟨v, hv, hpos⟩ := hnefA ε hε
    exact ⟨v, fun p => hv (ι p), fun p z hz => hpos (ι p) z hz⟩
  · exact fun p => hu (ι p)
  · -- `totalMass c' A' = totalMass c A`
    unfold totalMass
    have hsum1 : ∑ p : Fin k', ∫ z in chartPiece c' p, (A' p z).det.re =
        ∑ i ∈ S, ∫ z in chartPiece c i, (A i z).det.re := by
      refine Finset.sum_bij (fun p _ => ι p) (fun p _ => (e p).2)
        (fun p₁ _ p₂ _ h => hι_strict.injective h)
        (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩)
        (fun p _ => by rw [hchartPiece p])
    rw [hsum1]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    have hcp : chartPiece c i = ∅ := by
      ext z; simp only [chartPiece, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact Set.notMem_empty z (hempty_target i hi ▸ h.1)
    simp [hcp]
  · -- `positiveMass c' (rep c' A' u) = positiveMass c (rep c A u)`
    unfold positiveMass
    have hsum1 : ∑ p : Fin k', ∫ z in chartPiece c' p ∩ {z | (representative c' A' u p z).PosSemidef},
          (representative c' A' u p z).det.re =
        ∑ i ∈ S, ∫ z in chartPiece c i ∩ {z | (representative c A u i z).PosSemidef},
          (representative c A u i z).det.re := by
      refine Finset.sum_bij (fun p _ => ι p) (fun p _ => (e p).2)
        (fun p₁ _ p₂ _ h => hι_strict.injective h)
        (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩)
        (fun p _ => by rw [hchartPiece p, hrep_eq])
    rw [hsum1]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    have hcp : chartPiece c i ∩ {z | (representative c A u i z).PosSemidef} = ∅ := by
      ext z; simp only [Set.mem_inter_iff, chartPiece, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact Set.notMem_empty z (hempty_target i hi ▸ h.1.1)
    simp [hcp]

/- ============================================================================
   Part 6: Disconnected-to-connected component reduction
   ============================================================================ -/

private lemma locallyConnectedSpace_of_atlas {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (hatlas : isHolomorphicAtlas c) : LocallyConnectedSpace X := by
  refine LocallyConnectedSpace.mk fun x => ?_
  obtain ⟨i, hi⟩ := hatlas.1 x
  refine Filter.hasBasis_iff.mpr fun s => ?_
  constructor
  · intro hs
    have hs' : s ∩ (c i).source ∈ nhds x := Filter.inter_mem hs ((c i).open_source.mem_nhds hi)
    have hcont : ContinuousAt (c i).symm (c i x) :=
      (c i).continuousOn_invFun.continuousAt ((c i).open_target.mem_nhds ((c i).map_source hi))
    have hpre : (c i).symm ⁻¹' (s ∩ (c i).source) ∈ nhds (c i x) := by
      rw [← (c i).left_inv hi] at hs'
      exact hcont.preimage_mem_nhds hs'
    have hmem : (c i).target ∩ (c i).symm ⁻¹' (s ∩ (c i).source) ∈ nhds (c i x) :=
      Filter.inter_mem ((c i).open_target.mem_nhds ((c i).map_source hi)) hpre
    obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp hmem
    let V0 : Set X := (c i).symm '' Metric.ball (c i x) r
    refine ⟨V0, ⟨?_, ?_, ?_⟩, ?_⟩
    · -- `IsOpen V0`
      have heq : V0 = (c i).source ∩ (c i) ⁻¹' Metric.ball (c i x) r := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hzt : z ∈ (c i).target := (hrsub hz).1
          exact ⟨(c i).map_target hzt, by simpa [(c i).right_inv hzt] using hz⟩
        · rintro ⟨hy, hyb⟩
          exact ⟨c i y, hyb, (c i).left_inv hy⟩
      rw [heq]
      exact (c i).continuousOn_toFun.isOpen_inter_preimage (c i).open_source Metric.isOpen_ball
    · exact ⟨c i x, Metric.mem_ball_self hrpos, (c i).left_inv hi⟩
    · have hconn : IsConnected (Metric.ball (c i x) r) :=
        (convex_ball (c i x) r).isConnected (Metric.nonempty_ball.mpr hrpos)
      exact hconn.image (c i).symm ((c i).continuousOn_invFun.mono fun z hz => (hrsub hz).1)
    · rintro y ⟨z, hz, rfl⟩
      exact (hrsub hz).2.1
  · rintro ⟨t, ⟨htopen, hxt, _⟩, hts⟩
    exact Filter.mem_of_superset (htopen.mem_nhds hxt) hts

private noncomputable def restrictChart {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ : OpenPartialHomeomorph X (V n)) {U : Set X} (hU : IsOpen U) (y₀ : ↥U) :
    OpenPartialHomeomorph ↥U (V n) where
  toFun y := φ y.1
  invFun z := if hz : φ.symm z ∈ U then ⟨φ.symm z, hz⟩ else y₀
  source := Subtype.val ⁻¹' (φ.source ∩ U)
  target := φ.target ∩ φ.symm ⁻¹' U
  map_source' y hy := ⟨φ.map_source hy.1, by simp only [Set.mem_preimage, φ.left_inv hy.1]; exact y.2⟩
  map_target' z hz := by
    have hzU : φ.symm z ∈ U := hz.2
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    rw [dif_pos hzU]
    exact ⟨φ.map_target hz.1, hzU⟩
  left_inv' y hy := by
    have h1 : φ.symm (φ y.1) = y.1 := φ.left_inv hy.1
    have h2 : φ.symm (φ y.1) ∈ U := by rw [h1]; exact y.2
    rw [dif_pos h2]
    exact Subtype.ext h1
  right_inv' z hz := by
    have hzU : φ.symm z ∈ U := hz.2
    rw [dif_pos hzU]
    exact φ.right_inv hz.1
  open_source := (φ.open_source.inter hU).preimage continuous_subtype_val
  open_target := φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target hU
  continuousOn_toFun := φ.continuousOn_toFun.comp continuous_subtype_val.continuousOn
    fun y hy => hy.1
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun z : ↥(φ.target ∩ φ.symm ⁻¹' U) => (⟨φ.symm z.1, z.2.2⟩ : ↥U)) :=
      Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.mp (φ.continuousOn_invFun.mono Set.inter_subset_left)) _
    refine h1.congr fun z => ?_
    have hzU : φ.symm z.1 ∈ U := z.2.2
    simp only [Set.domRestrict_apply, dif_pos hzU]

private lemma restrictChart_symm_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    (φ : OpenPartialHomeomorph X (V n)) {U : Set X} (hU : IsOpen U) (y₀ : ↥U)
    {z : V n} (hz : φ.symm z ∈ U) :
    (restrictChart φ hU y₀).symm z = ⟨φ.symm z, hz⟩ := by
  change (if h : φ.symm z ∈ U then ⟨φ.symm z, h⟩ else y₀) = ⟨φ.symm z, hz⟩
  exact dif_pos hz

private noncomputable def restrictCharts {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {U : Set X} (hU : IsOpen U) (y₀ : ↥U) : Charts ↥U n k :=
  fun i => restrictChart (c i) hU y₀

private lemma restrictCharts_overlap {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {U : Set X} (hU : IsOpen U) (y₀ : ↥U) (i j : Fin k) :
    overlap (restrictCharts c hU y₀) i j = overlap c i j ∩ (c i).symm ⁻¹' U := by
  ext z
  simp only [overlap, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨⟨hzt, hzU⟩, hsrc⟩
    have hsym : (restrictCharts c hU y₀ i).symm z = ⟨(c i).symm z, hzU⟩ :=
      restrictChart_symm_apply (c i) hU y₀ hzU
    rw [hsym] at hsrc
    exact ⟨⟨hzt, hsrc.1⟩, hzU⟩
  · rintro ⟨⟨hzt, hsrc⟩, hzU⟩
    refine ⟨⟨hzt, hzU⟩, ?_⟩
    have hsym : (restrictCharts c hU y₀ i).symm z = ⟨(c i).symm z, hzU⟩ :=
      restrictChart_symm_apply (c i) hU y₀ hzU
    rw [hsym]
    exact ⟨hsrc, hzU⟩

private lemma restrictCharts_transition_eq {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {U : Set X} (hU : IsOpen U) (y₀ : ↥U) (i j : Fin k)
    {z : V n} (hz : z ∈ overlap (restrictCharts c hU y₀) i j) :
    transition (restrictCharts c hU y₀) i j z = transition c i j z := by
  have hzU : (c i).symm z ∈ U := ((restrictCharts_overlap c hU y₀ i j ▸ hz)).2
  change (c j) (if h : (c i).symm z ∈ U then ⟨(c i).symm z, h⟩ else y₀).1 = (c j) ((c i).symm z)
  rw [dif_pos hzU]

private lemma restrictCharts_jacobian_eq {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {U : Set X} (hU : IsOpen U) (y₀ : ↥U) (i j : Fin k)
    {z : V n} (hz : z ∈ overlap (restrictCharts c hU y₀) i j) :
    jacobian (restrictCharts c hU y₀) i j z = jacobian c i j z := by
  have hO : IsOpen (overlap (restrictCharts c hU y₀) i j) := isOpen_overlap (restrictCharts c hU y₀) i j
  have hev : transition (restrictCharts c hU y₀) i j =ᶠ[nhds z] transition c i j := by
    filter_upwards [hO.mem_nhds hz] with w hw
    exact restrictCharts_transition_eq c hU y₀ i j hw
  ext a b
  simp only [jacobian, hev.fderiv_eq]

private lemma restrictCharts_atlas {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) (hatlas : isHolomorphicAtlas c) {U : Set X} (hU : IsOpen U) (y₀ : ↥U) :
    isHolomorphicAtlas (restrictCharts c hU y₀) := by
  refine ⟨fun y => ?_, fun i j => ?_⟩
  · obtain ⟨i, hi⟩ := hatlas.1 y.1
    exact ⟨i, hi, y.2⟩
  · have hsub : overlap (restrictCharts c hU y₀) i j ⊆ overlap c i j := by
      rw [restrictCharts_overlap]; exact Set.inter_subset_left
    exact ((hatlas.2 i j).mono hsub).congr fun z hz => restrictCharts_transition_eq c hU y₀ i j hz

private lemma restrictCharts_realForm {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {U : Set X} (hU : IsOpen U) (y₀ : ↥U)
    {B : Coeff n k} (hrB : realForm c B) :
    realForm (restrictCharts c hU y₀) B := by
  refine ⟨fun i a b => (hrB.1 i a b).mono Set.inter_subset_left,
          fun i z hz => hrB.2.1 i z hz.1, fun i j z hz => ?_⟩
  have hz' : z ∈ overlap c i j := ((restrictCharts_overlap c hU y₀ i j ▸ hz)).1
  rw [restrictCharts_jacobian_eq c hU y₀ i j hz, restrictCharts_transition_eq c hU y₀ i j hz]
  exact hrB.2.2 i j z hz'

private lemma restrictCharts_closedForm {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {U : Set X} (hU : IsOpen U) (y₀ : ↥U)
    {A : Coeff n k} (hclA : closedForm c A) :
    closedForm (restrictCharts c hU y₀) A :=
  fun i z hz => hclA i z hz.1

private lemma restrictCharts_smoothPotential {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {U : Set X} (hU : IsOpen U) (y₀ : ↥U)
    {u : X → ℝ} (hu : smoothPotential c u) :
    smoothPotential (restrictCharts c hU y₀) (fun y : ↥U => u y.1) := by
  intro i
  refine ((hu i).mono Set.inter_subset_left).congr fun z hz => ?_
  have hzU : (c i).symm z ∈ U := hz.2
  change u (if h : (c i).symm z ∈ U then ⟨(c i).symm z, h⟩ else y₀).1 = u ((c i).symm z)
  rw [dif_pos hzU]

private lemma restrictCharts_representative_eq {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {U : Set X} (hU : IsOpen U) (y₀ : ↥U)
    (A : Coeff n k) (u : X → ℝ) (i : Fin k)
    {z : V n} (hz : z ∈ (restrictCharts c hU y₀ i).target) :
    representative (restrictCharts c hU y₀) A (fun y : ↥U => u y.1) i z =
      representative c A u i z := by
  have hT : IsOpen (restrictCharts c hU y₀ i).target := (restrictCharts c hU y₀ i).open_target
  ext a b
  unfold representative
  congr 1
  have hdb_eq : dbar a (fun w => (u ((restrictCharts c hU y₀ i).symm w).1 : ℂ)) =ᶠ[nhds z]
      dbar a (fun w => (u ((c i).symm w) : ℂ)) := by
    filter_upwards [hT.mem_nhds hz] with w hw
    have hfn : (fun w' => (u ((restrictCharts c hU y₀ i).symm w').1 : ℂ)) =ᶠ[nhds w]
        (fun w' => (u ((c i).symm w') : ℂ)) := by
      filter_upwards [hT.mem_nhds hw] with y hy
      have hyU : (c i).symm y ∈ U := hy.2
      change (u (if h : (c i).symm y ∈ U then ⟨(c i).symm y, h⟩ else y₀).1 : ℂ) =
        (u ((c i).symm y) : ℂ)
      rw [dif_pos hyU]
    exact dbar_congr_of_eventuallyEq hfn a
  exact dz_congr_of_eventuallyEq hdb_eq b

private lemma restrictCharts_nef {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {U : Set X} (hU : IsOpen U) (y₀ : ↥U)
    {h A : Coeff n k} (hnef : nef c h A) :
    nef (restrictCharts c hU y₀) h A := by
  intro ε hε
  obtain ⟨v, hv, hpos⟩ := hnef ε hε
  refine ⟨fun y => v y.1, restrictCharts_smoothPotential c hU y₀ hv, fun i z hz => ?_⟩
  rw [restrictCharts_representative_eq c hU y₀ A v i hz]
  exact hpos i z hz.1

private lemma restrictCharts_chartPiece {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (c : Charts X n k) {U : Set X} (hU : IsOpen U) (y₀ : ↥U) (i : Fin k) :
    chartPiece (restrictCharts c hU y₀) i = chartPiece c i ∩ (c i).symm ⁻¹' U := by
  ext z
  simp only [chartPiece, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨⟨hzt, hzU⟩, hmin⟩
    have hsym : (restrictCharts c hU y₀ i).symm z = ⟨(c i).symm z, hzU⟩ :=
      restrictChart_symm_apply (c i) hU y₀ hzU
    refine ⟨⟨hzt, fun j hj hj_mem => ?_⟩, hzU⟩
    have := hmin j hj
    rw [hsym] at this
    exact this ⟨hj_mem, hzU⟩
  · rintro ⟨⟨hzt, hmin⟩, hzU⟩
    have hsym : (restrictCharts c hU y₀ i).symm z = ⟨(c i).symm z, hzU⟩ :=
      restrictChart_symm_apply (c i) hU y₀ hzU
    refine ⟨⟨hzt, hzU⟩, fun j hj hj_mem => ?_⟩
    rw [hsym] at hj_mem
    exact hmin j hj hj_mem.1

private lemma setIntegral_biUnion_finset_disjoint {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {t : ι → Set α} {f : α → ℝ}
    (ht : ∀ i ∈ s, MeasurableSet (t i))
    (hd : Set.PairwiseDisjoint (↑s : Set ι) t)
    (hint : ∀ i ∈ s, IntegrableOn f (t i) μ) :
    ∫ x in ⋃ i ∈ s, t i, f x ∂μ = ∑ i ∈ s, ∫ x in t i, f x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (t a) (⋃ i ∈ s, t i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hmeas_rest : MeasurableSet (⋃ i ∈ s, t i) :=
      Finset.measurableSet_biUnion s fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have hint_rest : IntegrableOn f (⋃ i ∈ s, t i) μ :=
      (integrableOn_finset_iUnion).mpr fun i hi => hint i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.setIntegral_union hdisj hmeas_rest
      (hint a (Finset.mem_insert_self a s)) hint_rest]
    rw [ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
      (hd.subset (Finset.subset_insert a s))
      (fun i hi => hint i (Finset.mem_insert_of_mem hi))]

end

/- ============================================================================
   Orthogonal 3-way dimension split on compact connected nonempty manifolds
   ============================================================================ -/

/-- Complex curves (`n = 1`): Morse lower bound on compact connected nonempty Riemann surfaces
with nonempty charts, positive total mass, and `min u = 0` normalized smooth potential. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X]
    (k : ℕ), 1 ≤ k → ∀ (c : Charts X 1 k), (∀ i, (c i).source.Nonempty) → isHolomorphicAtlas c →
    ∀ h A : Coeff 1 k, realForm c h → (∀ i z, z ∈ (c i).target → (h i z).PosDef) →
    realForm c A → closedForm c A → nef c h A → 0 < totalMass c A →
    ∀ u : X → ℝ, smoothPotential c u → (∀ x, 0 ≤ u x) → (∃ x, u x = 0) →
    totalMass c A ≤ positiveMass c (representative c A u)

/-- Complex surfaces (`n = 2`): Morse lower bound on compact connected nonempty Hermitian
surfaces with nonempty charts, positive total mass, and `min u = 0` normalized smooth potential. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X]
    (k : ℕ), 1 ≤ k → ∀ (c : Charts X 2 k), (∀ i, (c i).source.Nonempty) → isHolomorphicAtlas c →
    ∀ h A : Coeff 2 k, realForm c h → (∀ i z, z ∈ (c i).target → (h i z).PosDef) →
    realForm c A → closedForm c A → nef c h A → 0 < totalMass c A →
    ∀ u : X → ℝ, smoothPotential c u → (∀ x, 0 ≤ u x) → (∃ x, u x = 0) →
    totalMass c A ≤ positiveMass c (representative c A u)

/-- Higher-dimensional compact connected nonempty Hermitian manifolds (`3 <= n`): Morse lower
bound with nonempty charts, positive total mass, and `min u = 0` normalized smooth potential. -/
def H3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty X]
    (n k : ℕ), 3 ≤ n → 1 ≤ k → ∀ (c : Charts X n k), (∀ i, (c i).source.Nonempty) →
    isHolomorphicAtlas c →
    ∀ h A : Coeff n k, realForm c h → (∀ i z, z ∈ (c i).target → (h i z).PosDef) →
    realForm c A → closedForm c A → nef c h A → 0 < totalMass c A →
    ∀ u : X → ℝ, smoothPotential c u → (∀ x, 0 ≤ u x) → (∃ x, u x = 0) →
    totalMass c A ≤ positiveMass c (representative c A u)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1906_09614_R1.H1 := by
  intro h1 h2 h3 X _ _ _ n k hn1 hk1 c hatlas h A hrh hpd hrA hclA hnefA u hu
  -- Establish `realForm c (representative c A u)` and integrability of both `A` and `rep`
  have hrRep : realForm c (representative c A u) := realForm_representative c hatlas hrA hu
  -- Discharge empty manifold `X` immediately
  by_cases hXne : Nonempty X
  swap
  · have hpos_nn : 0 ≤ positiveMass c (representative c A u) := positiveMass_nonneg c hrRep
    have htot_zero : totalMass c A = 0 := by
      unfold totalMass
      refine Finset.sum_eq_zero fun i _ => ?_
      have hcp : chartPiece c i = ∅ := by
        ext z
        simp only [chartPiece, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        exact hXne ⟨(c i).symm z⟩
      simp [hcp]
    linarith
  -- Discharge `totalMass c A ≤ 0` immediately
  by_cases htot_pos : 0 < totalMass c A
  swap
  · exact le_trans (not_lt.mp htot_pos) (positiveMass_nonneg c hrRep)
  -- Decompose compact locally connected `X` into finitely many pairwise-disjoint clopen components
  have hloc : LocallyConnectedSpace X := locallyConnectedSpace_of_atlas c hatlas
  have hcc_open : ∀ x : X, IsOpen (connectedComponent x) := fun _ => isOpen_connectedComponent
  have hcc_cov : (Set.univ : Set X) ⊆ ⋃ x : X, connectedComponent x := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, mem_connectedComponent⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover connectedComponent hcc_open hcc_cov
  set comps : Finset (Set X) := F.image connectedComponent
  have hcomp_props : ∀ U ∈ comps,
      IsOpen U ∧ IsClosed U ∧ U.Nonempty ∧ IsConnected U := by
    intro U hU
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨isOpen_connectedComponent, isClosed_connectedComponent,
      ⟨x, mem_connectedComponent⟩, isConnected_connectedComponent⟩
  have hcomp_disj : Set.PairwiseDisjoint (↑comps : Set (Set X)) id := by
    intro U hU V hV hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hV
    change Disjoint (connectedComponent x) (connectedComponent y)
    rw [Set.disjoint_left]
    intro z hzx hzy
    apply hne
    have h1 : connectedComponent x = connectedComponent z :=
      connectedComponent_eq hzx
    have h2 : connectedComponent y = connectedComponent z :=
      connectedComponent_eq hzy
    exact h1.trans h2.symm
  have hcomp_univ : ⋃ U ∈ comps, U = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx := hFcov (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨y, hyF, hxy⟩ := hx
    exact ⟨connectedComponent y, Finset.mem_image_of_mem _ hyF, hxy⟩
  -- For each component `U ∈ comps`, pick a basepoint and restrict charts
  have hchoose : ∀ U : Set X, U ∈ comps → ∃ y₀ : ↥U, True := fun U hU =>
    let ⟨x, hx⟩ := (hcomp_props U hU).2.2.1; ⟨⟨x, hx⟩, trivial⟩
  -- Prove component-wise inequality for every `U ∈ comps`
  have hcomp_le : ∀ U (hU : U ∈ comps),
      let hUo := (hcomp_props U hU).1
      let y₀ : ↥U := (hchoose U hU).choose
      totalMass (restrictCharts c hUo y₀) A ≤
        positiveMass (restrictCharts c hUo y₀)
          (representative (restrictCharts c hUo y₀) A (fun y : ↥U => u y.1)) := by
    intro U hU
    dsimp only
    set hUo : IsOpen U := (hcomp_props U hU).1
    set hUc : IsClosed U := (hcomp_props U hU).2.1
    set hUconn : IsConnected U := (hcomp_props U hU).2.2.2
    set y₀ : ↥U := (hchoose U hU).choose
    set cU := restrictCharts c hUo y₀
    set uU : ↥U → ℝ := fun y => u y.1
    have hCompactU : CompactSpace ↥U := isCompact_iff_compactSpace.mp hUc.isCompact
    have hConnU : ConnectedSpace ↥U := Subtype.connectedSpace hUconn
    have hNonemptyU : Nonempty ↥U := ⟨y₀⟩
    have hatlasU : isHolomorphicAtlas cU := restrictCharts_atlas c hatlas hUo y₀
    have hrhU : realForm cU h := restrictCharts_realForm c hUo y₀ hrh
    have hpdU : ∀ i z, z ∈ (cU i).target → (h i z).PosDef := fun i z hz => hpd i z hz.1
    have hrAU : realForm cU A := restrictCharts_realForm c hUo y₀ hrA
    have hclAU : closedForm cU A := restrictCharts_closedForm c hUo y₀ hclA
    have hnefAU : nef cU h A := restrictCharts_nef c hUo y₀ hnefA
    have huU : smoothPotential cU uU := restrictCharts_smoothPotential c hUo y₀ hu
    have hrRepU : realForm cU (representative cU A uU) :=
      realForm_representative cU hatlasU hrAU huU
    -- Discharge component with nonpositive total mass immediately
    by_cases htotU : 0 < totalMass cU A
    swap
    · exact le_trans (not_lt.mp htotU) (positiveMass_nonneg cU hrRepU)
    -- Prune empty charts on `↥U`
    obtain ⟨k', hk', c', h', A', hne_c', hatlas', hrh', hpd', hrA', hclA', hnefA', hu', htot_eq, hpos_eq⟩ :=
      prune_empty_charts cU hatlasU h A hrhU hpdU hrAU hclAU hnefAU uU huU
    -- Shift potential on `↥U` to `min u' = 0`
    obtain ⟨u', hu'', hrep_eq', hu'_nn, hu'_zero⟩ :=
      exists_min_zero_potential c' hatlas' A' hu'
    rw [← htot_eq, ← hpos_eq, ← hrep_eq']
    have htot'_pos : 0 < totalMass c' A' := by rwa [htot_eq]
    -- Dispatch by complex dimension `n = 1`, `n = 2`, `3 ≤ n`
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      exact h1 ↥U k' hk' c' hne_c' hatlas' h' A' hrh' hpd' hrA' hclA' hnefA' htot'_pos
        u' hu'' hu'_nn hu'_zero
    · by_cases hn_eq2 : n = 2
      · subst hn_eq2
        exact h2 ↥U k' hk' c' hne_c' hatlas' h' A' hrh' hpd' hrA' hclA' hnefA' htot'_pos
          u' hu'' hu'_nn hu'_zero
      · have hn3 : 3 ≤ n := by omega
        exact h3 ↥U n k' hn3 hk' c' hne_c' hatlas' h' A' hrh' hpd' hrA' hclA' hnefA' htot'_pos
          u' hu'' hu'_nn hu'_zero
  -- Exact additivity of `totalMass` over `comps`
  have htot_add : totalMass c A =
      ∑ U ∈ comps.attach,
        totalMass (restrictCharts c (hcomp_props U.1 U.2).1 (hchoose U.1 U.2).choose) A := by
    unfold totalMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hint_A : IntegrableOn (fun z => (A i z).det.re) (c i).target :=
      integrableOn_det_re_of_realForm c hatlas hrA i
    have hpart : chartPiece c i =
        ⋃ U ∈ comps.attach, chartPiece c i ∩ (c i).symm ⁻¹' U.1 := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hz
        have hmem : (c i).symm z ∈ ⋃ U ∈ comps, U := by rw [hcomp_univ]; exact Set.mem_univ _
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨U, hU, hzU⟩ := hmem
        exact ⟨⟨U, hU⟩, Finset.mem_attach _ _, hz, hzU⟩
      · rintro ⟨_, _, hz, _⟩; exact hz
    rw [hpart]
    have hsum := setIntegral_biUnion_finset_disjoint comps.attach
      (t := fun U => chartPiece c i ∩ (c i).symm ⁻¹' U.1)
      (f := fun z => (A i z).det.re)
      (fun U _ => by
        have h1 := measurableSet_chartPiece c i
        have h2 : MeasurableSet ((c i).target ∩ (c i).symm ⁻¹' U.1) :=
          ((c i).continuousOn_invFun.isOpen_inter_preimage (c i).open_target
            (hcomp_props U.1 U.2).1).measurableSet
        have heq : chartPiece c i ∩ (c i).symm ⁻¹' U.1 =
            chartPiece c i ∩ ((c i).target ∩ (c i).symm ⁻¹' U.1) := by
          ext z; simp only [Set.mem_inter_iff, chartPiece, Set.mem_ofPred_eq, Set.mem_preimage]; tauto
        rw [heq]; exact h1.inter h2)
      (fun U _ V _ hne => by
        have hne' : U.1 ≠ V.1 := fun h => hne (Subtype.ext h)
        have hd : Disjoint U.1 V.1 := hcomp_disj U.2 V.2 hne'
        change Disjoint (chartPiece c i ∩ (c i).symm ⁻¹' U.1) (chartPiece c i ∩ (c i).symm ⁻¹' V.1)
        rw [Set.disjoint_left] at hd ⊢
        intro z hz1 hz2
        exact hd hz1.2 hz2.2)
      (fun U _ => hint_A.mono_set (fun z hz => hz.1.1))
    rw [hsum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [restrictCharts_chartPiece]
  -- Exact additivity of `positiveMass` over `comps`
  have hpos_add : positiveMass c (representative c A u) =
      ∑ U ∈ comps.attach,
        positiveMass (restrictCharts c (hcomp_props U.1 U.2).1 (hchoose U.1 U.2).choose)
          (representative (restrictCharts c (hcomp_props U.1 U.2).1 (hchoose U.1 U.2).choose)
            A (fun y => u y.1)) := by
    unfold positiveMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hint_R : IntegrableOn (fun z => (representative c A u i z).det.re) (c i).target :=
      integrableOn_det_re_of_realForm c hatlas hrRep i
    have hpart : chartPiece c i ∩ {z | (representative c A u i z).PosSemidef} =
        ⋃ U ∈ comps.attach,
          (chartPiece c i ∩ {z | (representative c A u i z).PosSemidef}) ∩ (c i).symm ⁻¹' U.1 := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hz
        have hmem : (c i).symm z ∈ ⋃ U ∈ comps, U := by rw [hcomp_univ]; exact Set.mem_univ _
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨U, hU, hzU⟩ := hmem
        exact ⟨⟨U, hU⟩, Finset.mem_attach _ _, hz, hzU⟩
      · rintro ⟨_, _, hz, _⟩; exact hz
    rw [hpart]
    have hsum := setIntegral_biUnion_finset_disjoint comps.attach
      (t := fun U => (chartPiece c i ∩ {z | (representative c A u i z).PosSemidef}) ∩ (c i).symm ⁻¹' U.1)
      (f := fun z => (representative c A u i z).det.re)
      (fun U _ => by
        have h1 := measurableSet_chartPiece_inter_posSemidef c (representative c A u) i
          (continuousOn_of_realForm c hrRep i)
        have h2 : MeasurableSet ((c i).target ∩ (c i).symm ⁻¹' U.1) :=
          ((c i).continuousOn_invFun.isOpen_inter_preimage (c i).open_target
            (hcomp_props U.1 U.2).1).measurableSet
        have heq : (chartPiece c i ∩ {z | (representative c A u i z).PosSemidef}) ∩ (c i).symm ⁻¹' U.1 =
            (chartPiece c i ∩ {z | (representative c A u i z).PosSemidef}) ∩
              ((c i).target ∩ (c i).symm ⁻¹' U.1) := by
          ext z; simp only [Set.mem_inter_iff, chartPiece, Set.mem_ofPred_eq, Set.mem_preimage]; tauto
        rw [heq]; exact h1.inter h2)
      (fun U _ V _ hne => by
        have hne' : U.1 ≠ V.1 := fun h => hne (Subtype.ext h)
        have hd : Disjoint U.1 V.1 := hcomp_disj U.2 V.2 hne'
        change Disjoint ((chartPiece c i ∩ {z | (representative c A u i z).PosSemidef}) ∩ (c i).symm ⁻¹' U.1)
          ((chartPiece c i ∩ {z | (representative c A u i z).PosSemidef}) ∩ (c i).symm ⁻¹' V.1)
        rw [Set.disjoint_left] at hd ⊢
        intro z hz1 hz2
        exact hd hz1.2 hz2.2)
      (fun U _ => hint_R.mono_set (fun z hz => hz.1.1.1))
    rw [hsum]
    refine Finset.sum_congr rfl fun U _ => ?_
    set hUo := (hcomp_props U.1 U.2).1
    set y₀ := (hchoose U.1 U.2).choose
    have hset_eq : (chartPiece c i ∩ {z | (representative c A u i z).PosSemidef}) ∩ (c i).symm ⁻¹' U.1 =
        chartPiece (restrictCharts c hUo y₀) i ∩
          {z | (representative (restrictCharts c hUo y₀) A (fun y => u y.1) i z).PosSemidef} := by
      ext z
      rw [restrictCharts_chartPiece]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨⟨hcp, hpsd⟩, hzU⟩
        refine ⟨⟨hcp, hzU⟩, ?_⟩
        rw [restrictCharts_representative_eq c hUo y₀ A u i ⟨hcp.1, hzU⟩]
        exact hpsd
      · rintro ⟨⟨hcp, hzU⟩, hpsd⟩
        refine ⟨⟨hcp, ?_⟩, hzU⟩
        rwa [← restrictCharts_representative_eq c hUo y₀ A u i ⟨hcp.1, hzU⟩]
    rw [hset_eq]
    have hmeasU : MeasurableSet (chartPiece (restrictCharts c hUo y₀) i ∩
        {z | (representative (restrictCharts c hUo y₀) A (fun y => u y.1) i z).PosSemidef}) := by
      have hrepU : realForm (restrictCharts c hUo y₀)
          (representative (restrictCharts c hUo y₀) A (fun y => u y.1)) :=
        realForm_representative _ (restrictCharts_atlas c hatlas hUo y₀)
          (restrictCharts_realForm c hUo y₀ hrA) (restrictCharts_smoothPotential c hUo y₀ hu)
      exact measurableSet_chartPiece_inter_posSemidef _ _ i (continuousOn_of_realForm _ hrepU i)
    refine MeasureTheory.setIntegral_congr_fun hmeasU fun z hz => ?_
    rw [restrictCharts_representative_eq c hUo y₀ A u i hz.1.1]
  -- Sum the component inequalities
  rw [htot_add, hpos_add]
  exact Finset.sum_le_sum fun U _ => hcomp_le U.1 U.2

end OMA.R_arxiv_1906_09614_R1_H1_R1
