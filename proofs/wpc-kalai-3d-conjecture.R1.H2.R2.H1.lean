import OMAReductions.R_wpc_kalai_3d_conjecture_R1_H2_R2

-- Step wpc-kalai-3d-conjecture.R1.H2.R2.H1
-- Credit: @para1lel

/-! Rockafellar's conformal decomposition, following the sign-preserving
elimination of Müller and Regensburger, Lemma 2 and Theorem 3 of
https://arxiv.org/abs/1512.00267. We split at both extreme coordinate
ratios and record each independent vanishing coordinate. Thus all the
terminal lines, for every input row, are indexed by subsets of size r−1. -/

open Module Finset

namespace KalaiRows

private abbrev Row (I : Type) := Dual ℝ (I → ℝ)

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev e (i : I) : I → ℝ := Pi.single i 1

private lemma active {f : Row I} (hf : f ≠ 0) : ∃ i, f (e i) ≠ 0 := by
  by_contra! h
  apply hf
  apply (Pi.basisFun ℝ I).ext
  intro i
  rw [Pi.basisFun_apply]
  exact h i

/-- Rows vanishing on chosen coordinates. -/
private def cut (M : Submodule ℝ (Row I)) (S : Finset I) : Submodule ℝ (Row I) where
  carrier := {f | f ∈ M ∧ ∀ i ∈ S, f (e i) = 0}
  zero_mem' := ⟨M.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k⟩
    exact ⟨M.add_mem hf hg, fun i hi => by simp [h i hi, k i hi]⟩
  smul_mem' := by
    rintro a f ⟨hf,h⟩
    exact ⟨M.smul_mem a hf, fun i hi => by simp [h i hi]⟩

variable {M : Submodule ℝ (Row I)} {S : Finset I} {i : I} {f g : Row I}

omit [Fintype I] in
private lemma mem_cut_insert : f ∈ cut M (insert i S) ↔ f ∈ cut M S ∧ f (e i) = 0 := by
  change (f ∈ M ∧ ∀ j ∈ insert i S, f (e j) = 0) ↔ (f ∈ M ∧ ∀ j ∈ S, f (e j) = 0) ∧ _
  rw [Finset.forall_mem_insert]
  tauto

/-- Each coordinate which is nonzero somewhere on the current subspace
cuts the dimension by exactly one. -/
private lemma drop (hf : f ∈ cut M S) (hi : f (e i) ≠ 0) :
    i ∉ S ∧ finrank ℝ (cut M (insert i S)) + 1 = finrank ℝ (cut M S) := by
  refine ⟨fun h => hi (hf.2 i h), ?_⟩
  let L : Row I →ₗ[ℝ] ℝ := LinearMap.applyₗ (e i)
  have he : cut M (insert i S) = cut M S ⊓ LinearMap.ker L := by
    ext g
    exact mem_cut_insert
  have hlt : cut M (insert i S) < cut M S := by
    refine lt_of_le_not_ge (fun _ h => (mem_cut_insert.mp h).1) ?_
    exact fun h => hi (mem_cut_insert.mp (h hf)).2
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  have h := Submodule.finrank_sup_add_finrank_inf_eq (cut M S) (LinearMap.ker L)
  rw [← he] at h
  have hk := L.finrank_range_add_finrank_ker
  have h₁ := L.range.finrank_le
  rw [finrank_self] at h₁
  have h₂ := (cut M S ⊔ LinearMap.ker L).finrank_le
  omega

/-- A representation for which the coordinatewise triangle inequalities are sharp. -/
private def Rep (C : Finset (Row I)) (f : Row I) : Prop :=
  ∃ c : C → ℝ, f = ∑ g : C, c g • g.val ∧
    ∀ i, |f (e i)| = ∑ g : C, |c g| * |g.val (e i)|

variable {C : Finset (Row I)}

section Representations
omit [Fintype I]

private lemma rep_zero : Rep C 0 := by
  exact ⟨fun _ => 0, by simp⟩

private lemma rep_mem (h : f ∈ C) : Rep C f := by
  classical
  let v : C := ⟨f,h⟩
  refine ⟨fun g => if g = v then 1 else 0, ?_, ?_⟩
  · simp [ite_smul, v]
  · intro i
    simp [apply_ite abs, ite_mul, v]

private lemma rep_smul (a : ℝ) (hf : Rep C f) : Rep C (a • f) := by
  obtain ⟨c,hc,h⟩ := hf
  refine ⟨fun g => a * c g, ?_, ?_⟩
  · rw [hc, Finset.smul_sum]
    simp only [mul_smul]
  · intro i
    simp only [LinearMap.smul_apply, smul_eq_mul, abs_mul, h i, Finset.mul_sum, mul_assoc]

private lemma rep_add (hf : Rep C f) (hg : Rep C g)
    (h : ∀ i, |f (e i) + g (e i)| = |f (e i)| + |g (e i)|) : Rep C (f+g) := by
  obtain ⟨c,hc,ac⟩ := hf
  obtain ⟨d,hd,ad⟩ := hg
  refine ⟨fun v => c v + d v, ?_, ?_⟩
  · rw [hc, hd, ← Finset.sum_add_distrib]
    simp only [add_smul]
  · intro i
    apply le_antisymm
    · rw [LinearMap.add_apply, hc, hd, LinearMap.sum_apply, LinearMap.sum_apply,
        ← Finset.sum_add_distrib]
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      exact Finset.sum_le_sum fun v _ => by
        simp only [LinearMap.smul_apply, smul_eq_mul, ← add_mul, abs_mul, le_refl]
    · rw [LinearMap.add_apply, h i, ac i, ad i, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)

end Representations

private lemma same_sign {a b r x : ℝ} (ha : a ≤ r) (hb : r ≤ b) :
    |(r*x - a*x) + (b*x - r*x)| = |r*x - a*x| + |b*x - r*x| := by
  rw [← sub_mul, ← sub_mul, ← add_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (add_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)),
    abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb), add_mul]

/-- When g is supported within f and vanishes on an active coordinate of f,
the extreme ratios are distinct. Both differences lie in smaller cuts. -/
private lemma split_rows (hf : f ∈ cut M S) (hg : g ∈ cut M S) (hg₀ : g ≠ 0)
    (hi : f (e i) ≠ 0) (hgi : g (e i) = 0)
    (hz : ∀ j, f (e j) = 0 → g (e j) = 0)
    (ih : ∀ j, f (e j) ≠ 0 → ∀ u ∈ cut M (insert j S), Rep C u) : Rep C f := by
  classical
  let T := univ.filter fun j => f (e j) ≠ 0
  have ht (j : I) : j ∈ T ↔ f (e j) ≠ 0 := by simp [T]
  have hne : T.Nonempty := ⟨i,(ht i).mpr hi⟩
  let r (j : I) := g (e j) / f (e j)
  have hr (j : I) : g (e j) = r j * f (e j) := by
    by_cases hj : f (e j) = 0
    · rw [hz j hj, hj, mul_zero]
    · exact (div_mul_cancel₀ _ hj).symm
  obtain ⟨j,hj,hmin⟩ := T.exists_min_image r hne
  obtain ⟨k,hk,hmax⟩ := T.exists_max_image r hne
  have hneq : r k - r j ≠ 0 := by
    intro he
    obtain ⟨l,hl⟩ := active hg₀
    have hlt : l ∈ T := (ht l).mpr (fun h => hl (hz l h))
    have hri : r i = 0 := by simp [r,hgi]
    have hrl : r l = 0 := by
      have hit := (ht i).mpr hi
      linarith only [he,hmin i hit,hmax i hit,hmin l hlt,hmax l hlt,hri]
    exact hl (by rw [hr l, hrl, zero_mul])
  have h₁ : Rep C (g - r j • f) := by
    apply ih j ((ht j).mp hj)
    exact mem_cut_insert.mpr ⟨(cut M S).sub_mem hg ((cut M S).smul_mem _ hf), by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hr j, sub_self]⟩
  have h₂ : Rep C (r k • f - g) := by
    apply ih k ((ht k).mp hk)
    exact mem_cut_insert.mpr ⟨(cut M S).sub_mem ((cut M S).smul_mem _ hf) hg, by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hr k, sub_self]⟩
  have hsum : Rep C ((r k - r j) • f) := by
    rw [sub_smul (r k) (r j) f, show r k • f - r j • f = (g - r j • f) + (r k • f - g) by abel]
    apply rep_add h₁ h₂
    intro l
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hl : f (e l) = 0
    · simp [hz l hl, hl]
    · rw [hr l]
      exact same_sign (hmin l ((ht l).mpr hl)) (hmax l ((ht l).mpr hl))
  simpa only [inv_smul_smul₀ hneq] using rep_smul (r k - r j)⁻¹ hsum

/-- Induct over the remaining dimension while keeping the number of
independently imposed zero coordinates equal to the codimension. -/
private lemma generate (M : Submodule ℝ (Row I)) (C : Finset (Row I))
    (hline : ∀ S : Finset I, S.card = finrank ℝ M - 1 → finrank ℝ (cut M S) = 1 →
      ∀ f ∈ cut M S, Rep C f) : ∀ f ∈ M, Rep C f := by
  suffices h : ∀ d : ℕ, ∀ S : Finset I, finrank ℝ (cut M S) = d → S.card + d = finrank ℝ M →
      ∀ f ∈ cut M S, Rep C f by
    have he : cut M ∅ = M := by
      ext f
      change (f ∈ M ∧ ∀ i ∈ (∅ : Finset I), f (e i) = 0) ↔ _
      simp
    simpa only [he] using h (finrank ℝ M) ∅ (by rw [he]) (by simp)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro S hd hs f hf
    by_cases hf₀ : f = 0
    · rw [hf₀]
      exact rep_zero
    obtain ⟨i,hi⟩ := active hf₀
    have hdrop := (drop hf hi).2
    by_cases h₁ : d = 1
    · exact hline S (by omega) (by omega) f hf
    have step (j : I) {u : Row I} (hu : u ∈ cut M S) (hj : u (e j) ≠ 0) :
        ∀ v ∈ cut M (insert j S), Rep C v := by
      obtain ⟨hne,hj'⟩ := drop hu hj
      refine ih _ (by omega : finrank ℝ (cut M (insert j S)) < d) _ rfl ?_
      rw [Finset.card_insert_of_notMem hne]
      omega
    have hpos : cut M (insert i S) ≠ ⊥ := by
      rw [ne_eq, ← Submodule.finrank_eq_zero]
      omega
    obtain ⟨g,hg,hg₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpos
    obtain ⟨hg',hgi⟩ := mem_cut_insert.mp hg
    by_cases hz : ∀ j, f (e j) = 0 → g (e j) = 0
    · exact split_rows hf hg' hg₀ hi hgi hz (fun j hj => step j hf hj)
    · push Not at hz
      obtain ⟨j,hj,hgj⟩ := hz
      exact step j hg' hgj f (mem_cut_insert.mpr ⟨hf,hj⟩)

private lemma choose_line (M : Submodule ℝ (Row I)) (S : Finset I) :
    ∃ g ∈ M, finrank ℝ (cut M S) = 1 → ∀ f ∈ cut M S, ∃ a : ℝ, a • g = f := by
  by_cases h : finrank ℝ (cut M S) = 1
  · have hne : cut M S ≠ ⊥ := by rw [ne_eq, ← Submodule.finrank_eq_zero, h]; decide
    obtain ⟨g,hg,hg₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨g,hg.1,fun _ f hf => ?_⟩
    let v : cut M S := ⟨g,hg⟩
    have hv : v ≠ 0 := fun he => hg₀ (congrArg Subtype.val he)
    have hspan := (finrank_eq_one_iff_of_nonzero v hv).mp h
    have hm : (⟨f,hf⟩ : cut M S) ∈ ℝ ∙ v := by rw [hspan]; trivial
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨a, congrArg Subtype.val ha⟩
  · exact ⟨0,M.zero_mem,fun h' => (h h').elim⟩

end KalaiRows

open KalaiRows

theorem OMA.solution : OMA.R_wpc_kalai_3d_conjecture_R1_H2_R2.H1 := by
  classical
  intro I _ _ M _
  choose row hmem hgen using choose_line M
  let T := (univ : Finset I).powersetCard (finrank ℝ M - 1)
  let C := T.image row
  refine ⟨C, ?_, ?_, generate M C ?_⟩
  · intro g hg
    obtain ⟨S,_,rfl⟩ := mem_image.mp hg
    exact hmem S
  · exact card_image_le.trans (by simp [T])
  · intro S hs hd f hf
    obtain ⟨a,rfl⟩ := hgen S hd f hf
    have ht : S ∈ T := mem_powersetCard.mpr ⟨subset_univ _,hs⟩
    exact rep_smul a (rep_mem (mem_image_of_mem row ht))
