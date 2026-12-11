import OMAStatements.S_mo_297921

-- Credit: @para1lel

namespace OMA.R_mo_297921_R1

open Set
open scoped Cardinal

private def Signed (r : ℝ) : Prop := r = 0 ∨ r = 1 ∨ r = -1

private def Pattern {K : Type} [TopologicalSpace K] (p : K) :=
  {f : C(K, ℝ) // f p = 0 ∧ ∀ x, Signed (f x)}

private instance {K : Type} [TopologicalSpace K] {p : K} : Preorder (Pattern p) where
  le f g := ∀ x, f.val x ≠ 0 → g.val x = f.val x
  le_refl _ _ _ := rfl
  le_trans _ _ _ hfg hgh x hx := (hgh x (hfg x hx ▸ hx)).trans (hfg x hx)

private lemma pattern_norm_le {K : Type} [TopologicalSpace K] [CompactSpace K] {p : K}
    (f : Pattern p) : ‖f.val‖ ≤ 1 := by
  apply (ContinuousMap.norm_le f.val (by positivity)).2
  intro x
  rcases f.property.2 x with h | h | h <;> rw [h] <;> norm_num

private lemma extend_midpoint {K : Type} [TopologicalSpace K] {p : K}
    {f g : Pattern p} (h : f ≤ g) :
    ∃ r : Pattern p, f ≤ r ∧ g.val + r.val = f.val + f.val := by
  let r : C(K, ℝ) := f.val + f.val - g.val
  have hval (x : K) : r x = f.val x + f.val x - g.val x := rfl
  have hsame (x : K) (hx : f.val x ≠ 0) : r x = f.val x := by
    rw [hval, h x hx]
    ring
  have hr : r p = 0 ∧ ∀ x, Signed (r x) := by
    refine ⟨by simp [hval, f.property.1, g.property.1], ?_⟩
    intro x
    by_cases hx : f.val x = 0
    · rw [hval, hx, add_zero, zero_sub]
      rcases g.property.2 x with hg | hg | hg <;> rw [hg] <;> norm_num [Signed]
    · rw [hsame x hx]
      exact f.property.2 x
  refine ⟨⟨r, hr⟩, hsame, ?_⟩
  dsimp [r]
  abel

private def HasClopenRoom {K : Type} [TopologicalSpace K] (p : K) : Prop :=
  ∀ U : Set K, IsOpen U → p ∈ U →
    ∃ V : Set K, IsClopen V ∧ V.Nonempty ∧ V ⊆ U ∧ p ∉ V

private lemma distinct_midpoint {K : Type} [TopologicalSpace K] {p : K}
    (hroom : HasClopenRoom p) (f : Pattern p) :
    ∃ g r : Pattern p, f ≤ g ∧ f ≤ r ∧ g.val ≠ r.val ∧
      g.val + r.val = f.val + f.val := by
  let U : Set K := {x | |f.val x| < 1}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp f.val.continuous) continuous_const
  have hpU : p ∈ U := by change |f.val p| < 1; simp [f.property.1]
  obtain ⟨V, hV, ⟨x₀, hx₀⟩, hVU, hpV⟩ := hroom U hU hpU
  have fzero (x : K) (hx : x ∈ V) : f.val x = 0 := by
    have hsmall : |f.val x| < 1 := hVU hx
    rcases f.property.2 x with hf | hf | hf
    · exact hf
    all_goals rw [hf] at hsmall; norm_num at hsmall
  let b : C(K, ℝ) := (BoundedContinuousFunction.indicator V hV).toContinuousMap
  have b_in (x : K) (hx : x ∈ V) : b x = 1 := Set.indicator_of_mem hx _
  have b_out (x : K) (hx : x ∉ V) : b x = 0 := Set.indicator_of_notMem hx _
  let g : Pattern p := ⟨f.val + b, by
    refine ⟨by change f.val p + b p = 0; rw [f.property.1, b_out p hpV, add_zero], ?_⟩
    intro x
    change Signed (f.val x + b x)
    by_cases hx : x ∈ V
    · rw [fzero x hx, b_in x hx, zero_add]
      exact Or.inr (Or.inl rfl)
    · simpa only [b_out x hx, add_zero] using f.property.2 x⟩
  have hfg : f ≤ g := by
    intro x hx
    have hnot : x ∉ V := fun h => hx (fzero x h)
    change f.val x + b x = f.val x
    rw [b_out x hnot, add_zero]
  obtain ⟨r, hfr, hmid⟩ := extend_midpoint hfg
  refine ⟨g, r, hfg, hfr, ?_, hmid⟩
  intro heq
  have h := congrArg (fun a : C(K, ℝ) => a x₀) hmid
  rw [← heq] at h
  change (f.val x₀ + b x₀) + (f.val x₀ + b x₀) = f.val x₀ + f.val x₀ at h
  rw [fzero x₀ hx₀, b_in x₀ hx₀] at h
  norm_num at h

private lemma refine_oscillation {P : Type} [Preorder P] (v : P → ℝ)
    (hb : ∃ B, ∀ x, v x ≤ B)
    (hreflect : ∀ {q r}, q ≤ r → ∃ s, q ≤ s ∧ 2 * v q ≤ v r + v s)
    (p : P) {ε : ℝ} (hε : 0 < ε) :
    ∃ q, p ≤ q ∧ ∀ r s, q ≤ r → q ≤ s → v r - v s < ε := by
  let values := v '' Ici p
  have hbounded : BddAbove values := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, by rintro _ ⟨x, _, rfl⟩; exact hB x⟩
  have hne : values.Nonempty := ⟨v p, mem_image_of_mem _ (show p ∈ Ici p from le_rfl)⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hhigh⟩ := exists_lt_of_lt_csSup hne
    (show sSup values - ε / 2 < sSup values by linarith)
  refine ⟨q, hq, fun r s hr hs => ?_⟩
  have hupper (x : P) (hx : q ≤ x) : v x ≤ sSup values :=
    le_csSup hbounded (mem_image_of_mem _ (show p ≤ x from le_trans hq hx))
  obtain ⟨t, ht, hmid⟩ := hreflect hs
  have h₁ := hupper r hr
  have h₂ := hupper t ht
  linarith

private lemma no_strict_convex_renorming {K : Type} [TopologicalSpace K] [CompactSpace K] {p : K}
    (hroom : HasClopenRoom p)
    (hlimit : ∀ a : ℕ → Pattern p, Monotone a → ∃ f, ∀ n, a n ≤ f)
    (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [StrictConvexSpace ℝ Y] :
    ¬ Nonempty (C(K, ℝ) ≃L[ℝ] Y) := by
  classical
  rintro ⟨e⟩
  let v (f : Pattern p) : ℝ := ‖e f.val‖
  have hb : ∃ B, ∀ x, v x ≤ B := by
    refine ⟨‖e.toContinuousLinearMap‖, fun f => ?_⟩
    change ‖e.toContinuousLinearMap f.val‖ ≤ ‖e.toContinuousLinearMap‖
    simpa only [mul_one] using e.toContinuousLinearMap.le_opNorm_of_le (pattern_norm_le f)
  have hreflect {f g : Pattern p} (h : f ≤ g) : ∃ r, f ≤ r ∧ 2 * v f ≤ v g + v r := by
    obtain ⟨r, hr, hmid⟩ := extend_midpoint h
    have hsum : e g.val + e r.val = e f.val + e f.val := by rw [← e.map_add, hmid, e.map_add]
    have hnorm := norm_add_le (e g.val) (e r.val)
    have hdouble : ‖e f.val + e f.val‖ = 2 * v f := by rw [← two_smul ℝ, norm_smul]; simp [v]
    rw [hsum, hdouble] at hnorm
    exact ⟨r, hr, hnorm⟩
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have step (n : ℕ) (f : Pattern p) := refine_oscillation v hb @hreflect f (ε := ε n) (by dsimp [ε]; positivity)
  choose next hnext hosc using step
  let a : ℕ → Pattern p := Nat.rec (⟨0, by simp [Signed]⟩ : Pattern p) next
  have ha : Monotone a := monotone_nat_of_le_succ fun n => hnext n (a n)
  obtain ⟨f, hf⟩ := hlimit a ha
  obtain ⟨g, r, hfg, hfr, hne, hmid⟩ := distinct_midpoint hroom f
  have equal {x y : Pattern p} (hx : f ≤ x) (hy : f ≤ y) : v x = v y := by
    apply le_antisymm <;> apply le_of_not_gt
    · intro hxy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxy)
      exact (not_lt_of_ge hn.le) (hosc n (a n) x y ((hf (n + 1)).trans hx) ((hf (n + 1)).trans hy))
    · intro hyx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hyx)
      exact (not_lt_of_ge hn.le) (hosc n (a n) y x ((hf (n + 1)).trans hy) ((hf (n + 1)).trans hx))
  have hnorm : ‖e g.val‖ = ‖e r.val‖ := equal hfg hfr
  have hhalf : (1 / 2 : ℝ) • (e g.val + e r.val) = e f.val := by
    rw [← e.map_add, hmid, e.map_add, ← two_smul ℝ, smul_smul]
    norm_num
  have hstrict := (norm_midpoint_lt_iff hnorm).2 (fun h => hne (e.injective h))
  rw [hhalf] at hstrict
  exact (ne_of_lt hstrict) (equal le_rfl hfg)

private def ClopenBasis (K : Type) [TopologicalSpace K] : Prop :=
  TopologicalSpace.IsTopologicalBasis {s : Set K | IsClopen s}

/-- There is a compact Hausdorff space of clopen cardinality ℵ₁ with a point that
admits fresh clopen subsets in its neighborhoods and countable amalgamation of
increasing signed clopen patterns vanishing at that point. -/
def H1 : Prop := ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K),
  ClopenBasis K ∧ Cardinal.mk {s : Set K // IsClopen s} = ℵ₁ ∧
    ∃ p : K, HasClopenRoom p ∧
      ∀ a : ℕ → Pattern p, Monotone a → ∃ f, ∀ n, a n ≤ f

/-- The density formula for continuous functions on infinite compact Hausdorff
spaces with a clopen basis, in the case of ℵ₁ clopen sets. -/
def H2 : Prop := ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
  ClopenBasis K → Cardinal.mk {s : Set K // IsClopen s} = ℵ₁ →
    IsLeast {κ : Cardinal | ∃ s : Set C(K, ℝ), Dense s ∧ Cardinal.mk s = κ} ℵ₁

theorem main : H1 → H2 → type_of% @OMA.S_mo_297921.main := by
  intro h₁ h₂
  obtain ⟨K, t, c, h, hbase, hcard, p, hroom, hlimit⟩ := h₁
  letI : TopologicalSpace K := t
  letI : CompactSpace K := c
  letI : T2Space K := h
  exact ⟨C(K, ℝ), inferInstance, inferInstance, inferInstance, h₂ K hbase hcard,
    no_strict_convex_renorming hroom hlimit⟩

end OMA.R_mo_297921_R1
