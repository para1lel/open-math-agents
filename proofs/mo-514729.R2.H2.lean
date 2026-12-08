import OMAReductions.R_mo_514729_R2

-- Step mo-514729.R2.H2: hypothesis H2 of reduction mo-514729.R2
-- Credit: @para1lel
-- H2 := ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 → ∀ n : ℕ,     ∃ b : ℕ → ℕ, StrictMono b ∧ b 0 = 2 ∧ b n ≤ 2 + 3*n*n.factorial ∧       ∀ (p : ℝ) (f : ℝ → ℝ), f 0 = 0 →         (∑ i ∈ Finset.range (a n), f (mass a p n i)) =          ∑ i ∈ Finset.range (b n), f (mass b p n i)

open scoped BigOperators

section

variable {n : ℕ} {ι : Type}

private abbrev EntropyVector (n : ℕ) := Fin (n + 1) → ℚ

private def entropyActiveSpan (A : ι → (EntropyVector n)) (x : (EntropyVector n)) : Submodule ℚ (EntropyVector n) :=
  Submodule.span ℚ (A '' {i | A i ⬝ᵥ x = 0})

private abbrev entropyDot : LinearMap.BilinForm ℚ (EntropyVector n) := dotProductBilin ℚ ℚ

private theorem entropyCoordDot (j : Fin (n + 1)) (x : (EntropyVector n)) :
    (fun k => if j = k then (1 : ℚ) else 0) ⬝ᵥ x = x j := by
  have e : (fun k => if j = k then (1 : ℚ) else 0) = Pi.single j 1 := by
    funext k
    simp [Pi.single_apply, eq_comm]
  rw [e, single_dotProduct, one_mul]

private theorem entropyCoordNonneg (A : ι → (EntropyVector n))
    (hcoords : ∀ j, ∃ i, A i = fun k => if j = k then 1 else 0)
    {x : (EntropyVector n)} (hx : ∀ i, 0 ≤ A i ⬝ᵥ x) (j : Fin (n + 1)) : 0 ≤ x j := by
  obtain ⟨i, hi⟩ := hcoords j
  simpa only [hi, entropyCoordDot] using hx i

private theorem entropyCoordExists {x : (EntropyVector n)} (hx : x ≠ 0) : ∃ j, x j ≠ 0 := by
  by_contra! h
  exact hx (funext h)

private theorem entropyActiveMem (A : ι → (EntropyVector n)) {x : (EntropyVector n)} {i : ι} (hi : A i ⬝ᵥ x = 0) :
    A i ∈ entropyActiveSpan A x := Submodule.subset_span ⟨i, hi, rfl⟩

private theorem entropyActiveDot (A : ι → (EntropyVector n)) {x d : (EntropyVector n)}
    (hd : ∀ i, A i ⬝ᵥ x = 0 → A i ⬝ᵥ d = 0)
    {w : (EntropyVector n)} (hw : w ∈ entropyActiveSpan A x) : w ⬝ᵥ d = 0 := by
  have hle : entropyActiveSpan A x ≤ LinearMap.ker (entropyDot.flip d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hd i hi
  exact hle hw

private theorem entropyActiveRankLe (A : ι → (EntropyVector n)) {x : (EntropyVector n)} (hx : x ≠ 0) :
    Module.finrank ℚ (entropyActiveSpan A x) ≤ n := by
  obtain ⟨j, hj⟩ := entropyCoordExists hx
  have htop : entropyActiveSpan A x < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hm : (fun k => if j = k then (1 : ℚ) else 0) ∈ entropyActiveSpan A x := by
      rw [he]
      exact Submodule.mem_top
    exact hj (entropyCoordDot j x ▸ entropyActiveDot A (fun _ h => h) hm)
  have hl := Submodule.finrank_lt_finrank_of_lt htop
  simpa only [finrank_top, Module.finrank_pi, Fintype.card_fin, Nat.lt_succ_iff] using hl

variable [Fintype ι]

private theorem entropyActiveRows (A : ι → (EntropyVector n)) (x : (EntropyVector n)) {s : Set ι}
    (hs : LinearIndepOn ℚ A s) (hsx : ∀ i ∈ s, A i ⬝ᵥ x = 0)
    (hrank : Module.finrank ℚ (entropyActiveSpan A x) = n) :
    ∃ ix : Fin n → ι, LinearIndependent ℚ (A ∘ ix) ∧
      (∀ k, A (ix k) ⬝ᵥ x = 0) ∧ s ⊆ Set.range ix := by
  classical
  let t : Set ι := {i | A i ⬝ᵥ x = 0}
  have hst : s ⊆ t := hsx
  let u := hs.extend hst
  let : Fintype u := Fintype.ofFinite u
  have hu : u ⊆ t := hs.extend_subset hst
  have hsu : s ⊆ u := hs.subset_extend hst
  have hspan : Submodule.span ℚ (Set.range (fun i : u => A i)) = entropyActiveSpan A x := by
    change Submodule.span ℚ (Set.range (u.domRestrict A)) = _
    rw [Set.range_domRestrict]
    exact hs.span_image_extend_eq_span_image hst
  have hind : LinearIndependent ℚ (fun i : u => A i) :=
    (hs.linearIndepOn_extend hst).linearIndependent_restrict
  have hc : Fintype.card u = n := by
    rw [← finrank_span_eq_card hind, hspan, hrank]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun k => (e k : ι), hind.comp e e.injective, fun k => hu (e k).property, ?_⟩
  intro i hi
  let j : u := ⟨i, hsu hi⟩
  exact ⟨e.symm j, congrArg Subtype.val (e.apply_symm_apply j)⟩

private theorem entropyConeActiveRowsInclude (A : ι → (EntropyVector n)) {x : (EntropyVector n)} (hx : x ≠ 0)
    {ix : Fin n → ι} (hind : LinearIndependent ℚ (A ∘ ix))
    (hactive : ∀ k, A (ix k) ⬝ᵥ x = 0) {i : ι} (hi : A i ≠ 0)
    (hix : A i ⬝ᵥ x = 0) :
    ∃ iy : Fin n → ι, LinearIndependent ℚ (A ∘ iy) ∧
      (∀ k, A (iy k) ⬝ᵥ x = 0) ∧ i ∈ Set.range iy := by
  have hle : Submodule.span ℚ (Set.range (A ∘ ix)) ≤ entropyActiveSpan A x := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact entropyActiveMem A (hactive k)
  have hr := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hind, Fintype.card_fin] at hr
  obtain ⟨iy, hind', hactive', hi'⟩ := entropyActiveRows A x
    ((linearIndepOn_singleton_iff ℚ).mpr hi) (by simpa using hix)
    (le_antisymm (entropyActiveRankLe A hx) hr)
  exact ⟨iy, hind', hactive', hi' (Set.mem_singleton i)⟩

private theorem entropyConeStep (A : ι → (EntropyVector n)) {x d : (EntropyVector n)} (hx : ∀ i, 0 ≤ A i ⬝ᵥ x)
    (hd : ∀ i, A i ⬝ᵥ x = 0 → A i ⬝ᵥ d = 0) (hpos : ∃ i, 0 < A i ⬝ᵥ d) :
    ∃ c : ℚ, 0 < c ∧ (∀ i, 0 ≤ A i ⬝ᵥ (x - c • d)) ∧
      entropyActiveSpan A x < entropyActiveSpan A (x - c • d) := by
  classical
  let s := Finset.univ.filter (fun i => 0 < A i ⬝ᵥ d)
  have hmem (i : ι) : i ∈ s ↔ 0 < A i ⬝ᵥ d := by simp [s]
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image s
    (fun i => (A i ⬝ᵥ x) / (A i ⬝ᵥ d)) (by simpa only [Finset.Nonempty, hmem] using hpos)
  have hkpos := (hmem k).mp hk
  let c := (A k ⬝ᵥ x) / (A k ⬝ᵥ d)
  have hc : 0 < c := div_pos ((hx k).lt_of_ne (fun h => hkpos.ne' (hd k h.symm))) hkpos
  refine ⟨c, hc, ?_, ?_⟩
  · intro i
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    apply sub_nonneg.mpr
    by_cases hi : 0 < A i ⬝ᵥ d
    · exact (le_div_iff₀ hi).mp (hmin i ((hmem i).mpr hi))
    · exact (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hi)).trans (hx i)
  · apply lt_of_le_of_ne
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      have hix : A i ⬝ᵥ x = 0 := hi
      apply entropyActiveMem A
      rw [dotProduct_sub, dotProduct_smul, hix, hd i hix, smul_zero, sub_zero]
    · intro he
      have hm : A k ∈ entropyActiveSpan A (x - c • d) := by
        apply entropyActiveMem A
        simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, c]
        rw [div_mul_cancel₀ _ hkpos.ne', sub_self]
      exact hkpos.ne' (entropyActiveDot A hd (he ▸ hm))

omit [Fintype ι] in
private theorem entropyTangent (A : ι → (EntropyVector n)) (x : (EntropyVector n)) (i : ι)
    (hr : Module.finrank ℚ (entropyActiveSpan A x) < n) :
    ∃ d : (EntropyVector n), d ≠ 0 ∧ A i ⬝ᵥ d = 0 ∧ ∀ k, A k ⬝ᵥ x = 0 → A k ⬝ᵥ d = 0 := by
  let W := entropyActiveSpan A x ⊔ Submodule.span ℚ {A i}
  have hW : Module.finrank ℚ W ≤ Module.finrank ℚ (entropyActiveSpan A x) + 1 := by
    by_cases hi : A i ∈ entropyActiveSpan A x
    · have he : W = entropyActiveSpan A x := sup_eq_left.mpr
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hi)
      rw [he]
      exact Nat.le_succ _
    · exact (Submodule.finrank_sup_span_singleton hi).le
  have hne : entropyDot.orthogonal W ≠ ⊥ := by
    intro he
    have hsum := entropyDot.finrank_add_finrank_orthogonal' W
    rw [he, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hsum
    omega
  obtain ⟨d, hd, hdn⟩ := (Submodule.ne_bot_iff _).mp hne
  have hi : Submodule.span ℚ {A i} ≤ W := le_sup_right
  have hx : entropyActiveSpan A x ≤ W := le_sup_left
  refine ⟨d, hdn, hd _ (hi (Submodule.subset_span (Set.mem_singleton _))), ?_⟩
  intro k hk
  exact hd _ (hx (entropyActiveMem A hk))

private theorem entropyConeRay (A : ι → (EntropyVector n))
    (hcoords : ∀ j, ∃ i, A i = fun k => if j = k then 1 else 0)
    {x : (EntropyVector n)} (hx : ∀ i, 0 ≤ A i ⬝ᵥ x) (hxn : x ≠ 0) :
    ∃ v : (EntropyVector n), (∀ i, 0 ≤ A i ⬝ᵥ v) ∧ v ≠ 0 ∧
      Module.finrank ℚ (entropyActiveSpan A v) = n ∧
      (∀ i, A i ⬝ᵥ x = 0 → A i ⬝ᵥ v = 0) := by
  suffices aux : ∀ q, ∀ x : (EntropyVector n), n - Module.finrank ℚ (entropyActiveSpan A x) = q →
      (∀ i, 0 ≤ A i ⬝ᵥ x) → x ≠ 0 →
      ∃ v : (EntropyVector n), (∀ i, 0 ≤ A i ⬝ᵥ v) ∧ v ≠ 0 ∧
        Module.finrank ℚ (entropyActiveSpan A v) = n ∧
        (∀ i, A i ⬝ᵥ x = 0 → A i ⬝ᵥ v = 0) from aux _ x rfl hx hxn
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro x hq hx hxn
    have hr := entropyActiveRankLe A hxn
    by_cases he : Module.finrank ℚ (entropyActiveSpan A x) = n
    · exact ⟨x, hx, hxn, he, fun _ h => h⟩
    obtain ⟨j, hj⟩ := entropyCoordExists hxn
    obtain ⟨i, hi⟩ := hcoords j
    obtain ⟨d, hdj, hda, hdx⟩ : ∃ d : (EntropyVector n),
        d j = 0 ∧ (∀ i, A i ⬝ᵥ x = 0 → A i ⬝ᵥ d = 0) ∧ (∃ i, 0 < A i ⬝ᵥ d) := by
      obtain ⟨e, hen, hei, hex⟩ := entropyTangent A x i (lt_of_le_of_ne hr he)
      have hej : e j = 0 := by simpa only [hi, entropyCoordDot] using hei
      obtain ⟨k, hk⟩ := entropyCoordExists hen
      obtain ⟨l, hl⟩ := hcoords k
      rcases lt_or_gt_of_ne hk with hk' | hk'
      · refine ⟨-e, by simpa using hej, fun i hi => by simp [dotProduct_neg, hex i hi], l, ?_⟩
        simpa only [hl, entropyCoordDot, Pi.neg_apply, neg_pos] using hk'
      · exact ⟨e, hej, hex, l, by simpa only [hl, entropyCoordDot] using hk'⟩
    obtain ⟨c, _, hy, hlt⟩ := entropyConeStep A hx hda hdx
    let y := x - c • d
    have hyn : y ≠ 0 := by
      intro hz
      have hjy : y j = x j := by simp [y, hdj]
      rw [hz] at hjy
      exact hj hjy.symm
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    have hq' : n - Module.finrank ℚ (entropyActiveSpan A y) < q := by
      dsimp only [y]
      omega
    obtain ⟨v, hv, hvn, hvr, hvi⟩ := ih _ hq' y rfl hy hyn
    refine ⟨v, hv, hvn, hvr, fun i hi => hvi i ?_⟩
    exact entropyActiveDot A (fun _ h => h) (hlt.le (entropyActiveMem A hi))

/-- Every feasible vector is a positive linear combination of at most `n + 1`
nonzero feasible rays, each with `n` linearly independent active rows. -/
private theorem entropyConeDecompose (A : ι → (EntropyVector n))
    (hcoords : ∀ j, ∃ i, A i = fun k => if j = k then 1 else 0)
    (x : (EntropyVector n)) (hx : ∀ i, 0 ≤ A i ⬝ᵥ x) :
    ∃ (r : ℕ) (c : Fin r → ℚ) (v : Fin r → (EntropyVector n)),
      r ≤ n + 1 ∧ (∀ j, 0 < c j) ∧ x = (∑ j, c j • v j) ∧
      ∀ j, (∀ i, 0 ≤ A i ⬝ᵥ v j) ∧ v j ≠ 0 ∧
        ∃ ix : Fin n → ι, LinearIndependent ℚ (A ∘ ix) ∧ (∀ k, A (ix k) ⬝ᵥ v j = 0) := by
  suffices aux : ∀ q, ∀ x : (EntropyVector n), n + 1 - Module.finrank ℚ (entropyActiveSpan A x) = q →
      (∀ i, 0 ≤ A i ⬝ᵥ x) →
      ∃ (r : ℕ) (c : Fin r → ℚ) (v : Fin r → (EntropyVector n)),
        r ≤ q ∧ (∀ j, 0 < c j) ∧ x = (∑ j, c j • v j) ∧
        ∀ j, (∀ i, 0 ≤ A i ⬝ᵥ v j) ∧ v j ≠ 0 ∧
          ∃ ix : Fin n → ι, LinearIndependent ℚ (A ∘ ix) ∧ (∀ k, A (ix k) ⬝ᵥ v j = 0) by
    obtain ⟨r, c, v, hr, hcp, hs, hv⟩ := aux _ x rfl hx
    exact ⟨r, c, v, hr.trans (Nat.sub_le _ _), hcp, hs, hv⟩
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro x hq hx
    by_cases hxn : x = 0
    · exact ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun j => j.elim0, by simp [hxn],
        fun j => j.elim0⟩
    obtain ⟨w, hw, hwn, hwr, hwx⟩ := entropyConeRay A hcoords hx hxn
    have hpos : ∃ i, 0 < A i ⬝ᵥ w := by
      obtain ⟨j, hj⟩ := entropyCoordExists hwn
      obtain ⟨i, hi⟩ := hcoords j
      exact ⟨i, by simpa only [hi, entropyCoordDot] using
        (entropyCoordNonneg A hcoords hw j).lt_of_ne hj.symm⟩
    obtain ⟨a, ha, hy, hlt⟩ := entropyConeStep A hx hwx hpos
    let y := x - a • w
    have hr := entropyActiveRankLe A hxn
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    have hq' : n + 1 - Module.finrank ℚ (entropyActiveSpan A y) < q := by
      dsimp only [y]
      omega
    obtain ⟨r, c, v, hcard, hcp, hs, hv⟩ := ih _ hq' y rfl hy
    refine ⟨r + 1, Fin.cons a c, Fin.cons w v, by omega, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using ha
      · simpa using hcp k
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hs]
      dsimp only [y]
      abel
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cons_zero]
        obtain ⟨ix, hind, hact, _⟩ := entropyActiveRows A w
          (linearIndepOn_empty ℚ A) (by simp) hwr
        exact ⟨hw, hwn, ix, hind, hact⟩
      · simpa only [Fin.cons_succ] using hv k

end

open scoped BigOperators
open Matrix

private theorem entropy_det_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, |A i j| ≤ 1) : |A.det| ≤ (n.factorial : ℤ) := by
  classical
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, Finset.abs_prod]
      have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [Int.cast_id, hsign, one_mul]
      exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hA (σ i) i)
    _ = _ := by simp [Fintype.card_perm]

private theorem entropy_det_column {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i j : Fin (n + 1)) (h : ∀ k, A k j = if k = i then 1 else 0) :
    |A.det| = |(A.submatrix i.succAbove j.succAbove).det| := by
  classical
  rw [Matrix.det_succ_column A j, Finset.sum_eq_single i]
  · simp [h, abs_mul, abs_pow]
  · intro k _ hk
    simp [h, hk]
  · simp

private theorem entropy_det_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i j : Fin (n + 1)) (h : ∀ k, A i k = if k = j then 1 else 0) :
    |A.det| = |(A.submatrix i.succAbove j.succAbove).det| := by
  classical
  rw [Matrix.det_succ_row A i, Finset.sum_eq_single j]
  · simp [h, abs_mul, abs_pow]
  · intro k _ hk
    simp [h, hk]
  · simp

private theorem entropy_integer_ray {n : ℕ} (B : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (hB : ∀ i j, |B i j| ≤ 1)
    (hLI : LinearIndependent ℚ (fun i j => (B i j : ℚ)))
    (v : Fin (n + 1) → ℚ) (hv : ∀ j, 0 ≤ v j) (hvne : v ≠ 0)
    (hker : ∀ i, (fun j => (B i j : ℚ)) ⬝ᵥ v = 0) :
    ∃ (k : ℚ) (r : Fin (n + 1) → ℤ), 0 < k ∧
      (∀ j, (r j : ℚ) = k * v j) ∧
      (∀ j, r j ≤ (n.factorial : ℤ)) ∧
      ((∃ i, B i = fun j => if j = 0 then 1 else 0) →
        ∀ j, r j ≤ ((n - 1).factorial : ℤ)) := by
  classical
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Fin.cons (fun _ => 1) B
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := M.map (Int.castRingHom ℚ)
  let E : Fin (n + 1) → ℤ := fun j => if j = 0 then 1 else 0
  let e : Fin (n + 1) → ℚ := fun j => (E j : ℚ)
  let s : ℚ := ∑ j, v j
  have hs : 0 < s := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hvne
    exact Finset.sum_pos' (fun j _ => hv j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hv i) (Ne.symm hi)⟩
  have hNzero (j : Fin (n + 1)) : N 0 j = 1 := rfl
  have hNsucc (i : Fin n) (j : Fin (n + 1)) : N i.succ j = (B i j : ℚ) := rfl
  have hNv : N *ᵥ v = s • e := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [Matrix.mulVec, dotProduct, hNzero, s, e, E]
    · simp [Matrix.mulVec, hNsucc, hker, e, E]
  have hU : IsUnit N := by
    apply Matrix.linearIndependent_rows_iff_isUnit.mp
    apply linearIndependent_finSucc.mpr
    refine ⟨hLI, ?_⟩
    have hspan : ∀ w ∈ Submodule.span ℚ (Set.range (Fin.tail N)), w ⬝ᵥ v = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact hker i
      | zero => simp
      | add x y _ _ hx hy => simp [add_dotProduct, hx, hy]
      | smul c x _ hx => simp [smul_dotProduct, hx]
    intro hh
    have hh' := hspan (N 0) hh
    rw [show N 0 ⬝ᵥ v = s by simp [dotProduct, hNzero, s]] at hh'
    exact hs.ne' hh'
  have hcramer : N.cramer e = (N.det / s) • v := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hU)
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hNv, smul_smul,
      div_mul_cancel₀ _ hs.ne']
  have hcast (j : Fin (n + 1)) : (M.cramer E j : ℚ) = N.cramer e j := by
    simp only [Matrix.cramer_apply]
    rw [Int.cast_det, Matrix.map_updateCol]
    rfl
  have hminor (j : Fin (n + 1)) :
      |M.cramer E j| = |(B.submatrix id j.succAbove).det| := by
    rw [Matrix.cramer_apply, entropy_det_column (M.updateCol j E) 0 j]
    · have hm : (M.updateCol j E).submatrix (0 : Fin (n + 1)).succAbove j.succAbove =
          B.submatrix id j.succAbove := by
        ext i k
        change (M.updateCol j E) i.succ (j.succAbove k) = B i (j.succAbove k)
        rw [Matrix.updateCol_ne (Fin.succAbove_ne _ _)]
        rfl
      rw [hm]
    · intro i
      simp [E]
  refine ⟨|N.det| / s, fun j => |M.cramer E j|,
    div_pos (abs_pos.mpr ((Matrix.isUnit_iff_isUnit_det N).mp hU).ne_zero) hs, ?_, ?_, ?_⟩
  · intro j
    rw [Int.cast_abs, hcast, hcramer, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_div, abs_of_pos hs, abs_of_nonneg (hv j)]
  · intro j
    change |M.cramer E j| ≤ _
    rw [hminor]
    exact entropy_det_bound _ (fun i l => hB i (j.succAbove l))
  · rintro ⟨i, hi⟩ j
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      by_cases hj : j = 0
      · subst j
        have hv0 : v 0 = 0 := by simpa [hi, dotProduct] using hker i
        have hzero : (↑(|M.cramer E 0| : ℤ) : ℚ) = 0 := by
          rw [Int.cast_abs, hcast, hcramer, Pi.smul_apply, hv0]
          simp
        exact le_trans (le_of_eq (by exact_mod_cast hzero)) (by positivity)
      · change |M.cramer E j| ≤ _
        rw [hminor, entropy_det_row _ i 0]
        · rw [Nat.add_sub_cancel]
          exact entropy_det_bound _ (fun k l =>
            hB (i.succAbove k) (j.succAbove ((0 : Fin (n + 1)).succAbove l)))
        · intro k
          have h0 : j.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero hj
          change B i (j.succAbove k) = _
          rw [hi, ← h0]
          simp

private theorem entropy_bounded_rows {n : ℕ} (hn : 0 < n) {ι : Type} [Fintype ι]
    (A : ι → Fin (n + 1) → ℤ) (hA : ∀ i j, |A i j| ≤ 1)
    (hcoords : ∀ j, ∃ i, A i = fun k => if j = k then 1 else 0)
    (x : Fin (n + 1) → ℤ) (hx0 : x 0 = 1)
    (hx : ∀ i, 0 ≤ A i ⬝ᵥ x) :
    ∃ y : Fin (n + 1) → ℤ, y 0 = 1 ∧ (∀ j, y j ≤ (3 * n.factorial : ℤ)) ∧
      (∀ i, 0 ≤ A i ⬝ᵥ y) ∧ (∀ i, A i ⬝ᵥ y = 0 ↔ A i ⬝ᵥ x = 0) := by
  classical
  let Q (i : ι) (j : Fin (n + 1)) : ℚ := A i j
  let X (j : Fin (n + 1)) : ℚ := x j
  have hcastDot (i : ι) (z : Fin (n + 1) → ℤ) :
      (↑(A i ⬝ᵥ z) : ℚ) = Q i ⬝ᵥ (fun k => (z k : ℚ)) := by
    simp [dotProduct, Q]
  have hqc (j : Fin (n + 1)) : ∃ i, Q i = fun k => if j = k then 1 else 0 := by
    obtain ⟨i, hi⟩ := hcoords j
    exact ⟨i, funext fun k => by simp [Q, hi, apply_ite]⟩
  have hdot (z : Fin (n + 1) → ℚ) {i : ι} {j : Fin (n + 1)}
      (h : Q i = fun k => if j = k then 1 else 0) : Q i ⬝ᵥ z = z j := by
    simp [h, dotProduct]
  obtain ⟨r, c, v, hr, hc, hX, hv⟩ := entropyConeDecompose Q hqc X (fun i => by
    rw [← hcastDot i x]
    exact_mod_cast hx i)
  obtain ⟨i0, hi0⟩ := hcoords 0
  have hi0q : Q i0 = fun j => if (0 : Fin (n + 1)) = j then 1 else 0 := by
    funext j
    simp [Q, hi0, apply_ite]
  have hi0ne : Q i0 ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin (n + 1))
    simp [hi0q] at hh
  have ray (j : Fin r) : ∃ (k : ℚ) (u : Fin (n + 1) → ℤ), 0 < k ∧
      (∀ i, (u i : ℚ) = k * v j i) ∧ (∀ i, u i ≤ (n.factorial : ℤ)) ∧
      (v j 0 = 0 → ∀ i, u i ≤ ((n-1).factorial : ℤ)) := by
    obtain ⟨hvj, hnz, ix, hix, hact⟩ := hv j
    have hpos (i : Fin (n+1)) : 0 ≤ v j i := by
      obtain ⟨l, hl⟩ := hqc i
      rw [← hdot (v j) hl]
      exact hvj l
    have rows : ∃ ix : Fin n → ι, LinearIndependent ℚ (Q ∘ ix) ∧
        (∀ k, Q (ix k) ⬝ᵥ v j = 0) ∧ (v j 0 = 0 → i0 ∈ Set.range ix) := by
      by_cases hz : v j 0 = 0
      · obtain ⟨iy, hiy, hay, hmem⟩ := entropyConeActiveRowsInclude Q hnz hix hact hi0ne
          ((hdot (v j) hi0q).trans hz)
        exact ⟨iy, hiy, hay, fun _ => hmem⟩
      · exact ⟨ix, hix, hact, fun h => (hz h).elim⟩
    obtain ⟨iy, hiy, hay, hmem⟩ := rows
    obtain ⟨k, u, hk, hu, hub, hus⟩ := entropy_integer_ray (fun i => A (iy i))
      (fun i => hA (iy i)) hiy (v j) hpos hnz hay
    refine ⟨k, u, hk, hu, hub, fun hz => hus ?_⟩
    obtain ⟨i, hi⟩ := hmem hz
    exact ⟨i, by simpa [hi, eq_comm] using hi0⟩
  choose k u hk hu hub hus using ray
  have hun (j : Fin r) (i : Fin (n+1)) : 0 ≤ u j i := by
    obtain ⟨l, hl⟩ := hqc i
    have h := (hdot (v j) hl) ▸ (hv j).1 l
    have hz : (0 : ℚ) ≤ u j i := by rw [hu]; exact mul_nonneg (hk j).le h
    exact_mod_cast hz
  let U (j : Fin r) (i : Fin (n+1)) : ℚ := u j i
  let w (j : Fin r) := c j / k j
  have hw (j : Fin r) : 0 < w j := div_pos (hc j) (hk j)
  have hrep : X = ∑ j, w j • U j := by
    rw [hX]
    apply Finset.sum_congr rfl
    intro j _
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, U, hu]
    change c j * v j i = (c j / k j) * (k j * v j i)
    field_simp [(hk j).ne']
  have hU (i : ι) (j : Fin r) : 0 ≤ Q i ⬝ᵥ U j := by
    have heq : U j = k j • v j := funext (hu j)
    rw [heq, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (hk j).le ((hv j).1 i)
  let t (j : Fin r) : ℤ := if u j 0 = 0 then ⌈w j⌉ - 1 else 0
  let d (j : Fin r) : ℚ := w j - t j
  have hdiff (j : Fin r) (h : u j 0 = 0) : 0 < d j ∧ d j ≤ 1 := by
    simp only [d, t, if_pos h]
    push_cast
    constructor <;> linarith [Int.ceil_lt_add_one (w j), Int.le_ceil (w j)]
  have hdp (j : Fin r) : 0 < d j := by
    by_cases hz : u j 0 = 0
    · exact (hdiff j hz).1
    · simpa [d,t,hz] using hw j
  let y (i : Fin (n+1)) : ℤ := x i - ∑ j, t j * u j i
  let Y (i : Fin (n+1)) : ℚ := y i
  have hyrep : Y = ∑ j, d j • U j := by
    funext i
    have hi := congrFun hrep i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    change (↑(x i - ∑ j, t j * u j i) : ℚ) = _
    push_cast
    rw [show (x i : ℚ) = _ from hi, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by change _ = (w j - t j) * U j i; ring
  have hy0 : y 0 = 1 := by
    dsimp [y]
    rw [hx0, Finset.sum_eq_zero, sub_zero]
    intro j _
    by_cases hz : u j 0 = 0 <;> simp [t,hz]
  have hmass : ∑ j, d j * U j 0 = 1 := by
    have h := congrFun hyrep (0 : Fin (n+1))
    simpa only [Y, hy0, Int.cast_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  have hterm (i : Fin (n+1)) (j : Fin r) :
      d j * U j i ≤ (d j * U j 0) * (n.factorial : ℚ) + ((n-1).factorial : ℚ) := by
    have hnU : 0 ≤ U j i := by dsimp [U]; exact_mod_cast hun j i
    have hB : U j i ≤ (n.factorial : ℚ) := by dsimp [U]; exact_mod_cast hub j i
    by_cases hz : u j 0 = 0
    · have hzv : v j 0 = 0 := by
        have h := hu j 0
        rw [hz, Int.cast_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (hk j).ne'
      have hB' : U j i ≤ ((n-1).factorial : ℚ) := by dsimp [U]; exact_mod_cast hus j hzv i
      simpa [U, hz] using (mul_le_mul_of_nonneg_right (hdiff j hz).2 hnU).trans
        (by simpa only [one_mul] using hB')
    · have h1 : (1 : ℤ) ≤ u j 0 := by have := hun j 0; omega
      have h1q : (1 : ℚ) ≤ U j 0 := by dsimp [U]; exact_mod_cast h1
      have hh := mul_le_mul_of_nonneg_left (hB.trans (le_mul_of_one_le_left (by positivity) h1q))
        (hdp j).le
      rw [← mul_assoc] at hh
      exact hh.trans (le_add_of_nonneg_right (by positivity))
  have hyb (i : Fin (n+1)) : y i ≤ (3 * n.factorial : ℤ) := by
    have hi := congrFun hyrep i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm i j
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hf : (n : ℚ) * ((n-1).factorial : ℚ) = (n.factorial : ℚ) := by
      cases n with
      | zero => omega
      | succ n => simp [Nat.factorial_succ, Nat.cast_mul]
    have hrq : (r : ℚ) ≤ n + 1 := by exact_mod_cast hr
    have hnq : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have hstep : (r : ℚ) * ((n-1).factorial : ℚ) ≤ 2 * (n.factorial : ℚ) := calc
      _ ≤ (2 * (n : ℚ)) * ((n-1).factorial : ℚ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [mul_assoc, hf]
    have hq : (y i : ℚ) ≤ 3 * (n.factorial : ℚ) := by change Y i ≤ _; rw [hi]; linarith
    exact_mod_cast hq
  have form (i : ι) (e : Fin r → ℚ) (he : ∀ j, 0 < e j) :
      0 ≤ Q i ⬝ᵥ (∑ j, e j • U j) ∧
      (Q i ⬝ᵥ (∑ j, e j • U j) = 0 ↔ ∀ j, Q i ⬝ᵥ U j = 0) := by
    rw [dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul]
    have hnn (j : Fin r) : 0 ≤ e j * (Q i ⬝ᵥ U j) := mul_nonneg (he j).le (hU i j)
    refine ⟨Finset.sum_nonneg fun j _ => hnn j, ?_⟩
    rw [Fintype.sum_eq_zero_iff_of_nonneg hnn]
    constructor
    · intro h j
      have hj := congrFun h j
      exact (mul_eq_zero.mp hj).resolve_left (he j).ne'
    · intro h
      funext j
      change e j * (Q i ⬝ᵥ U j) = 0
      rw [h j, mul_zero]
  refine ⟨y, hy0, hyb, fun i => ?_, fun i => ?_⟩
  · have h : 0 ≤ Q i ⬝ᵥ Y := hyrep ▸ (form i d hdp).1
    rw [← hcastDot i y] at h
    exact_mod_cast h
  · have he : Q i ⬝ᵥ Y = 0 ↔ Q i ⬝ᵥ X = 0 := by
      rw [hyrep, hrep, (form i d hdp).2, (form i w hw).2]
    rw [← hcastDot i y, ← hcastDot i x] at he
    exact_mod_cast he

namespace OMA.R_mo_514729_R2

open OMA.S_mo_514729
open scoped BigOperators

private def entropyOffset (a : ℕ → ℕ) {n : ℕ} (j : Fin (n + 1)) : ℕ :=
  Fin.cases 1 (fun i => a ((i : ℕ) + 1) - a (i : ℕ)) j

private def entropyIndex (a : ℕ → ℕ) {n : ℕ} (s : Finset (Fin (n + 1))) : ℕ :=
  ∑ j ∈ s, entropyOffset a j

private noncomputable def entropyWeight {m : ℕ} (p : ℝ) (s : Finset (Fin m)) : ℝ :=
  ∏ j : Fin m, if j ∈ s then 1 - p else p

private theorem entropyOffset_castSucc (a : ℕ → ℕ) {n : ℕ} (j : Fin (n + 1)) :
    entropyOffset a j.castSucc = entropyOffset a j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · change entropyOffset a i.castSucc.succ = entropyOffset a i.succ
    simp [entropyOffset]

private theorem entropyOffset_last (a : ℕ → ℕ) (n : ℕ) :
    entropyOffset a (Fin.last (n + 1)) = a (n + 1) - a n := by
  change entropyOffset a (Fin.last n).succ = _
  rfl

private theorem entropy_last_notMem_image_castSucc {m : ℕ} (s : Finset (Fin m)) :
    Fin.last m ∉ s.image Fin.castSucc := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  exact (Fin.castSucc_lt_last j).ne hj

private theorem entropy_sum_finsets_succ {M : Type*} [AddCommMonoid M] {m : ℕ}
    (g : Finset (Fin (m + 1)) → M) :
    (∑ s, g s) =
      (∑ s : Finset (Fin m), g (s.image Fin.castSucc)) +
      ∑ s : Finset (Fin m), g (insert (Fin.last m) (s.image Fin.castSucc)) := by
  classical
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert (Fin.last m) (Finset.univ.image Fin.castSucc) := by
    simpa only [Finset.cons_eq_insert, Finset.map_eq_image, Fin.coe_castSuccEmb] using
      Fin.univ_castSuccEmb m
  rw [← Finset.powerset_univ, huniv,
    Finset.sum_powerset_insert (entropy_last_notMem_image_castSucc _), Finset.powerset_image]
  rw [Finset.sum_image, Finset.sum_image] <;>
    simp only [Finset.powerset_univ, (Finset.image_injective (Fin.castSucc_injective m)).injOn]

private theorem entropyIndex_image_castSucc (a : ℕ → ℕ) {n : ℕ}
    (s : Finset (Fin (n + 1))) :
    entropyIndex a (s.image Fin.castSucc) = entropyIndex a s := by
  unfold entropyIndex
  rw [Finset.sum_image (Fin.castSucc_injective _).injOn]
  exact Finset.sum_congr rfl fun j _ => entropyOffset_castSucc a j

private theorem entropyIndex_insert_last (a : ℕ → ℕ) {n : ℕ}
    (s : Finset (Fin (n + 1))) :
    entropyIndex a (insert (Fin.last (n + 1)) (s.image Fin.castSucc)) =
      (a (n + 1) - a n) + entropyIndex a s := by
  unfold entropyIndex
  rw [Finset.sum_insert, entropyOffset_last]
  · exact congrArg ((a (n + 1) - a n) + ·) (entropyIndex_image_castSucc a s)
  · exact entropy_last_notMem_image_castSucc s

private theorem entropyWeight_image_castSucc (p : ℝ) {m : ℕ} (s : Finset (Fin m)) :
    entropyWeight p (s.image Fin.castSucc) = p * entropyWeight p s := by
  unfold entropyWeight
  rw [Fin.prod_univ_castSucc, if_neg (entropy_last_notMem_image_castSucc s), mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by
    simp [Finset.mem_image, (Fin.castSucc_injective m).eq_iff]

private theorem entropyWeight_insert_last (p : ℝ) {m : ℕ} (s : Finset (Fin m)) :
    entropyWeight p (insert (Fin.last m) (s.image Fin.castSucc)) = (1 - p) * entropyWeight p s := by
  classical
  unfold entropyWeight
  rw [Fin.prod_univ_castSucc, if_pos (Finset.mem_insert_self ..), mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by
    simp [Finset.mem_image, (Fin.castSucc_injective m).eq_iff, (Fin.castSucc_lt_last j).ne]

private theorem entropyIndex_lt (a : ℕ → ℕ) (ha : Monotone a) (ha0 : a 0 = 2)
    (n : ℕ) (s : Finset (Fin (n + 1))) : entropyIndex a s < a n := by
  have total : (∑ j : Fin (n + 1), entropyOffset a j) = a n - 1 := by
    clear s
    induction n with
    | zero => simp [entropyOffset, ha0]
    | succ n ih =>
      change (∑ j : Fin (n + 2), entropyOffset a j) = a (n + 1) - 1
      rw [Fin.sum_univ_castSucc, entropyOffset_last]
      simp only [entropyOffset_castSucc a, ih]
      have hn : a n ≤ a (n + 1) := ha (Nat.le_succ n)
      have h0n := ha (Nat.zero_le n)
      omega
  have hle : entropyIndex a s ≤ ∑ j : Fin (n + 1), entropyOffset a j :=
    Finset.sum_le_sum_of_subset s.subset_univ
  have h0n := ha (Nat.zero_le n)
  omega

private theorem entropy_mass_paths (a : ℕ → ℕ) (ha : Monotone a) (ha0 : a 0 = 2)
    (p : ℝ) (n i : ℕ) :
    mass a p n i = ∑ s : Finset (Fin (n + 1)),
      if entropyIndex a s = i then entropyWeight p s else 0 := by
  classical
  induction n generalizing i with
  | zero =>
    rw [entropy_sum_finsets_succ]
    have hEmpty (s : Finset (Fin 0)) : s = ∅ := Finset.eq_empty_of_isEmpty s
    simp only [hEmpty, Finset.image_empty, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, one_nsmul]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [mass, entropyIndex, entropyWeight, entropyOffset]
    rcases eq_or_ne i 1 with rfl | hi1
    · simp [mass, entropyIndex, entropyWeight, entropyOffset]
    · simp [mass, entropyIndex, entropyOffset, hi0, hi1, hi0.symm, hi1.symm]
  | succ n ih =>
    rw [entropy_sum_finsets_succ, mass]
    simp only [entropyIndex_image_castSucc, entropyIndex_insert_last,
      entropyWeight_image_castSucc, entropyWeight_insert_last]
    have hn : a n ≤ a (n + 1) := ha (Nat.le_succ n)
    congr 1
    · by_cases hi : i < a n
      · rw [if_pos hi, ih, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by simp only [mul_ite, mul_zero]
      · rw [if_neg hi, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro s _
        rw [if_neg (ne_of_lt ((entropyIndex_lt a ha ha0 n s).trans_le (Nat.le_of_not_gt hi)))]
    · by_cases hi : a (n + 1) - a n ≤ i ∧ i < a (n + 1)
      · rw [if_pos hi, ih, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        have heq : a (n + 1) - a n + entropyIndex a s = i ↔
            entropyIndex a s = i - (a (n + 1) - a n) := by omega
        simp only [heq, mul_ite, mul_zero]
      · rw [if_neg hi, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro s _
        have hlt := entropyIndex_lt a ha ha0 n s
        rw [if_neg (show a (n + 1) - a n + entropyIndex a s ≠ i by omega)]

private theorem entropy_mass_eq_of_collisions (a b : ℕ → ℕ) (ha : StrictMono a) (hb : StrictMono b)
    (ha0 : a 0 = 2) (hb0 : b 0 = 2) (n : ℕ)
    (h : ∀ s t : Finset (Fin (n + 1)),
      (∑ j ∈ s, entropyOffset a j) = (∑ j ∈ t, entropyOffset a j) ↔
      (∑ j ∈ s, entropyOffset b j) = (∑ j ∈ t, entropyOffset b j))
    (p : ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ i ∈ Finset.range (a n), f (mass a p n i)) =
      ∑ i ∈ Finset.range (b n), f (mass b p n i) := by
  classical
  let bins (c : ℕ → ℕ) := (Finset.univ : Finset (Finset (Fin (n + 1)))).image (entropyIndex c)
  have restrict (c : ℕ → ℕ) (hc : Monotone c) (hc0 : c 0 = 2) :
      (∑ i ∈ bins c, f (mass c p n i)) = ∑ i ∈ Finset.range (c n), f (mass c p n i) := by
    apply Finset.sum_subset
    · intro i hi
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (entropyIndex_lt c hc hc0 n s)
    · intro i _ hi
      rw [entropy_mass_paths c hc hc0]
      refine (congrArg f ?_).trans hf
      apply Finset.sum_eq_zero
      intro s hs
      exact if_neg fun heq => hi (Finset.mem_image.mpr ⟨s, hs, heq⟩)
  rw [← restrict a ha.monotone ha0, ← restrict b hb.monotone hb0]
  let rep (i : ℕ) (hi : i ∈ bins a) : Finset (Fin (n + 1)) :=
    (Finset.mem_image.mp hi).choose
  have hrep (i : ℕ) (hi : i ∈ bins a) : entropyIndex a (rep i hi) = i :=
    (Finset.mem_image.mp hi).choose_spec.2
  refine Finset.sum_bij (fun i hi => entropyIndex b (rep i hi)) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro i hi j hj hij
    rw [← hrep i hi, ← hrep j hj]
    exact (h (rep i hi) (rep j hj)).mpr hij
  · intro j hj
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
    let hi : entropyIndex a s ∈ bins a := Finset.mem_image_of_mem _ hs
    exact ⟨entropyIndex a s, hi, (h (rep _ hi) s).mp (hrep _ hi)⟩
  · intro i hi
    congr 1
    rw [entropy_mass_paths a ha.monotone ha0, entropy_mass_paths b hb.monotone hb0]
    apply Finset.sum_congr rfl
    intro s _
    have heq : entropyIndex a s = i ↔ entropyIndex b s = entropyIndex b (rep i hi) := by
      have hs := h s (rep i hi)
      change entropyIndex a s = entropyIndex a (rep i hi) ↔
        entropyIndex b s = entropyIndex b (rep i hi) at hs
      simpa only [hrep i hi] using hs
    simp only [heq]

end OMA.R_mo_514729_R2

namespace OMA.R_mo_514729_R2
open OMA.S_mo_514729

private def entropyDiff {n : ℕ} (s t : Finset (Fin (n+1))) (j : Fin (n+1)) : ℤ :=
  (if j ∈ s then 1 else 0) - (if j ∈ t then 1 else 0)

private theorem entropyDiff_dot {n : ℕ} (s t : Finset (Fin (n+1)))
    (z : Fin (n+1) → ℤ) : entropyDiff s t ⬝ᵥ z = (∑ j ∈ s, z j) - ∑ j ∈ t, z j := by
  have h (s : Finset (Fin (n+1))) :
      (∑ j : Fin (n+1), (if j ∈ s then (1 : ℤ) else 0) * z j) = ∑ j ∈ s, z j := by
    rw [← Finset.sum_subset s.subset_univ (f := fun j => (if j ∈ s then (1 : ℤ) else 0) * z j)]
    · exact Finset.sum_congr rfl fun j hj => by simp [hj]
    · intro j _ hj
      simp [hj]
  simp only [dotProduct, entropyDiff, sub_mul, Finset.sum_sub_distrib, h]

private theorem entropyDiff_bound {n : ℕ} (s t : Finset (Fin (n+1)))
    (j : Fin (n+1)) : |entropyDiff s t j| ≤ 1 := by
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> norm_num [entropyDiff, hs, ht]

private def entropyIncrements {n : ℕ} (y : Fin (n+1) → ℤ) (i : ℕ) : ℕ :=
  if h : i < n then (y (Fin.succ ⟨i,h⟩)).toNat else 1

private def entropySequence {n : ℕ} (y : Fin (n+1) → ℤ) (k : ℕ) : ℕ :=
  2 + ∑ i ∈ Finset.range k, entropyIncrements y i

private theorem entropySequence_succ {n : ℕ} (y : Fin (n+1) → ℤ) (k : ℕ) :
    entropySequence y (k+1) = entropySequence y k + entropyIncrements y k := by
  simp [entropySequence, Finset.sum_range_succ, Nat.add_assoc]

private theorem entropyOffset_sequence {n : ℕ} (y : Fin (n+1) → ℤ) (h0 : y 0 = 1)
    (hy : ∀ j, 0 < y j) (j : Fin (n+1)) : (entropyOffset (entropySequence y) j : ℤ) = y j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [entropyOffset] using h0.symm
  · simp [entropyOffset, entropySequence_succ, entropyIncrements, Int.toNat_of_nonneg (hy i.succ).le]

private theorem entropy_collision_rep (a : ℕ → ℕ) (ha : StrictMono a) {n : ℕ} (hn : 0 < n) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ b 0 = 2 ∧ b n ≤ 2 + 3*n*n.factorial ∧
      ∀ s t : Finset (Fin (n+1)),
        (∑ j ∈ s, entropyOffset a j) = (∑ j ∈ t, entropyOffset a j) ↔
        (∑ j ∈ s, entropyOffset b j) = (∑ j ∈ t, entropyOffset b j) := by
  classical
  let x (j : Fin (n+1)) : ℤ := entropyOffset a j
  have hx (j : Fin (n+1)) : 0 < x j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · norm_num [x, entropyOffset]
    · change (0 : ℤ) < (↑(a (i.val + 1) - a i.val) : ℤ)
      exact_mod_cast Nat.sub_pos_of_lt (ha (Nat.lt_succ_self i.val))
  let A : Fin (n+1) ⊕ (Finset (Fin (n+1)) × Finset (Fin (n+1))) → Fin (n+1) → ℤ :=
    Sum.elim (fun j k => if j = k then 1 else 0) (fun (s,t) =>
      if 0 ≤ entropyDiff s t ⬝ᵥ x then entropyDiff s t else -entropyDiff s t)
  have hAb (i : Fin (n+1) ⊕ (Finset (Fin (n+1)) × Finset (Fin (n+1)))) (j : Fin (n+1)) :
      |A i j| ≤ 1 := by
    rcases i with k | ⟨s,t⟩
    · by_cases h : k = j <;> simp [A,h]
    · by_cases h : 0 ≤ entropyDiff s t ⬝ᵥ x <;>
        simpa [A,h] using entropyDiff_bound s t j
  have hd (z : Fin (n+1) → ℤ) (j : Fin (n+1)) : A (Sum.inl j) ⬝ᵥ z = z j := by
    simp [dotProduct,A]
  have hAx (i : Fin (n+1) ⊕ (Finset (Fin (n+1)) × Finset (Fin (n+1)))) : 0 ≤ A i ⬝ᵥ x := by
    rcases i with j | ⟨s,t⟩
    · rw [hd]; exact (hx j).le
    · by_cases h : 0 ≤ entropyDiff s t ⬝ᵥ x
      · simp [A,h]
      · simpa [A,h,neg_dotProduct] using (lt_of_not_ge h).le
  obtain ⟨y, hy0, hyb, hyn, hzero⟩ := entropy_bounded_rows hn A hAb
    (fun j => ⟨Sum.inl j, rfl⟩) x rfl hAx
  have hy (j : Fin (n+1)) : 0 < y j := by
    have h := hyn (Sum.inl j)
    have hz := hzero (Sum.inl j)
    rw [hd] at h
    rw [hd, hd] at hz
    exact lt_of_le_of_ne h (fun heq => (hx j).ne' (hz.mp heq.symm))
  refine ⟨entropySequence y, strictMono_nat_of_lt_succ fun k => ?_, by simp [entropySequence], ?_, ?_⟩
  · rw [entropySequence_succ, Nat.lt_add_right_iff_pos]
    by_cases hk : k < n
    · rw [entropyIncrements, dif_pos hk]
      have hh := hy (Fin.succ ⟨k,hk⟩)
      have hc : (↑(y (Fin.succ ⟨k,hk⟩)).toNat : ℤ) = y (Fin.succ ⟨k,hk⟩) :=
        Int.toNat_of_nonneg hh.le
      exact_mod_cast (show (0 : ℤ) < (↑(y (Fin.succ ⟨k,hk⟩)).toNat : ℤ) by rwa [hc])
    · simp [entropyIncrements,hk]
  · have hg (i : ℕ) (hi : i ∈ Finset.range n) : entropyIncrements y i ≤ 3 * n.factorial := by
      have hi' := Finset.mem_range.mp hi
      rw [entropyIncrements, dif_pos hi']
      have h := hyb (Fin.succ ⟨i,hi'⟩)
      exact_mod_cast (show (↑(y (Fin.succ ⟨i,hi'⟩)).toNat : ℤ) ≤ (3 * n.factorial : ℤ) by
        rwa [Int.toNat_of_nonneg (hy _).le])
    have hs := Finset.sum_le_sum hg
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have ht : n * (3 * n.factorial) = 3 * n * n.factorial := by ac_rfl
    exact Nat.add_le_add_left (ht ▸ hs) 2
  · intro s t
    have hz := (hzero (Sum.inr (s,t))).symm
    have he : entropyDiff s t ⬝ᵥ x = 0 ↔ entropyDiff s t ⬝ᵥ y = 0 := by
      by_cases h : 0 ≤ entropyDiff s t ⬝ᵥ x <;> simpa [A,h,neg_dotProduct] using hz
    have hxsum (s : Finset (Fin (n+1))) : (∑ j ∈ s, x j) = (↑(∑ j ∈ s, entropyOffset a j) : ℤ) := by
      simp [x]
    have hysum (s : Finset (Fin (n+1))) : (∑ j ∈ s, y j) = (↑(∑ j ∈ s, entropyOffset (entropySequence y) j) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => (entropyOffset_sequence y hy0 hy j).symm
    simp only [entropyDiff_dot, sub_eq_zero, hxsum, hysum, Nat.cast_inj] at he
    exact he

end OMA.R_mo_514729_R2

theorem OMA.solution : OMA.R_mo_514729_R2.H2 := by
  intro a ha h0 n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨a, ha, h0, by simp [h0], fun _ _ _ => rfl⟩
  obtain ⟨b, hb, hb0, hbound, heq⟩ := OMA.R_mo_514729_R2.entropy_collision_rep a ha hn
  exact ⟨b, hb, hb0, hbound, OMA.R_mo_514729_R2.entropy_mass_eq_of_collisions a b ha hb h0 hb0 n heq⟩

