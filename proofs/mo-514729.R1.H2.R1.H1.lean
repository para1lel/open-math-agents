import OMAReductions.R_mo_514729_R1_H2_R1

open OMA.S_mo_514729 Filter
open Finset hiding Icc Ioo
open Set hiding univ
open scoped BigOperators Topology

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


private def entropyPrefixIndex {m : ℕ} (d : Fin m → ℕ) (b : Fin m → Bool) : ℕ :=
  ∑ j, if b j then d j else 0

private theorem entropyPrefixIndex_injective {m : ℕ} (d : Fin m → ℕ)
    (hSuper : ∀ j, (∑ i ∈ Finset.univ.filter (· < j), d i) < d j) :
    Function.Injective (entropyPrefixIndex d) := by
  classical
  intro u v he
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let D := Finset.univ.filter fun i => u i ≠ v i
  have hD : D.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := D.max' hD
  have hj : u j ≠ v j := (Finset.mem_filter.mp (D.max'_mem hD)).2
  have hgt (i : Fin m) (hi : j < i) : u i = v i := by
    by_contra hh
    exact (not_le_of_gt hi) (D.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
  let A := Finset.univ.filter (· < j)
  let B := Finset.univ.filter (j < ·)
  have hA : (Finset.univ.erase j).filter (· < j) = A := by
    ext i
    simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨And.right, fun hi => ⟨hi.ne, hi⟩⟩
  have hB : (Finset.univ.erase j).filter (fun i => ¬ i < j) = B := by
    ext i
    simp only [B, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h.2) h.1.symm, fun h => ⟨h.ne', h.not_gt⟩⟩
  let f (w : Fin m → Bool) (i : Fin m) := if w i then d i else 0
  have hsplit (w : Fin m → Bool) : entropyPrefixIndex d w =
      (∑ i ∈ A, f w i) + (∑ i ∈ B, f w i) + f w j := by
    change (∑ i, f w i) = _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (· < j), hA, hB]
  have hbound (w : Fin m → Bool) : (∑ i ∈ A, f w i) ≤ ∑ i ∈ A, d i := by
    apply Finset.sum_le_sum
    intro i _
    cases h : w i <;> simp [f, h]
  have hrest : (∑ i ∈ B, f u i) = ∑ i ∈ B, f v i :=
    Finset.sum_congr rfl fun i hi => by simp only [f, hgt i (Finset.mem_filter.mp hi).2]
  have hsup : (∑ i ∈ A, d i) < d j := hSuper j
  have hu := hsplit u
  have hv := hsplit v
  have hfalse (w : Fin m → Bool) (h : w j = false) : f w j = 0 := by simp [f, h]
  have htrue (w : Fin m → Bool) (h : w j = true) : f w j = d j := by simp [f, h]
  cases h₁ : u j <;> cases h₂ : v j
  · exact hj (h₁.trans h₂.symm)
  · rw [hfalse u h₁] at hu
    rw [htrue v h₂] at hv
    have hb := hbound u
    omega
  · rw [htrue u h₁] at hu
    rw [hfalse v h₂] at hv
    have hb := hbound v
    omega
  · exact hj (h₁.trans h₂.symm)

private noncomputable def entropyFaceWeight {m : ℕ} (p : ℝ) (S : Finset (Fin m))
    (b : Fin m → Bool) : ℝ :=
  ∏ j ∈ S, if b j then p else 1 - p

private noncomputable def entropyBranch {m : ℕ} (d : Fin m → ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  ∑ b : Fin m → Bool, if entropyPrefixIndex d b = i then entropyFaceWeight p Finset.univ b else 0

private noncomputable def entropyMerge (x y : ℝ) : ℝ :=
  (x + y) * Real.log (x + y) - x * Real.log x - y * Real.log y

private abbrev EntropyWord (m : ℕ) := Fin m → Bool
private abbrev EntropyFace (m : ℕ) := Finset (Fin m) × EntropyWord m

private noncomputable def entropyFacePair {m : ℕ} (F : EntropyFace m) : Finset (EntropyWord m) := by
  classical
  exact Finset.univ.filter (fun w => ∀ j ∈ F.1, w j = F.2 j) ∪
    Finset.univ.filter (fun w => ∀ j ∈ F.1, w j = !F.2 j)

open Classical in
private theorem entropyFace_endpoints_disjoint {m : ℕ} {F : EntropyFace m}
    (hF : F.1.Nonempty) :
    Disjoint (Finset.univ.filter (fun w : EntropyWord m => ∀ j ∈ F.1, w j = F.2 j))
      (Finset.univ.filter (fun w : EntropyWord m => ∀ j ∈ F.1, w j = !F.2 j)) := by
  obtain ⟨j, hj⟩ := hF
  apply Finset.disjoint_left.mpr
  intro w h₁ h₂
  have h := ((Finset.mem_filter.mp h₁).2 j hj).symm.trans ((Finset.mem_filter.mp h₂).2 j hj)
  cases hb : F.2 j <;> simp [hb] at h

private def facesAgree {m : ℕ} (F : EntropyFace m) (w : EntropyWord m) : Prop :=
  ∀ j ∈ F.1, w j = F.2 j

private def facesFlip {m : ℕ} (S : Finset (Fin m)) (w : EntropyWord m) : EntropyWord m :=
  fun j => if j ∈ S then !w j else w j

private def facesType {m : ℕ} (c : EntropyWord m × EntropyWord m) : EntropyFace m :=
  (Finset.univ.filter (fun j => c.1 j ≠ c.2 j), fun j => if c.1 j ≠ c.2 j then c.1 j else false)

private noncomputable def facesCollisions {m : ℕ} (d : Fin m → ℕ) (Δ : ℕ) :
    Finset (EntropyWord (m + 1) × EntropyWord (m + 1)) := by
  classical
  exact Finset.univ.filter fun c =>
    c.1 (Fin.last m) = false ∧ c.2 (Fin.last m) = true ∧
      entropyPrefixIndex d (Fin.init c.1) = entropyPrefixIndex d (Fin.init c.2) + Δ

private theorem faces_mem_collisions {m : ℕ} {d : Fin m → ℕ} {Δ : ℕ}
    {c : EntropyWord (m + 1) × EntropyWord (m + 1)} :
    c ∈ facesCollisions d Δ ↔
      c.1 (Fin.last m) = false ∧ c.2 (Fin.last m) = true ∧
        entropyPrefixIndex d (Fin.init c.1) = entropyPrefixIndex d (Fin.init c.2) + Δ := by
  classical
  simp [facesCollisions]

private theorem faces_mem_support {m : ℕ} (c : EntropyWord m × EntropyWord m) (j : Fin m) :
    j ∈ (facesType c).1 ↔ c.1 j ≠ c.2 j := by
  simp [facesType]

private theorem faces_agree_type {m : ℕ} (c : EntropyWord m × EntropyWord m) :
    facesAgree (facesType c) c.1 := by
  intro j hj
  exact (if_pos ((faces_mem_support c j).mp hj)).symm

private theorem faces_flip_type {m : ℕ} (c : EntropyWord m × EntropyWord m) :
    facesFlip (facesType c).1 c.1 = c.2 := by
  funext j
  by_cases hj : c.1 j = c.2 j
  · simp [facesFlip, faces_mem_support, hj]
  · cases h₁ : c.1 j <;> cases h₂ : c.2 j <;> simp_all [facesFlip, faces_mem_support]

private theorem faces_type_flip {m : ℕ} (c : EntropyWord m × EntropyWord m)
    (w : EntropyWord m) (hw : facesAgree (facesType c) w) :
    facesType (w, facesFlip (facesType c).1 w) = facesType c := by
  have hs (j : Fin m) : w j ≠ facesFlip (facesType c).1 w j ↔ c.1 j ≠ c.2 j := by
    by_cases hj : c.1 j = c.2 j
    · simp [facesFlip, faces_mem_support, hj]
    · have hnot : w j ≠ !w j := by cases w j <;> decide
      simp [facesFlip, faces_mem_support, hj, hnot]
  apply Prod.ext
  · ext j
    rw [faces_mem_support, faces_mem_support, ← hs]
  · funext j
    change (if w j ≠ facesFlip (facesType c).1 w j then w j else false) =
      (if c.1 j ≠ c.2 j then c.1 j else false)
    by_cases hj : c.1 j ≠ c.2 j
    · rw [if_pos ((hs j).mpr hj), if_pos hj]
      simpa [facesType, hj] using hw j ((faces_mem_support c j).mpr hj)
    · rw [if_neg (fun h => hj ((hs j).mp h)), if_neg hj]

private theorem faces_type_fiber {m : ℕ} (a c : EntropyWord m × EntropyWord m) :
    facesType c = facesType a ↔ facesAgree (facesType a) c.1 ∧
      c.2 = facesFlip (facesType a).1 c.1 := by
  constructor
  · intro h
    rw [← h]
    exact ⟨faces_agree_type c, (faces_flip_type c).symm⟩
  · rintro ⟨h, hflip⟩
    rw [show c = (c.1, c.2) from rfl, hflip]
    exact faces_type_flip a c.1 h

private theorem faces_same_delta {m : ℕ} (d : Fin m → ℕ)
    {a c : EntropyWord (m + 1) × EntropyWord (m + 1)} (h : facesType c = facesType a) :
    (entropyPrefixIndex d (Fin.init c.1) : ℤ) - entropyPrefixIndex d (Fin.init c.2) =
      (entropyPrefixIndex d (Fin.init a.1) : ℤ) - entropyPrefixIndex d (Fin.init a.2) := by
  simp only [entropyPrefixIndex, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hs : c.1 j.castSucc ≠ c.2 j.castSucc ↔ a.1 j.castSucc ≠ a.2 j.castSucc := by
    rw [← faces_mem_support, ← faces_mem_support, h]
  have ⟨hc, hf⟩ := (faces_type_fiber a c).mp h
  change ((if c.1 j.castSucc then d j else 0 : ℕ) : ℤ) -
      (if c.2 j.castSucc then d j else 0 : ℕ) =
    ((if a.1 j.castSucc then d j else 0 : ℕ) : ℤ) -
      (if a.2 j.castSucc then d j else 0 : ℕ)
  by_cases hj : a.1 j.castSucc ≠ a.2 j.castSucc
  · have hj' := (faces_mem_support a j.castSucc).mpr hj
    have hleft : c.1 j.castSucc = a.1 j.castSucc := by simpa [facesType, hj] using hc _ hj'
    have hright : c.2 j.castSucc = a.2 j.castSucc := by
      rw [hf, ← faces_flip_type a]
      simp only [facesFlip, hleft]
    rw [hleft, hright]
  · have ha : a.1 j.castSucc = a.2 j.castSucc := not_ne_iff.mp hj
    have hc' : c.1 j.castSucc = c.2 j.castSucc := not_ne_iff.mp (fun hne => hj (hs.mp hne))
    simp [ha, hc']

private theorem faces_collision_of_type {m : ℕ} {d : Fin m → ℕ} {Δ : ℕ}
    {a c : EntropyWord (m + 1) × EntropyWord (m + 1)} (ha : a ∈ facesCollisions d Δ)
    (h : facesType c = facesType a) : c ∈ facesCollisions d Δ := by
  obtain ⟨ha₁, ha₂, hΔ⟩ := faces_mem_collisions.mp ha
  have hl : Fin.last m ∈ (facesType a).1 := by simp [faces_mem_support, ha₁, ha₂]
  have ⟨hc, hf⟩ := (faces_type_fiber a c).mp h
  have hc₁ : c.1 (Fin.last m) = false := by simpa [facesType, ha₁, ha₂] using hc _ hl
  have hc₂ : c.2 (Fin.last m) = true := by simp [hf, facesFlip, hl, hc₁]
  have heq := faces_same_delta d h
  exact faces_mem_collisions.mpr ⟨hc₁, hc₂, by omega⟩

private theorem faces_prefix_le_sum {m : ℕ} (d : Fin m → ℕ) (w : EntropyWord m) :
    entropyPrefixIndex d w ≤ ∑ j, d j := by
  apply Finset.sum_le_sum
  intro j _
  cases w j <;> simp

private theorem faces_word_eq {m : ℕ} {u v : EntropyWord (m + 1)}
    (hi : Fin.init u = Fin.init v) (hl : u (Fin.last m) = v (Fin.last m)) : u = v := by
  rw [← Fin.snoc_init_self u, hi, hl, Fin.snoc_init_self]

private theorem faces_index_inj {m : ℕ} {d : Fin m → ℕ} {Δ : ℕ}
    (hd : Function.Injective (entropyPrefixIndex d))
    {a c : EntropyWord (m + 1) × EntropyWord (m + 1)}
    (ha : a ∈ facesCollisions d Δ) (hc : c ∈ facesCollisions d Δ)
    (h : entropyPrefixIndex d (Fin.init a.1) = entropyPrefixIndex d (Fin.init c.1)) : a = c := by
  obtain ⟨ha₁, ha₂, haΔ⟩ := faces_mem_collisions.mp ha
  obtain ⟨hc₁, hc₂, hcΔ⟩ := faces_mem_collisions.mp hc
  exact Prod.ext (faces_word_eq (hd h) (ha₁.trans hc₁.symm))
    (faces_word_eq (hd (by omega)) (ha₂.trans hc₂.symm))

private theorem faces_endpoint_collision {m : ℕ} {d : Fin m → ℕ} {Δ : ℕ}
    {a : EntropyWord (m + 1) × EntropyWord (m + 1)} (ha : a ∈ facesCollisions d Δ)
    {w : EntropyWord (m + 1)} (hw : w ∈ entropyFacePair (facesType a)) :
    ∃ c ∈ facesCollisions d Δ, facesType c = facesType a ∧ (c.1 = w ∨ c.2 = w) := by
  classical
  simp only [entropyFacePair, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  rcases hw with h | h
  · have he := faces_type_flip a w h
    exact ⟨(w, facesFlip (facesType a).1 w), faces_collision_of_type ha he, he, Or.inl rfl⟩
  · let u := facesFlip (facesType a).1 w
    have hu : facesAgree (facesType a) u := by
      intro j hj
      simp [u, facesFlip, hj, h j hj]
    have hv : facesFlip (facesType a).1 u = w := by
      funext j
      by_cases hj : j ∈ (facesType a).1 <;> simp [u, facesFlip, hj]
    have he : facesType (u, w) = facesType a := (faces_type_fiber a _).mpr ⟨hu, hv.symm⟩
    exact ⟨(u, w), faces_collision_of_type ha he, he, Or.inr rfl⟩

private theorem faces_disjoint {m : ℕ} {d : Fin m → ℕ} {Δ : ℕ}
    (hd : Function.Injective (entropyPrefixIndex d))
    {a c : EntropyWord (m + 1) × EntropyWord (m + 1)}
    (ha : a ∈ facesCollisions d Δ) (hc : c ∈ facesCollisions d Δ)
    (hne : facesType a ≠ facesType c) : Disjoint (entropyFacePair (facesType a)) (entropyFacePair (facesType c)) := by
  apply Finset.disjoint_left.mpr
  intro w hwa hwc
  obtain ⟨a', ha', hta, hwa'⟩ := faces_endpoint_collision ha hwa
  obtain ⟨c', hc', htc, hwc'⟩ := faces_endpoint_collision hc hwc
  obtain ⟨ha₁, ha₂, haΔ⟩ := faces_mem_collisions.mp ha'
  obtain ⟨hc₁, hc₂, hcΔ⟩ := faces_mem_collisions.mp hc'
  apply hne
  rw [← hta, ← htc]
  congr 1
  apply faces_index_inj hd ha' hc'
  rcases hwa' with h | h <;> rcases hwc' with h' | h'
  · rw [h, h']
  · rw [h] at ha₁
    rw [h'] at hc₂
    simp_all
  · rw [h] at ha₂
    rw [h'] at hc₁
    simp_all
  · rw [h] at haΔ
    rw [h'] at hcΔ
    rw [haΔ, hcΔ]

private theorem faces_support_card {m : ℕ} {d : Fin m → ℕ} {Δ : ℕ} (hΔ : 0 < Δ)
    {c : EntropyWord (m + 1) × EntropyWord (m + 1)} (hc : c ∈ facesCollisions d Δ) :
    2 ≤ (facesType c).1.card := by
  obtain ⟨hc₁, hc₂, h⟩ := faces_mem_collisions.mp hc
  have hne : Fin.init c.1 ≠ Fin.init c.2 := by
    intro he
    rw [he] at h
    omega
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  exact Finset.one_lt_card.mpr ⟨j.castSucc, (faces_mem_support c _).mpr hj, Fin.last m,
    by simp [faces_mem_support, hc₁, hc₂], (Fin.castSucc_lt_last j).ne⟩

private theorem faces_merge_zero (x : ℝ) : entropyMerge x 0 = 0 := by simp [entropyMerge]

private theorem faces_zero_merge (y : ℝ) : entropyMerge 0 y = 0 := by simp [entropyMerge]

private theorem faces_merge_mul {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    entropyMerge (c * x) (c * y) = c * entropyMerge x y := by
  have hs : ∀ z : ℝ, 0 ≤ z → (c * z) * Real.log (c * z) =
      c * (z * Real.log z) + (c * z) * Real.log c := by
    intro z hz
    rcases eq_or_lt_of_le hc with rfl | hc'
    · simp
    rcases eq_or_lt_of_le hz with rfl | hz'
    · simp
    rw [Real.log_mul hc'.ne' hz'.ne']
    ring
  unfold entropyMerge
  rw [← mul_add, hs (x + y) (add_nonneg hx hy), hs x hx, hs y hy]
  ring

private theorem faces_weight_nonneg {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset (Fin m)) (w : EntropyWord m) : 0 ≤ entropyFaceWeight p S w := by
  apply Finset.prod_nonneg
  intro j _
  split <;> linarith

private theorem faces_weight_split {m : ℕ} (p : ℝ) (S : Finset (Fin m)) (w : EntropyWord m) :
    entropyFaceWeight p Finset.univ w = entropyFaceWeight p (Finset.univ \ S) w *
      entropyFaceWeight p S w := by
  unfold entropyFaceWeight
  exact (Finset.prod_sdiff S.subset_univ).symm

private theorem faces_weight_agree {m : ℕ} (p : ℝ) {F : EntropyFace m} {w : EntropyWord m}
    (h : facesAgree F w) : entropyFaceWeight p F.1 w = entropyFaceWeight p F.1 F.2 := by
  exact Finset.prod_congr rfl fun j hj => by rw [h j hj]

private theorem faces_weight_flip_compl {m : ℕ} (p : ℝ) (S : Finset (Fin m)) (w : EntropyWord m) :
    entropyFaceWeight p (Finset.univ \ S) (facesFlip S w) =
      entropyFaceWeight p (Finset.univ \ S) w := by
  exact Finset.prod_congr rfl fun j hj => by rw [facesFlip, if_neg (Finset.mem_sdiff.mp hj).2]

open Classical in
private theorem faces_fiber_normalize {m : ℕ} (p : ℝ) (F : EntropyFace m) :
    (∑ w ∈ Finset.univ.filter (facesAgree F), entropyFaceWeight p (Finset.univ \ F.1) w) = 1 := by
  classical
  let f (j : Fin m) (b : Bool) : ℝ :=
    if j ∈ F.1 then (if b = F.2 j then 1 else 0) else if b then p else 1 - p
  have hs (j : Fin m) : (∑ b : Bool, f j b) = 1 := by
    by_cases hj : j ∈ F.1
    · cases hb : F.2 j <;> simp [f, hj, hb]
    · simp [f, hj]
  have hprod (w : EntropyWord m) : (∏ j, f j (w j)) =
      if facesAgree F w then entropyFaceWeight p (Finset.univ \ F.1) w else 0 := by
    by_cases hw : facesAgree F w
    · rw [if_pos hw, entropyFaceWeight, Finset.sdiff_eq_filter, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ F.1 <;> simp [f, hj, fun h => hw j h]
    · rw [if_neg hw]
      unfold facesAgree at hw
      push Not at hw
      obtain ⟨j, hj, hne⟩ := hw
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f, hj, hne])
  rw [Finset.sum_filter, ← show (∏ j : Fin m, ∑ b : Bool, f j b) = 1 by
    simp only [hs, Finset.prod_const_one], Fintype.prod_sum]
  exact Finset.sum_congr rfl fun w _ => (hprod w).symm

private theorem faces_merge_fiber {m : ℕ} {d : Fin m → ℕ} {Δ : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) {a : EntropyWord (m + 1) × EntropyWord (m + 1)}
    (ha : a ∈ facesCollisions d Δ) :
    (∑ c ∈ (facesCollisions d Δ).filter (fun c => facesType c = facesType a),
      entropyMerge (entropyFaceWeight p Finset.univ c.1) (entropyFaceWeight p Finset.univ c.2)) =
      entropyMerge (entropyFaceWeight p (facesType a).1 (facesType a).2)
        (entropyFaceWeight p (facesType a).1 (fun j => !(facesType a).2 j)) := by
  classical
  let F := facesType a
  let L := entropyMerge (entropyFaceWeight p F.1 F.2)
    (entropyFaceWeight p F.1 (fun j => !F.2 j))
  trans ∑ w ∈ Finset.univ.filter (facesAgree F), entropyFaceWeight p (Finset.univ \ F.1) w * L
  · refine Finset.sum_bij (fun c _ => c.1) ?_ ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((faces_type_fiber a c).mp (Finset.mem_filter.mp hc).2).1⟩
    · intro c hc c' hc' he
      obtain ⟨_, h⟩ := (faces_type_fiber a c).mp (Finset.mem_filter.mp hc).2
      obtain ⟨_, h'⟩ := (faces_type_fiber a c').mp (Finset.mem_filter.mp hc').2
      exact Prod.ext he (by rw [h, h', he])
    · intro w hw
      have he := faces_type_flip a w (Finset.mem_filter.mp hw).2
      exact ⟨(w, facesFlip F.1 w), Finset.mem_filter.mpr ⟨faces_collision_of_type ha he, he⟩, rfl⟩
    · intro c hc
      obtain ⟨h, hf⟩ := (faces_type_fiber a c).mp (Finset.mem_filter.mp hc).2
      have h₂ : facesAgree (F.1, fun j => !F.2 j) c.2 := by
        intro j hj
        change j ∈ (facesType a).1 at hj
        simp [F, hf, facesFlip, hj, h j hj]
      rw [faces_weight_split p F.1 c.1, faces_weight_split p F.1 c.2,
        faces_weight_agree p h, faces_weight_agree p h₂]
      change entropyMerge (_ * entropyFaceWeight p F.1 F.2) (_ * entropyFaceWeight p F.1 (fun j => !F.2 j)) = _
      rw [show entropyFaceWeight p (Finset.univ \ F.1) c.2 =
        entropyFaceWeight p (Finset.univ \ F.1) c.1 by rw [hf, faces_weight_flip_compl]]
      exact faces_merge_mul (faces_weight_nonneg hp hp' _ _) (faces_weight_nonneg hp hp' _ _)
        (faces_weight_nonneg hp hp' _ _)
  · rw [← Finset.sum_mul, faces_fiber_normalize, one_mul]

private theorem faces_branch_hit {m : ℕ} {d : Fin m → ℕ}
    (hd : Function.Injective (entropyPrefixIndex d)) (p : ℝ) (w : EntropyWord m) :
    entropyBranch d p (entropyPrefixIndex d w) = entropyFaceWeight p Finset.univ w := by
  classical
  unfold entropyBranch
  rw [Finset.sum_eq_single w]
  · simp
  · intro u _ h
    exact if_neg fun he => h (hd he)
  · simp

private theorem faces_branch_miss {m : ℕ} {d : Fin m → ℕ} {i : ℕ}
    (p : ℝ) (h : ¬ ∃ w, entropyPrefixIndex d w = i) : entropyBranch d p i = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  exact if_neg fun he => h ⟨w, he⟩

private theorem faces_weight_last {m : ℕ} (p : ℝ) (w : EntropyWord (m + 1)) :
    entropyFaceWeight p Finset.univ w = entropyFaceWeight p Finset.univ (Fin.init w) *
      (if w (Fin.last m) then p else 1 - p) := by
  unfold entropyFaceWeight
  rw [Fin.prod_univ_castSucc]
  rfl

private theorem faces_bins_sum {m : ℕ} (d : Fin m → ℕ) (Δ : ℕ)
    (hd : Function.Injective (entropyPrefixIndex d)) (p : ℝ) :
    (∑ i ∈ Finset.range ((∑ j, d j) + 1),
      entropyMerge (entropyBranch d p i * (1 - p)) (if Δ ≤ i then entropyBranch d p (i - Δ) * p else 0)) =
      ∑ c ∈ facesCollisions d Δ,
        entropyMerge (entropyFaceWeight p Finset.univ c.1) (entropyFaceWeight p Finset.univ c.2) := by
  classical
  let t := (Finset.range ((∑ j, d j) + 1)).filter fun i =>
    Δ ≤ i ∧ (∃ w, entropyPrefixIndex d w = i) ∧ (∃ w, entropyPrefixIndex d w = i - Δ)
  let g (i : ℕ) := entropyMerge (entropyBranch d p i * (1 - p))
    (if Δ ≤ i then entropyBranch d p (i - Δ) * p else 0)
  change (∑ i ∈ _, g i) = _
  trans ∑ i ∈ t, g i
  · symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    have h : ¬ (Δ ≤ i ∧ (∃ w, entropyPrefixIndex d w = i) ∧
        (∃ w, entropyPrefixIndex d w = i - Δ)) := fun he => hnot (Finset.mem_filter.mpr ⟨hi, he⟩)
    by_cases hΔ : Δ ≤ i
    · dsimp only [g]
      rw [if_pos hΔ]
      by_cases h₁ : ∃ w, entropyPrefixIndex d w = i
      · have h₂ : ¬ ∃ w, entropyPrefixIndex d w = i - Δ := fun h₂ => h ⟨hΔ, h₁, h₂⟩
        rw [faces_branch_miss p h₂, zero_mul, faces_merge_zero]
      · rw [faces_branch_miss p h₁, zero_mul, faces_zero_merge]
    · dsimp only [g]
      rw [if_neg hΔ, faces_merge_zero]
  · symm
    refine Finset.sum_bij (fun c _ => entropyPrefixIndex d (Fin.init c.1)) ?_ ?_ ?_ ?_
    · intro c hc
      have h := (faces_mem_collisions.mp hc).2.2
      have hi := faces_prefix_le_sum d (Fin.init c.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega,
        ⟨Fin.init c.1, rfl⟩, ⟨Fin.init c.2, by omega⟩⟩
    · intro a ha c hc h
      exact faces_index_inj hd ha hc h
    · intro i hi
      obtain ⟨_, hΔ, ⟨u, hu⟩, ⟨v, hv⟩⟩ := Finset.mem_filter.mp hi
      refine ⟨(Fin.snoc u false, Fin.snoc v true), faces_mem_collisions.mpr ?_, ?_⟩
      · simp only [Fin.snoc_last, Fin.init_snoc, true_and]
        omega
      · simpa only [Fin.init_snoc] using hu
    · intro c hc
      obtain ⟨h₁, h₂, h⟩ := faces_mem_collisions.mp hc
      have hΔ : Δ ≤ entropyPrefixIndex d (Fin.init c.1) := by omega
      have hv : entropyPrefixIndex d (Fin.init c.1) - Δ = entropyPrefixIndex d (Fin.init c.2) := by omega
      simp only [g, if_pos hΔ, hv, faces_branch_hit hd, faces_weight_last, h₁, h₂, Bool.false_eq_true,
        if_false, if_true]

private theorem entropy_faces {m : ℕ} (d : Fin m → ℕ) (Δ : ℕ)
    (hd : Function.Injective (entropyPrefixIndex d)) (hΔ : 0 < Δ) :
    ∃ fs : Finset (Finset (Fin (m + 1)) × (Fin (m + 1) → Bool)),
      (∀ F ∈ fs, 2 ≤ F.1.card) ∧
      (∀ F ∈ fs, ∀ G ∈ fs, F ≠ G → Disjoint (entropyFacePair F) (entropyFacePair G)) ∧
      ∀ p : ℝ, 0 < p → p < 1 →
        (∑ i ∈ Finset.range ((∑ j, d j) + 1),
          entropyMerge (entropyBranch d p i * (1 - p))
            (if Δ ≤ i then entropyBranch d p (i - Δ) * p else 0)) =
        ∑ F ∈ fs, entropyMerge (entropyFaceWeight p F.1 F.2)
          (entropyFaceWeight p F.1 (fun j => !F.2 j)) := by
  classical
  refine ⟨(facesCollisions d Δ).image facesType, ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hF
    exact faces_support_card hΔ hc
  · intro F hF G hG hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hG
    exact faces_disjoint hd ha hc hne
  · intro p hp hp'
    rw [faces_bins_sum d Δ hd p, ← Finset.sum_fiberwise_of_maps_to
      (fun c hc => Finset.mem_image_of_mem facesType hc)]
    apply Finset.sum_congr rfl
    intro F hF
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hF
    exact faces_merge_fiber hp.le hp'.le ha

private noncomputable def entropyLogOdds (b : ℝ) : ℝ :=
  Real.log (1 + b) - Real.log (1 - b)

private theorem entropy_logOdds_deriv {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt entropyLogOdds (2 / (1 - b ^ 2)) b := by
  have hp : 0 < 1 + b := by linarith [hb.1]
  have hm : 0 < 1 - b := sub_pos.mpr hb.2
  have h₁ : HasDerivAt (fun x : ℝ => 1 + x) 1 b := (hasDerivAt_id b).const_add 1
  have h₂ : HasDerivAt (fun x : ℝ => 1 - x) (-1) b := (hasDerivAt_id b).const_sub 1
  have he : 1 / (1 + b) - (-1) / (1 - b) = 2 / (1 - b ^ 2) := by
    have hh : 1 - b ^ 2 ≠ 0 := ne_of_gt (by nlinarith [mul_pos hp hm])
    field_simp
    ring
  rw [← he]
  exact (h₁.log hp.ne').sub (h₂.log hm.ne')

private theorem entropy_logOdds_le {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    entropyLogOdds b ≤ 2 * b / (1 - b ^ 2) := by
  let f (x : ℝ) := 2 * x / (1 - x ^ 2) - entropyLogOdds x
  have hcont : ContinuousOn f (Icc 0 b) := by
    intro x hx
    have h₁ : 0 < 1 + x := by linarith [hx.1]
    have h₂ : 0 < 1 - x := by linarith [hx.2, hb.2]
    have h₃ : 0 < 1 - x ^ 2 := by nlinarith [mul_pos h₁ h₂]
    have hden := h₃.ne'
    unfold f entropyLogOdds
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hf {x : ℝ} (hx : x ∈ Ioo 0 b) :
      HasDerivAt f (4 * x ^ 2 / (1 - x ^ 2)^2) x := by
    have hxi : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hb.2⟩
    have hden : 1 - x ^ 2 ≠ 0 := by
      have hh := mul_pos (by linarith [hx.1] : 0 < 1 + x) (by linarith [hxi.2] : 0 < 1 - x)
      exact ne_of_gt (by nlinarith)
    have hg := ((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_id x).pow 2 |>.const_sub 1) hden
    have he : (2 * (1-x^2) - (2*x) * (-(2*x))) / (1-x^2)^2 -
        2 / (1-x^2) = 4*x^2 / (1-x^2)^2 := by
      field_simp; ring
    rw [← he]
    have hd := hg.sub (entropy_logOdds_deriv hxi)
    simp only [Pi.pow_apply, id_eq, show 2 - 1 = 1 by decide, pow_one, Nat.cast_ofNat,
      mul_one] at hd
    exact hd
  have hmono : MonotoneOn f (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont
    · rw [interior_Icc]
      exact fun x hx => (hf hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hf hx).deriv]
      positivity
  have h := hmono ⟨le_rfl, hb.1.le⟩ ⟨hb.1.le, le_rfl⟩ hb.1.le
  simpa [f, entropyLogOdds, sub_nonneg] using h

private theorem entropy_logOdds_ratio_mono :
    MonotoneOn (fun b : ℝ => entropyLogOdds b / b) (Ioo 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro b hb
    have h₁ : 0 < 1 + b := by linarith [hb.1]
    have h₂ : 0 < 1 - b := sub_pos.mpr hb.2
    have hb0 := hb.1.ne'
    unfold entropyLogOdds
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  · rw [isOpen_Ioo.interior_eq]
    intro b hb
    exact ((entropy_logOdds_deriv hb).div (hasDerivAt_id b) hb.1.ne').differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro b hb
    have h := ((entropy_logOdds_deriv hb).div (hasDerivAt_id b) hb.1.ne').deriv
    change deriv (fun b : ℝ => entropyLogOdds b / b) b = _ at h
    rw [h]
    apply div_nonneg _ (sq_nonneg b)
    change 0 ≤ (2 / (1-b^2)) * b - entropyLogOdds b * 1
    rw [mul_one, div_mul_eq_mul_div]
    exact sub_nonneg.mpr (entropy_logOdds_le hb)

private theorem entropy_binary_chord {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    Real.log 2 - Real.binEntropy t ≤ Real.log 2 * (1 - 2 * t) ^ 2 := by
  let g (x : ℝ) := Real.log 2 - Real.binEntropy ((1 - Real.sqrt x) / 2)
  have hg : Continuous g := continuous_const.sub (Real.binEntropy_continuous.comp (by fun_prop))
  have hder {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt g (entropyLogOdds (Real.sqrt x) / (4 * Real.sqrt x)) x := by
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
    have hs' : Real.sqrt x < 1 := (Real.sqrt_lt' (by norm_num)).2 (by simpa using hx.2)
    have harg : 0 < (1 - Real.sqrt x) / 2 := by linarith
    have harg' : (1 - Real.sqrt x) / 2 < 1 := by linarith
    have hinner := ((Real.hasDerivAt_sqrt hx.1.ne').const_sub 1).div_const 2
    have houter := (Real.differentiableAt_binEntropy harg.ne' harg'.ne).hasDerivAt
    have h := (houter.comp x hinner).const_sub (Real.log 2)
    have he : -(deriv Real.binEntropy ((1 - Real.sqrt x) / 2) * (-(1 / (2 * Real.sqrt x)) / 2)) =
        entropyLogOdds (Real.sqrt x) / (4 * Real.sqrt x) := by
      rw [Real.deriv_binEntropy,
        show 1 - (1 - Real.sqrt x) / 2 = (1 + Real.sqrt x) / 2 by ring,
        Real.log_div (by positivity : (1 + Real.sqrt x) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_div (sub_pos.mpr hs').ne' (by norm_num : (2 : ℝ) ≠ 0)]
      unfold entropyLogOdds
      ring
    simpa only [g, Function.comp_apply, he] using h
  have hc : ConvexOn ℝ (Icc 0 1) g := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hg.continuousOn
    · rw [interior_Icc]
      exact fun x hx => (hder hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx y hy hxy
      rw [(hder hx).deriv, (hder hy).deriv]
      have sm : MonotoneOn (fun x : ℝ => Real.sqrt x) (Ioo 0 1) := Real.sqrt_monotone.monotoneOn _
      have hs (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : Real.sqrt z ∈ Ioo (0 : ℝ) 1 :=
        ⟨Real.sqrt_pos.2 hz.1, (Real.sqrt_lt' (by norm_num)).2 (by simpa using hz.2)⟩
      have h := entropy_logOdds_ratio_mono (hs x hx) (hs y hy) (sm hx hy hxy)
      simp only [show ∀ b : ℝ, entropyLogOdds b / (4 * b) = entropyLogOdds b / b / 4 by intro b; ring]
      exact div_le_div_of_nonneg_right h (show (0:ℝ) ≤ 4 by norm_num)
  have h0 : g 0 = 0 := by simp [g, show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
  have h1 : g 1 = Real.log 2 := by simp [g]
  have hb : 0 ≤ 1 - 2 * t := by linarith
  have hb' : 1 - 2 * t ≤ 1 := by linarith
  let x := (1 - 2 * t) ^ 2
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by dsimp [x]; nlinarith [mul_nonneg hb (sub_nonneg.mpr hb')]⟩
  have h := hc.2 (show (0:ℝ) ∈ Icc 0 1 by simp)
    (show (1:ℝ) ∈ Icc 0 1 by simp) (sub_nonneg.mpr hx.2) hx.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, h0, h1] at h
  have harg : (1 - Real.sqrt x) / 2 = t := by dsimp [x]; rw [Real.sqrt_sq hb]; ring
  simpa only [g, harg, mul_comm x] using h

private theorem entropy_binary_inequalities (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    0 ≤ -t * Real.log t - (1-t) * Real.log (1-t) ∧
    0 ≤ -t * Real.log t + (1-t) * Real.log (1-t) ∧
    0 ≤ Real.log 2 - (-t * Real.log t - (1-t) * Real.log (1-t)) ∧
    Real.log 2 - (-t * Real.log t - (1-t) * Real.log (1-t)) ≤ Real.log 2 * (1-2*t)^2 := by
  have ht1 : t < 1 := by linarith
  have heq : Real.binEntropy t = -t * Real.log t - (1-t) * Real.log (1-t) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [Real.negMulLog, neg_mul, sub_eq_add_neg]
    ring
  rw [← heq]
  refine ⟨Real.binEntropy_nonneg ht.le ht1.le, ?_, sub_nonneg.mpr Real.binEntropy_le_log_two,
    entropy_binary_chord ht ht'⟩
  let j (x : ℝ) := -(x * Real.log x) + (1 - x) * Real.log (1 - x)
  have jder {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt j (-(Real.log x + 1) - (Real.log (1-x) + 1)) x := by
    have hh := (Real.hasDerivAt_mul_log hx.1.ne').neg.add
      ((Real.hasDerivAt_mul_log (sub_pos.mpr hx.2).ne').comp x ((hasDerivAt_id x).const_sub 1))
    have he : (-(Real.log x + 1) + (Real.log (1-x) + 1) * -1) =
        -(Real.log x + 1) - (Real.log (1-x) + 1) := by ring
    rw [← he]
    exact hh
  have jder₂ {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (deriv j) (-(x⁻¹) + (1-x)⁻¹) x := by
    have he : deriv j =ᶠ[nhds x] (fun y => -(Real.log y + 1) - (Real.log (1-y) + 1)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (jder hy).deriv
    have hd : HasDerivAt (fun y : ℝ => -(Real.log y + 1) - (Real.log (1-y) + 1))
        (-(x⁻¹) + (1-x)⁻¹) x := by
      have hh := ((Real.hasDerivAt_log hx.1.ne').add_const 1).neg.sub
        (((Real.hasDerivAt_log (sub_pos.mpr hx.2).ne').comp x ((hasDerivAt_id x).const_sub 1)).add_const 1)
      have he : -(x⁻¹) - ((1-x)⁻¹ * -1) = -(x⁻¹) + (1-x)⁻¹ := by ring
      rw [← he]
      exact hh
    exact hd.congr_of_eventuallyEq he
  have hj : ConcaveOn ℝ (Icc (0 : ℝ) (1/2)) j := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 (1/2))
    · exact (Real.continuous_mul_log.neg.add (Real.continuous_mul_log.comp (by fun_prop))).continuousOn
    · rw [interior_Icc]
      exact fun x hx => (jder ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => (jder₂ ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      change deriv (deriv j) x ≤ 0
      rw [(jder₂ ⟨hx.1, by linarith [hx.2]⟩).deriv]
      have hle := inv_anti₀ hx.1 (show x ≤ 1-x by linarith [hx.2])
      linarith
  have h := hj.min_le_of_mem_Icc (x := 0) (y := 1/2) (z := t) (by norm_num) (by norm_num) ⟨ht.le, ht'⟩
  have h0 : j 0 = 0 := by simp [j]
  have h1 : j (1/2) = 0 := by
    unfold j
    rw [show 1 - (1/2 : ℝ) = 1/2 by ring, neg_add_cancel]
  rw [h0, h1, min_self] at h
  simpa only [j, neg_mul] using h

private theorem entropy_prod_sum {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → Bool → ℝ) :
    ∑ b : ι → Bool, ∏ i, g i (b i) = ∏ i, (g i false + g i true) := by
  have h := Finset.sum_prod_piFinset (Finset.univ : Finset Bool) g
  rw [show Fintype.piFinset (fun _ : ι => (Finset.univ : Finset Bool)) = Finset.univ by
    ext b
    simp] at h
  simpa only [Fintype.sum_bool, add_comm] using h

private theorem entropy_expect_coordinate {ι : Type} [Fintype ι] [DecidableEq ι]
    (g z : ι → Bool → ℝ) (hg : ∀ i, g i false + g i true = 1) (i : ι) :
    ∑ b : ι → Bool, (∏ j, g j (b j)) * z i (b i) =
      g i false * z i false + g i true * z i true := by
  classical
  let h (j : ι) (v : Bool) := g j v * if j = i then z j v else 1
  have he (b : ι → Bool) : (∏ j, h j (b j)) = (∏ j, g j (b j)) * z i (b i) := by
    rw [show (∏ j, h j (b j)) = (∏ j, g j (b j)) * (∏ j, if j = i then z j (b j) else 1) by
      unfold h; rw [prod_mul_distrib]]
    simp
  simp_rw [← he]
  rw [entropy_prod_sum]
  have hh (j : ι) : h j false + h j true =
      if j = i then g j false * z j false + g j true * z j true else 1 := by
    by_cases hij : j = i <;> simp [h, hij, hg]
  simp_rw [hh]
  simp

private theorem entropy_expect_cross {ι : Type} [Fintype ι] [DecidableEq ι]
    (g z : ι → Bool → ℝ) (_hg : ∀ i, g i false + g i true = 1) {i j : ι} (hij : i ≠ j)
    (hz : g i false * z i false + g i true * z i true = 0) :
    ∑ b : ι → Bool, (∏ e, g e (b e)) * (z i (b i) * z j (b j)) = 0 := by
  classical
  let h (e : ι) (v : Bool) := g e v * ((if e = i then z e v else 1) * (if e = j then z e v else 1))
  have he (b : ι → Bool) : (∏ e, h e (b e)) = (∏ e, g e (b e)) * (z i (b i) * z j (b j)) := by
    unfold h
    rw [prod_mul_distrib, prod_mul_distrib]
    simp
  simp_rw [← he]
  rw [entropy_prod_sum]
  exact prod_eq_zero (mem_univ i) (by simpa [h, hij] using hz)

private theorem entropy_expect_square {ι : Type} [Fintype ι] [DecidableEq ι]
    (g z : ι → Bool → ℝ) (hg : ∀ i, g i false + g i true = 1)
    (hz : ∀ i, g i false * z i false + g i true * z i true = 0) (a : ℝ) :
    ∑ b : ι → Bool, (∏ j, g j (b j)) * (a + ∑ i, z i (b i))^2 =
      a^2 + ∑ i, (g i false * z i false ^ 2 + g i true * z i true ^ 2) := by
  classical
  let W (b : ι → Bool) := ∏ i, g i (b i)
  let X (b : ι → Bool) := ∑ i, z i (b i)
  have hmass : ∑ b, W b = 1 := by simp [W, entropy_prod_sum, hg]
  have hfirst : ∑ b, W b * (∑ i, z i (b i)) = 0 := by
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    simp [W, entropy_expect_coordinate, hg, hz]
  have hsecond : ∑ b, W b * (∑ i, z i (b i))^2 =
      ∑ i, (g i false * z i false ^ 2 + g i true * z i true ^ 2) := by
    simp_rw [pow_two, sum_mul, mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [Finset.sum_comm, ← add_sum_erase _ _ (mem_univ i)]
    have hzero : ∑ j ∈ univ.erase i, ∑ b, W b * (z i (b i) * z j (b j)) = 0 := by
      apply sum_eq_zero
      intro j hj
      exact entropy_expect_cross g z hg (ne_of_mem_erase hj).symm (hz i)
    rw [hzero, add_zero]
    simpa only [W, pow_two] using entropy_expect_coordinate g (fun i b => z i b * z i b) hg i
  calc
    _ = (∑ b, W b) * a^2 + 2*a*(∑ b, W b * (∑ i, z i (b i))) +
         ∑ b, W b * (∑ i, z i (b i))^2 := by
      change (∑ b, W b * (a + X b)^2) =
        (∑ b, W b) * a^2 + 2*a*(∑ b, W b * X b) + ∑ b, W b * (X b)^2
      simp only [sum_mul, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro b hb
      ring
    _ = _ := by rw [hmass, hfirst, hsecond]; ring

private def entropyBit (x : Bool) : ℝ := if x then 1 else 0

private noncomputable def entropyVarianceSide {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (b : ι → Bool) : Finset (ι → Bool) := by
  classical
  exact univ.filter (fun x => ∀ i ∈ S, x i = b i)

private theorem entropy_face_moments {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (b : ι → Bool) (p : ℝ) :
    let w := fun x : Bool => if x then p else 1-p
    let Z := ∏ i ∈ S, w (b i)
    let r := ∑ i ∈ S, entropyBit (b i) - (S.card : ℝ)*p
    (∑ x ∈ entropyVarianceSide S b, ∏ i, w (x i)) = Z ∧
    (∑ x ∈ entropyVarianceSide S b, (∏ i, w (x i)) * (∑ i, (entropyBit (x i)-p))^2) =
       Z * (r^2 + (univ \ S).card * p * (1-p)) := by
  classical
  dsimp only
  let w (x : Bool) := if x then p else 1-p
  let Z := ∏ i ∈ S, w (b i)
  let r := ∑ i ∈ S, entropyBit (b i) - (S.card : ℝ)*p
  let g (i : ι) (y : Bool) := if i ∈ S then if y = b i then (1:ℝ) else 0 else w y
  let z (i : ι) (y : Bool) := if i ∈ S then 0 else entropyBit y - p
  have hg (i : ι) : g i false + g i true = 1 := by by_cases hi : i ∈ S <;> cases hb : b i <;> simp [g, hi, hb, w]
  have hz (i : ι) : g i false * z i false + g i true * z i true = 0 := by
    by_cases hi : i ∈ S <;> simp [g, z, hi, w, entropyBit]
    all_goals ring
  have hz₂ (i : ι) : g i false * z i false ^ 2 + g i true * z i true ^ 2 =
      if i ∈ S then 0 else p*(1-p) := by
    by_cases hi : i ∈ S <;> simp [g, z, hi, w, entropyBit]
    all_goals ring
  have hmatch (x : ι → Bool) (hx : ∀ i ∈ S, x i = b i) :
      (∏ i, w (x i)) = Z * (∏ i, g i (x i)) := by
    have hsplit (f : ι → ℝ) : (∏ i ∈ S, f i) * (∏ i ∈ univ \ S, f i) = ∏ i, f i := by
      rw [mul_comm, Finset.prod_sdiff (subset_univ S)]
    rw [← hsplit (fun i => w (x i)), ← hsplit (fun i => g i (x i))]
    have hS : (∏ i ∈ S, w (x i)) = Z := prod_congr rfl fun i hi => congrArg w (hx i hi)
    have hG : (∏ i ∈ S, g i (x i)) = 1 := by apply prod_eq_one; intro i hi; simp [g, hi, hx i hi]
    have hT : (∏ i ∈ univ \ S, g i (x i)) = ∏ i ∈ univ \ S, w (x i) :=
      prod_congr rfl fun i hi => by simp [g, (mem_sdiff.mp hi).2]
    rw [hS, hG, hT, one_mul]
  have hmiss (x : ι → Bool) (hx : ¬ ∀ i ∈ S, x i = b i) : (∏ i, g i (x i)) = 0 := by
    push Not at hx
    obtain ⟨i, hi, hne⟩ := hx
    exact prod_eq_zero (mem_univ i) (by simp [g, hi, hne])
  have hr (x : ι → Bool) (hx : ∀ i ∈ S, x i = b i) :
      (∑ i, (entropyBit (x i) - p)) = r + ∑ i, z i (x i) := by
    have hsplit (f : ι → ℝ) : (∑ i ∈ S, f i) + (∑ i ∈ univ \ S, f i) = ∑ i, f i := by
      rw [add_comm, Finset.sum_sdiff (subset_univ S)]
    rw [← hsplit (fun i => entropyBit (x i)-p), ← hsplit (fun i => z i (x i))]
    have hS : (∑ i ∈ S, (entropyBit (x i)-p)) = r := by
      simp only [r, sum_sub_distrib, sum_const, nsmul_eq_mul]
      congr 1
      exact sum_congr rfl fun i hi => congrArg entropyBit (hx i hi)
    have hZ : (∑ i ∈ S, z i (x i)) = 0 := by apply sum_eq_zero; intro i hi; simp [z, hi]
    have hT : (∑ i ∈ univ \ S, z i (x i)) = ∑ i ∈ univ \ S, (entropyBit (x i)-p) :=
      sum_congr rfl fun i hi => by simp [z, (mem_sdiff.mp hi).2]
    rw [hS, hZ, hT, zero_add]
  change (∑ x ∈ entropyVarianceSide S b, ∏ i, w (x i)) = Z ∧
    (∑ x ∈ entropyVarianceSide S b, (∏ i, w (x i)) * (∑ i, (entropyBit (x i)-p))^2) =
       Z * (r^2 + (univ \ S).card * p * (1-p))
  constructor
  · have hh : (∑ x ∈ entropyVarianceSide S b, ∏ i, w (x i)) = Z * ∑ x : ι → Bool, ∏ i, g i (x i) := by
      rw [entropyVarianceSide, sum_filter, mul_sum]
      apply sum_congr rfl
      intro x hx
      by_cases h : ∀ i ∈ S, x i = b i
      · rw [if_pos h, hmatch x h]
      · simp [h, hmiss x h]
    rw [hh, entropy_prod_sum]
    simp [hg]
  · have hh : (∑ x ∈ entropyVarianceSide S b, (∏ i, w (x i)) * (∑ i, (entropyBit (x i)-p))^2) =
        Z * ∑ x : ι → Bool, (∏ i, g i (x i)) * (r + ∑ i, z i (x i))^2 := by
      rw [entropyVarianceSide, sum_filter, mul_sum]
      apply sum_congr rfl
      intro x hx
      by_cases h : ∀ i ∈ S, x i = b i
      · rw [if_pos h, hmatch x h, hr x h, mul_assoc]
      · simp [h, hmiss x h]
    rw [hh, entropy_expect_square g z hg hz, show (∑ i, (g i false * z i false^2 + g i true * z i true^2)) =
       (univ \ S).card * p * (1-p) by
      simp_rw [hz₂]
      simp_rw [show ∀ i, (if i ∈ S then (0:ℝ) else p*(1-p)) =
        if i ∉ S then p*(1-p) else 0 by intro i; by_cases hi : i ∈ S <;> simp [hi]]
      rw [← sum_filter]
      simp [Finset.sdiff_eq_filter, mul_assoc, nsmul_eq_mul]]

private def entropyPowerWeight (a b : ℕ) (p : ℝ) : ℝ :=
  p ^ a * (1 - p) ^ b

private noncomputable def entropyFace (s r : ℕ) (p : ℝ) : ℝ :=
  let u := entropyPowerWeight r (s - r) p
  let v := entropyPowerWeight (s - r) r p
  (u + v) * Real.log (u + v) - u * Real.log u - v * Real.log v

private theorem entropy_faceWeight_pos (a b : ℕ) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    0 < entropyPowerWeight a b p := by
  unfold entropyPowerWeight
  exact mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hq) _)

private theorem entropy_face_contDiffOn (s r : ℕ) :
    ContDiffOn ℝ 2 (entropyFace s r) (Ioo 0 1) := by
  have hw (a b : ℕ) : ContDiffOn ℝ 2 (entropyPowerWeight a b) (Ioo 0 1) :=
    ((contDiff_id.pow a).mul ((contDiff_const.sub contDiff_id).pow b)).contDiffOn
  have hu := hw r (s - r)
  have hv := hw (s - r) r
  have hu' : ∀ x ∈ Ioo (0 : ℝ) 1, entropyPowerWeight r (s - r) x ≠ 0 :=
    fun _ hx => (entropy_faceWeight_pos _ _ hx.1 hx.2).ne'
  have hv' : ∀ x ∈ Ioo (0 : ℝ) 1, entropyPowerWeight (s - r) r x ≠ 0 :=
    fun _ hx => (entropy_faceWeight_pos _ _ hx.1 hx.2).ne'
  have hsum : ∀ x ∈ Ioo (0 : ℝ) 1,
      entropyPowerWeight r (s - r) x + entropyPowerWeight (s - r) r x ≠ 0 :=
    fun _ hx => (add_pos (entropy_faceWeight_pos _ _ hx.1 hx.2)
      (entropy_faceWeight_pos _ _ hx.1 hx.2)).ne'
  exact (((hu.add hv).mul ((hu.add hv).log hsum)).sub (hu.mul (hu.log hu'))).sub
    (hv.mul (hv.log hv'))

private theorem entropy_faceWeight_deriv (a b : ℕ) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    HasDerivAt (entropyPowerWeight a b)
      (entropyPowerWeight a b p * ((a : ℝ) - ((a : ℝ) + b) * p) / (p * (1 - p))) p := by
  have hm (n : ℕ) (x : ℝ) : (n : ℝ) * x ^ (n - 1) * x = (n : ℝ) * x ^ n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  have h1 := (hasDerivAt_id p).pow a
  have h2 := ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).pow b
  convert h1.mul h2 using 1 <;> try rfl
  simp only [entropyPowerWeight, id_eq, zero_sub, mul_neg_one, Pi.pow_apply, Pi.sub_apply]
  apply (div_eq_iff (mul_pos hp (sub_pos.mpr hq)).ne').mpr
  calc
    p ^ a * (1 - p) ^ b * ((a : ℝ) - ((a : ℝ) + b) * p) =
        ((a : ℝ) * p ^ a) * ((1 - p) ^ b * (1 - p)) -
          ((b : ℝ) * (1 - p) ^ b) * (p ^ a * p) := by ring
    _ = _ := by rw [← hm a p, ← hm b (1 - p)]; ring

private theorem entropy_faceWeight_deriv₂ (a b : ℕ) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    HasDerivAt (deriv (entropyPowerWeight a b))
      (entropyPowerWeight a b p * (((a : ℝ) - ((a : ℝ) + b) * p) ^ 2 -
        (1 - 2 * p) * ((a : ℝ) - ((a : ℝ) + b) * p) - ((a : ℝ) + b) * (p * (1 - p))) /
          (p * (1 - p)) ^ 2) p := by
  have hw := entropy_faceWeight_deriv a b hp hq
  have hA : HasDerivAt (fun x : ℝ => (a : ℝ) - ((a : ℝ) + b) * x) (-((a : ℝ) + b)) p := by
    convert (hasDerivAt_const p (a : ℝ)).sub ((hasDerivAt_id p).const_mul ((a : ℝ) + b)) using 1
    <;> first | rfl | simp
  have hw' : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * p) p := by
    convert (hasDerivAt_id p).mul ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)) using 1
    <;> try rfl
    simp only [id_eq, Pi.sub_apply, zero_sub, one_mul]
    ring
  have hden : p * (1 - p) ≠ 0 := (mul_pos hp (sub_pos.mpr hq)).ne'
  have he : deriv (entropyPowerWeight a b) =ᶠ[𝓝 p]
      fun x => entropyPowerWeight a b x * ((a : ℝ) - ((a : ℝ) + b) * x) / (x * (1 - x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show p ∈ Ioo (0 : ℝ) 1 from ⟨hp, hq⟩)] with x hx
    exact (entropy_faceWeight_deriv a b hx.1 hx.2).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert (hw.mul hA).div hw' hden using 1 <;> try rfl
  simp only [Pi.mul_apply]
  field_simp [hden, hp.ne', (sub_pos.mpr hq).ne']
  ring

private theorem entropy_face_merge_deriv {u v : ℝ → ℝ} {u' v' p : ℝ}
    (hu : HasDerivAt u u' p) (hv : HasDerivAt v v' p) (hu0 : 0 < u p) (hv0 : 0 < v p) :
    HasDerivAt (fun x => (u x + v x) * Real.log (u x + v x) -
      u x * Real.log (u x) - v x * Real.log (v x))
      (u' * (Real.log (u p + v p) - Real.log (u p)) +
        v' * (Real.log (u p + v p) - Real.log (v p))) p := by
  have hP := hu.add hv
  convert ((hP.mul (hP.log (add_pos hu0 hv0).ne')).sub (hu.mul (hu.log hu0.ne'))).sub
    (hv.mul (hv.log hv0.ne')) using 1 <;> try rfl
  simp only [Pi.add_apply]
  field_simp [hu0.ne', hv0.ne', (add_pos hu0 hv0).ne']
  ring

private noncomputable def entropyFaceScaled (h k A B u v : ℝ) : ℝ :=
  u * (A ^ 2 - h * A - k) * (Real.log (u + v) - Real.log u) +
    v * (B ^ 2 - h * B - k) * (Real.log (u + v) - Real.log v) -
    u * v / (u + v) * (A - B) ^ 2

private theorem entropy_face_scaled_eq (a b : ℕ) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    let u := entropyPowerWeight a b
    let v := entropyPowerWeight b a
    let w := p * (1 - p)
    let n := (a : ℝ) + b
    w ^ 2 * deriv (deriv (fun x => (u x + v x) * Real.log (u x + v x) -
      u x * Real.log (u x) - v x * Real.log (v x))) p =
      entropyFaceScaled (1 - 2 * p) (n * w) (a - n * p) (b - n * p) (u p) (v p) := by
  dsimp only
  let u := entropyPowerWeight a b
  let v := entropyPowerWeight b a
  let w := p * (1 - p)
  let n := (a : ℝ) + b
  let A := (a : ℝ) - n * p
  let B := (b : ℝ) - n * p
  let h := 1 - 2 * p
  let k := n * w
  let P := u p + v p
  have hw : w ≠ 0 := (mul_pos hp (sub_pos.mpr hq)).ne'
  have hu0 : 0 < u p := entropy_faceWeight_pos _ _ hp hq
  have hv0 : 0 < v p := entropy_faceWeight_pos _ _ hp hq
  have hP : P ≠ 0 := (add_pos hu0 hv0).ne'
  have hu : HasDerivAt u (u p * A / w) p := entropy_faceWeight_deriv a b hp hq
  have hv : HasDerivAt v (v p * B / w) p := by
    simpa only [u, v, w, B, n, add_comm (b : ℝ) (a : ℝ)] using
      entropy_faceWeight_deriv b a hp hq
  have huu : HasDerivAt (deriv u) (u p * (A ^ 2 - h * A - k) / w ^ 2) p :=
    entropy_faceWeight_deriv₂ a b hp hq
  have hvv : HasDerivAt (deriv v) (v p * (B ^ 2 - h * B - k) / w ^ 2) p := by
    simpa only [v, w, B, n, h, k, add_comm (b : ℝ) (a : ℝ)] using
      entropy_faceWeight_deriv₂ b a hp hq
  have hlog := (hu.add hv).log hP
  have hlogu := hlog.sub (hu.log hu0.ne')
  have hlogv := hlog.sub (hv.log hv0.ne')
  have he : deriv (fun x => (u x + v x) * Real.log (u x + v x) -
      u x * Real.log (u x) - v x * Real.log (v x)) =ᶠ[𝓝 p]
      fun x => deriv u x * (Real.log (u x + v x) - Real.log (u x)) +
        deriv v x * (Real.log (u x + v x) - Real.log (v x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show p ∈ Ioo (0 : ℝ) 1 from ⟨hp, hq⟩)] with x hx
    have hxU := entropy_faceWeight_deriv a b hx.1 hx.2
    have hxV := entropy_faceWeight_deriv b a hx.1 hx.2
    rw [hxU.deriv, hxV.deriv]
    exact (entropy_face_merge_deriv hxU hxV (entropy_faceWeight_pos _ _ hx.1 hx.2)
      (entropy_faceWeight_pos _ _ hx.1 hx.2)).deriv
  have hm := ((huu.mul hlogu).add (hvv.mul hlogv)).congr_of_eventuallyEq he
  change w ^ 2 * deriv (deriv (fun x => (u x + v x) * Real.log (u x + v x) -
    u x * Real.log (u x) - v x * Real.log (v x))) p =
      entropyFaceScaled h k A B (u p) (v p)
  rw [hm.deriv, hu.deriv, hv.deriv]
  unfold entropyFaceScaled
  change w ^ 2 * _ = u p * (A ^ 2 - h * A - k) * (Real.log P - Real.log (u p)) +
    v p * (B ^ 2 - h * B - k) * (Real.log P - Real.log (v p)) - u p * v p / P * (A - B) ^ 2
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [show u p + v p = P by rfl]
  field_simp [hw, hu0.ne', hv0.ne', hP]
  dsimp only [P]
  ring

private def entropyFaceBinaryBounds : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
    0 ≤ -t * Real.log t - (1 - t) * Real.log (1 - t) ∧
    0 ≤ -t * Real.log t + (1 - t) * Real.log (1 - t) ∧
    0 ≤ Real.log 2 - (-t * Real.log t - (1 - t) * Real.log (1 - t)) ∧
    Real.log 2 - (-t * Real.log t - (1 - t) * Real.log (1 - t)) ≤ Real.log 2 * (1 - 2 * t) ^ 2

private theorem entropy_face_scaled_bound_ordered (hbin : entropyFaceBinaryBounds)
    {h k c d u v : ℝ} (hh : 0 ≤ h) (hc : h ≤ c) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hu : 0 < u) (huv : u ≤ v) :
    -(1 - Real.log 2) * (u * (c + d) ^ 2 + v * (c - d) ^ 2) - Real.log 2 * k * (u + v) ≤
      entropyFaceScaled h k (c + d) (c - d) u v := by
  have hv : 0 < v := hu.trans_le huv
  let P := u + v
  let t := u / P
  let b := 1 - 2 * t
  let l := Real.log 2
  let H := -t * Real.log t - (1 - t) * Real.log (1 - t)
  let J := -t * Real.log t + (1 - t) * Real.log (1 - t)
  have hP : 0 < P := add_pos hu hv
  have ht : 0 < t := div_pos hu hP
  have ht' : t ≤ 1 / 2 := (div_le_iff₀ hP).2 (by dsimp [P]; linarith)
  obtain ⟨hH, hJ, hD, hDb⟩ := hbin t ht ht'
  change 0 ≤ H at hH
  change 0 ≤ J at hJ
  change 0 ≤ l - H at hD
  change l - H ≤ l * b ^ 2 at hDb
  have hL : 0 ≤ 1 - l := by
    dsimp [l]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1)]
  have htv : 1 - t = v / P := by
    change 1 - u / P = v / P
    field_simp [hP.ne']
    dsimp only [P]
    ring
  have hU : u = P * t := by
    change u = P * (u / P)
    field_simp [hP.ne']
  have hV : v = P * (1 - t) := by rw [htv]; field_simp [hP.ne']
  have hUV : u * v / P = P * t * (1 - t) := by
    apply (div_eq_iff hP.ne').2
    rw [hU, hV]
    ring
  have hlogu : Real.log P - Real.log u = -Real.log t := by
    change _ = -Real.log (u / P)
    rw [Real.log_div hu.ne' hP.ne']
    ring
  have hlogv : Real.log P - Real.log v = -Real.log (1 - t) := by
    rw [htv, Real.log_div hv.ne' hP.ne']
    ring
  have hscaled : entropyFaceScaled h k (c + d) (c - d) u v =
      P * (H * (c ^ 2 + d ^ 2 - h * c - k) + J * (2 * c * d - h * d) - (1 - b ^ 2) * d ^ 2) := by
    unfold entropyFaceScaled
    rw [show u + v = P by rfl, hlogu, hlogv, hUV, hU, hV]
    dsimp only [H, J, b]
    ring
  have hscores : u * (c + d) ^ 2 + v * (c - d) ^ 2 = P * (c ^ 2 + d ^ 2 - 2 * b * c * d) := by
    rw [hU, hV]
    dsimp only [b]
    ring
  -- Keeping the term with `c - h` makes the nonnegative decomposition exact.
  have hpoly : H * (c ^ 2 + d ^ 2 - h * c - k) + J * (2 * c * d - h * d) - (1 - b ^ 2) * d ^ 2 +
      (1 - l) * (c ^ 2 + d ^ 2 - 2 * b * c * d) + l * k =
      (1 - l) * (c - b * d) ^ 2 + J * c * d + d ^ 2 * (l * b ^ 2 - (l - H)) +
        k * (l - H) + (c - h) * (H * c + J * d) := by ring
  have haux : 0 ≤ (1 - l) * (c - b * d) ^ 2 + J * c * d + d ^ 2 * (l * b ^ 2 - (l - H)) +
      k * (l - H) + (c - h) * (H * c + J * d) := by
    have hc0 := hh.trans hc
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg hL (sq_nonneg _)) (mul_nonneg (mul_nonneg hJ hc0) hd))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hDb))) (mul_nonneg hk hD))
      (mul_nonneg (sub_nonneg.mpr hc) (add_nonneg (mul_nonneg hH hc0) (mul_nonneg hJ hd)))
  rw [← hpoly] at haux
  rw [hscaled, hscores, show u + v = P by rfl]
  change -(1 - l) * (P * (c ^ 2 + d ^ 2 - 2 * b * c * d)) - l * k * P ≤ _
  calc
    -(1 - l) * (P * (c ^ 2 + d ^ 2 - 2 * b * c * d)) - l * k * P =
        P * (-(1 - l) * (c ^ 2 + d ^ 2 - 2 * b * c * d) - l * k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [haux]) hP.le

private def entropyFaceBound (h k A B u v : ℝ) : Prop :=
  -(1 - Real.log 2) * (u * A ^ 2 + v * B ^ 2) - Real.log 2 * k * (u + v) ≤
    entropyFaceScaled h k A B u v

private theorem entropy_face_bound_swap (h k A B u v : ℝ) :
    entropyFaceBound h k A B u v ↔ entropyFaceBound h k B A v u := by
  have he : entropyFaceScaled h k B A v u = entropyFaceScaled h k A B u v := by
    unfold entropyFaceScaled
    rw [add_comm v u]
    ring
  unfold entropyFaceBound
  rw [he, add_comm v u, add_comm (v * B ^ 2) (u * A ^ 2)]

private theorem entropy_face_bound_neg (h k A B u v : ℝ) :
    entropyFaceBound h k A B u v ↔ entropyFaceBound (-h) k (-A) (-B) u v := by
  have he : entropyFaceScaled (-h) k (-A) (-B) u v = entropyFaceScaled h k A B u v := by
    unfold entropyFaceScaled
    ring
  simp only [entropyFaceBound, he, neg_sq]

private def entropyPowerWeightBound (a b : ℕ) (p : ℝ) : Prop :=
  let n := (a : ℝ) + b
  entropyFaceBound (1 - 2 * p) (n * (p * (1 - p))) (a - n * p) (b - n * p)
    (entropyPowerWeight a b p) (entropyPowerWeight b a p)

private theorem entropy_face_weight_bound_sorted (hbin : entropyFaceBinaryBounds)
    (a b : ℕ) (hs : 2 ≤ a + b) (hab : b ≤ a) {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (hp' : p ≤ 1 / 2) : entropyPowerWeightBound a b p := by
  let n := (a : ℝ) + b
  let h := 1 - 2 * p
  let c := n * h / 2
  let d := ((a : ℝ) - b) / 2
  let k := n * (p * (1 - p))
  have hn : 2 ≤ n := by dsimp [n]; exact_mod_cast hs
  have hh : 0 ≤ h := by dsimp [h]; linarith
  have hc : h ≤ c := by
    dsimp only [c]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) hh]
  have hk : 0 ≤ k := mul_nonneg (by linarith only [hn]) (mul_pos hp (sub_pos.mpr hq)).le
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)) (by norm_num)
  have hu := entropy_faceWeight_pos a b hp hq
  have huv : entropyPowerWeight a b p ≤ entropyPowerWeight b a p := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hab
    simp only [entropyPowerWeight, pow_add]
    calc
      p ^ b * p ^ e * (1 - p) ^ b = (p ^ b * (1 - p) ^ b) * p ^ e := by ring
      _ ≤ (p ^ b * (1 - p) ^ b) * (1 - p) ^ e := by
        apply mul_le_mul_of_nonneg_left _ (mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hq) _)).le
        exact pow_le_pow_left₀ hp.le (by linarith only [hp']) _
      _ = _ := by ring
  have hA : (a : ℝ) - n * p = c + d := by dsimp [c, d, h, n]; ring
  have hB : (b : ℝ) - n * p = c - d := by dsimp [c, d, h, n]; ring
  change entropyFaceBound h k ((a : ℝ) - n * p) ((b : ℝ) - n * p) _ _
  rw [hA, hB]
  exact entropy_face_scaled_bound_ordered hbin hh hc hk hd hu huv

private theorem entropy_face_weight_bound_half (hbin : entropyFaceBinaryBounds)
    (a b : ℕ) (hs : 2 ≤ a + b) {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (hp' : p ≤ 1 / 2) : entropyPowerWeightBound a b p := by
  by_cases hab : b ≤ a
  · exact entropy_face_weight_bound_sorted hbin a b hs hab hp hq hp'
  · have h := entropy_face_weight_bound_sorted hbin b a (by omega) (by omega) hp hq hp'
    unfold entropyPowerWeightBound at h ⊢
    simp only [add_comm (b : ℝ) (a : ℝ)] at h
    exact (entropy_face_bound_swap _ _ _ _ _ _).2 h

private theorem entropy_face_weight_bound (hbin : entropyFaceBinaryBounds)
    (a b : ℕ) (hs : 2 ≤ a + b) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    entropyPowerWeightBound a b p := by
  by_cases hp' : p ≤ 1 / 2
  · exact entropy_face_weight_bound_half hbin a b hs hp hq hp'
  · have ht := entropy_face_weight_bound_half hbin a b hs (p := 1 - p) (by linarith only [hq])
      (by linarith only [hp]) (by linarith only [hp'])
    let n := (a : ℝ) + b
    let h := 1 - 2 * p
    let k := n * (p * (1 - p))
    let A := (a : ℝ) - n * p
    let B := (b : ℝ) - n * p
    let u := entropyPowerWeight a b p
    let v := entropyPowerWeight b a p
    have hh : 1 - 2 * (1 - p) = -h := by dsimp [h]; ring
    have hk : n * ((1 - p) * (1 - (1 - p))) = k := by dsimp [k]; ring
    have hA : (a : ℝ) - n * (1 - p) = -B := by dsimp [n, B]; ring
    have hB : (b : ℝ) - n * (1 - p) = -A := by dsimp [n, A]; ring
    have hu : entropyPowerWeight a b (1 - p) = v := by
      simp only [entropyPowerWeight, v, sub_sub_cancel, mul_comm]
    have hv : entropyPowerWeight b a (1 - p) = u := by
      simp only [entropyPowerWeight, u, sub_sub_cancel, mul_comm]
    change entropyFaceBound (1 - 2 * (1 - p)) (n * ((1 - p) * (1 - (1 - p))))
      ((a : ℝ) - n * (1 - p)) ((b : ℝ) - n * (1 - p)) _ _ at ht
    rw [hh, hk, hA, hB, hu, hv] at ht
    exact (entropy_face_bound_neg h k A B u v).2 ((entropy_face_bound_swap _ _ _ _ _ _).2 ht)

private theorem entropy_face_curvature (hbin : entropyFaceBinaryBounds)
    {s r : ℕ} (hs : 2 ≤ s) (hr : r ≤ s) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    let u := entropyPowerWeight r (s - r) p
    let v := entropyPowerWeight (s - r) r p
    (-(1 - Real.log 2) * (u * ((r : ℝ) - s * p) ^ 2 + v * (((s - r : ℕ) : ℝ) - s * p) ^ 2) -
      Real.log 2 * (s : ℝ) * (p * (1 - p)) * (u + v) ≤ (p * (1 - p)) ^ 2 *
        deriv (deriv (entropyFace s r)) p) := by
  have hn : r + (s - r) = s := by omega
  have hn' : (r : ℝ) + ((s - r : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast hn
  have hscaled := entropy_face_scaled_eq r (s - r) hp hq
  dsimp only at hscaled
  rw [hn'] at hscaled
  have hbound := entropy_face_weight_bound hbin r (s - r) (by omega) hp hq
  unfold entropyPowerWeightBound entropyFaceBound at hbound
  dsimp only at hbound
  rw [hn'] at hbound
  rw [← hscaled] at hbound
  delta entropyFace
  simpa only [mul_assoc] using hbound

private theorem entropy_offset_total (a : ℕ → ℕ) (ha : Monotone a) (h0 : a 0 = 2) (n : ℕ) :
    (∑ j : Fin (n + 1), entropyOffset a j) + 1 = a n := by
  induction n with
  | zero => simp [entropyOffset, h0]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, entropyOffset_last]
    simp_rw [entropyOffset_castSucc]
    have h : a n ≤ a (n+1) := ha (Nat.le_succ n)
    change (∑ j : Fin (n+1), entropyOffset a j) + (a (n+1) - a n) + 1 = a (n+1)
    omega

private theorem entropy_offset_super (a : ℕ → ℕ) (ha : Monotone a) (h0 : a 0 = 2)
    {k : ℕ} (hd : ∀ j < k, a j ≤ a (j+1) - a j) (i : Fin (k+1)) :
    (∑ j ∈ Finset.univ.filter (· < i), entropyOffset a j) < entropyOffset a i := by
  classical
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [entropyOffset]
  · let cast : Fin (i.val+1) → Fin (k+1) := Fin.castLE (by omega)
    have he : (Finset.univ : Finset (Fin (k+1))).filter (· < i.succ) =
        (Finset.univ : Finset (Fin (i.val+1))).image cast := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def, Fin.val_succ]
      constructor
      · intro hj
        exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
      · rintro ⟨j', rfl⟩
        exact j'.isLt
    rw [he]
    rw [Finset.sum_image (g := cast) (f := fun j : Fin (k+1) => entropyOffset a j)
      (fun _ _ _ _ h => Fin.ext (congrArg (fun j : Fin (k+1) => j.val) h))]
    have hoff (j : Fin (i.val+1)) : entropyOffset a (cast j) =
        entropyOffset a j := by
      refine Fin.cases ?_ (fun j => ?_) j
      · rfl
      · rfl
    simp_rw [hoff]
    change (∑ j : Fin (i.val+1), entropyOffset a j) < a (i.val+1) - a i.val
    have ht := entropy_offset_total a ha h0 i.val
    exact (Nat.lt_of_succ_le ht.le).trans_le (hd i.val i.isLt)

private def entropyWordSubsets (m : ℕ) : (Fin m → Bool) ≃ Finset (Fin m) where
  toFun w := Finset.univ.filter fun j => w j
  invFun s := fun j => decide (j ∈ s)
  left_inv w := by funext j; cases h : w j <;> simp [h]
  right_inv s := by ext j; simp

private theorem entropy_branch_mass (a : ℕ → ℕ) (ha : Monotone a) (h0 : a 0 = 2)
    (n i : ℕ) (p : ℝ) : entropyBranch (fun j : Fin (n+1) => entropyOffset a j) (1-p) i = mass a p n i := by
  classical
  rw [entropy_mass_paths a ha h0 p n i]
  unfold entropyBranch
  refine Fintype.sum_equiv (entropyWordSubsets (n+1)) _ _ (fun w => ?_)
  have hi : entropyPrefixIndex (fun j : Fin (n+1) => entropyOffset a j) w =
      entropyIndex a (entropyWordSubsets (n+1) w) := by
    simp [entropyPrefixIndex, entropyWordSubsets, entropyIndex, Finset.sum_filter]
  rw [hi]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  cases hw : w j <;> simp [entropyWordSubsets, hw]

private theorem entropy_merge_comm (x y : ℝ) : entropyMerge x y = entropyMerge y x := by
  unfold entropyMerge
  rw [add_comm x y]
  ring

private theorem entropy_weight_complement {m : ℕ} (p : ℝ) (S : Finset (Fin m)) (b : Fin m → Bool) :
    entropyFaceWeight (1-p) S b = entropyFaceWeight p S (fun j => !b j) := by
  unfold entropyFaceWeight
  exact Finset.prod_congr rfl fun j _ => by cases hj : b j <;> simp [hj]

private def entropyHeads {m : ℕ} (F : EntropyFace m) : ℕ := (F.1.filter fun j => F.2 j).card

private theorem entropy_heads_le {m : ℕ} (F : EntropyFace m) : entropyHeads F ≤ F.1.card :=
  Finset.card_filter_le _ _

private theorem entropy_face_weight_powers {m : ℕ} (S : Finset (Fin m)) (b : Fin m → Bool) (p : ℝ) :
    entropyFaceWeight p S b =
      entropyPowerWeight (entropyHeads (S,b)) (S.card - entropyHeads (S,b)) p := by
  classical
  have hc : (S.filter (fun j => ¬ b j)).card = S.card - entropyHeads (S,b) := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun j => b j)
    unfold entropyHeads
    dsimp only
    omega
  unfold entropyFaceWeight entropyPowerWeight
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => b j)]
  rw [show (∏ j ∈ S.filter (fun j => b j), if b j then p else 1 - p) = p ^ entropyHeads (S,b) by
    change (∏ j ∈ S.filter (fun j => b j), if b j then p else 1 - p) =
      p ^ (S.filter (fun j => b j)).card
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => if_pos (Finset.mem_filter.mp hj).2]
  congr 1
  rw [← hc, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_filter.mp hj).2

private theorem entropy_heads_flip {m : ℕ} (F : EntropyFace m) :
    entropyHeads (F.1, fun j => !F.2 j) = F.1.card - entropyHeads F := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := F.1) (fun j => F.2 j)
  have he : (F.1.filter (fun j => !F.2 j)) = F.1.filter (fun j => ¬ F.2 j) := by
    ext j
    cases hh : F.2 j <;> simp [hh]
  unfold entropyHeads
  dsimp only
  rw [he]
  omega

private theorem entropy_merge_face {m : ℕ} (F : EntropyFace m) (p : ℝ) :
    entropyMerge (entropyFaceWeight p F.1 F.2) (entropyFaceWeight p F.1 (fun j => !F.2 j)) =
      entropyFace F.1.card (entropyHeads F) p := by
  rw [entropy_face_weight_powers, entropy_face_weight_powers, entropy_heads_flip,
    Nat.sub_sub_self (entropy_heads_le F)]
  rfl

private noncomputable def entropyLayer (a : ℕ → ℕ) (k : ℕ) (p : ℝ) : ℝ :=
  let d := a (k+1) - a k
  ∑ i ∈ Finset.range (a k), if d ≤ i then entropyMerge (p * mass a p k i)
    ((1-p) * mass a p k (i-d)) else 0

private theorem entropy_layer_faces (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 2)
    {k : ℕ} (hd : ∀ j < k, a j ≤ a (j+1) - a j) :
    ∃ fs : Finset (EntropyFace (k+2)),
      (∀ F ∈ fs, 2 ≤ F.1.card) ∧
      (∀ F ∈ fs, ∀ G ∈ fs, F ≠ G → Disjoint (entropyFacePair F) (entropyFacePair G)) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, entropyLayer a k p = ∑ F ∈ fs, entropyFace F.1.card (entropyHeads F) p := by
  let d (j : Fin (k+1)) := entropyOffset a j
  let Δ := a (k+1) - a k
  have hΔ : 0 < Δ := Nat.sub_pos_of_lt (ha (Nat.lt_succ_self k))
  obtain ⟨fs, hs, hdis, h⟩ := entropy_faces d Δ
    (entropyPrefixIndex_injective d (entropy_offset_super a ha.monotone h0 hd)) hΔ
  refine ⟨fs, hs, hdis, fun p hp => ?_⟩
  have hE := h (1-p) (sub_pos.mpr hp.2) (by linarith [hp.1])
  have ht : (∑ j, d j) + 1 = a k := entropy_offset_total a ha.monotone h0 k
  rw [ht] at hE
  simp_rw [show ∀ i, entropyBranch d (1-p) i = mass a p k i from
    fun i => entropy_branch_mass a ha.monotone h0 k i p, sub_sub_cancel] at hE
  calc
    entropyLayer a k p = _ := Finset.sum_congr rfl (fun i _ => by
      change (if Δ ≤ i then _ else _) = entropyMerge (_ * p) (if Δ ≤ i then _ else _)
      by_cases hi : Δ ≤ i
      · simp only [if_pos hi, mul_comm p, mul_comm (1-p), Δ]
      · simp [hi, entropyMerge])
    _ = _ := hE
    _ = _ := Finset.sum_congr rfl fun F _ => by
      rw [entropy_weight_complement, entropy_weight_complement]
      simp only [Bool.not_not]
      rw [entropy_merge_comm, entropy_merge_face]

private theorem entropy_bits_count {m : ℕ} (F : EntropyFace m) :
    (∑ j ∈ F.1, entropyBit (F.2 j)) = (entropyHeads F : ℝ) := by
  unfold entropyHeads entropyBit
  rw [← Finset.sum_filter]
  simp

private theorem entropy_faces_bound {m : ℕ} (fs : Finset (EntropyFace m))
    (hs : ∀ F ∈ fs, 2 ≤ F.1.card)
    (hdis : ∀ F ∈ fs, ∀ G ∈ fs, F ≠ G → Disjoint (entropyFacePair F) (entropyFacePair G))
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    -(m : ℝ)/(p*(1-p)) ≤ deriv (deriv (fun x => ∑ F ∈ fs, entropyFace F.1.card (entropyHeads F) x)) p := by
  classical
  let w := p*(1-p)
  let l := Real.log 2
  let C (F : EntropyFace m) := entropyFace F.1.card (entropyHeads F)
  let T (b : EntropyWord m) := entropyFaceWeight p Finset.univ b
  let V (b : EntropyWord m) := T b * (∑ j, (entropyBit (b j) - p))^2
  let Q (b : EntropyWord m) := (1-l)*V b + l*(m:ℝ)*w*T b
  have hw : 0 < w := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hl : 0 ≤ l := Real.log_nonneg (by norm_num)
  have hl' : 0 ≤ 1-l := sub_nonneg.mpr (by
    dsimp [l]
    linarith only [Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2:ℝ)) (by norm_num : (2:ℝ) ≠ 1)])
  have hT (b : EntropyWord m) : 0 ≤ T b := by
    unfold T entropyFaceWeight
    exact Finset.prod_nonneg fun i _ => by split <;> linarith [hp.1, hp.2]
  have hQ (b : EntropyWord m) : 0 ≤ Q b := by
    exact add_nonneg (mul_nonneg hl' (mul_nonneg (hT b) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg hl (Nat.cast_nonneg _)) hw.le) (hT b))
  have hall := entropy_face_moments (∅ : Finset (Fin m)) (fun _ => false) p
  have hfall : entropyVarianceSide (∅ : Finset (Fin m)) (fun _ => false) = Finset.univ := by
    simp [entropyVarianceSide]
  have ht : ∑ b, T b = 1 := by simpa [hfall, T, entropyFaceWeight] using hall.1
  have hv : ∑ b, V b = (m:ℝ)*w := by
    simpa [hfall, V, T, entropyFaceWeight, w, mul_assoc] using hall.2
  have hq : ∑ b, Q b = (m:ℝ)*w := by
    simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum, ht, hv]
    ring
  have hdiff (F : EntropyFace m) : ContDiffOn ℝ 2 (C F) (Ioo 0 1) :=
    entropy_face_contDiffOn _ _
  have hderiv : deriv (deriv (fun x => ∑ F ∈ fs, C F x)) p = ∑ F ∈ fs, deriv (deriv (C F)) p := by
    have hEq : deriv (fun x => ∑ F ∈ fs, C F x) =ᶠ[𝓝 p] fun x => ∑ F ∈ fs, deriv (C F) x := by
      filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx
      exact deriv_fun_sum (fun F _ => ((hdiff F).contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt (by decide))
    rw [hEq.deriv_eq]
    exact deriv_fun_sum (fun F _ => (((hdiff F).deriv_of_isOpen isOpen_Ioo (m := 1) (by decide)).contDiffAt
      (Ioo_mem_nhds hp.1 hp.2)).differentiableAt_one)
  have hone (F : EntropyFace m) (hF : F ∈ fs) :
      -(∑ b ∈ entropyFacePair F, Q b) ≤ w^2 * deriv (deriv (C F)) p := by
    have hc := entropy_face_curvature entropy_binary_inequalities (hs F hF) (entropy_heads_le F) hp.1 hp.2
    let B := fun j => !F.2 j
    let S := F.1
    let u := entropyFaceWeight p S F.2
    let v := entropyFaceWeight p S B
    let A := (entropyHeads F : ℝ) - S.card*p
    let D := ((S.card-entropyHeads F : ℕ):ℝ) - S.card*p
    have hu : 0 ≤ u := by
      unfold u entropyFaceWeight
      exact Finset.prod_nonneg fun i _ => by split <;> linarith [hp.1, hp.2]
    have hv' : 0 ≤ v := by
      unfold v entropyFaceWeight
      exact Finset.prod_nonneg fun i _ => by split <;> linarith [hp.1, hp.2]
    have hu' : u = entropyPowerWeight (entropyHeads F) (S.card-entropyHeads F) p :=
      entropy_face_weight_powers S F.2 p
    have hv'' : v = entropyPowerWeight (S.card-entropyHeads F) (entropyHeads F) p := by
      dsimp only [v, B, S]
      rw [entropy_face_weight_powers, entropy_heads_flip, Nat.sub_sub_self (entropy_heads_le F)]
    dsimp only at hc
    rw [← hu', ← hv''] at hc
    change -(1-l)*(u*A^2 + v*D^2) - l*(S.card:ℝ)*w*(u+v) ≤ w^2 * deriv (deriv (C F)) p at hc
    have hm₁ := entropy_face_moments S F.2 p
    have hm₂ := entropy_face_moments S B p
    have e₁ : ∑ j ∈ S, entropyBit (F.2 j) - S.card*p = A := by
      dsimp only [A, S]
      rw [entropy_bits_count F]
    have e₂ : ∑ j ∈ S, entropyBit (B j) - S.card*p = D := by
      dsimp only [B, S, D]
      rw [entropy_bits_count (F.1, fun j => !F.2 j), entropy_heads_flip]
    have aux (b : EntropyWord m) (u' R : ℝ)
        (h₁ : ∑ x ∈ entropyVarianceSide S b, T x = u')
        (h₂ : ∑ x ∈ entropyVarianceSide S b, V x = u'*(R^2 + (Finset.univ \ S).card*w)) :
        ∑ x ∈ entropyVarianceSide S b, Q x =
          (1-l)*(u'*(R^2 + (Finset.univ \ S).card*w)) + l*(m:ℝ)*w*u' := by
      simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂]
    have h₁ := aux F.2 u A (by simpa [T, u, entropyFaceWeight] using hm₁.1)
      (by simpa [V, T, u, entropyFaceWeight, e₁, w, mul_assoc] using hm₁.2)
    have h₂ := aux B v D (by simpa [T, v, entropyFaceWeight] using hm₂.1)
      (by simpa [V, T, v, entropyFaceWeight, e₂, w, mul_assoc] using hm₂.2)
    have hd : Disjoint (entropyVarianceSide S F.2) (entropyVarianceSide S B) := by
      simpa only [entropyVarianceSide, S, B] using
        entropyFace_endpoints_disjoint (F := F) (Finset.card_pos.mp (by have := hs F hF; omega))
    have hpair : entropyFacePair F = entropyVarianceSide S F.2 ∪ entropyVarianceSide S B := by
      ext b
      simp [entropyFacePair, entropyVarianceSide, S, B]
    rw [hpair]
    rw [Finset.sum_union hd, h₁, h₂]
    have hcard : (S.card:ℝ) ≤ m := by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
    apply le_trans _ hc
    have hnon := mul_nonneg hl' (mul_nonneg (add_nonneg hu hv') (mul_nonneg (Nat.cast_nonneg (Finset.univ \ S).card) hw.le))
    have hnon' := mul_nonneg (mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hcard)) hw.le) (add_nonneg hu hv')
    linarith only [hnon, hnon']
  have hbound : ∑ F ∈ fs, ∑ b ∈ entropyFacePair F, Q b ≤ (m:ℝ)*w := by
    rw [← Finset.sum_biUnion (fun F hF G hG hne => hdis F hF G hG hne), ← hq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hQ i)
  have hsum := Finset.sum_le_sum (fun F hF => hone F hF)
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  change -(m:ℝ)/w ≤ _
  rw [hderiv]
  have hres : -(m:ℝ)*w ≤ w^2 * ∑ F ∈ fs, deriv (deriv (C F)) p := by linarith only [hbound, hsum]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hw)).mp
  calc
    w^2 * (-(m:ℝ)/w) = -(m:ℝ)*w := by field_simp [hw.ne']
    _ ≤ _ := hres

theorem OMA.solution : OMA.R_mo_514729_R1_H2_R1.H1 := by
  intro a ha h0 n k hkn _ hprev p hp _
  change -((n:ℝ)+1)/(p*(1-p)) ≤ deriv (deriv (entropyLayer a k)) p
  have hd (j : ℕ) (hj : j < k) := hprev j (hj.trans hkn) hj.ne
  obtain ⟨fs, hs, hdis, he⟩ := entropy_layer_faces a ha h0 hd
  have hEq : entropyLayer a k =ᶠ[𝓝 p] fun x => ∑ F ∈ fs, entropyFace F.1.card (entropyHeads F) x := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx using he x hx
  rw [hEq.deriv.deriv_eq]
  refine le_trans (div_le_div_of_nonneg_right ?_ (mul_pos hp.1 (sub_pos.mpr hp.2)).le)
    (entropy_faces_bound fs hs hdis hp)
  have hc : k+2 ≤ n+1 := by omega
  have hcast : ((k+2:ℕ):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hc
  linarith
