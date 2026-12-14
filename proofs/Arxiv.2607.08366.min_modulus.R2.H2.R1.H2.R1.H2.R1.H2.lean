import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R1

/-!
# A uniform lower bound of 462 for the modulus of a valid nine-set

We remove the odd-order assumption in the repeated endpoint deletion argument.
For a valid set without antipodes, a singleton difference d cannot equal -d.
This applies at every successive deletion, even for moduli divisible by large
powers of two. Combine the resulting joint overlap estimate with two packed
second moments. An antipodal pair descends to one fewer point at half the
modulus. The induction stops at six points, where at most two ordered pairs
of distinct centers have an exceptional difference of order two.

Credit: @para1lel. Uses our set-pair and endpoint arguments in PRs #289309
and #289391. The multiset and double-counting lemmas are from @ACabrejas,
`reductions/Arxiv.2607.08366.min_modulus.R1.H1.R2.H1.R1.lean`. The antipodal
projection adapts @git-xuan, PR #158424, after @connoranderson, PR #18714.
Translation is from @LordMike, and the parent reduction is by @manolosake.
-/

namespace UniformNine
open Finset Arxiv.«2607.08366»

/-- Master forbidden-relation lemma: if a multiset `P` supported on `A` and a finset `Q ⊆ A`
have the same cardinality and the same sum in `ZMod N`, then `P = Q.val`. -/
private lemma multiset_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (P : Multiset (ZMod N)) (hP : ∀ x ∈ P, x ∈ A)
    (Q : Finset (ZMod N)) (hQ : Q ⊆ A)
    (hcard : P.card = #Q) (hsum : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  classical
  let m : ZMod N → ℕ := fun x => 1 + P.count x - (if x ∈ Q then 1 else 0)
  have hle : ∀ x, (if x ∈ Q then 1 else 0) ≤ 1 + P.count x := fun x => by split_ifs <;> omega
  have hsum_count : ∑ x ∈ A, P.count x = P.card := by
    rw [← Multiset.toFinset_sum_count_eq P]
    symm
    apply Finset.sum_subset
    · intro x hx
      exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    simp
  have hm_card : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]
      have := hle x
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ind, hsum_count,
      Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hsum_P_mul : ∑ x ∈ A, (P.count x : ZMod N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : ZMod N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_count P).symm
    rw [← h1]
    symm
    apply Finset.sum_subset
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      rw [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))]
      simp
  have hsum_Q_mul : ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x = ∑ x ∈ Q, x := by
    have : ∀ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        if x ∈ Q then x else 0 := fun x _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hQ]
  have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∀ x ∈ A, (m x : ZMod N) * x + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        x + (P.count x : ZMod N) * x := by
      intro x _
      have hx : m x + (if x ∈ Q then 1 else 0) = 1 + P.count x := by
        dsimp only [m]; have := hle x; omega
      have hx' : ((m x : ZMod N) + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N)) =
          1 + (P.count x : ZMod N) := by
        have hcast := congrArg (Nat.cast (R := ZMod N)) hx
        simpa using hcast
      linear_combination x * hx'
    have h2 : ∑ x ∈ A, (m x : ZMod N) * x +
        ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        ∑ x ∈ A, x + ∑ x ∈ A, (P.count x : ZMod N) * x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    rw [hsum_Q_mul, hsum_P_mul, hsum] at h2
    linear_combination h2
  have hm1 := hv m hm_card hm_sum
  ext x
  by_cases hxA : x ∈ A
  · have hmx := hm1 x hxA
    dsimp only [m] at hmx
    by_cases hxQ : x ∈ Q
    · rw [if_pos hxQ] at hmx
      rw [Multiset.count_eq_one_of_mem Q.nodup hxQ]
      omega
    · rw [if_neg hxQ] at hmx
      rw [Multiset.count_eq_zero.2 hxQ]
      omega
  · have h1 : P.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hP x h))
    have h2 : Q.val.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hQ h))
    rw [h1, h2]

/-- Distinct `k`-subset sums of a valid set `A`. -/
private lemma subset_sum_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) (A.powersetCard k : Set (Finset (ZMod N))) := by
  intro S hS T hT hsum
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
  have hmeq := multiset_eq_of_valid hv S.val (fun x hx => hS.1 hx) T hT.1
    (by rw [Finset.card_val, hS.2, hT.2]) (by simpa using hsum)
  exact Finset.val_injective hmeq

private lemma card_powersetCard_sum {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    #((A.powersetCard k).image (fun S => ∑ x ∈ S, x)) = (#A).choose k := by
  rw [Finset.card_image_of_injOn (subset_sum_inj hv k), Finset.card_powersetCard]

/-- Double-counting first moment: `∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, deg(g)`. -/
private lemma sum_card_eq_sum_deg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) := by
  classical
  have h1 : ∀ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, (if g ∈ F z then (1 : ℕ) else 0) := by
    intro z hz
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun hg => ⟨⟨z, hz, hg⟩, hg⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- Double-counting second moment over `A.offDiag`. -/
private lemma sum_offDiag_inter_eq_sum_deg_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) * (#(A.filter fun z => g ∈ F z) - 1) := by
  classical
  have h1 : ∀ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, (if g ∈ F p.1 ∧ g ∈ F p.2 then (1 : ℕ) else 0) := by
    intro p hp
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hg1, hg2⟩ => ⟨⟨p.1, (Finset.mem_offDiag.1 hp).1, hg1⟩, hg1, hg2⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  let B := A.filter fun z => g ∈ F z
  have hcard : #(B.offDiag) = #B * (#B - 1) := by
    have := Finset.offDiag_card (s := B)
    have hmul : #B * #B - #B = #B * (#B - 1) := by
      cases hb : #B with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  rw [← hcard, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_offDiag, B]
  tauto

private lemma bonferroni_12 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    2 * ∑ z ∈ A, #(F z) ≤ 2 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h2U : 2 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h2U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; nlinarith

/-- Second-moment Bonferroni inequality tight at multiplicities `m ∈ {2, 3}` (for two-sums). -/
private lemma bonferroni_23 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    4 * ∑ z ∈ A, #(F z) ≤ 6 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h6U : 6 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 6 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h6U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; nlinarith

/-- Second-moment Bonferroni inequality tight at multiplicities `m ∈ {3, 4}` (for three-sums). -/
private lemma bonferroni_34 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    6 * ∑ z ∈ A, #(F z) ≤ 12 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h12U : 12 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 12 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h12U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · rcases m with _ | m
      · simp
      · rcases m with _ | m
        · simp
        · simp only [Nat.add_sub_cancel]; nlinarith

/-- Sixty times the chance of seeing all the left points before all the right
points, used only for sides of cardinality at most three. -/
private def weight (a b : ℕ) := 60 / (a+b).choose a

private lemma weight_step (a b : ℕ) (ha : a ≤ 3) (ha0 : 0 < a) (hb : b ≤ 3) :
    a * weight (a-1) b = (a+b) * weight a b := by
  interval_cases a <;> interval_cases b <;> decide

private lemma weight_sum {α : Type*} [DecidableEq α] (U S T : Finset α)
    (hS : S ⊆ U) (hT : T ⊆ U) (hd : Disjoint S T) (hpos : 0 < #S) (hs : #S ≤ 3) (ht : #T ≤ 3) :
    (∑ x ∈ U, if x ∈ T then 0 else weight #(S.erase x) #T) = #U * weight #S #T := by
  have hstu := Finset.union_subset hS hT
  let f (x : α) := if x ∈ T then 0 else weight #(S.erase x) #T
  have h1 : ∑ x ∈ S, f x = #S * weight (#S-1) #T := by
    refine sum_const_nat fun x hx => ?_
    simp only [f, if_neg (disjoint_left.mp hd hx), card_erase_of_mem hx]
  have h2 : ∑ x ∈ T, f x = 0 := by
    exact sum_eq_zero fun x hx => if_pos hx
  have h3 : ∑ x ∈ U \ (S ∪ T), f x = #(U \ (S ∪ T)) * weight #S #T := by
    refine sum_const_nat fun x hx => ?_
    obtain ⟨hs', ht'⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hx).2)
    simp only [f, if_neg ht', erase_eq_of_notMem hs']
  change ∑ x ∈ U, f x = _
  have hcard := card_sdiff_add_card_eq_card hstu
  rw [card_union_of_disjoint hd] at hcard
  rw [← sum_sdiff hstu, sum_union hd, h1, h2, h3, add_zero, weight_step _ _ hs hpos ht,
    ← Nat.add_mul, hcard]

/-- Bollobás's set-pairs inequality, by induction conditioning on a first point.
The surviving pairs are precisely those whose right side avoids the point. -/
private lemma set_pairs {α ι : Type*} [DecidableEq α] (U : Finset α) (I : Finset ι)
    (S T : ι → Finset α) (hb : ∀ i ∈ I, S i ⊆ U ∧ T i ⊆ U ∧ #(S i) ≤ 3 ∧ #(T i) ≤ 3)
    (hc : ∀ i ∈ I, ∀ j ∈ I, Disjoint (S i) (T j) ↔ i = j) :
    ∑ i ∈ I, weight #(S i) #(T i) ≤ 60 := by
  classical
  induction U using Finset.strongInductionOn generalizing I S T with
  | _ U ih =>
    by_cases hsmall : #I ≤ 1
    · have W (i : ι) (_ : i ∈ I) : weight #(S i) #(T i) ≤ 60 := Nat.div_le_self _ _
      have h := sum_le_card_nsmul I _ 60 W
      rw [smul_eq_mul] at h
      omega
    have pos (i : ι) (hi : i ∈ I) : 0 < #(S i) := by
      by_contra! h
      have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      have uniq (j : ι) (hj : j ∈ I) := (hc i hi j hj).mp (by rw [he]; simp)
      exact hsmall (card_le_one.mpr fun j hj k hk => (uniq j hj).symm.trans (uniq k hk))
    have hu : 0 < #U := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #I by omega)
      exact (pos i hi).trans_le (card_le_card (hb i hi).1)
    have step (x : α) (hx : x ∈ U) :
        ∑ i ∈ I, (if x ∈ T i then 0 else weight #((S i).erase x) #(T i)) ≤ 60 := by
      rw [show (fun i => if x ∈ T i then 0 else weight #((S i).erase x) #(T i)) =
          (fun i => if x ∉ T i then weight #((S i).erase x) #(T i) else 0) by
            funext i; by_cases h : x ∈ T i <;> simp [h], ← sum_filter]
      refine ih _ (erase_ssubset hx) _ (fun i => (S i).erase x) T ?_ ?_
      · intro i hi
        obtain ⟨hi, hxi⟩ := mem_filter.mp hi
        obtain ⟨hS,hT,hs,ht⟩ := hb i hi
        exact ⟨erase_subset_erase x hS, subset_erase.mpr ⟨hT,hxi⟩,
          (card_le_card (erase_subset _ _)).trans hs, ht⟩
      · intro i hi j hj
        obtain ⟨hj,hxj⟩ := mem_filter.mp hj
        rw [← hc i (mem_filter.mp hi).1 j hj, disjoint_left, disjoint_left]
        exact ⟨fun h y hy hyt => h (mem_erase.mpr ⟨by rintro rfl; exact hxj hyt, hy⟩) hyt,
          fun h _ hy => h (mem_of_mem_erase hy)⟩
    have bound := sum_le_card_nsmul U _ 60 step
    rw [sum_comm, smul_eq_mul] at bound
    apply Nat.le_of_mul_le_mul_left _ hu
    rw [Finset.mul_sum]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
    intro i hi
    obtain ⟨hS,hT,hs,ht⟩ := hb i hi
    exact (weight_sum U (S i) (T i) hS hT ((hc i hi i hi).mpr rfl) (pos i hi) hs ht).symm

section Differences
variable {N : ℕ} {A : Finset (ZMod N)}

private lemma same_difference (hv : IsValidMod A) {S T P Q : Finset (ZMod N)}
    (hs : S ⊆ A) (ht : T ⊆ A) (hp : P ⊆ A) (hq : Q ⊆ A)
    (hd : Disjoint S T) (hd' : Disjoint P Q) (h1 : #S = #T) (h2 : #P = #Q)
    (he : ∑ x ∈ S, x - ∑ x ∈ T, x = ∑ x ∈ P, x - ∑ x ∈ Q, x)
    (hc : Disjoint S Q) : S = P ∧ T = Q := by
  have hm := multiset_eq_of_valid hv (P.val + T.val)
    (fun x hx => (Multiset.mem_add.mp hx).elim (fun h => hp h) (fun h => ht h))
    (S ∪ Q) (union_subset hs hq) (by rw [Multiset.card_add,card_val,card_val,card_union_of_disjoint hc]; omega)
    (by rw [Multiset.sum_add,Finset.sum_val,Finset.sum_val,sum_union hc]; simp only [id_eq]; linear_combination -he)
  have hmem (x : ZMod N) : x ∈ P ∨ x ∈ T ↔ x ∈ S ∨ x ∈ Q := by
    rw [← mem_union, ← mem_union]
    change x ∈ P ∪ T ↔ x ∈ (S ∪ Q).val
    rw [← hm, Multiset.mem_add, mem_union]; rfl
  refine ⟨?_, ?_⟩
  · ext x
    have a : x ∈ S → x ∉ T := fun h => disjoint_left.mp hd h
    have b : x ∈ P → x ∉ Q := fun h => disjoint_left.mp hd' h
    exact ⟨fun h => ((hmem x).mpr (.inl h)).resolve_right (a h),
      fun h => ((hmem x).mp (.inl h)).resolve_right (b h)⟩
  · ext x
    exact ⟨fun h => ((hmem x).mp (.inr h)).resolve_left (disjoint_left.mp hd.symm h),
      fun h => ((hmem x).mpr (.inr h)).resolve_left (disjoint_left.mp hd'.symm h)⟩

private lemma diff_unique (hv : IsValidMod A) {x y u v : ZMod N}
    (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hvv : v ∈ A)
    (hxy : x ≠ y) (huv : u ≠ v) (he : x - y = u - v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases h : x = v
  · by_cases h' : y = u
    · exact .inr ⟨h,h'⟩
    have H := same_difference hv (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hvv)
      (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy) (by simpa) (by simpa)
      (by simp) (by simp) (by simpa using he.symm) (by simpa using Ne.symm h')
    simp at H
    exact .inl ⟨H.1.symm,H.2.symm⟩
  have H := same_difference hv (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hvv) (by simpa) (by simpa)
    (by simp) (by simp) (by simpa using he) (by simpa)
  exact .inl (by simpa using H)

private def shifts (A : Finset (ZMod N)) (k : ℕ) (z : ZMod N) : Finset (ZMod N) :=
  (A.powersetCard k).image fun S => z + ∑ x ∈ S, x

private def reps (A : Finset (ZMod N)) (d : ZMod N) :=
  (A.powerset ×ˢ A.powerset).filter fun p => Disjoint p.1 p.2 ∧ #p.1 = #p.2 ∧ #p.1 ≤ 3 ∧
    (∑ x ∈ p.1, x) - ∑ x ∈ p.2, x = d

private lemma mem_reps {d : ZMod N} {p : Finset (ZMod N) × Finset (ZMod N)} :
    p ∈ reps A d ↔ (p.1 ⊆ A ∧ p.2 ⊆ A) ∧ Disjoint p.1 p.2 ∧ #p.1 = #p.2 ∧ #p.1 ≤ 3 ∧
      (∑ x ∈ p.1, x) - ∑ x ∈ p.2, x = d := by
  simp only [reps,mem_filter,mem_product,mem_powerset]

private lemma reps_cross (hv : IsValidMod A) {d : ZMod N}
    {p q : Finset (ZMod N) × Finset (ZMod N)} (hp : p ∈ reps A d) (hq : q ∈ reps A d) :
    Disjoint p.1 q.2 ↔ p = q := by
  obtain ⟨⟨hs,ht⟩,hd,hst,_,he⟩ := mem_reps.mp hp
  obtain ⟨⟨hu,hv'⟩,hd',huv,_,he'⟩ := mem_reps.mp hq
  refine ⟨fun h => ?_, by rintro rfl; exact hd⟩
  exact Prod.ext_iff.mpr (same_difference hv hs ht hu hv' hd hd' hst huv (he.trans he'.symm) h)

private lemma reps_pos {d : ZMod N} (hd : d ≠ 0)
    {p : Finset (ZMod N) × Finset (ZMod N)} (hp : p ∈ reps A d) : 0 < #p.1 := by
  obtain ⟨_,_,he,_,hs⟩ := mem_reps.mp hp
  by_contra! ht
  rw [card_eq_zero.mp (by omega : #p.1 = 0), card_eq_zero.mp (by omega : #p.2 = 0),
    sum_empty, sub_self] at hs
  exact hd hs.symm

/-- Ways to restore common points to disjoint representatives to get two k-sets. -/
private def restoreCount (n k j : ℕ) := if j ≤ k then (n - (j+j)).choose (k-j) else 0

private lemma inter_bound (A : Finset (ZMod N)) (k : ℕ) (hk : k ≤ 3) (z w : ZMod N) :
    #(shifts A k z ∩ shifts A k w) ≤ ∑ p ∈ reps A (w-z), restoreCount #A k #p.1 := by
  let f (p : Finset (ZMod N) × Finset (ZMod N)) :=
    if #p.1 ≤ k then ((A \ (p.1 ∪ p.2)).powersetCard (k - #p.1)).image
      (fun R => z + ∑ x ∈ p.1 ∪ R, x) else ∅
  have sub : shifts A k z ∩ shifts A k w ⊆ (reps A (w-z)).biUnion f := by
    intro g hg
    obtain ⟨hg,hg'⟩ := mem_inter.mp hg
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hg
    obtain ⟨T,ht,hst⟩ := mem_image.mp hg'
    obtain ⟨hS,hks⟩ := mem_powersetCard.mp hs
    obtain ⟨hT,hkt⟩ := mem_powersetCard.mp ht
    let R := S ∩ T
    have hsr : R ⊆ S := inter_subset_left
    have htr : R ⊆ T := inter_subset_right
    have hsc := card_sdiff_add_card_eq_card hsr
    have htc := card_sdiff_add_card_eq_card htr
    refine mem_biUnion.mpr ⟨(S \ R,T \ R), mem_reps.mpr ?_, ?_⟩
    · dsimp only
      refine ⟨⟨(sdiff_subset.trans hS), (sdiff_subset.trans hT)⟩, ?_, by omega, by omega, ?_⟩
      · exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2
          (mem_inter.mpr ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩)
      · rw [← sum_sdiff hsr, ← sum_sdiff htr] at hst
        linear_combination -hst
    · simp only [f, if_pos (show #(S \ R) ≤ k by omega)]
      refine mem_image.mpr ⟨R, mem_powersetCard.mpr ⟨?_, by omega⟩, ?_⟩
      · intro x hx
        refine mem_sdiff.mpr ⟨hS (hsr hx), fun h => ?_⟩
        exact (mem_union.mp h).elim (fun h => (mem_sdiff.mp h).2 hx)
          (fun h => (mem_sdiff.mp h).2 hx)
      · rw [sdiff_union_of_subset hsr]
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro p hp
  obtain ⟨⟨hs,ht⟩,hd,he,_,_⟩ := mem_reps.mp hp
  simp only [f,restoreCount]
  split_ifs
  · apply card_image_le.trans
    rw [card_powersetCard,card_sdiff_of_subset (union_subset hs ht),
      card_union_of_disjoint hd,he]
  · simp

private def single (A : Finset (ZMod N)) (d : ZMod N) :=
  ∃ p ∈ reps A d, #p.1 = 1

/-- For a singleton difference d distinct from -d, the remaining representatives lose exactly one point
on each side, and become representatives of 2d. -/
private lemma strip (hv : IsValidMod A) {d : ZMod N} (hn : d ≠ -d) (h : single A d)
    (f : ℕ → ℕ) :
    ∑ q ∈ reps A d, f #q.1 ≤ f 1 + ∑ q ∈ reps A (2*d), f (#q.1 + 1) := by
  obtain ⟨p,hp,hp1⟩ := h
  obtain ⟨_,_,he,_,hdp⟩ := mem_reps.mp hp
  obtain ⟨x,hx⟩ := card_eq_one.mp hp1
  obtain ⟨y,hy⟩ := card_eq_one.mp (he.symm.trans hp1)
  rw [hx,hy,sum_singleton,sum_singleton] at hdp
  let J := (reps A d).erase p
  let g (q : Finset (ZMod N) × Finset (ZMod N)) := (q.1.erase y, q.2.erase x)
  have props (q) (hq : q ∈ J) : y ∈ q.1 ∧ x ∈ q.2 ∧ 2 ≤ #q.1 := by
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have hsy : y ∈ q.1 := by
      have h := mt (reps_cross hv hq hp).mp hne
      simpa [hy] using h
    have htx : x ∈ q.2 := by
      have h := mt (reps_cross hv hp hq).mp (Ne.symm hne)
      simpa [hx] using h
    refine ⟨hsy,htx,?_⟩
    obtain ⟨_,_,heq,_,hdq⟩ := mem_reps.mp hq
    by_contra! hsize
    have eq1 : q.1 = {y} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hsy)
      (by rw [card_singleton]; omega) |>.symm
    have eq2 : q.2 = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr htx)
      (by rw [card_singleton]; omega) |>.symm
    rw [eq1,eq2,sum_singleton,sum_singleton] at hdq
    exact hn (by linear_combination -hdp - hdq)
  have maps : J.image g ⊆ reps A (2*d) := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    obtain ⟨hy,hx,h2⟩ := props q hq
    obtain ⟨⟨hs,ht⟩,hd,he,hk,hsum⟩ := mem_reps.mp (mem_of_mem_erase hq)
    refine mem_reps.mpr ⟨⟨(erase_subset _ _).trans hs, (erase_subset _ _).trans ht⟩,
      hd.mono (erase_subset _ _) (erase_subset _ _), ?_, ?_, ?_⟩
    · simp only [g,card_erase_of_mem hy,card_erase_of_mem hx,he]
    · simp only [g,card_erase_of_mem hy]; omega
    · dsimp only [g]
      rw [sum_erase_eq_sub hy,sum_erase_eq_sub hx]
      linear_combination hsum + hdp
  have inj : Set.InjOn g (J : Set (Finset (ZMod N) × Finset (ZMod N))) := by
    intro q hq r hr heq
    obtain ⟨h1,h2⟩ := Prod.ext_iff.mp heq
    exact Prod.ext
      (by rw [← insert_erase (props q hq).1, ← insert_erase (props r hr).1]; exact congrArg (insert y) h1)
      (by rw [← insert_erase (props q hq).2.1, ← insert_erase (props r hr).2.1]; exact congrArg (insert x) h2)
  rw [← add_sum_erase _ _ hp, hp1]
  refine Nat.add_le_add_left (le_trans (le_of_eq ?_) (sum_le_sum_of_subset maps)) _
  rw [sum_image inj]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hy,_,h2⟩ := props q hq
  rw [show #(g q).1 + 1 = #q.1 by dsimp [g]; rw [card_erase_of_mem hy]; omega]

private lemma no_single_bound (hv : IsValidMod A) {d : ZMod N} (hd : d ≠ 0)
    (h : ¬single A d) (f : ℕ → ℕ) (B : ℕ)
    (hB : ∀ j, 2 ≤ j → j ≤ 3 → 60 * f j ≤ B * weight j j) :
    ∑ p ∈ reps A d, f #p.1 ≤ B := by
  have w := set_pairs A (reps A d) Prod.fst Prod.snd
    (by
      intro p hp
      obtain ⟨⟨hs,ht⟩,_,he,hk,_⟩ := mem_reps.mp hp
      exact ⟨hs,ht,hk,he ▸ hk⟩)
    (fun _ hp _ hq => reps_cross hv hp hq)
  have b : 60 * ∑ p ∈ reps A d, f #p.1 ≤ B * ∑ p ∈ reps A d, weight #p.1 #p.2 := by
    rw [Finset.mul_sum,Finset.mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,_,he,hk,_⟩ := mem_reps.mp hp
    have pos := reps_pos hd hp
    have ne : #p.1 ≠ 1 := fun e => h ⟨p,hp,e⟩
    rw [← he]
    exact hB _ (by omega) hk
  exact Nat.le_of_mul_le_mul_left (b.trans ((Nat.mul_le_mul_left B w).trans_eq (Nat.mul_comm B 60))) (by decide)

private def gain (j : ℕ) := 2 * restoreCount 9 2 j + restoreCount 9 3 j

private def separates (A : Finset (ZMod N)) :=
  Set.InjOn (fun x => 2*x) (A : Set (ZMod N))

private lemma single_ne (hi : separates A) {d : ZMod N} (hd : d ≠ 0) (hs : single A d) :
    2*d ≠ 0 := by
  obtain ⟨p,hp,h1⟩ := hs
  obtain ⟨⟨hP,hQ⟩,_,he,_,hsum⟩ := mem_reps.mp hp
  obtain ⟨x,hx⟩ := card_eq_one.mp h1
  obtain ⟨y,hy⟩ := card_eq_one.mp (he.symm.trans h1)
  rw [hx] at hP hsum
  rw [hy] at hQ
  rw [hy, sum_singleton, sum_singleton] at hsum
  intro h
  have eq : x = y := hi (singleton_subset_iff.mp hP) (singleton_subset_iff.mp hQ)
    (by linear_combination 2 * hsum + h)
  exact hd (by rw [← hsum,eq,sub_self])

private lemma neg_ne (hi : separates A) {d : ZMod N} (hd : d ≠ 0) (hs : single A d) :
    d ≠ -d := by
  intro h
  exact single_ne hi hd hs (by linear_combination h)

/-- The successive singleton contributions are 35, 7, 1. If the first
singleton is absent, the bound is strictly smaller. -/
private lemma gain_bound (hv : IsValidMod A) {d : ZMod N} (hd : d ≠ 0) (hi : separates A) :
    (∑ p ∈ reps A d, gain #p.1) ≤ 43 := by
  by_cases hs : single A d
  · refine (strip hv (neg_ne hi hd hs) hs gain).trans ?_
    have g1 : gain 1 = 35 := by decide
    rw [g1]
    have h2 := single_ne hi hd hs
    by_cases hs2 : single A (2*d)
    · have h := strip hv (neg_ne hi h2 hs2) hs2 (fun j => gain (j+1))
      have g2 : gain (1+1) = 7 := by decide
      rw [g2] at h
      have h4 := single_ne hi h2 hs2
      have bound : ∑ q ∈ reps A (2*(2*d)), gain (#q.1+1+1) ≤ 1 := by
        by_cases hs4 : single A (2*(2*d))
        · refine (strip hv (neg_ne hi h4 hs4) hs4 (fun j => gain (j+1+1))).trans ?_
          have h8 := single_ne hi h4 hs4
          have hzero : ∑ q ∈ reps A (2*(2*(2*d))), gain (#q.1+1+1+1) = 0 := by
            refine sum_eq_zero fun q hq => ?_
            have hp := reps_pos h8 hq
            simp [gain,restoreCount,show ¬#q.1+1+1+1 ≤ 2 by omega,show ¬#q.1+1+1+1 ≤ 3 by omega]
          rw [hzero]; decide
        · apply no_single_bound hv h4 hs4 (fun j => gain (j+1+1)) 1
          intro j h h'
          interval_cases j <;> decide
      omega
    · have b := no_single_bound hv h2 hs2 (fun j => gain (j+1)) 8 (by
        intro j hj hj'; interval_cases j <;> decide)
      omega
  · have b := no_single_bound hv hd hs gain 42 (by
      intro j hj hj'; interval_cases j <;> decide)
    omega

private lemma pair_bound {n : ℕ} (hn : n = 7 ∨ n = 8) (hv : IsValidMod A) {d : ZMod N} (hd : d ≠ 0) (hi : separates A) :
    ∑ p ∈ reps A d, restoreCount n 2 #p.1 ≤ n - 1 := by
  by_cases hs : single A d
  · refine (strip hv (neg_ne hi hd hs) hs (restoreCount n 2)).trans ?_
    have h2 := single_ne hi hd hs
    have r1 : restoreCount n 2 1 = n - 2 := by rcases hn with rfl|rfl <;> decide
    rw [r1]
    by_cases hs2 : single A (2*d)
    · have h := strip hv (neg_ne hi h2 hs2) hs2 (fun j => restoreCount n 2 (j+1))
      have h4 := single_ne hi h2 hs2
      have hzero : ∑ q ∈ reps A (2*(2*d)), restoreCount n 2 (#q.1+1+1) = 0 := by
        refine sum_eq_zero fun q hq => ?_
        have hp := reps_pos h4 hq
        exact if_neg (by omega)
      rw [hzero, show restoreCount n 2 (1+1) = 1 by rcases hn with rfl|rfl <;> decide] at h; omega
    · have b := no_single_bound hv h2 hs2 (fun j => restoreCount n 2 (j+1)) 0 (by
        intro j hj hj'; rcases hn with rfl|rfl <;> interval_cases j <;> decide)
      omega
  · apply no_single_bound hv hd hs (restoreCount n 2) (n - 1)
    intro j hj hj'
    rcases hn with rfl|rfl <;> interval_cases j <;> decide

private lemma count_shifts (hv : IsValidMod A) (k : ℕ) (z : ZMod N) :
    #(shifts A k z) = (#A).choose k := by
  unfold shifts
  refine (card_image_of_injOn ?_).trans (card_powersetCard k A)
  intro S hs T ht h
  exact subset_sum_inj hv k hs ht (add_left_cancel h)
/-- Every repeated sum has a non-squarefree witness supported on A. -/
private lemma repeated_witness {k : ℕ} {C : Finset (ZMod N)}
    (hc : C ⊆ A.image (fun a => 2*a)) {z : ZMod N} (hz : z ∈ C.biUnion (shifts A k)) :
    ∃ P : Multiset (ZMod N), (∀ x ∈ P, x ∈ A) ∧ P.card = k + 2 ∧ P.sum = z ∧ ¬P.Nodup := by
  obtain ⟨c,hc',hz⟩ := mem_biUnion.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hc hc')
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
  obtain ⟨hS,hk⟩ := mem_powersetCard.mp hs
  refine ⟨x ::ₘ x ::ₘ S.val, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Multiset.mem_cons] at ha
    rcases ha with rfl | rfl | h
    · exact hx
    · exact hx
    · exact hS h
  · simp [hk]
  · simp only [Multiset.sum_cons,Finset.sum_val,id_eq,two_mul,add_assoc]
  · simp

/-- Pack restricted sums, repeated sums and the reflected complementary repetitions. -/
private lemma packing [NeZero N] (j k : ℕ) (ha : #A = j + k + 4) (hv : IsValidMod A) {C : Finset (ZMod N)}
    (hc : C ⊆ A.image (fun a => 2*a)) :
    (#A).choose (j+2) + #(C.biUnion (shifts A j)) + #(C.biUnion (shifts A k)) ≤ N := by
  let S := (A.powersetCard (j+2)).image fun P => ∑ x ∈ P, x
  let R := C.biUnion (shifts A j)
  let T := C.biUnion (shifts A k)
  let f (y : ZMod N) := (∑ x ∈ A, x) - y
  have hs : #S = (#A).choose (j+2) := card_powersetCard_sum hv (j+2)
  have ds : Disjoint S R := by
    refine disjoint_left.mpr fun g hg hr => ?_
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hg
    obtain ⟨hd,h4⟩ := mem_powersetCard.mp hD
    obtain ⟨P,hP,hk,hsum,hnd⟩ := repeated_witness hc hr
    exact hnd ((multiset_eq_of_valid hv P hP D hd (by omega) hsum).symm ▸ D.nodup)
  have dt : Disjoint (S ∪ R) (T.image f) := by
    refine disjoint_left.mpr fun g hg ht => ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨Q,hQ,h5,he,hnd⟩ := repeated_witness hc hy
    have h : ∃ P : Multiset (ZMod N), (∀ x ∈ P, x ∈ A) ∧ P.card = j+2 ∧ P.sum = f y := by
      rcases mem_union.mp hg with h | h
      · obtain ⟨D,hD,hd⟩ := mem_image.mp h
        obtain ⟨hs,h4⟩ := mem_powersetCard.mp hD
        exact ⟨D.val, fun _ hx => hs hx, (card_val _).trans h4, by simpa using hd⟩
      · obtain ⟨P,hP,hk,hp,_⟩ := repeated_witness hc h
        exact ⟨P,hP,hk,hp⟩
    obtain ⟨P,hP,h4,hp⟩ := h
    have eq := multiset_eq_of_valid hv (P + Q)
      (fun x hx => (Multiset.mem_add.mp hx).elim (fun h => hP x h) (fun h => hQ x h))
      A (Subset.rfl) (by rw [Multiset.card_add]; omega)
      (by rw [Multiset.sum_add,hp,he,show f y = (∑ x ∈ A, x) - y from rfl,sub_add_cancel])
    exact hnd (Multiset.nodup_add.mp (eq.symm ▸ A.nodup)).2.1
  have hf : Function.Injective f := fun _ _ h => sub_right_inj.mp h
  have h := (card_le_univ (S ∪ R ∪ T.image f)).trans_eq (ZMod.card N)
  rw [card_union_of_disjoint dt,card_union_of_disjoint ds,hs,card_image_of_injective _ hf] at h
  exact h

private theorem halves (M : ℕ) (hM : 0<M) (x : ZMod (2*M)) :
    2*x=0 ↔ x=0 ∨ x=(M : ZMod (2*M)) := by
  have : NeZero (2*M) := ⟨by omega⟩
  have hh : (M : ZMod (2*M)).val = M := ZMod.val_cast_of_lt (by omega)
  rw [show 2*x=0 ↔ -x=x by rw [neg_eq_iff_add_eq_zero,two_mul x],ZMod.neg_eq_self_iff]
  constructor
  · rintro (e|e)
    · exact Or.inl e
    · right; apply ZMod.val_injective (n := 2*M); omega
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (by omega)

private theorem project_kernel (M : ℕ) (hM : 0 < M) (x : ZMod (2*M)) :
    ZMod.castHom (show M ∣ 2*M by exact dvd_mul_left _ _) (ZMod M) x = 0 →
      x=0 ∨ x=(M : ZMod (2*M)) := by
  have : NeZero (2*M) := ⟨by omega⟩
  intro eqn
  have hval : (x.val : ZMod M) = 0 := by
    have e := congrArg (ZMod.castHom (show M ∣ 2*M by exact dvd_mul_left _ _) (ZMod M))
      (ZMod.natCast_zmod_val x)
    rw [map_natCast] at e
    exact e.trans eqn
  obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hval
  have bound := ZMod.val_lt x
  have small : j < 2 := by by_contra! h; nlinarith
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · left; exact (ZMod.val_eq_zero x).mp (by simpa using hj)
  · right; apply ZMod.val_injective (n := 2*M)
    rw [ZMod.val_cast_of_lt (by omega)]; simpa using hj

private theorem merge_pair (M : ℕ) (hM : 0<M) (A : Finset (ZMod (2*M)))
    (zA : 0∈A) (tA : (M : ZMod (2*M)) ∈ A) (valid : IsValidMod A) :
    ∃ B : Finset (ZMod M), #B = #A - 1 ∧ IsValidMod B := by
  classical
  have : NeZero (2*M) := ⟨by omega⟩
  let t : ZMod (2*M) := M
  let f := (ZMod.castHom (dvd_mul_left M 2) (ZMod M))
  let E := A.erase t
  have tne : t ≠ 0 := by
    have val : t.val=M := ZMod.val_cast_of_lt (by omega)
    intro he; rw [he,ZMod.val_zero] at val; omega
  have htA : t∈A := tA
  have size : #E=#A-1 := Finset.card_erase_of_mem tA
  have inj : Set.InjOn f (E : Set (ZMod (2*M))) := by
    intro x hx y hy e
    by_contra ne
    have xy := ((project_kernel M hM (x-y))
      (by change f (x-y)=0; rw [map_sub,e,sub_self])).resolve_left (sub_ne_zero.mpr ne)
    have hdiff := diff_unique valid (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
      tA zA ne tne (by rw [sub_zero]; exact xy)
    exact hdiff.elim (fun h => (ne_of_mem_erase hx) h.1) (fun h => (ne_of_mem_erase hy) h.2)
  refine ⟨E.image f,(Finset.card_image_of_injOn inj).trans size,?_⟩
  intro m cnt sum u hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  rw [Finset.sum_image inj,Finset.card_image_of_injOn inj] at cnt
  rw [Finset.sum_image inj,Finset.sum_image inj] at sum
  let w (a : ZMod (2*M)) := if a=t then 0 else m (f a)
  have wt : w t=0 := by simp [w]
  have wE (a : ZMod (2*M)) (ha : a∈E) : w a=m (f a) := if_neg (Finset.ne_of_mem_erase ha)
  have wc : (∑ a∈A,w a)=#E := by
    rw [← Finset.sum_erase_add _ _ htA,wt,add_zero]
    exact (Finset.sum_congr rfl wE).trans cnt
  have ws : (∑ a∈A,(w a : ZMod (2*M))*a) = ∑ a∈E,(m (f a) : ZMod (2*M))*a := by
    rw [← Finset.sum_erase_add _ _ htA,wt,Nat.cast_zero,zero_mul,add_zero]
    exact Finset.sum_congr rfl (fun a ha => by rw [wE a ha])
  let diff := (∑ a∈A,(w a : ZMod (2*M))*a) - ∑ a∈E,a
  have fd : f diff = 0 := by
    dsimp only [diff]; rw [ws,map_sub,map_sum,map_sum]
    simp only [map_mul,map_natCast,sum,sub_self]
  have lift (b : ZMod (2*M)) (hb : b∈A) (eqn : diff+b=t) :
      ∀ a∈A,w a + (if a=b then 1 else 0) = 1 := by
    apply valid
    · rw [Finset.sum_add_distrib,wc]
      have hpos := Finset.card_pos.mpr (show A.Nonempty from ⟨0,zA⟩)
      simp only [Finset.sum_ite_eq',hb,if_true,size]; omega
    · simp only [Nat.cast_add,add_mul,Finset.sum_add_distrib,Nat.cast_ite,Nat.cast_one,
        Nat.cast_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',hb,if_true]
      have hfull : (∑ a∈E,a)+t = ∑ a∈A,a := Finset.sum_erase_add _ _ tA
      dsimp only [diff] at eqn
      linear_combination eqn+hfull
  rcases project_kernel M hM diff fd with eq0|eqt
  · have all := lift t tA (by rw [eq0,zero_add])
    have hxne := Finset.ne_of_mem_erase hx
    simpa [w,hx,hxne] using all x (Finset.mem_of_mem_erase hx)
  · have bad := lift 0 zA (by rw [eqt,add_zero]) t tA
    simp [w,tne] at bad

private lemma antipodal_normalize {M : ℕ} (hM : 0 < M) (A : Finset (ZMod (2 * M)))
    (hv : IsValidMod A) (h : ¬ Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M)))) :
    ∃ A' : Finset (ZMod (2 * M)), #A' = #A ∧ (0 : ZMod (2 * M)) ∈ A' ∧
      ((M : ℕ) : ZMod (2 * M)) ∈ A' ∧ IsValidMod A' := by
  classical
  simp only [Set.InjOn, not_forall, exists_prop, Finset.mem_coe] at h
  obtain ⟨a, ha, b, hb, e, hne⟩ := h
  have hroot : 2 * (b - a) = 0 := by linear_combination -e
  have half := ((halves M hM (b - a)).mp hroot).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  exact ⟨A.image (fun x => x - a), Finset.card_image_of_injective _ sub_left_injective,
    Finset.mem_image.mpr ⟨a, ha, sub_self a⟩, Finset.mem_image.mpr ⟨b, hb, half⟩,
    OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate A a hv⟩

/-- A valid set containing `0` and `M` modulo `2M` gives a valid set of one size less modulo `M`. -/
private lemma merge_descent {M : ℕ} (hM : 0 < M) (A : Finset (ZMod (2 * M)))
    (h0 : (0 : ZMod (2 * M)) ∈ A) (hM' : ((M : ℕ) : ZMod (2 * M)) ∈ A) (hv : IsValidMod A) :
    ∃ B : Finset (ZMod M), #B + 1 = #A ∧ IsValidMod B := by
  obtain ⟨B, hB, hvB⟩ := merge_pair M hM A h0 hM' hv
  have hpos : 0 < #A := Finset.card_pos.mpr ⟨0, h0⟩
  exact ⟨B, by omega, hvB⟩

variable [NeZero N]

private lemma order_two {x y : ZMod N} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : x = -x) (he' : y = -y) : x = y := by
  have : NeZero x := ⟨hx⟩
  have : NeZero y := ⟨hy⟩
  apply ZMod.val_injective N
  have h1 := congrArg ZMod.val he
  have h2 := congrArg ZMod.val he'
  rw [ZMod.val_neg_of_ne_zero] at h1 h2
  have := x.val_lt
  have := y.val_lt
  omega

private lemma five_centers (ha : #A = 6) (hv : IsValidMod A) :
    5 ≤ #(A.image fun a => 2*a) := by
  by_contra! h
  have maps : Set.MapsTo (fun a => 2*a) (A : Set (ZMod N))
      (↑(A.image fun a => 2*a) : Set (ZMod N)) := fun x hx => mem_image_of_mem _ hx
  obtain ⟨x,hx,y,hy,hxy,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show #(A.image fun a => 2*a) < #A by omega) maps
  obtain ⟨u,hu,v,hv',huv,huv'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show #(A.image fun a => 2*a) < #(A.erase x) by rw [card_erase_of_mem hx]; omega)
    (fun a ha => maps (mem_of_mem_erase ha))
  have eqd := order_two (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr huv) (by linear_combination he)
    (by linear_combination huv')
  exact (diff_unique hv hx hy (mem_of_mem_erase hu) (mem_of_mem_erase hv') hxy huv eqd).elim
    (fun e => (mem_erase.mp hu).1 e.1.symm) (fun e => (mem_erase.mp hv').1 e.1.symm)

private lemma unique_exception (hv : IsValidMod A) {C : Finset (ZMod N)}
    (hc : C ⊆ A.image (fun a => 2*a)) :
    #(C.offDiag.filter (fun p => p.2-p.1 = -(p.2-p.1))) ≤ 2 := by
  let E := C.offDiag.filter (fun p => p.2-p.1 = -(p.2-p.1))
  by_cases h : E.Nonempty
  · obtain ⟨⟨x,y⟩,hp⟩ := h
    have ss : E ⊆ {(x,y),(y,x)} := by
      rintro ⟨u,v⟩ hq
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hq,he'⟩ := mem_filter.mp hq
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
      obtain ⟨hu,hv',huv⟩ := mem_offDiag.mp hq
      dsimp only at hx hy hu hv' hxy huv he he'
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (hc hx)
      obtain ⟨b,hb,rfl⟩ := mem_image.mp (hc hy)
      obtain ⟨c,hc',rfl⟩ := mem_image.mp (hc hu)
      obtain ⟨d,hd,rfl⟩ := mem_image.mp (hc hv')
      have hab : b ≠ a := by rintro rfl; exact hxy rfl
      have hcd : d ≠ c := by rintro rfl; exact huv rfl
      have e1 := sub_ne_zero.mpr (Ne.symm hxy)
      have e2 := sub_ne_zero.mpr (Ne.symm huv)
      have eqd := order_two e1 e2 he he'
      have cases : b-a = d-c ∨ b-a = c-d := by
        by_cases hh : b-a = d-c
        · exact .inl hh
        have e := order_two (sub_ne_zero.mpr hh) e1 (by linear_combination eqd) he
        exact .inr (by linear_combination -e)
      rcases cases with h | h
      · rcases diff_unique hv hb ha hd hc' hab hcd h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
      · rcases diff_unique hv hb ha hc' hd hab hcd.symm h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    exact (card_le_card ss).trans card_le_two
  · change #E ≤ 2
    rw [not_nonempty_iff_eq_empty.mp h]; simp

omit [NeZero N] in
private lemma inter_one (hv : IsValidMod A) {u v : ZMod N} (hne : u ≠ v) :
    #(shifts A 1 u ∩ shifts A 1 v) ≤ 1 + (if v-u = -(v-u) then 1 else 0) := by
  let D := shifts A 1 u ∩ shifts A 1 v
  have eqn (w z : ZMod N) (h : w ∈ shifts A 1 z) : w-z ∈ A := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hS,h1⟩ := mem_powersetCard.mp hs
    obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    simpa using (singleton_subset_iff.mp hS)
  by_cases h : D.Nonempty
  · obtain ⟨x,hx⟩ := h
    have eq (y) (hy : y ∈ D) : x = y ∨ (y = x+u-v ∧ v-u = -(v-u)) := by
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      obtain ⟨h3,h4⟩ := mem_inter.mp hy
      rcases diff_unique hv (eqn _ _ h1) (eqn _ _ h2) (eqn _ _ h3) (eqn _ _ h4)
        (fun e => hne (by linear_combination -e)) (fun e => hne (by linear_combination -e))
        (by abel) with ⟨e,_⟩|⟨e,f⟩
      · left; linear_combination e
      · right; constructor
        · linear_combination -f
        · linear_combination e - f
    split_ifs with he
    · have ss : D ⊆ {x,x+u-v} := by
        intro y hy
        rcases eq y hy with rfl|⟨rfl,_⟩ <;> simp
      exact (card_le_card ss).trans card_le_two
    · have ss : D ⊆ {x} := by
        intro y hy
        exact mem_singleton.mpr ((eq y hy).resolve_right fun f => he f.2).symm
      exact (card_le_card ss).trans_eq (card_singleton _)
  · change #D ≤ _
    rw [not_nonempty_iff_eq_empty.mp h]; simp

private lemma one_moment (hv : IsValidMod A) {C : Finset (ZMod N)}
    (hc : C ⊆ A.image (fun a => 2*a)) :
    2 * (#C * #A) ≤ 2 * #(C.biUnion (shifts A 1)) + #C.offDiag + 2 := by
  have h := bonferroni_12 C (shifts A 1)
  rw [sum_const_nat (fun z _ => count_shifts hv 1 z), Nat.choose_one_right] at h
  have le := sum_le_sum (s := C.offDiag) (fun _ hp => inter_one hv (mem_offDiag.mp hp).2.2)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at le
  have e := unique_exception hv hc
  omega

private lemma six_bound (ha : #A = 6) (hv : IsValidMod A) : 58 ≤ N := by
  obtain ⟨C,hc,h5⟩ := exists_subset_card_eq (five_centers ha hv)
  have h := one_moment hv hc
  rw [offDiag_card,h5,ha] at h
  have p := packing 1 1 ha hv hc
  rw [ha,show (6:ℕ).choose (1+2) = 20 by decide] at p
  omega

omit [NeZero N] in
private lemma pair_moment (ha : #A = 7 ∨ #A = 8) (hv : IsValidMod A) (hi : separates A)
    {C : Finset (ZMod N)} (hc : #C = #A) :
    4 * (#A * (#A).choose 2) ≤ 6 * #(C.biUnion (shifts A 2)) + #A * (#A - 1) * (#A - 1) := by
  have s := bonferroni_23 C (shifts A 2)
  rw [sum_const_nat (fun z _ => count_shifts hv 2 z),hc] at s
  have bound : ∑ p ∈ C.offDiag, #(shifts A 2 p.1 ∩ shifts A 2 p.2) ≤ #C.offDiag • (#A - 1) := by
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    exact (inter_bound A 2 (by decide) p.1 p.2).trans (pair_bound ha hv
      (sub_ne_zero.mpr (mem_offDiag.mp hp).2.2.symm) hi)
  rw [offDiag_card,hc,smul_eq_mul] at bound
  rw [Nat.mul_sub #A, Nat.mul_one]
  exact s.trans (Nat.add_le_add_left bound _)

private lemma descend (hn : 0 < N) (hv : IsValidMod A) (hi : ¬separates A) :
    ∃ M : ℕ, 0 < M ∧ N = 2*M ∧ ∃ B : Finset (ZMod M), #B+1 = #A ∧ IsValidMod B := by
  rcases Nat.mod_two_eq_zero_or_one N with he|ho
  · obtain ⟨M,rfl⟩ : ∃ M, N = 2*M := ⟨N/2,by omega⟩
    have hM : 0 < M := by omega
    obtain ⟨D,hD,h0,hm,v⟩ := antipodal_normalize hM A hv hi
    obtain ⟨B,hB,hvB⟩ := merge_descent hM D h0 hm v
    exact ⟨M,hM,rfl,B,hB.trans hD,hvB⟩
  · have u : IsUnit (2 : ZMod N) :=
      (ZMod.isUnit_iff_coprime 2 N).mpr (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
    exact (hi (fun _ _ _ _ h => u.mul_left_cancel h)).elim

private lemma seven_bound (ha : #A = 7) (hv : IsValidMod A) : 116 ≤ N := by
  by_cases hi : separates A
  · let C := A.image (fun x => 2*x)
    have hc : #C = #A := card_image_of_injOn hi
    have b := pair_moment (.inl ha) hv hi hc
    have h := one_moment hv (show C ⊆ A.image (fun x => 2*x) from Subset.rfl)
    have p := packing 1 2 ha hv (show C ⊆ A.image (fun x => 2*x) from Subset.rfl)
    rw [offDiag_card,hc,ha] at h
    rw [ha,show (7:ℕ).choose 2 = 21 by decide] at b
    rw [ha,show (7:ℕ).choose (1+2) = 35 by decide] at p
    omega
  · obtain ⟨M,hM,he,B,hB,v⟩ := descend (NeZero.pos N) hv hi
    have : NeZero M := ⟨by omega⟩
    have := six_bound (by omega) v
    omega

private lemma eight_bound (ha : #A = 8) (hv : IsValidMod A) : 232 ≤ N := by
  by_cases hi : separates A
  · let C := A.image (fun x => 2*x)
    have hc : #C = #A := card_image_of_injOn hi
    have b := pair_moment (.inr ha) hv hi hc
    have p := packing 2 2 ha hv (show C ⊆ A.image (fun x => 2*x) from Subset.rfl)
    rw [ha,show (8:ℕ).choose 2 = 28 by decide] at b
    rw [ha,show (8:ℕ).choose (2+2) = 70 by decide] at p
    omega
  · obtain ⟨M,hM,he,B,hB,v⟩ := descend (NeZero.pos N) hv hi
    have : NeZero M := ⟨by omega⟩
    have := seven_bound (by omega) v
    omega

private lemma nine_bound_separated (ha : #A = 9) (hv : IsValidMod A)
    (hi : separates A) : 462 ≤ N := by
  let C := A.image (fun x => 2*x)
  have hc : #C = 9 := (card_image_of_injOn hi).trans ha
  let overlap (k : ℕ) (p : ZMod N × ZMod N) := #(shifts A k p.1 ∩ shifts A k p.2)
  let bound (p : ZMod N × ZMod N) := 2 * overlap 2 p + overlap 3 p
  have b (p) (hp : p ∈ C.offDiag) : bound p ≤ 43 := by
    have hd := sub_ne_zero.mpr (mem_offDiag.mp hp).2.2.symm
    refine le_trans ?_ (gain_bound hv hd hi)
    simp only [gain,sum_add_distrib,← Finset.mul_sum]
    have u := inter_bound A 2 (by decide) p.1 p.2
    have v := inter_bound A 3 (by decide) p.1 p.2
    rw [ha] at u v
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 u) v
  have s2 := bonferroni_23 C (shifts A 2)
  have s3 := bonferroni_34 C (shifts A 3)
  rw [sum_const_nat (fun z _ => count_shifts hv 2 z), hc, ha, show (9:ℕ).choose 2 = 36 by decide] at s2
  rw [sum_const_nat (fun z _ => count_shifts hv 3 z), hc, ha, show (9:ℕ).choose 3 = 84 by decide] at s3
  have p := packing 2 3 ha hv (show C ⊆ A.image (fun a => 2*a) from Subset.rfl)
  rw [ha,show (9:ℕ).choose (2+2) = 126 by decide] at p
  have le : ∑ p ∈ C.offDiag, bound p ≤ ∑ _ ∈ C.offDiag, 43 := sum_le_sum b
  dsimp only [bound,overlap] at le
  rw [sum_const,smul_eq_mul,offDiag_card,hc,sum_add_distrib,← Finset.mul_sum] at le
  omega

/-- Every positive modulus supporting a valid nine-set is at least 462. -/
theorem modulus_ge_462 (ha : #A = 9) (hv : IsValidMod A) : 462 ≤ N := by
  by_cases hi : separates A
  · exact nine_bound_separated ha hv hi
  obtain ⟨M,hM,he,B,hB,v⟩ := descend (NeZero.pos N) hv hi
  have : NeZero M := ⟨by omega⟩
  have := eight_bound (by omega) v
  omega

end Differences
end UniformNine

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro _ B _ _ _ hB _ _ _ _ _ hvalid
  exact (by decide : ¬462 ≤ 390) (UniformNine.modulus_ge_462 hB hvalid)

