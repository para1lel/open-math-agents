import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R2

/-!
A translated four-sum with a summand of the form 2z-c gives a five-sum with a
repeat after adding c. We bound the cost of uncovered terms in both stages
of the four-sum argument, and recover this cost from doubled differences
crossing the domain of z ↦ 2z-c. A counterexample must lose at least four points for every c.

Write U for the number of ordered distinct pairs in A whose doubled
difference is absent from A−A. If r is the number of points missed by
A ∩ (2·A−c), we prove 2r(n−r) ≤ U+r(r+3) by controlling ordinary
neighbours of an outlier. In the opposite direction, two Bonferroni
lines give counterexample upper bounds on U. The bounds conflict for
1 ≤ r ≤ 3, and the fully closed case r = 0 follows by induction.
Choosing c in A ensures that every repeated four-sum survives, giving
the global exclusions U > 64 at n = 9 and U > 85 at n = 10.
The two remaining high-energy hypotheses retain both collision bounds
from the earlier alternatives.

The private signed-pair and counting lemmas preceding the projection
argument are from @alireza-karimi, PR #51229 (the parent reduction).
Source: https://github.com/lefttosolve2/open-math-agents/pull/51229
-/
namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R3

open Finset Arxiv.«2607.08366»
open scoped Pointwise

private lemma mul_two_inj {N : ℕ} (hodd : N % 2 = 1) :
    Function.Injective (fun x : ZMod N => (2 : ZMod N) * x) := by
  have hcop : Nat.Coprime 2 N := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd)
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 hcop
  intro x y hxy
  exact hu.mul_left_cancel hxy

private lemma mul_two_cancel {N : ℕ} (hodd : N % 2 = 1) {x y : ZMod N}
    (h : 2 * x = 2 * y) : x = y :=
  mul_two_inj hodd h

private lemma add_self_cancel {N : ℕ} (hodd : N % 2 = 1) {x y : ZMod N}
    (h : x + x = y + y) : x = y :=
  mul_two_cancel hodd (by linear_combination h)

private lemma finset_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    s.val.sum = ∑ x ∈ s, x :=
  Finset.sum_val s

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

/-- Sidon + No-3-AP combined: if `a + b = c + d` in `A` with `c ≠ d`, then `{a, b} = {c, d}`. -/
private lemma sidon_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hP : ∀ x ∈ ({a, b} : Multiset (ZMod N)), x ∈ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hQ : ({c, d} : Finset (ZMod N)) ⊆ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Multiset (ZMod N)).card = #({c, d} : Finset (ZMod N)) := by
    rw [Finset.card_pair hcd]; simp
  have hsum : ({a, b} : Multiset (ZMod N)).sum = ∑ x ∈ ({c, d} : Finset (ZMod N)), x := by
    rw [Finset.sum_pair hcd]; simp [heq]
  have hmeq := multiset_eq_of_valid hv {a, b} hP {c, d} hQ hcard hsum
  have hmem_a : a ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hmem_b : b ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hca : a = c ∨ a = d := by simpa using hmem_a
  have hcb : b = c ∨ b = d := by simpa using hmem_b
  rcases hca with rfl | rfl
  · left; exact ⟨rfl, by linear_combination heq⟩
  · right; exact ⟨rfl, by linear_combination heq⟩

/-- No 3-AP: `a + b = 2 * c` with `a, b, c ∈ A` forces `a = c ∧ b = c`. -/
private lemma no_3ap_of_valid_odd {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b c : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (heq : a + b = 2 * c) : a = c ∧ b = c := by
  by_cases hab : a = b
  · subst hab
    have h : a = c := mul_two_cancel hodd (by linear_combination heq)
    exact ⟨h, h⟩
  · exfalso
    have h := sidon_of_valid hv hc hc ha hb hab (by linear_combination -heq)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab (by rw [← h1, ← h2])

/-- Distinctness of pair differences in a valid odd set. -/
private lemma diff_inj_of_valid {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c ∧ b = d := by
  have hsum : a + d = c + b := by linear_combination heq
  by_cases hcb : c = b
  · subst hcb
    have h3 := no_3ap_of_valid_odd hodd hv ha hd hc (by linear_combination hsum)
    exact absurd h3.1 hab
  · rcases sidon_of_valid hv ha hd hc hb hcb hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2.symm⟩
    · exact absurd h1 hab

/-- No `2 * x + y = u + v + w` when `u, v, w` are distinct elements of `A`. -/
private lemma no_two_plus_one_eq_three {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {x y u v w : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv' : v ∈ A) (hw : w ∈ A)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (heq : 2 * x + y = u + v + w) : False := by
  classical
  let P : Multiset (ZMod N) := {x, x, y}
  let Q : Finset (ZMod N) := {u, v, w}
  have hP : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hQ : Q ⊆ A := by
    intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hQcard : #Q = 3 := by
    simp [Q, Finset.card_insert_of_notMem, huv, huw, hvw]
  have hQsum : ∑ z ∈ Q, z = u + v + w := by
    simp [Q, Finset.sum_insert, huv, huw, hvw]; ring
  have hPcard : P.card = #Q := by rw [hQcard]; simp [P]
  have hPsum : P.sum = ∑ z ∈ Q, z := by rw [hQsum]; simp [P]; linear_combination heq
  have hmeq := multiset_eq_of_valid hv P hP Q hQ hPcard hPsum
  have hcnt : P.count x = Q.val.count x := by rw [hmeq]
  have h1 : 2 ≤ P.count x := by
    simp [P]
  have h2 : Q.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup x
  omega

/-- No `4 * x = a + b + c + d` when `a, b, c, d` are 4 distinct elements of `A`. -/
private lemma no_four_eq_four_distinct {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {x a b c d : ZMod N} (hx : x ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : 4 * x = a + b + c + d) : False := by
  classical
  let P : Multiset (ZMod N) := {x, x, x, x}
  let Q : Finset (ZMod N) := {a, b, c, d}
  have hP : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz; rcases hz with rfl; exact hx
  have hQ : Q ⊆ A := by
    intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hQcard : #Q = 4 := by
    simp [Q, Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  have hQsum : ∑ z ∈ Q, z = a + b + c + d := by
    simp [Q, Finset.sum_insert, hab, hac, had, hbc, hbd, hcd]; ring
  have hPcard : P.card = #Q := by rw [hQcard]; simp [P]
  have hPsum : P.sum = ∑ z ∈ Q, z := by rw [hQsum]; simp [P]; linear_combination heq
  have hmeq := multiset_eq_of_valid hv P hP Q hQ hPcard hPsum
  have hcnt : P.count x = Q.val.count x := by rw [hmeq]
  have h1 : 4 ≤ P.count x := by simp [P]
  have h2 : Q.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup x
  omega

/-- Distinct `k`-subset sums of a valid set `A`: `#((A.powersetCard k).image sum) = (#A).choose k`. -/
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

/- Unconditional `U`-pair bound `≤ 3` -/

private lemma pair_cross_inter {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    {P1 Q1 P2 Q2 : Finset (ZMod N)}
    (hP1 : P1 ∈ A.powersetCard 2) (hQ1 : Q1 ∈ A.powersetCard 2)
    (hP2 : P2 ∈ A.powersetCard 2) (hQ2 : Q2 ∈ A.powersetCard 2)
    (hd1 : Disjoint P1 Q1) (hd2 : Disjoint P2 Q2)
    (hs1 : (∑ x ∈ Q1, x) - (∑ x ∈ P1, x) = d)
    (hs2 : (∑ x ∈ Q2, x) - (∑ x ∈ P2, x) = d)
    (hne : (P1, Q1) ≠ (P2, Q2)) :
    P1 ≠ P2 ∧ Q1 ≠ Q2 ∧ ¬ (P1 = Q2 ∧ Q1 = P2) ∧
    ¬ Disjoint P1 Q2 ∧ ¬ Disjoint P2 Q1 ∧
    (Disjoint P1 P2 ∨ Disjoint Q1 Q2) := by
  classical
  rw [Finset.mem_powersetCard] at hP1 hQ1 hP2 hQ2
  have hP12 : P1 ≠ P2 := by
    intro h; subst h
    have hq : ∑ x ∈ Q1, x = ∑ x ∈ Q2, x := by linear_combination hs1 - hs2
    have := subset_sum_inj hv 2 (Finset.mem_powersetCard.2 hQ1) (Finset.mem_powersetCard.2 hQ2) hq
    exact hne (Prod.ext rfl this)
  have hQ12 : Q1 ≠ Q2 := by
    intro h; subst h
    have hp : ∑ x ∈ P1, x = ∑ x ∈ P2, x := by linear_combination hs2 - hs1
    have := subset_sum_inj hv 2 (Finset.mem_powersetCard.2 hP1) (Finset.mem_powersetCard.2 hP2) hp
    exact hne (Prod.ext this rfl)
  have hnorev : ¬ (P1 = Q2 ∧ Q1 = P2) := by
    rintro ⟨rfl, rfl⟩
    have : 2 * d = 0 := by linear_combination -(hs1 + hs2)
    exact hd0 (mul_two_cancel hodd (by simpa using this))
  have hcross1 : ¬ Disjoint P1 Q2 := by
    intro hdj
    have hUsub : P1 ∪ Q2 ⊆ A := Finset.union_subset hP1.1 hQ2.1
    have hUcard : (P2.val + Q1.val).card = #(P1 ∪ Q2) := by
      rw [Finset.card_union_of_disjoint hdj, Multiset.card_add, Finset.card_val, Finset.card_val,
        hP1.2, hQ1.2, hP2.2, hQ2.2]
    have hUsum : (P2.val + Q1.val).sum = ∑ x ∈ P1 ∪ Q2, x := by
      rw [Finset.sum_union hdj, Multiset.sum_add, finset_val_sum, finset_val_sum]
      linear_combination hs1 - hs2
    have hmeq := multiset_eq_of_valid hv (P2.val + Q1.val)
      (fun x hx => by
        rw [Multiset.mem_add] at hx
        rcases hx with hx | hx
        · exact hP2.1 hx
        · exact hQ1.1 hx)
      (P1 ∪ Q2) hUsub hUcard hUsum
    have hsub : P1 ⊆ P2 := by
      intro x hx
      have hx' : x ∈ P2.val + Q1.val := by
        rw [hmeq]; exact Finset.mem_union_left Q2 hx
      rw [Multiset.mem_add] at hx'
      rcases hx' with hx' | hx'
      · exact hx'
      · exact absurd hx' (Finset.disjoint_left.1 hd1 hx)
    exact hP12 (Finset.eq_of_subset_of_card_le hsub (by rw [hP1.2, hP2.2]))
  have hcross2 : ¬ Disjoint P2 Q1 := by
    intro hdj
    have hUsub : P2 ∪ Q1 ⊆ A := Finset.union_subset hP2.1 hQ1.1
    have hUcard : (P1.val + Q2.val).card = #(P2 ∪ Q1) := by
      rw [Finset.card_union_of_disjoint hdj, Multiset.card_add, Finset.card_val, Finset.card_val,
        hP1.2, hQ1.2, hP2.2, hQ2.2]
    have hUsum : (P1.val + Q2.val).sum = ∑ x ∈ P2 ∪ Q1, x := by
      rw [Finset.sum_union hdj, Multiset.sum_add, finset_val_sum, finset_val_sum]
      linear_combination hs2 - hs1
    have hmeq := multiset_eq_of_valid hv (P1.val + Q2.val)
      (fun x hx => by
        rw [Multiset.mem_add] at hx
        rcases hx with hx | hx
        · exact hP1.1 hx
        · exact hQ2.1 hx)
      (P2 ∪ Q1) hUsub hUcard hUsum
    have hsub : P2 ⊆ P1 := by
      intro x hx
      have hx' : x ∈ P1.val + Q2.val := by
        rw [hmeq]; exact Finset.mem_union_left Q1 hx
      rw [Multiset.mem_add] at hx'
      rcases hx' with hx' | hx'
      · exact hx'
      · exact absurd hx' (Finset.disjoint_left.1 hd2 hx)
    exact hP12 (Finset.eq_of_subset_of_card_le hsub (by rw [hP2.2, hP1.2])).symm
  have hnoswap : Disjoint P1 P2 ∨ Disjoint Q1 Q2 := by
    by_contra h
    push Not at h
    rcases Finset.not_disjoint_iff.1 h.1 with ⟨a, ha1, ha2⟩
    rcases Finset.not_disjoint_iff.1 h.2 with ⟨u, hu1, hu2⟩
    obtain ⟨b, hb1, hab⟩ : ∃ b ∈ P1, b ≠ a := by
      have : 1 < #P1 := by omega
      rcases Finset.exists_mem_ne this a with ⟨b, hb1, hab⟩
      exact ⟨b, hb1, hab⟩
    obtain ⟨c, hc2, hac⟩ : ∃ c ∈ P2, c ≠ a := by
      have : 1 < #P2 := by omega
      rcases Finset.exists_mem_ne this a with ⟨c, hc2, hac⟩
      exact ⟨c, hc2, hac⟩
    obtain ⟨v, hv1, huv⟩ : ∃ v ∈ Q1, v ≠ u := by
      have : 1 < #Q1 := by omega
      rcases Finset.exists_mem_ne this u with ⟨v, hv1, huv⟩
      exact ⟨v, hv1, huv⟩
    obtain ⟨w, hw2, huw⟩ : ∃ w ∈ Q2, w ≠ u := by
      have : 1 < #Q2 := by omega
      rcases Finset.exists_mem_ne this u with ⟨w, hw2, huw⟩
      exact ⟨w, hw2, huw⟩
    have hP1eq : P1 = {a, b} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hab.symm, hP1.2]
    have hP2eq : P2 = {a, c} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hac.symm, hP2.2]
    have hQ1eq : Q1 = {u, v} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair huv.symm, hQ1.2]
    have hQ2eq : Q2 = {u, w} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair huw.symm, hQ2.2]
    have hbc : b ≠ c := by
      intro hbc; subst hbc; exact hP12 (by rw [hP1eq, hP2eq])
    -- From P1 ∩ Q2 ≠ ∅: a ∉ Q2 (since a ∈ P2 and hd2) and b ≠ u (since u ∈ Q1 and hd1) => b = w
    have hbw : b = w := by
      rcases Finset.not_disjoint_iff.1 hcross1 with ⟨x, hx1, hx2⟩
      rw [hP1eq] at hx1; rw [hQ2eq] at hx2; simp at hx1 hx2
      rcases hx1 with rfl | rfl
      · exact absurd (by rw [hQ2eq]; simp [hx2]) (Finset.disjoint_left.1 hd2 ha2)
      · rcases hx2 with rfl | rfl
        · exact absurd hu1 (Finset.disjoint_left.1 hd1 hb1)
        · rfl
    have hcv : c = v := by
      rcases Finset.not_disjoint_iff.1 hcross2 with ⟨x, hx2, hx1⟩
      rw [hP2eq] at hx2; rw [hQ1eq] at hx1; simp at hx1 hx2
      rcases hx2 with rfl | rfl
      · exact absurd (by rw [hQ1eq]; simp [hx1]) (Finset.disjoint_left.1 hd1 ha1)
      · rcases hx1 with rfl | rfl
        · exact absurd hu2 (Finset.disjoint_left.1 hd2 hc2)
        · rfl
    rw [hP1eq, hQ1eq, Finset.sum_pair hab.symm, Finset.sum_pair huv.symm] at hs1
    rw [hP2eq, hQ2eq, Finset.sum_pair hac.symm, Finset.sum_pair huw.symm] at hs2
    rw [← hcv] at hs1; rw [← hbw] at hs2
    have h2 : 2 * c = 2 * b := by linear_combination hs1 - hs2
    exact hbc (mul_two_cancel hodd h2).symm
  exact ⟨hP12, hQ12, hnorev, hcross1, hcross2, hnoswap⟩

private lemma pair_eq_of_mem_of_card_two {α : Type*} [DecidableEq α] {P : Finset α} {a : α}
    (hP : #P = 2) (ha : a ∈ P) : ∃ b, b ≠ a ∧ P = {a, b} := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < #P) a
  refine ⟨b, hba, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair hba.symm, hP]

private lemma u_pair_claim1_left {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    (h4 : 4 ≤ #S) {p0 p1 : Finset (ZMod N) × Finset (ZMod N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hne01 : p1 ≠ p0) :
    p1.1 ≠ p0.2 := by
  classical
  intro hpeq
  have h0 := hS p0 hp0
  have h1 := hS p1 hp1
  have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
    h0.2.2.2 h1.2.2.2 hne01.symm
  have hP0card : #p0.1 = 2 := (Finset.mem_powersetCard.1 h0.1).2
  have hQ1card : #p1.2 = 2 := (Finset.mem_powersetCard.1 h1.2.1).2
  rcases Finset.not_disjoint_iff.1 hci01.2.2.2.1 with ⟨a, haP0, haQ1⟩
  obtain ⟨b, hba, hP0eq⟩ := pair_eq_of_mem_of_card_two hP0card haP0
  obtain ⟨z, hza, hQ1eq⟩ := pair_eq_of_mem_of_card_two hQ1card haQ1
  have hbQ1 : b ∉ p1.2 := by
    intro hbQ1
    have hQ1eqP0 : p1.2 = p0.1 := by
      rw [hP0eq]
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hba.symm, hQ1card]
    exact hci01.2.2.1 ⟨hQ1eqP0.symm, hpeq.symm⟩
  have hS2card : 2 ≤ #((S.erase p0).erase p1) := by
    have h1' : 3 ≤ #(S.erase p0) := by rw [Finset.card_erase_of_mem hp0]; omega
    have hp1' : p1 ∈ S.erase p0 := Finset.mem_erase.2 ⟨hne01, hp1⟩
    rw [Finset.card_erase_of_mem hp1']; omega
  obtain ⟨p2, hp2, p3, hp3, hne23⟩ := Finset.one_lt_card.1 (by omega : 1 < #((S.erase p0).erase p1))
  have mem_b : ∀ p ∈ (S.erase p0).erase p1, b ∈ p.2 := by
    intro p hp
    have hnep1 : p ≠ p1 := (Finset.mem_erase.1 hp).1
    have hnep0 : p ≠ p0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).1
    have hpS : p ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).2
    have hgp := hS p hpS
    have hci0p := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 hgp.1 hgp.2.1 h0.2.2.1 hgp.2.2.1
      h0.2.2.2 hgp.2.2.2 hnep0.symm
    have hci1p := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 hgp.1 hgp.2.1 h1.2.2.1 hgp.2.2.1
      h1.2.2.2 hgp.2.2.2 hnep1.symm
    have hnd1p : ¬ Disjoint p1.1 p.1 := by
      rw [hpeq]; exact fun hd => hci0p.2.2.2.2.1 hd.symm
    have hdjQ : Disjoint p1.2 p.2 := hci1p.2.2.2.2.2.resolve_left hnd1p
    have ha_not : a ∉ p.2 := Finset.disjoint_left.1 hdjQ haQ1
    rcases Finset.not_disjoint_iff.1 hci0p.2.2.2.1 with ⟨x, hxP0, hxQ⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact absurd hxQ ha_not
    · exact hxQ
  have hb2 : b ∈ p2.2 := mem_b p2 hp2
  have hb3 : b ∈ p3.2 := mem_b p3 hp3
  have hp2S : p2 ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp2).2).2
  have hp3S : p3 ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).2
  have hnep20 : p2 ≠ p0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp2).2).1
  have hnep30 : p3 ≠ p0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).1
  have hnep21 : p2 ≠ p1 := (Finset.mem_erase.1 hp2).1
  have hnep31 : p3 ≠ p1 := (Finset.mem_erase.1 hp3).1
  have h2 := hS p2 hp2S
  have h3 := hS p3 hp3S
  have hci23 := pair_cross_inter hodd hv hd0 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1
    h2.2.2.2 h3.2.2.2 hne23
  have hdjP23 : Disjoint p2.1 p3.1 :=
    hci23.2.2.2.2.2.resolve_right (Finset.not_disjoint_iff.2 ⟨b, hb2, hb3⟩)
  have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
    h1.2.2.2 h2.2.2.2 hnep21.symm
  have hci13 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2.1 h3.2.2.1
    h1.2.2.2 h3.2.2.2 hnep31.symm
  have ha_in_one : a ∈ p2.1 ∨ a ∈ p3.1 := by
    rcases Finset.not_disjoint_iff.1 hci12.2.2.2.2.1 with ⟨x, hxP2, hxQ1⟩
    rcases Finset.not_disjoint_iff.1 hci13.2.2.2.2.1 with ⟨y, hyP3, hyQ1⟩
    rw [hQ1eq] at hxQ1 hyQ1; simp at hxQ1 hyQ1
    rcases hxQ1 with rfl | rfl
    · exact Or.inl hxP2
    · rcases hyQ1 with rfl | rfl
      · exact Or.inr hyP3
      · exact absurd hyP3 (Finset.disjoint_left.1 hdjP23 hxP2)
  rcases ha_in_one with ha2 | ha3
  · have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
      h0.2.2.2 h2.2.2.2 hnep20.symm
    have hdjQ02 : Disjoint p0.2 p2.2 :=
      hci02.2.2.2.2.2.resolve_left (Finset.not_disjoint_iff.2 ⟨a, haP0, ha2⟩)
    rw [← hpeq] at hdjQ02
    exact hci12.2.2.2.1 hdjQ02
  · have hci03 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h3.1 h3.2.1 h0.2.2.1 h3.2.2.1
      h0.2.2.2 h3.2.2.2 hnep30.symm
    have hdjQ03 : Disjoint p0.2 p3.2 :=
      hci03.2.2.2.2.2.resolve_left (Finset.not_disjoint_iff.2 ⟨a, haP0, ha3⟩)
    rw [← hpeq] at hdjQ03
    exact hci13.2.2.2.1 hdjQ03

private lemma u_pair_claim1_right {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    (h4 : 4 ≤ #S) {p0 p1 : Finset (ZMod N) × Finset (ZMod N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hne01 : p1 ≠ p0) :
    p1.2 ≠ p0.1 := by
  classical
  let Sw := S.image Prod.swap
  have hSw : ∀ p ∈ Sw, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = -d := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨⟨P, Q⟩, hq, rfl⟩
    have h := hS (P, Q) hq
    exact ⟨h.2.1, h.1, h.2.2.1.symm, by dsimp [Prod.swap]; linear_combination -h.2.2.2⟩
  have hSw4 : 4 ≤ #Sw := by
    rw [Finset.card_image_of_injective S Prod.swap_injective]; exact h4
  have hne : Prod.swap p1 ≠ Prod.swap p0 := fun h => hne01 (Prod.swap_injective h)
  exact u_pair_claim1_left hodd hv (neg_ne_zero.2 hd0) Sw hSw hSw4
    (Finset.mem_image_of_mem _ hp0) (Finset.mem_image_of_mem _ hp1) hne

private lemma u_pair_claim2 {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    (h4 : 4 ≤ #S) {p0 p1 : Finset (ZMod N) × Finset (ZMod N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hne01 : p1 ≠ p0) :
    ¬ (Disjoint p1.1 p0.1 ∧ Disjoint p1.2 p0.2) := by
  classical
  rintro ⟨hdjP, hdjQ⟩
  have h0 := hS p0 hp0
  have h1 := hS p1 hp1
  have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
    h0.2.2.2 h1.2.2.2 hne01.symm
  have hP0c : #p0.1 = 2 := (Finset.mem_powersetCard.1 h0.1).2
  have hQ0c : #p0.2 = 2 := (Finset.mem_powersetCard.1 h0.2.1).2
  have hP1c : #p1.1 = 2 := (Finset.mem_powersetCard.1 h1.1).2
  have hQ1c : #p1.2 = 2 := (Finset.mem_powersetCard.1 h1.2.1).2
  rcases Finset.not_disjoint_iff.1 hci01.2.2.2.2.1 with ⟨c, hcP1, hcQ0⟩
  rcases Finset.not_disjoint_iff.1 hci01.2.2.2.1 with ⟨a, haP0, haQ1⟩
  obtain ⟨e, hec, hQ0eq⟩ := pair_eq_of_mem_of_card_two hQ0c hcQ0
  obtain ⟨b, hba, hP0eq⟩ := pair_eq_of_mem_of_card_two hP0c haP0
  obtain ⟨w, hwc, hP1eq⟩ := pair_eq_of_mem_of_card_two hP1c hcP1
  obtain ⟨z, hza, hQ1eq⟩ := pair_eq_of_mem_of_card_two hQ1c haQ1
  have he_not_P1 : e ∉ p1.1 := by
    intro he
    have hEq : p1.1 = p0.2 := by
      rw [hQ0eq]; symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hec.symm, hP1c]
    exact u_pair_claim1_left hodd hv hd0 S hS h4 hp0 hp1 hne01 hEq
  have hb_not_Q1 : b ∉ p1.2 := by
    intro hb
    have hEq : p1.2 = p0.1 := by
      rw [hP0eq]; symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hba.symm, hQ1c]
    exact u_pair_claim1_right hodd hv hd0 S hS h4 hp0 hp1 hne01 hEq
  have hwb : w ≠ b := by
    intro h; subst h
    have hwP1 : w ∈ p1.1 := by rw [hP1eq]; simp
    have hwP0 : w ∈ p0.1 := by rw [hP0eq]; simp
    exact Finset.disjoint_left.1 hdjP hwP1 hwP0
  have hze : z ≠ e := by
    intro h; subst h
    have hzQ1 : z ∈ p1.2 := by rw [hQ1eq]; simp
    have hzQ0 : z ∈ p0.2 := by rw [hQ0eq]; simp
    exact Finset.disjoint_left.1 hdjQ hzQ1 hzQ0
  have he_not_bw : e ≠ b ∧ e ≠ w := by
    constructor
    · intro h; subst h
      have : e ∈ p0.1 := by rw [hP0eq]; simp
      exact Finset.disjoint_left.1 h0.2.2.1 this (by rw [hQ0eq]; simp)
    · intro h; subst h; exact he_not_P1 (by rw [hP1eq]; simp)
  have hz_not_bw : z ≠ b ∧ z ≠ w := by
    constructor
    · intro h; subst h; exact hb_not_Q1 (by rw [hQ1eq]; simp)
    · intro h; subst h
      have hzP1 : z ∈ p1.1 := by rw [hP1eq]; simp
      exact Finset.disjoint_left.1 h1.2.2.1 hzP1 (by rw [hQ1eq]; simp)
  have hdj_ez_bw : Disjoint ({e, z} : Finset (ZMod N)) ({b, w} : Finset (ZMod N)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact he_not_bw.1 rfl
    · exact he_not_bw.2 rfl
    · exact hz_not_bw.1 rfl
    · exact hz_not_bw.2 rfl
  have hS2card : 2 ≤ #((S.erase p0).erase p1) := by
    have h1' : 3 ≤ #(S.erase p0) := by rw [Finset.card_erase_of_mem hp0]; omega
    have hp1' : p1 ∈ S.erase p0 := Finset.mem_erase.2 ⟨hne01, hp1⟩
    rw [Finset.card_erase_of_mem hp1']; omega
  obtain ⟨p2, hp2, p3, hp3, hne23⟩ := Finset.one_lt_card.1 (by omega : 1 < #((S.erase p0).erase p1))
  have either_eq : ∀ p ∈ (S.erase p0).erase p1, p.2 = {b, w} ∨ p.1 = {e, z} := by
    intro p hp
    have hnep1 : p ≠ p1 := (Finset.mem_erase.1 hp).1
    have hnep0 : p ≠ p0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).1
    have hpS : p ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).2
    have hgp := hS p hpS
    have hPc : #p.1 = 2 := (Finset.mem_powersetCard.1 hgp.1).2
    have hQc : #p.2 = 2 := (Finset.mem_powersetCard.1 hgp.2.1).2
    have hci0p := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 hgp.1 hgp.2.1 h0.2.2.1 hgp.2.2.1
      h0.2.2.2 hgp.2.2.2 hnep0.symm
    have hci1p := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 hgp.1 hgp.2.1 h1.2.2.1 hgp.2.2.1
      h1.2.2.2 hgp.2.2.2 hnep1.symm
    by_cases hcP : c ∈ p.1
    · left
      have hdjQ1p : Disjoint p1.2 p.2 :=
        hci1p.2.2.2.2.2.resolve_left (Finset.not_disjoint_iff.2 ⟨c, hcP1, hcP⟩)
      have ha_not : a ∉ p.2 := Finset.disjoint_left.1 hdjQ1p haQ1
      have hc_not : c ∉ p.2 := Finset.disjoint_left.1 hgp.2.2.1 hcP
      have hbQ : b ∈ p.2 := by
        rcases Finset.not_disjoint_iff.1 hci0p.2.2.2.1 with ⟨x, hxP0, hxQ⟩
        rw [hP0eq] at hxP0; simp at hxP0
        rcases hxP0 with rfl | rfl
        · exact absurd hxQ ha_not
        · exact hxQ
      have hwQ : w ∈ p.2 := by
        rcases Finset.not_disjoint_iff.1 hci1p.2.2.2.1 with ⟨x, hxP1, hxQ⟩
        rw [hP1eq] at hxP1; simp at hxP1
        rcases hxP1 with rfl | rfl
        · exact absurd hxQ hc_not
        · exact hxQ
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hwb.symm, hQc]
    · by_cases haP : a ∈ p.1
      · left
        have hdjQ0p : Disjoint p0.2 p.2 :=
          hci0p.2.2.2.2.2.resolve_left (Finset.not_disjoint_iff.2 ⟨a, haP0, haP⟩)
        have hc_not : c ∉ p.2 := Finset.disjoint_left.1 hdjQ0p hcQ0
        have ha_not : a ∉ p.2 := Finset.disjoint_left.1 hgp.2.2.1 haP
        have hbQ : b ∈ p.2 := by
          rcases Finset.not_disjoint_iff.1 hci0p.2.2.2.1 with ⟨x, hxP0, hxQ⟩
          rw [hP0eq] at hxP0; simp at hxP0
          rcases hxP0 with rfl | rfl
          · exact absurd hxQ ha_not
          · exact hxQ
        have hwQ : w ∈ p.2 := by
          rcases Finset.not_disjoint_iff.1 hci1p.2.2.2.1 with ⟨x, hxP1, hxQ⟩
          rw [hP1eq] at hxP1; simp at hxP1
          rcases hxP1 with rfl | rfl
          · exact absurd hxQ hc_not
          · exact hxQ
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hwb.symm, hQc]
      · right
        have heP : e ∈ p.1 := by
          rcases Finset.not_disjoint_iff.1 hci0p.2.2.2.2.1 with ⟨x, hxP, hxQ0⟩
          rw [hQ0eq] at hxQ0; simp at hxQ0
          rcases hxQ0 with rfl | rfl
          · exact absurd hxP hcP
          · exact hxP
        have hzP : z ∈ p.1 := by
          rcases Finset.not_disjoint_iff.1 hci1p.2.2.2.2.1 with ⟨x, hxP, hxQ1⟩
          rw [hQ1eq] at hxQ1; simp at hxQ1
          rcases hxQ1 with rfl | rfl
          · exact absurd hxP haP
          · exact hxP
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hze.symm, hPc]
  have hp2S : p2 ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp2).2).2
  have hp3S : p3 ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).2
  have h2 := hS p2 hp2S
  have h3 := hS p3 hp3S
  have hci23 := pair_cross_inter hodd hv hd0 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1
    h2.2.2.2 h3.2.2.2 hne23
  rcases either_eq p2 hp2 with h2Q | h2P <;> rcases either_eq p3 hp3 with h3Q | h3P
  · exact hci23.2.1 (by rw [h2Q, h3Q])
  · exact hci23.2.2.2.2.1 (by rw [h3P, h2Q]; exact hdj_ez_bw)
  · exact hci23.2.2.2.1 (by rw [h2P, h3Q]; exact hdj_ez_bw)
  · exact hci23.1 (by rw [h2P, h3P])

private lemma u_pair_no_two_A_one_B {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    {p0 p1 p2 p3 : Finset (ZMod N) × Finset (ZMod N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hp2 : p2 ∈ S) (hp3 : p3 ∈ S)
    (h01 : p1 ≠ p0) (h02 : p2 ≠ p0) (h03 : p3 ≠ p0)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1A : ¬ Disjoint p1.1 p0.1 ∧ Disjoint p1.2 p0.2)
    (h2A : ¬ Disjoint p2.1 p0.1 ∧ Disjoint p2.2 p0.2)
    (h3B : Disjoint p3.1 p0.1 ∧ ¬ Disjoint p3.2 p0.2) : False := by
  classical
  have h0 := hS p0 hp0
  have h1 := hS p1 hp1
  have h2 := hS p2 hp2
  have h3 := hS p3 hp3
  have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1 h0.2.2.2 h1.2.2.2 h01.symm
  have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1 h0.2.2.2 h2.2.2.2 h02.symm
  have hci03 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h3.1 h3.2.1 h0.2.2.1 h3.2.2.1 h0.2.2.2 h3.2.2.2 h03.symm
  have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1 h1.2.2.2 h2.2.2.2 h12
  have hci13 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2.1 h3.2.2.1 h1.2.2.2 h3.2.2.2 h13
  have hci23 := pair_cross_inter hodd hv hd0 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1 h2.2.2.2 h3.2.2.2 h23
  have hP0c : #p0.1 = 2 := (Finset.mem_powersetCard.1 h0.1).2
  have hQ0c : #p0.2 = 2 := (Finset.mem_powersetCard.1 h0.2.1).2
  have hP1c : #p1.1 = 2 := (Finset.mem_powersetCard.1 h1.1).2
  have hQ1c : #p1.2 = 2 := (Finset.mem_powersetCard.1 h1.2.1).2
  have hP2c : #p2.1 = 2 := (Finset.mem_powersetCard.1 h2.1).2
  have hQ2c : #p2.2 = 2 := (Finset.mem_powersetCard.1 h2.2.1).2
  have hP3c : #p3.1 = 2 := (Finset.mem_powersetCard.1 h3.1).2
  have hQ3c : #p3.2 = 2 := (Finset.mem_powersetCard.1 h3.2.1).2
  rcases Finset.not_disjoint_iff.1 h1A.1 with ⟨a, haP1, haP0⟩
  obtain ⟨b, hba, hP0eq⟩ := pair_eq_of_mem_of_card_two hP0c haP0
  have hbP0 : b ∈ p0.1 := by rw [hP0eq]; simp
  have ha_not_Q1 : a ∉ p1.2 := Finset.disjoint_left.1 h1.2.2.1 haP1
  have hbQ1 : b ∈ p1.2 := by
    rcases Finset.not_disjoint_iff.1 hci01.2.2.2.1 with ⟨x, hxP0, hxQ1⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact absurd hxQ1 ha_not_Q1
    · exact hxQ1
  -- p2 cannot also contain a in p2.1 (else b ∈ p2.2 and no_swap(p1,p2) fails)
  have ha_not_P2 : a ∉ p2.1 := by
    intro haP2
    have ha_not_Q2 : a ∉ p2.2 := Finset.disjoint_left.1 h2.2.2.1 haP2
    have hbQ2 : b ∈ p2.2 := by
      rcases Finset.not_disjoint_iff.1 hci02.2.2.2.1 with ⟨x, hxP0, hxQ2⟩
      rw [hP0eq] at hxP0; simp at hxP0
      rcases hxP0 with rfl | rfl
      · exact absurd hxQ2 ha_not_Q2
      · exact hxQ2
    rcases hci12.2.2.2.2.2 with hdjP | hdjQ
    · exact Finset.disjoint_left.1 hdjP haP1 haP2
    · exact Finset.disjoint_left.1 hdjQ hbQ1 hbQ2
  have hbP2 : b ∈ p2.1 := by
    rcases Finset.not_disjoint_iff.1 h2A.1 with ⟨x, hxP2, hxP0⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact absurd hxP2 ha_not_P2
    · exact hxP2
  have hb_not_Q2 : b ∉ p2.2 := Finset.disjoint_left.1 h2.2.2.1 hbP2
  have haQ2 : a ∈ p2.2 := by
    rcases Finset.not_disjoint_iff.1 hci02.2.2.2.1 with ⟨x, hxP0, hxQ2⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact hxQ2
    · exact absurd hxQ2 hb_not_Q2
  rcases Finset.not_disjoint_iff.1 hci01.2.2.2.2.1 with ⟨c, hcP1, hcQ0⟩
  obtain ⟨e, hec, hQ0eq⟩ := pair_eq_of_mem_of_card_two hQ0c hcQ0
  have heQ0 : e ∈ p0.2 := by rw [hQ0eq]; simp
  obtain ⟨w1, hw1b, hQ1eq⟩ := pair_eq_of_mem_of_card_two hQ1c hbQ1
  obtain ⟨w2, hw2a, hQ2eq⟩ := pair_eq_of_mem_of_card_two hQ2c haQ2
  have hw1Q1 : w1 ∈ p1.2 := by rw [hQ1eq]; simp
  have hw2Q2 : w2 ∈ p2.2 := by rw [hQ2eq]; simp
  have ha_not_P3 : a ∉ p3.1 := Finset.disjoint_right.1 h3B.1 haP0
  have hb_not_P3 : b ∉ p3.1 := Finset.disjoint_right.1 h3B.1 hbP0
  have hw1P3 : w1 ∈ p3.1 := by
    rcases Finset.not_disjoint_iff.1 hci13.2.2.2.2.1 with ⟨x, hxP3, hxQ1⟩
    rw [hQ1eq] at hxQ1; simp at hxQ1
    rcases hxQ1 with rfl | rfl
    · exact absurd hxP3 hb_not_P3
    · exact hxP3
  have hw2P3 : w2 ∈ p3.1 := by
    rcases Finset.not_disjoint_iff.1 hci23.2.2.2.2.1 with ⟨x, hxP3, hxQ2⟩
    rw [hQ2eq] at hxQ2; simp at hxQ2
    rcases hxQ2 with rfl | rfl
    · exact absurd hxP3 ha_not_P3
    · exact hxP3
  rcases Finset.not_disjoint_iff.1 hci03.2.2.2.2.1 with ⟨x0, hx0P3, hx0Q0⟩
  have hw1_ne_x0 : w1 ≠ x0 := fun h => by subst h; exact Finset.disjoint_left.1 h1A.2 hw1Q1 hx0Q0
  have hw2_ne_x0 : w2 ≠ x0 := fun h => by subst h; exact Finset.disjoint_left.1 h2A.2 hw2Q2 hx0Q0
  have hw_eq : w1 = w2 := by
    obtain ⟨y, hyx0, hP3eq'⟩ := pair_eq_of_mem_of_card_two hP3c hx0P3
    have h1y : w1 = y := by
      have : w1 ∈ ({x0, y} : Finset (ZMod N)) := by rw [← hP3eq']; exact hw1P3
      simp at this; exact this.resolve_left hw1_ne_x0
    have h2y : w2 = y := by
      have : w2 ∈ ({x0, y} : Finset (ZMod N)) := by rw [← hP3eq']; exact hw2P3
      simp at this; exact this.resolve_left hw2_ne_x0
    rw [h1y, h2y]
  subst hw_eq
  -- Now w1 ∈ Q1 ∩ Q2 ⇒ Disjoint P1 P2!
  have hdjP12 : Disjoint p1.1 p2.1 :=
    hci12.2.2.2.2.2.resolve_right (Finset.not_disjoint_iff.2 ⟨w1, hw1Q1, hw2Q2⟩)
  have hac : a ≠ c := fun h => by subst h; exact Finset.disjoint_left.1 h0.2.2.1 haP0 hcQ0
  have hae : a ≠ e := fun h => by subst h; exact Finset.disjoint_left.1 h0.2.2.1 haP0 heQ0
  have hbc : b ≠ c := fun h => by subst h; exact Finset.disjoint_left.1 h0.2.2.1 hbP0 hcQ0
  have hbe : b ≠ e := fun h => by subst h; exact Finset.disjoint_left.1 h0.2.2.1 hbP0 heQ0
  have hcw1 : c ≠ w1 := fun h => by subst h; exact Finset.disjoint_left.1 h1A.2 hw1Q1 hcQ0
  have hew1 : e ≠ w1 := fun h => by subst h; exact Finset.disjoint_left.1 h1A.2 hw1Q1 heQ0
  have hP1eq : p1.1 = {a, c} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hac, hP1c]
  have hc_not_P2 : c ∉ p2.1 := Finset.disjoint_left.1 hdjP12 hcP1
  have heP2 : e ∈ p2.1 := by
    rcases Finset.not_disjoint_iff.1 hci02.2.2.2.2.1 with ⟨x, hxP2, hxQ0⟩
    rw [hQ0eq] at hxQ0; simp at hxQ0
    rcases hxQ0 with rfl | rfl
    · exact absurd hxP2 hc_not_P2
    · exact hxP2
  have hP2eq : p2.1 = {b, e} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hbe, hP2c]
  have haA : a ∈ A := (Finset.mem_powersetCard.1 h0.1).1 haP0
  have hbA : b ∈ A := (Finset.mem_powersetCard.1 h0.1).1 hbP0
  have hcA : c ∈ A := (Finset.mem_powersetCard.1 h0.2.1).1 hcQ0
  have heA : e ∈ A := (Finset.mem_powersetCard.1 h0.2.1).1 heQ0
  have hwA : w1 ∈ A := (Finset.mem_powersetCard.1 h1.2.1).1 hw1Q1
  have hs0 : (c + e) - (a + b) = d := by
    have := h0.2.2.2; rw [hP0eq, hQ0eq, Finset.sum_pair hba.symm, Finset.sum_pair hec.symm] at this; exact this
  have hs1 : (b + w1) - (a + c) = d := by
    have := h1.2.2.2; rw [hP1eq, hQ1eq, Finset.sum_pair hac, Finset.sum_pair hw1b.symm] at this; exact this
  have hs2 : (a + w1) - (b + e) = d := by
    have := h2.2.2.2; rw [hP2eq, hQ2eq, Finset.sum_pair hbe, Finset.sum_pair hw2a.symm] at this; exact this
  -- Split x0 ∈ {c, e}
  rw [hQ0eq] at hx0Q0; simp at hx0Q0
  rcases hx0Q0 with hx0c | hx0e
  · -- x0 = c: P3 = {c, w1}, Q3 = {a, e}
    have hcP3 : c ∈ p3.1 := hx0c ▸ hx0P3
    have hP3eq : p3.1 = {c, w1} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hcw1, hP3c]
    have hc_not_Q3 : c ∉ p3.2 := Finset.disjoint_left.1 h3.2.2.1 hcP3
    have heQ3 : e ∈ p3.2 := by
      rcases Finset.not_disjoint_iff.1 h3B.2 with ⟨x, hxQ3, hxQ0⟩
      rw [hQ0eq] at hxQ0; simp at hxQ0
      rcases hxQ0 with rfl | rfl
      · exact absurd hxQ3 hc_not_Q3
      · exact hxQ3
    have haQ3 : a ∈ p3.2 := by
      rcases Finset.not_disjoint_iff.1 hci13.2.2.2.1 with ⟨x, hxP1, hxQ3⟩
      rw [hP1eq] at hxP1; simp at hxP1
      rcases hxP1 with rfl | rfl
      · exact hxQ3
      · exact absurd hxQ3 hc_not_Q3
    have hQ3eq : p3.2 = {a, e} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hae, hQ3c]
    have hs3 : (a + e) - (c + w1) = d := by
      have := h3.2.2.2; rw [hP3eq, hQ3eq, Finset.sum_pair hcw1, Finset.sum_pair hae] at this; exact this
    exact no_four_eq_four_distinct hv haA hbA hcA heA hwA
      hbc hbe hw1b.symm hec.symm hcw1 hew1 (by linear_combination -hs0 - hs1 + hs2 + hs3)
  · -- x0 = e: P3 = {e, w1}, Q3 = {b, c}
    have heP3 : e ∈ p3.1 := hx0e ▸ hx0P3
    have hP3eq : p3.1 = {e, w1} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hew1, hP3c]
    have he_not_Q3 : e ∉ p3.2 := Finset.disjoint_left.1 h3.2.2.1 heP3
    have hcQ3 : c ∈ p3.2 := by
      rcases Finset.not_disjoint_iff.1 h3B.2 with ⟨x, hxQ3, hxQ0⟩
      rw [hQ0eq] at hxQ0; simp at hxQ0
      rcases hxQ0 with rfl | rfl
      · exact hxQ3
      · exact absurd hxQ3 he_not_Q3
    have hbQ3 : b ∈ p3.2 := by
      rcases Finset.not_disjoint_iff.1 hci23.2.2.2.1 with ⟨x, hxP2, hxQ3⟩
      rw [hP2eq] at hxP2; simp at hxP2
      rcases hxP2 with rfl | rfl
      · exact hxQ3
      · exact absurd hxQ3 he_not_Q3
    have hQ3eq : p3.2 = {b, c} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hbc, hQ3c]
    have hs3 : (b + c) - (e + w1) = d := by
      have := h3.2.2.2; rw [hP3eq, hQ3eq, Finset.sum_pair hew1, Finset.sum_pair hbc] at this; exact this
    exact no_four_eq_four_distinct hv hbA haA hcA heA hwA
      hac hae hw2a.symm hec.symm hcw1 hew1 (by linear_combination -hs0 + hs1 - hs2 + hs3)

/-- Unconditional `U`-pair bound: at most 3 disjoint 2-subset pairs can have the same nonzero difference `d`. -/
private lemma u_pair_le_three {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d) :
    #S ≤ 3 := by
  classical
  by_contra hlt
  have h4 : 4 ≤ #S := by omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.1 (by omega : 0 < #S)
  have h0 := hS p0 hp0
  let S' := S.erase p0
  have hS'card : 3 ≤ #S' := by rw [Finset.card_erase_of_mem hp0]; omega
  let SA := S'.filter (fun p => ¬ Disjoint p.1 p0.1)
  let SB := S'.filter (fun p => Disjoint p.1 p0.1)
  have hAB : #SA + #SB = #S' := by
    have h := Finset.card_filter_add_card_filter_not (s := S') (fun p => ¬ Disjoint p.1 p0.1)
    have e : (S'.filter fun p => ¬ ¬ Disjoint p.1 p0.1) = SB :=
      Finset.filter_congr (fun _ _ => not_not)
    rw [e] at h; exact h
  have hSA_prop : ∀ p ∈ SA, ¬ Disjoint p.1 p0.1 ∧ Disjoint p.2 p0.2 := by
    intro p hp
    have hpS' := (Finset.mem_filter.1 hp).1
    have hnd := (Finset.mem_filter.1 hp).2
    have hne : p ≠ p0 := (Finset.mem_erase.1 hpS').1
    have hpS : p ∈ S := (Finset.mem_erase.1 hpS').2
    have hgp := hS p hpS
    have hci := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 hgp.1 hgp.2.1 h0.2.2.1 hgp.2.2.1
      h0.2.2.2 hgp.2.2.2 hne.symm
    exact ⟨hnd, (hci.2.2.2.2.2.resolve_left (fun h => hnd h.symm)).symm⟩
  have hSB_prop : ∀ p ∈ SB, Disjoint p.1 p0.1 ∧ ¬ Disjoint p.2 p0.2 := by
    intro p hp
    have hpS' := (Finset.mem_filter.1 hp).1
    have hdj := (Finset.mem_filter.1 hp).2
    have hne : p ≠ p0 := (Finset.mem_erase.1 hpS').1
    have hpS : p ∈ S := (Finset.mem_erase.1 hpS').2
    exact ⟨hdj, fun hdjQ => u_pair_claim2 hodd hv hd0 S hS h4 hp0 hpS hne ⟨hdj, hdjQ⟩⟩
  -- #SA ≤ 2: inject each p ∈ SA into p0.1 (no two share an element of p0.1)
  have hSA_le2 : #SA ≤ 2 := by
    have hP0c : #p0.1 = 2 := (Finset.mem_powersetCard.1 h0.1).2
    have hneP0 : p0.1.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, haP0⟩ := hneP0
    obtain ⟨b, hba, hP0eq⟩ := pair_eq_of_mem_of_card_two hP0c haP0
    let SAa := SA.filter (fun p => a ∈ p.1)
    let SAb := SA.filter (fun p => a ∉ p.1)
    have hsplit : #SAa + #SAb = #SA := Finset.card_filter_add_card_filter_not _
    have hSAa_le1 : #SAa ≤ 1 := by
      by_contra h
      obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SAa)
      have ha1 : a ∈ p1.1 := (Finset.mem_filter.1 hp1).2
      have ha2 : a ∈ p2.1 := (Finset.mem_filter.1 hp2).2
      have hp1S' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).1
      have hp2S' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp2).1).1
      have h1 := hS p1 (Finset.mem_erase.1 hp1S').2
      have h2 := hS p2 (Finset.mem_erase.1 hp2S').2
      have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
        h0.2.2.2 h1.2.2.2 (Finset.mem_erase.1 hp1S').1.symm
      have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
        h0.2.2.2 h2.2.2.2 (Finset.mem_erase.1 hp2S').1.symm
      have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
        h1.2.2.2 h2.2.2.2 hne12
      have hb1 : b ∈ p1.2 := by
        rcases Finset.not_disjoint_iff.1 hci01.2.2.2.1 with ⟨x, hx0, hx1⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx1 (Finset.disjoint_left.1 h1.2.2.1 ha1)
        · exact hx1
      have hb2 : b ∈ p2.2 := by
        rcases Finset.not_disjoint_iff.1 hci02.2.2.2.1 with ⟨x, hx0, hx2⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx2 (Finset.disjoint_left.1 h2.2.2.1 ha2)
        · exact hx2
      rcases hci12.2.2.2.2.2 with hdjP | hdjQ
      · exact Finset.disjoint_left.1 hdjP ha1 ha2
      · exact Finset.disjoint_left.1 hdjQ hb1 hb2
    have hSAb_le1 : #SAb ≤ 1 := by
      by_contra h
      obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SAb)
      have ha1 : a ∉ p1.1 := (Finset.mem_filter.1 hp1).2
      have ha2 : a ∉ p2.1 := (Finset.mem_filter.1 hp2).2
      have hp1SA := (Finset.mem_filter.1 hp1).1
      have hp2SA := (Finset.mem_filter.1 hp2).1
      have hb1P : b ∈ p1.1 := by
        rcases Finset.not_disjoint_iff.1 (hSA_prop p1 hp1SA).1 with ⟨x, hx1, hx0⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx1 ha1
        · exact hx1
      have hb2P : b ∈ p2.1 := by
        rcases Finset.not_disjoint_iff.1 (hSA_prop p2 hp2SA).1 with ⟨x, hx2, hx0⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx2 ha2
        · exact hx2
      have hp1S' := (Finset.mem_filter.1 hp1SA).1
      have hp2S' := (Finset.mem_filter.1 hp2SA).1
      have h1 := hS p1 (Finset.mem_erase.1 hp1S').2
      have h2 := hS p2 (Finset.mem_erase.1 hp2S').2
      have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
        h0.2.2.2 h1.2.2.2 (Finset.mem_erase.1 hp1S').1.symm
      have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
        h0.2.2.2 h2.2.2.2 (Finset.mem_erase.1 hp2S').1.symm
      have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
        h1.2.2.2 h2.2.2.2 hne12
      have ha1Q : a ∈ p1.2 := by
        rcases Finset.not_disjoint_iff.1 hci01.2.2.2.1 with ⟨x, hx0, hx1⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact hx1
        · exact absurd hx1 (Finset.disjoint_left.1 h1.2.2.1 hb1P)
      have ha2Q : a ∈ p2.2 := by
        rcases Finset.not_disjoint_iff.1 hci02.2.2.2.1 with ⟨x, hx0, hx2⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact hx2
        · exact absurd hx2 (Finset.disjoint_left.1 h2.2.2.1 hb2P)
      rcases hci12.2.2.2.2.2 with hdjP | hdjQ
      · exact Finset.disjoint_left.1 hdjP hb1P hb2P
      · exact Finset.disjoint_left.1 hdjQ ha1Q ha2Q
    omega
  -- Split: either 2 ≤ #SA (and 1 ≤ #SB) or 2 ≤ #SB (and 1 ≤ #SA)
  by_cases hA2 : 2 ≤ #SA
  · have hB1 : 1 ≤ #SB := by omega
    obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SA)
    obtain ⟨p3, hp3⟩ := Finset.card_pos.1 (by omega : 0 < #SB)
    have hp1S' := (Finset.mem_filter.1 hp1).1
    have hp2S' := (Finset.mem_filter.1 hp2).1
    have hp3S' := (Finset.mem_filter.1 hp3).1
    have h13 : p1 ≠ p3 := fun h => by
      subst h; exact (hSA_prop p1 hp1).1 (hSB_prop p1 hp3).1
    have h23 : p2 ≠ p3 := fun h => by
      subst h; exact (hSA_prop p2 hp2).1 (hSB_prop p2 hp3).1
    exact u_pair_no_two_A_one_B hodd hv hd0 S hS hp0
      (Finset.mem_erase.1 hp1S').2 (Finset.mem_erase.1 hp2S').2 (Finset.mem_erase.1 hp3S').2
      (Finset.mem_erase.1 hp1S').1 (Finset.mem_erase.1 hp2S').1 (Finset.mem_erase.1 hp3S').1
      hne12 h13 h23 (hSA_prop p1 hp1) (hSA_prop p2 hp2) (hSB_prop p3 hp3)
  · -- #SA ≤ 1, so #SB ≥ 2; actually check if #SB ≥ 3 -> impossible by same swap argument!
    -- Even better: if #SA = 0, then #SB ≥ 3, impossible by #SA_swap ≤ 2!
    have hSB_le2 : #SB ≤ 2 := by
      have hQ0c : #p0.2 = 2 := (Finset.mem_powersetCard.1 h0.2.1).2
      obtain ⟨c, hcQ0⟩ := Finset.card_pos.1 (by omega : 0 < #p0.2)
      obtain ⟨e, hec, hQ0eq⟩ := pair_eq_of_mem_of_card_two hQ0c hcQ0
      let SBc := SB.filter (fun p => c ∈ p.2)
      let SBe := SB.filter (fun p => c ∉ p.2)
      have hsplit : #SBc + #SBe = #SB := Finset.card_filter_add_card_filter_not _
      have hSBc_le1 : #SBc ≤ 1 := by
        by_contra h
        obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SBc)
        have hc1 : c ∈ p1.2 := (Finset.mem_filter.1 hp1).2
        have hc2 : c ∈ p2.2 := (Finset.mem_filter.1 hp2).2
        have hp1S' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).1
        have hp2S' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp2).1).1
        have h1 := hS p1 (Finset.mem_erase.1 hp1S').2
        have h2 := hS p2 (Finset.mem_erase.1 hp2S').2
        have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
          h0.2.2.2 h1.2.2.2 (Finset.mem_erase.1 hp1S').1.symm
        have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
          h0.2.2.2 h2.2.2.2 (Finset.mem_erase.1 hp2S').1.symm
        have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
          h1.2.2.2 h2.2.2.2 hne12
        have he1 : e ∈ p1.1 := by
          rcases Finset.not_disjoint_iff.1 hci01.2.2.2.2.1 with ⟨x, hx1, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx1 (Finset.disjoint_right.1 h1.2.2.1 hc1)
          · exact hx1
        have he2 : e ∈ p2.1 := by
          rcases Finset.not_disjoint_iff.1 hci02.2.2.2.2.1 with ⟨x, hx2, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx2 (Finset.disjoint_right.1 h2.2.2.1 hc2)
          · exact hx2
        rcases hci12.2.2.2.2.2 with hdjP | hdjQ
        · exact Finset.disjoint_left.1 hdjP he1 he2
        · exact Finset.disjoint_left.1 hdjQ hc1 hc2
      have hSBe_le1 : #SBe ≤ 1 := by
        by_contra h
        obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SBe)
        have hc1 : c ∉ p1.2 := (Finset.mem_filter.1 hp1).2
        have hc2 : c ∉ p2.2 := (Finset.mem_filter.1 hp2).2
        have hp1SB := (Finset.mem_filter.1 hp1).1
        have hp2SB := (Finset.mem_filter.1 hp2).1
        have he1Q : e ∈ p1.2 := by
          rcases Finset.not_disjoint_iff.1 (hSB_prop p1 hp1SB).2 with ⟨x, hx1, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx1 hc1
          · exact hx1
        have he2Q : e ∈ p2.2 := by
          rcases Finset.not_disjoint_iff.1 (hSB_prop p2 hp2SB).2 with ⟨x, hx2, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx2 hc2
          · exact hx2
        have hp1S' := (Finset.mem_filter.1 hp1SB).1
        have hp2S' := (Finset.mem_filter.1 hp2SB).1
        have h1 := hS p1 (Finset.mem_erase.1 hp1S').2
        have h2 := hS p2 (Finset.mem_erase.1 hp2S').2
        have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
          h0.2.2.2 h1.2.2.2 (Finset.mem_erase.1 hp1S').1.symm
        have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
          h0.2.2.2 h2.2.2.2 (Finset.mem_erase.1 hp2S').1.symm
        have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
          h1.2.2.2 h2.2.2.2 hne12
        have hc1P : c ∈ p1.1 := by
          rcases Finset.not_disjoint_iff.1 hci01.2.2.2.2.1 with ⟨x, hx1, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact hx1
          · exact absurd hx1 (Finset.disjoint_right.1 h1.2.2.1 he1Q)
        have hc2P : c ∈ p2.1 := by
          rcases Finset.not_disjoint_iff.1 hci02.2.2.2.2.1 with ⟨x, hx2, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact hx2
          · exact absurd hx2 (Finset.disjoint_right.1 h2.2.2.1 he2Q)
        rcases hci12.2.2.2.2.2 with hdjP | hdjQ
        · exact Finset.disjoint_left.1 hdjP hc1P hc2P
        · exact Finset.disjoint_left.1 hdjQ he1Q he2Q
      omega
    have hB2 : 2 ≤ #SB := by omega
    have hA1 : 1 ≤ #SA := by omega
    obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SB)
    obtain ⟨p3, hp3⟩ := Finset.card_pos.1 (by omega : 0 < #SA)
    have hp1S' := (Finset.mem_filter.1 hp1).1
    have hp2S' := (Finset.mem_filter.1 hp2).1
    have hp3S' := (Finset.mem_filter.1 hp3).1
    let Sw := S.image Prod.swap
    have hSw : ∀ p ∈ Sw, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
        Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = -d := by
      intro p hp
      rcases Finset.mem_image.1 hp with ⟨⟨P, Q⟩, hq, rfl⟩
      have h := hS (P, Q) hq
      exact ⟨h.2.1, h.1, h.2.2.1.symm, by dsimp [Prod.swap]; linear_combination -h.2.2.2⟩
    have h13 : p1 ≠ p3 := fun h => by
      subst h; exact (hSA_prop p1 hp3).1 (hSB_prop p1 hp1).1
    have h23 : p2 ≠ p3 := fun h => by
      subst h; exact (hSA_prop p2 hp3).1 (hSB_prop p2 hp2).1
    exact u_pair_no_two_A_one_B hodd hv (neg_ne_zero.2 hd0) Sw hSw
      (Finset.mem_image_of_mem _ hp0)
      (Finset.mem_image_of_mem _ (Finset.mem_erase.1 hp1S').2)
      (Finset.mem_image_of_mem _ (Finset.mem_erase.1 hp2S').2)
      (Finset.mem_image_of_mem _ (Finset.mem_erase.1 hp3S').2)
      (fun h => (Finset.mem_erase.1 hp1S').1 (Prod.swap_injective h))
      (fun h => (Finset.mem_erase.1 hp2S').1 (Prod.swap_injective h))
      (fun h => (Finset.mem_erase.1 hp3S').1 (Prod.swap_injective h))
      (fun h => hne12 (Prod.swap_injective h))
      (fun h => h13 (Prod.swap_injective h))
      (fun h => h23 (Prod.swap_injective h))
      ⟨(hSB_prop p1 hp1).2, (hSB_prop p1 hp1).1⟩
      ⟨(hSB_prop p2 hp2).2, (hSB_prop p2 hp2).1⟩
      ⟨(hSA_prop p3 hp3).2, (hSA_prop p3 hp3).1⟩

private lemma self_multiset_repr {N : ℕ} (A : Finset (ZMod N)) :
    ∀ x ∈ A, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = 1 ∧ P.sum = x := by
  intro x hx
  exact ⟨{x}, fun a ha => (Multiset.mem_singleton.1 ha) ▸ hx, by simp, by simp⟩

private lemma add_multiset_repr {N : ℕ} {A X Y : Finset (ZMod N)} {k1 k2 : ℕ}
    (hX : ∀ x ∈ X, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k1 ∧ P.sum = x)
    (hY : ∀ y ∈ Y, ∃ Q : Multiset (ZMod N), (∀ a ∈ Q, a ∈ A) ∧ Q.card = k2 ∧ Q.sum = y) :
    ∀ z ∈ X + Y, ∃ R : Multiset (ZMod N), (∀ a ∈ R, a ∈ A) ∧ R.card = k1 + k2 ∧ R.sum = z := by
  intro z hz
  rcases Finset.mem_add.1 hz with ⟨x, hx, y, hy, rfl⟩
  rcases hX x hx with ⟨P, hP, hPc, hPs⟩
  rcases hY y hy with ⟨Q, hQ, hQc, hQs⟩
  refine ⟨P + Q, fun a ha => ?_, by rw [Multiset.card_add, hPc, hQc],
    by rw [Multiset.sum_add, hPs, hQs]⟩
  rw [Multiset.mem_add] at ha
  rcases ha with ha | ha
  · exact hP a ha
  · exact hQ a ha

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

private lemma bonferroni_k3 {α β : Type*} [DecidableEq α] [DecidableEq β]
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
    · simp only [Nat.add_sub_cancel]; nlinarith

private lemma bonferroni_k4 {α β : Type*} [DecidableEq α] [DecidableEq β]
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

private lemma card_inter_S_le_of_U {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {z1 z2 : ZMod N} (_hz1 : z1 ∈ A) (_hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤ 3 := by
  classical
  let d := 2 * (z1 - z2)
  have hd0 : d ≠ 0 := fun h => hne (mul_two_cancel hodd (by linear_combination h))
  let S_z1 := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let S_z2 := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Pairs := ((A.powersetCard 2).product (A.powersetCard 2)).filter fun pq =>
    Disjoint pq.1 pq.2 ∧ (∑ x ∈ pq.2, x) - (∑ x ∈ pq.1, x) = d
  have hPairs_le3 : #Pairs ≤ 3 := by
    apply u_pair_le_three hodd hv hd0 Pairs
    intro pq hpq
    have h := Finset.mem_filter.1 hpq
    have hp := Finset.mem_product.1 h.1
    exact ⟨hp.1, hp.2, h.2.1, h.2.2⟩
  have hsub : S_z1 ∩ S_z2 ⊆ Pairs.image (fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := by
    intro g hg
    rcases Finset.mem_inter.1 hg with ⟨hg1, hg2⟩
    rcases Finset.mem_image.1 hg1 with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨Q, hQ, hQeq⟩
    have hdiff : (∑ x ∈ Q, x) - (∑ x ∈ P, x) = d := by linear_combination hQeq
    have hdj : Disjoint P Q := by
      by_contra hnd
      rcases Finset.not_disjoint_iff.1 hnd with ⟨x, hxP, hxQ⟩
      obtain ⟨a, hax, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hxP
      obtain ⟨c, hcx, hQeq'⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 hxQ
      rw [hPeq, hQeq', Finset.sum_pair hax.symm, Finset.sum_pair hcx.symm] at hdiff
      have haA : a ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
      have hcA : c ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq']; simp)
      exact hU ⟨c, hcA, a, haA, by linear_combination -hdiff⟩
    exact Finset.mem_image.2 ⟨(P, Q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hP, hQ⟩, hdj, hdiff⟩, rfl⟩
  calc #(S_z1 ∩ S_z2) ≤ #(Pairs.image fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := Finset.card_le_card hsub
    _ ≤ #Pairs := Finset.card_image_le
    _ ≤ 3 := hPairs_le3

private lemma card_inter_S_le_of_L {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {z1 z2 : ZMod N} (_hz1 : z1 ∈ A) (_hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤
      (#A - 2) + if (∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (z1 - z2) = c0 - a0 ∧
        ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0) then 1 else 0 := by
  classical
  rcases hL with ⟨c0, hc0, a0, ha0, hca⟩
  have hca_ne : c0 ≠ a0 := by
    intro h; subst h
    have : 2 * z1 = 2 * z2 := by linear_combination hca
    exact hne (mul_two_cancel hodd this)
  let S_z1 := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let S_z2 := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Sh := (A.erase c0 |>.erase a0).image (fun x => 2 * z1 + a0 + x)
  have hSh_le : #Sh ≤ #A - 2 := by
    have h1 : #(A.erase c0 |>.erase a0) = #A - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hca_ne.symm, ha0⟩),
        Finset.card_erase_of_mem hc0]; omega
    calc #Sh ≤ #(A.erase c0 |>.erase a0) := Finset.card_image_le
      _ = #A - 2 := h1
  let Rem := (S_z1 ∩ S_z2) \ Sh
  have hRem_le : #Rem ≤ if (∃ c0' ∈ A, ∃ a0' ∈ A, 2 * (z1 - z2) = c0' - a0' ∧
        ∃ d ∈ A, ∃ b ∈ A, 2 * (c0' - a0') = d - b ∧ b ≠ c0' ∧ d ≠ a0') then 1 else 0 := by
    have hmem_rem : ∀ g ∈ Rem, ∃ d ∈ A, ∃ b ∈ A,
        2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0 ∧ g = 2 * z1 + c0 + b := by
      intro g hg
      have hgI := (Finset.mem_sdiff.1 hg).1
      have hgN := (Finset.mem_sdiff.1 hg).2
      rcases Finset.mem_inter.1 hgI with ⟨hg1, hg2⟩
      rcases Finset.mem_image.1 hg1 with ⟨P, hP, rfl⟩
      rcases Finset.mem_image.1 hg2 with ⟨Q, hQ, hQeq⟩
      have hdiff : (∑ x ∈ Q, x) - (∑ x ∈ P, x) = c0 - a0 := by linear_combination hQeq + hca
      have hdj : Disjoint P Q := by
        by_contra hnd
        rcases Finset.not_disjoint_iff.1 hnd with ⟨x, hxP, hxQ⟩
        obtain ⟨a, hax, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hxP
        obtain ⟨c, hcx, hQeq'⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 hxQ
        rw [hPeq, hQeq', Finset.sum_pair hax.symm, Finset.sum_pair hcx.symm] at hdiff
        have haA : a ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
        have hcA : c ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq']; simp)
        rcases diff_inj_of_valid hodd hv hc0 ha0 hcA haA hca_ne (by linear_combination -hdiff) with ⟨rfl, rfl⟩
        have hxA : x ∈ A := (Finset.mem_powersetCard.1 hP).1 hxP
        have hxmem : x ∈ (A.erase c0).erase a0 :=
          Finset.mem_erase.2 ⟨hax.symm, Finset.mem_erase.2 ⟨hcx.symm, hxA⟩⟩
        apply hgN
        refine Finset.mem_image.2 ⟨x, hxmem, ?_⟩
        rw [hPeq, Finset.sum_pair hax.symm]; ring
      -- Disjoint P Q with sum Q + a0 = sum P + c0 ⇒ a0 ∈ Q and c0 ∈ P!
      have hPc := (Finset.mem_powersetCard.1 hP).2
      have hQc := (Finset.mem_powersetCard.1 hQ).2
      have hPsub := (Finset.mem_powersetCard.1 hP).1
      have hQsub := (Finset.mem_powersetCard.1 hQ).1
      have ha0Q : a0 ∈ Q := by
        by_contra ha0_not
        let Q' := insert a0 Q
        have hQ'c : #Q' = 3 := by rw [Finset.card_insert_of_notMem ha0_not, hQc]
        have hQ's : ∑ x ∈ Q', x = a0 + ∑ x ∈ Q, x := Finset.sum_insert ha0_not
        let P' : Multiset (ZMod N) := c0 ::ₘ P.val
        have hP'A : ∀ x ∈ P', x ∈ A := by
          intro x hx; rw [Multiset.mem_cons] at hx
          rcases hx with rfl | hx; exact hc0; exact hPsub hx
        have hmeq := multiset_eq_of_valid hv P' hP'A Q' (Finset.insert_subset ha0 hQsub)
          (by rw [Multiset.card_cons, Finset.card_val, hPc, hQ'c])
          (by rw [Multiset.sum_cons, finset_val_sum, hQ's]; linear_combination -hdiff)
        -- Every x ∈ P is in P' = Q'.val, so x ∈ Q' = insert a0 Q; since Disjoint P Q, x = a0 for ALL x ∈ P!
        obtain ⟨u, huP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
        obtain ⟨v, hvu, hPeq⟩ := pair_eq_of_mem_of_card_two hPc huP
        have huQ' : u ∈ Q' := by
          have : u ∈ Q'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem huP
          exact this
        have hvQ' : v ∈ Q' := by
          have : v ∈ Q'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem (by rw [hPeq]; simp)
          exact this
        have hu_eq : u = a0 := (Finset.mem_insert.1 huQ').resolve_right (Finset.disjoint_left.1 hdj huP)
        have hv_eq : v = a0 := (Finset.mem_insert.1 hvQ').resolve_right
          (Finset.disjoint_left.1 hdj (by rw [hPeq]; simp))
        exact hvu (by rw [hu_eq, hv_eq])
      have hc0P : c0 ∈ P := by
        by_contra hc0_not
        let P' := insert c0 P
        have hP'c : #P' = 3 := by rw [Finset.card_insert_of_notMem hc0_not, hPc]
        have hP's : ∑ x ∈ P', x = c0 + ∑ x ∈ P, x := Finset.sum_insert hc0_not
        let Q' : Multiset (ZMod N) := a0 ::ₘ Q.val
        have hQ'A : ∀ x ∈ Q', x ∈ A := by
          intro x hx; rw [Multiset.mem_cons] at hx
          rcases hx with rfl | hx; exact ha0; exact hQsub hx
        have hmeq := multiset_eq_of_valid hv Q' hQ'A P' (Finset.insert_subset hc0 hPsub)
          (by rw [Multiset.card_cons, Finset.card_val, hQc, hP'c])
          (by rw [Multiset.sum_cons, finset_val_sum, hP's]; linear_combination hdiff)
        obtain ⟨u, huQ⟩ := Finset.card_pos.1 (by omega : 0 < #Q)
        obtain ⟨v, hvu, hQeq'⟩ := pair_eq_of_mem_of_card_two hQc huQ
        have huP' : u ∈ P' := by
          have : u ∈ P'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem huQ
          exact this
        have hvP' : v ∈ P' := by
          have : v ∈ P'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem (by rw [hQeq']; simp)
          exact this
        have hu_eq : u = c0 := (Finset.mem_insert.1 huP').resolve_right (Finset.disjoint_right.1 hdj huQ)
        have hv_eq : v = c0 := (Finset.mem_insert.1 hvP').resolve_right
          (Finset.disjoint_right.1 hdj (by rw [hQeq']; simp))
        exact hvu (by rw [hu_eq, hv_eq])
      obtain ⟨b, hbc0, hPeq⟩ := pair_eq_of_mem_of_card_two hPc hc0P
      obtain ⟨d, hda0, hQeq'⟩ := pair_eq_of_mem_of_card_two hQc ha0Q
      have hbA : b ∈ A := hPsub (by rw [hPeq]; simp)
      have hdA : d ∈ A := hQsub (by rw [hQeq']; simp)
      rw [hPeq, hQeq', Finset.sum_pair hbc0.symm, Finset.sum_pair hda0.symm] at hdiff
      refine ⟨d, hdA, b, hbA, by linear_combination -hdiff, hbc0, hda0, ?_⟩
      rw [hPeq, Finset.sum_pair hbc0.symm]; ring
    split_ifs with hex
    · rw [Finset.card_le_one]
      intro g1 hg1 g2 hg2
      rcases hmem_rem g1 hg1 with ⟨d1, hd1, b1, hb1, heq1, _, _, rfl⟩
      rcases hmem_rem g2 hg2 with ⟨d2, hd2, b2, hb2, heq2, _, _, rfl⟩
      have hd1b1 : d1 ≠ b1 := by
        intro h; subst h
        have : 2 * c0 = 2 * a0 := by linear_combination heq1
        exact hca_ne (mul_two_cancel hodd this)
      have hdi := diff_inj_of_valid hodd hv hd1 hb1 hd2 hb2 hd1b1 (by rw [← heq1, ← heq2])
      rw [hdi.2]
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro g hg
      rcases hmem_rem g hg with ⟨d, hd, b, hb, heq, hbc0, hda0, _⟩
      exact hex ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, heq, hbc0, hda0⟩
  have hcu : #(S_z1 ∩ S_z2) ≤ #Sh + #Rem := by
    have hsub : S_z1 ∩ S_z2 ⊆ Sh ∪ Rem := fun x hx => by
      by_cases hxSh : x ∈ Sh
      · exact Finset.mem_union_left _ hxSh
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hxSh⟩)
    calc #(S_z1 ∩ S_z2) ≤ #(Sh ∪ Rem) := Finset.card_le_card hsub
      _ ≤ #Sh + #Rem := Finset.card_union_le _ _
  exact le_trans hcu (Nat.add_le_add hSh_le hRem_le)

/- Transferring a fourfold family into repeated five-sums -/

variable {N : ℕ} {A : Finset (ZMod N)}

private lemma sum_mono {n : ℕ} (M : Multiset (ZMod N))
    (hM : ∀ x ∈ M, x ∈ A) (hn : M.card = n) :
    (n = 3 → M.sum ∈ A + A + A) ∧ (n = 5 → M.sum ∈ A + A + A + A + A) := by
  have step {n : ℕ} {M : Multiset (ZMod N)} (hM : ∀ x ∈ M, x ∈ A) (hn : M.card = n + 1) :
      ∃ x ∈ A, ∃ P : Multiset (ZMod N), (∀ y ∈ P, y ∈ A) ∧ P.card = n ∧ P.sum + x = M.sum := by
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < M.card by omega)
    obtain ⟨P,rfl⟩ := Multiset.exists_cons_of_mem hx
    exact ⟨x, hM x (by simp), P, fun y hy => hM y (by simp [hy]), by simpa using hn,
      by simp [add_comm]⟩
  have three {P : Multiset (ZMod N)} (hP : ∀ x ∈ P, x ∈ A) (hp : P.card = 3) :
      P.sum ∈ A + A + A := by
    obtain ⟨x,hx,Q,hQ,hq,he⟩ := step hP hp
    obtain ⟨y,hy,R,hR,hr,he'⟩ := step hQ hq
    obtain ⟨z,rfl⟩ := Multiset.card_eq_one.mp hr
    exact mem_add.mpr ⟨Q.sum, mem_add.mpr ⟨_, by simpa using hR z (by simp), _, hy, he'⟩, _, hx, he⟩
  constructor
  · intro h; exact three hM (hn.trans h)
  intro h
  obtain ⟨x,hx,P,hP,hp,he⟩ := step hM (hn.trans h)
  obtain ⟨y,hy,Q,hQ,hq,he'⟩ := step hP hp
  exact mem_add.mpr ⟨P.sum, mem_add.mpr ⟨_, three hQ hq, _, hy, he'⟩, _, hx, he⟩

private lemma pack {X R : Finset (ZMod N)} {k : ℕ} (hv : IsValidMod A)
    (hR : ∀ t ∈ R, ∃ P : Multiset (ZMod N), (∀ x ∈ P, x ∈ A) ∧
      P.card = k ∧ P.sum = t ∧ ¬P.Nodup)
    (hRX : R ⊆ X) (hX : ∀ S ∈ A.powersetCard k, (∑ x ∈ S, x) ∈ X) :
    #R + (#A).choose k ≤ #X := by
  let F := (A.powersetCard k).image fun S => ∑ x ∈ S, x
  have hd : Disjoint R F := by
    rw [Finset.disjoint_left]
    intro t ht hs
    obtain ⟨P,hP,hc,hp,hn⟩ := hR t ht
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hs
    obtain ⟨hSA,hk⟩ := mem_powersetCard.mp hS
    exact hn ((multiset_eq_of_valid hv P hP S hSA (hc.trans hk.symm) hp).symm ▸ S.nodup)
  rw [← card_powersetCard_sum hv k, ← card_union_of_disjoint hd]
  exact card_le_card (union_subset hRX (image_subset_iff.mpr hX))

private lemma repeated_five (hv : IsValidMod A) (c : ZMod N)
    (G : Finset (ZMod N))
    (hG : ∀ t ∈ G, ∃ z ∈ A, ∃ s ∈ A + A + A, t + c = 2*z + s) :
    #G + (#A).choose 5 ≤ #(A + A + A + A + A) := by
  let R := G.image (· + c)
  have hc : #R = #G := card_image_of_injective _ (add_left_injective c)
  rw [← hc]
  apply pack hv
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨z,hz,s,hs,e⟩ := hG u hu
    have ha := self_multiset_repr A
    obtain ⟨P,hP,hc,hp⟩ := add_multiset_repr (add_multiset_repr ha ha) ha s hs
    exact ⟨z ::ₘ z ::ₘ P, by simpa [hz] using hP, by simp [hc],
      by simp only [Multiset.sum_cons, hp]; linear_combination -e, by simp⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨z,hz,s,hs,e⟩ := hG u hu
    exact mem_add.mpr ⟨s + z, mem_add.mpr ⟨s,hs,z,hz,rfl⟩,z,hz,by linear_combination -e⟩
  · intro S hS
    obtain ⟨hS,hc⟩ := mem_powersetCard.mp hS
    simpa using (sum_mono S.val (fun _ hx => hS hx) (by simpa using hc : S.val.card = 5)).2 rfl

private lemma lift_sum {c : ZMod N} {C : Finset (ZMod N)} (hC : ∀ x ∈ C, ∃ z ∈ A, x = 2*z-c)
    (M : Multiset (ZMod N)) (hM : ∀ x ∈ M, x ∈ A) (hc : M.card = 4)
    (h : ∃ x ∈ C, x ∈ M) :
    ∃ z ∈ A, ∃ s ∈ A + A + A, M.sum + c = 2*z + s := by
  obtain ⟨x,hx,hxm⟩ := h
  obtain ⟨z,hz,e⟩ := hC x hx
  obtain ⟨P,rfl⟩ := Multiset.exists_cons_of_mem hxm
  have hp : P.card = 3 := by simpa using hc
  refine ⟨z,hz,P.sum,(sum_mono P (fun y hy => hM y (by simp [hy])) hp).1 rfl,?_⟩
  rw [Multiset.sum_cons, e]; abel_nf

private lemma closed_step (hv : IsValidMod A) {c : ZMod N}
    (hC : ∀ x ∈ A, ∃ z ∈ A, x = 2*z-c) {k : ℕ} (hk : 0 < k)
    {D : Finset (ZMod N)} (hD : ∀ t ∈ D, ∃ P : Multiset (ZMod N), (∀ y ∈ P, y ∈ A) ∧
      P.card = k ∧ P.sum = t) :
    ∃ B : Finset (ZMod N), #D + (#A).choose (k+1) ≤ #B ∧
      ∀ t ∈ B, ∃ P : Multiset (ZMod N), (∀ y ∈ P, y ∈ A) ∧ P.card = k+1 ∧ P.sum = t := by
  let R := D.image (· + c)
  let F := (A.powersetCard (k+1)).image fun S => ∑ x ∈ S, x
  have hR : ∀ t ∈ R, ∃ P : Multiset (ZMod N), (∀ y ∈ P, y ∈ A) ∧
      P.card = k+1 ∧ P.sum = t ∧ ¬P.Nodup := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨P,hP,hc,rfl⟩ := hD s hs
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < P.card by omega)
    obtain ⟨z,hz,e⟩ := hC x (hP x hx)
    obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hx
    have hQ : ∀ y ∈ Q, y ∈ A := fun y hy => hP y (by simp [hy])
    exact ⟨z ::ₘ z ::ₘ Q,by simpa [hz] using hQ,by simp [← hc],
      by simp only [Multiset.sum_cons]; linear_combination -e,by simp⟩
  refine ⟨R ∪ F, ?_, ?_⟩
  · have hc : #R = #D := card_image_of_injective _ (add_left_injective c)
    rw [← hc]
    exact pack hv hR subset_union_left (fun S hS => mem_union_right _ (mem_image_of_mem _ hS))
  intro t ht
  rcases mem_union.mp ht with hr|hf
  · obtain ⟨P,hP,hc,he,_⟩ := hR t hr
    exact ⟨P,hP,hc,he⟩
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hf
  obtain ⟨hS,hc⟩ := mem_powersetCard.mp hS
  exact ⟨S.val, fun _ hx => hS hx, by simpa using hc, by simp⟩

private lemma closed_five (hv : IsValidMod A) {c : ZMod N}
    (hC : ∀ x ∈ A, ∃ z ∈ A, x = 2*z-c) :
    #A + (#A).choose 2 + (#A).choose 3 + (#A).choose 4 + (#A).choose 5 ≤
      #(A + A + A + A + A) := by
  obtain ⟨_,h2,hB⟩ := closed_step hv hC (by decide : 0 < 1) (self_multiset_repr A)
  obtain ⟨_,h3,hD⟩ := closed_step hv hC (by decide : 0 < 2) hB
  obtain ⟨_,h4,hE⟩ := closed_step hv hC (by decide : 0 < 3) hD
  obtain ⟨F,h5,hF⟩ := closed_step hv hC (by decide : 0 < 4) hE
  have sub : F ⊆ A + A + A + A + A := by
    intro t ht
    obtain ⟨P,hP,hc,rfl⟩ := hF t ht
    exact (sum_mono P hP hc).2 rfl
  have := card_le_card sub
  norm_num only at h2 h3 h4 h5
  omega

private lemma uncovered {k : ℕ} {C E S : Finset (ZMod N)} (hE : E = A \ C)
    (hs : S ∈ A.powersetCard k) (he : S ∉ E.powersetCard k) : ∃ x ∈ C, x ∈ S := by
  contrapose! he
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp hs
  rw [hE]
  exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨hs hx,fun h => he x h hx⟩, hk⟩

/-- Translate selected repeated four-sums and all covered restricted four-sums.
Only the terms supported entirely off the affine image are charged as losses. -/
private lemma projection (ho : N % 2 = 1) (hv : IsValidMod A) (hn : 4 ≤ #A)
    {c : ZMod N} {C : Finset (ZMod N)} (hC : ∀ x ∈ C, ∃ z ∈ A, x = 2*z-c) :
    let r := #(A \ C)
    let m := if c ∈ A then 0 else r
    let U := #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1-p.2) = u-v)
    6 * ((#A).choose 4 + (#A).choose 5) + 4 * (#A * (#A).choose 2) + (#A-4) * U ≤
      6 * #(A + A + A + A + A) + 6 * r.choose 4 + 4 * (m * r.choose 2) +
        (#A-1) * (#A * #A - #A) ∧
    2 * ((#A).choose 4 + (#A).choose 5) + 2 * (#A * (#A).choose 2) + (#A-4) * U ≤
      2 * #(A + A + A + A + A) + 2 * r.choose 4 + 2 * (m * r.choose 2) +
        (#A-1) * (#A * #A - #A) := by
  classical
  let E := A \ C
  have hEA : E ⊆ A := sdiff_subset
  have sub (k : ℕ) : E.powersetCard k ⊆ A.powersetCard k := by
    intro S hS
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨hs.trans hEA,hk⟩
  let W := A.powersetCard 4 \ E.powersetCard 4
  let F := W.image fun S => ∑ x ∈ S, x
  let D₀ := if c ∈ A then ∅ else E
  have hd : D₀ ⊆ A := by unfold D₀; split <;> simp [hEA]
  let V (z : ZMod N) := A.powersetCard 2 \ (if z ∈ D₀ then E.powersetCard 2 else ∅)
  let R (z : ZMod N) := (V z).image fun S => 2*z + ∑ x ∈ S, x
  have wf : #F + (#E).choose 4 = (#A).choose 4 := by
    have inj := (subset_sum_inj hv 4).mono (show (W : Set (Finset (ZMod N))) ⊆
      (A.powersetCard 4 : Set (Finset (ZMod N))) from sdiff_subset)
    simp only [F,card_image_of_injOn inj,W,card_sdiff_add_card_eq_card (sub 4),
      ← card_powersetCard]
  have hfirst : ∑ z ∈ A, #(R z) + #D₀ * (#E).choose 2 = #A * (#A).choose 2 := by
    have eq (z : ZMod N) : #(R z) + (if z ∈ D₀ then (#E).choose 2 else 0) = (#A).choose 2 := by
      have inj : Set.InjOn (fun S => 2*z + ∑ x ∈ S, x) (V z : Set (Finset (ZMod N))) := by
        intro S hs T ht h
        exact subset_sum_inj hv 2 (mem_sdiff.mp hs).1 (mem_sdiff.mp ht).1 (add_left_cancel h)
      rw [show #(R z) = #(V z) from card_image_of_injOn inj]
      by_cases he : z ∈ D₀
      · simp only [V,if_pos he,← card_powersetCard,card_sdiff_add_card_eq_card (sub 2)]
      · simp [V,he]
    have h := sum_congr (s₁ := A) rfl (fun z _ => eq z)
    rwa [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hd,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
  have hsecond : ∑ p ∈ A.offDiag, #(R p.1 ∩ R p.2) +
      (#A-4) * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2*(p.1-p.2) = u-v) ≤
      (#A-1) * (#A * #A - #A) := by
    let D z := (A.powersetCard 2).image fun S => 2*z + ∑ x ∈ S, x
    have hs (z) : R z ⊆ D z := image_mono (fun S : Finset (ZMod N) => 2*z + ∑ x ∈ S, x) (show V z ⊆ A.powersetCard 2 from sdiff_subset)
    let P (p : ZMod N × ZMod N) := ¬ ∃ u ∈ A, ∃ v ∈ A, 2*(p.1-p.2) = u-v
    have eq : ∑ p ∈ A.offDiag, (if P p then #A-4 else 0) = (#A-4) * #(A.offDiag.filter P) := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    rw [← eq,← sum_add_distrib,← offDiag_card, mul_comm,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hp
    have hle : #(R p.1 ∩ R p.2) ≤ #(D p.1 ∩ D p.2) :=
      card_le_card (inter_subset_inter (hs _) (hs _))
    split_ifs with h
    · have b : #(D p.1 ∩ D p.2) ≤ 3 := card_inter_S_le_of_U ho hv hx hy hne h
      omega
    have b := card_inter_S_le_of_L ho hv hx hy hne (not_not.mp h)
    dsimp [D] at hle
    split at b <;> omega
  have ds : Disjoint (A.biUnion R) F := by
    rw [disjoint_left]
    intro t hr hf
    obtain ⟨z,hz,ht⟩ := mem_biUnion.mp hr
    obtain ⟨P,hP,rfl⟩ := mem_image.mp ht
    obtain ⟨Q,hQ,he⟩ := mem_image.mp hf
    obtain ⟨hp,h2⟩ := mem_powersetCard.mp (mem_sdiff.mp hP).1
    obtain ⟨hq,h4⟩ := mem_powersetCard.mp (mem_sdiff.mp hQ).1
    have hP' : ∀ x ∈ P.val, x ∈ A := fun x hx => hp hx
    have bad := multiset_eq_of_valid hv (z ::ₘ z ::ₘ P.val) (by simpa [hz] using hP') Q hq
      (by simp [h2,h4]) (by simp [he,two_mul,add_assoc])
    have : (z ::ₘ z ::ₘ P.val).Nodup := bad.symm ▸ Q.nodup
    simp at this
  have htotal : #(A.biUnion R) + #F + (#A).choose 5 ≤ #(A + A + A + A + A) := by
    rw [← card_union_of_disjoint ds]
    apply repeated_five hv c
    intro t ht
    rcases mem_union.mp ht with hr|hf
    · obtain ⟨z,hz,ht⟩ := mem_biUnion.mp hr
      obtain ⟨P,hP,rfl⟩ := mem_image.mp ht
      obtain ⟨hP,hmiss⟩ := mem_sdiff.mp hP
      obtain ⟨hp,h2⟩ := mem_powersetCard.mp hP
      by_cases ha : c ∈ A
      · obtain ⟨a,b,hab,e⟩ := card_eq_two.mp h2
        rw [e,sum_pair hab]
        have h := insert_subset_iff.mp (e ▸ hp : ({a,b} : Finset (ZMod N)) ⊆ A)
        exact ⟨z,hz,a+b+c,mem_add.mpr ⟨a+b,mem_add.mpr ⟨a,h.1,b,singleton_subset_iff.mp h.2,rfl⟩,c,ha,rfl⟩,by abel⟩
      have hx : ∃ x ∈ C, x ∈ z ::ₘ z ::ₘ P.val := by
        by_cases hc : z ∈ C
        · exact ⟨z,hc,by simp⟩
        have he : z ∈ D₀ := by simpa [D₀,ha] using (show z ∈ E from mem_sdiff.mpr ⟨hz,hc⟩)
        rw [if_pos he] at hmiss
        obtain ⟨x,hx,hxm⟩ := uncovered (C:=C) (A:=A) rfl hP hmiss
        exact ⟨x,hx,by simp [hxm]⟩
      have hP' : ∀ x ∈ P.val, x ∈ A := fun x hx => hp hx
      simpa [two_mul,add_assoc] using lift_sum hC (z ::ₘ z ::ₘ P.val)
        (by simpa [hz] using hP') (by simp [h2]) hx
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hf
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hQ
    obtain ⟨xs,h4⟩ := mem_powersetCard.mp hq
    simpa using lift_sum hC Q.val (fun _ hx => xs hx) (by simpa using h4)
      (uncovered (C:=C) (A:=A) rfl hq hn)
  have hbon := bonferroni_k4 A R
  have hb := bonferroni_k3 A R
  have hc : #D₀ = if c ∈ A then 0 else #E := by unfold D₀; split <;> simp
  rw [hc] at hfirst
  dsimp only
  change 6 * _ + 4 * _ + _ ≤ 6 * _ + 6 * (#E).choose 4 + 4 * ((if c ∈ A then 0 else #E) * (#E).choose 2) + _ ∧
    2 * _ + 2 * _ + _ ≤ 2 * _ + 2 * (#E).choose 4 + 2 * ((if c ∈ A then 0 else #E) * (#E).choose 2) + _
  constructor <;> omega

/- The boundary of an affine doubling domain -/

/-- For t outside A, a representation t=a+u-v with a≠u forces the negative
endpoint of any other representation into the positive pair. -/
private lemma cross (hv : IsValidMod A) {t a u v b p q : ZMod N} (ht : t ∉ A)
    (ha : a ∈ A) (hu : u ∈ A) (hv' : v ∈ A) (hb : b ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (ha' : a ≠ u) (hab : a ≠ b) (e : t = a+u-v) (e' : t = b+p-q) :
    q = a ∨ q = u ∨ u = b := by
  by_contra! h
  let M : Multiset (ZMod N) := {b,p,v}
  let S : Finset (ZMod N) := {a,u,q}
  have hm : ∀ x ∈ M, x ∈ A := by simp [M,hb,hp,hv']
  have hs : S ⊆ A := by intro x hx; simp [S] at hx; rcases hx with rfl|rfl|rfl <;> assumption
  have hms := multiset_eq_of_valid hv M hm S hs
    (by simp [M,S,ha',h.1.symm,h.2.1.symm])
    (by simp [M,S,ha',h.1.symm,h.2.1.symm]; linear_combination e - e')
  have hbm : b ∈ M := by simp [M]
  rw [hms] at hbm
  have hbq : b ≠ q := by intro eb; exact ht ((show t = p by linear_combination e' + eb).symm ▸ hp)
  simp [S,Ne.symm hab,Ne.symm h.2.2,hbq] at hbm

/-- If an outlier has three neighbours in the affine image, each such
neighbour a is the midpoint of t and an element of A. -/
private lemma row_midpoints (ho : N % 2 = 1) (hv : IsValidMod A)
    {J : Finset (ZMod N)} (hJ : J ⊆ A) {t : ZMod N} (ht : t ∉ A)
    (hrep : ∀ a ∈ J, ∃ u ∈ A, ∃ v ∈ A, t = a+u-v)
    (hneg : ∀ a ∈ J, ∀ b ∈ J, ∀ d ∈ J, t ≠ a+b-d)
    (hmid : ∀ a ∈ J, ∀ b ∈ J, 2*t ≠ a+b)
    (h3 : 3 ≤ #J) : ∀ a ∈ J, 2*a-t ∈ A := by
  have avoid (a) (ha : a ∈ J) (u v) (hu : u ∈ J) (hv' : v ∈ A)
      (e : t = a+u-v) : a = u := by
    by_contra hne
    have hm : v ∉ J := fun h => hneg a ha u hu v h e
    have hpos : 0 < #((J.erase a).erase u) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne,hu⟩),card_erase_of_mem ha]; omega
    obtain ⟨b,hb⟩ := card_pos.mp hpos
    obtain ⟨hbu,hb⟩ := mem_erase.mp hb
    obtain ⟨hba,hb⟩ := mem_erase.mp hb
    obtain ⟨p,hp,q,hq,e'⟩ := hrep b hb
    have hqj : q ∈ J := by
      rcases cross hv ht (hJ ha) (hJ hu) hv' (hJ hb) hp hq hne hba.symm e e' with l|l|l
      · exact l.symm ▸ ha
      · exact l.symm ▸ hu
      · exact (hbu l.symm).elim
    have hbj : b ≠ p := fun l => hneg b hb p (l ▸ hb) q hqj e'
    have ep : v = p := by
      rcases cross hv ht (hJ hb) hp hq (hJ ha) (hJ hu) hv' hbj hba e' e with l|l|l
      · exact (hm (l.symm ▸ hb)).elim
      · exact l
      · exact (hneg b hb p (l.symm ▸ ha) q hqj e').elim
    rcases cross hv ht (hJ ha) (hJ hu) hv' (hJ hb) hp hq hne hba.symm e e' with l|l|l
    · exact hmid u hu b hb (by linear_combination e + e' - l - ep)
    · exact hmid a ha b hb (by linear_combination e + e' - l - ep)
    exact hbu l.symm
  intro a ha
  obtain ⟨u,hu,v,hv',e⟩ := hrep a ha
  by_cases he : a = u
  · rw [show 2*a-t = v by linear_combination -e + he]; exact hv'
  have huJ : u ∉ J := fun j => he (avoid _ ha _ _ j hv' e)
  have only (b) (hb : b ∈ J) (hba : b ≠ a) (p q) (hp : p ∈ A) (hq : q ∈ A)
      (e' : t = b+p-q) : q = a ∨ q = u := by
    rcases cross hv ht (hJ ha) hu hv' (hJ hb) hp hq he hba.symm e e' with l|l|l
    · exact Or.inl l
    · exact Or.inr l
    exact (huJ (l.symm ▸ hb)).elim
  obtain ⟨b,hb,d,hd,hbd⟩ := one_lt_card.mp (show 1 < #(J.erase a) by
    rw [card_erase_of_mem ha]; omega)
  obtain ⟨hba,hb⟩ := mem_erase.mp hb
  obtain ⟨hda,hd⟩ := mem_erase.mp hd
  obtain ⟨p,hp,q,hq,e'⟩ := hrep b hb
  obtain ⟨s,hs,r,hr,e''⟩ := hrep d hd
  have hqr : q ≠ r := by
    intro h
    rcases sidon_of_valid hv (hJ hd) hs (hJ hb) hp
        (show b ≠ p by
          intro hbp
          have hds := no_3ap_of_valid_odd ho hv (hJ hd) hs (hJ hb)
            (by linear_combination e' - e'' - hbp - h)
          exact hbd hds.1.symm)
        (by linear_combination e' - e'' - h) with l|l
    · exact hbd l.1.symm
    exact hbd ((avoid _ hb p q (l.1 ▸ hd) hq e').trans l.1.symm)
  have bad (b d) (hb : b ∈ J) (hd : d ∈ J) (hba : b ≠ a) (hbd : b ≠ d)
      (p s) (hp : p ∈ A) (hs : s ∈ A) (eb : t = b+p-a) (ed : t = d+s-u) : False := by
    have hbp : b ≠ p := fun h => hneg b hb p (h ▸ hb) a ha eb
    have ep : u = p := by
      rcases cross hv ht (hJ hb) hp (hJ ha) (hJ hd) hs hu hbp hbd eb ed with l|l|l
      · exact (huJ (l.symm ▸ hb)).elim
      · exact l
      exact (hbd ((avoid _ hb _ _ (l.symm ▸ hd) (hJ ha) eb).trans l)).elim
    have h := no_3ap_of_valid_odd ho hv (hJ hb) hv' (hJ ha)
      (by linear_combination e - eb + ep)
    exact hba h.1
  exfalso
  rcases only _ hb hba p q hp hq e' with l|l <;> rcases only _ hd hda s r hs hr e'' with g|g
  · exact hqr (l.trans g.symm)
  · exact bad b d hb hd hba hbd p s hp hs (by rwa [← l]) (by rwa [← g])
  · exact bad d b hd hb hda hbd.symm s p hs hp (by rwa [← g]) (by rwa [← l])
  exact hqr (l.trans g.symm)

private lemma two_rows {T : Finset (ZMod N)} (R : ZMod N → ℕ)
    (hs : ∀ t ∈ T, R t ≤ #T+1)
    (hp : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → R t + R u ≤ #T+3) :
    2 * ∑ t ∈ T, R t ≤ #T * (#T+3) := by
  by_cases ht : #T ≤ 1
  · have h : ∑ t ∈ T, R t ≤ ∑ _ ∈ T, (#T+1) := sum_le_sum hs
    rw [sum_const,smul_eq_mul] at h
    nlinarith
  have ha (t) (h : t ∈ T) :
      (#T-1)*R t + ∑ u ∈ T.erase t, R u ≤ (#T-1)*(#T+3) := by
    have b : ∑ u ∈ T.erase t, (R t + R u) ≤ ∑ _ ∈ T.erase t, (#T+3) := by
      exact sum_le_sum fun u hu => hp t h u (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm
    rwa [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_erase_of_mem h] at b
  have hb (t) (h : t ∈ T) : (#T-1)*R t + ∑ u ∈ T, R u ≤ (#T-1)*(#T+3) + R t := by
    have := ha t h
    have := sum_erase_add _ R h
    omega
  have hc := sum_le_sum hb
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at hc
  apply Nat.le_of_mul_le_mul_left _ (show 0 < #T - 1 by omega)
  have mul : #T * (∑ t ∈ T, R t) = (#T-1) * (∑ t ∈ T, R t) + ∑ t ∈ T, R t := by
    rw [← Nat.succ_mul, show (#T-1).succ = #T by omega]
  rw [mul] at hc
  nlinarith only [hc]

private lemma row_mass (ho : N % 2 = 1) (hv : IsValidMod A)
    (c : ZMod N) (X : Finset (ZMod N)) (hX : X = A.image fun x => 2*x-c)
    {T C : Finset (ZMod N)} (hT : T = X \ A) (hC : C = A ∩ X) (ht : 0 < #T)
    (R : ZMod N → Finset (ZMod N))
    (hr : ∀ t ∈ T, R t ⊆ C)
    (he : ∀ t ∈ T, ∀ a ∈ R t, ∃ u ∈ A, ∃ v ∈ A, t = a+u-v) :
    2 * ∑ t ∈ T, #(R t) ≤ #T * (#T+3) := by
  let E := A.filter (fun a => 2*a-c ∉ A)
  have ecard : #E = #T := by
    have eq : E.image (fun a => 2*a-c) = T := by
      ext z
      rw [hT,hX]
      simp only [E,mem_image,mem_filter,mem_sdiff]
      constructor
      · rintro ⟨a,⟨ha,hna⟩,rfl⟩; exact ⟨⟨a,ha,rfl⟩,hna⟩
      rintro ⟨⟨a,ha,rfl⟩,hna⟩; exact ⟨a,⟨ha,hna⟩,rfl⟩
    rw [← eq,card_image_of_injective]
    intro a b hab
    exact mul_two_cancel ho (sub_left_inj.mp hab)
  have pre (x) (hx : x ∈ X) : ∃ w ∈ A, 2*w-c = x := mem_image.mp (hX ▸ hx)
  have ax (a t) (ht : t ∈ T) (ha : a ∈ R t) : a ∈ A ∧ a ∈ X :=
    mem_inter.mp (hC ▸ hr t ht ha)
  have td (t) (ht : t ∈ T) : t ∈ X ∧ t ∉ A := mem_sdiff.mp (hT ▸ ht)
  have high (t) (ht : t ∈ T) (h3 : 3 ≤ #(R t)) : ∀ a ∈ R t, 2*a-t ∈ A := by
    apply row_midpoints ho hv (fun {a} h => (ax a t ht h).1) (td t ht).2 (he t ht) _ _ h3
    · intro a ha b hb d hd eq
      obtain ⟨w,hw,ew⟩ := pre t (td t ht).1
      obtain ⟨x,hx,ex⟩ := pre a (ax a t ht ha).2
      obtain ⟨y,hy,ey⟩ := pre b (ax b t ht hb).2
      obtain ⟨z,hz,ez⟩ := pre d (ax d t ht hd).2
      have hwx : w ≠ x := by
        intro h; subst x
        exact (td t ht).2 ((ex.symm.trans ew) ▸ (ax a t ht ha).1)
      have hh : w-x = y-z := mul_two_cancel ho (by linear_combination ew - ex - ey + ez + eq)
      have hw' := (diff_inj_of_valid ho hv hw hx hy hz hwx hh).1
      subst y
      exact (td t ht).2 ((ey.symm.trans ew) ▸ (ax b t ht hb).1)
    intro a ha b hb eq
    obtain ⟨w,hw,ew⟩ := pre t (td t ht).1
    obtain ⟨x,hx,ex⟩ := pre a (ax a t ht ha).2
    obtain ⟨y,hy,ey⟩ := pre b (ax b t ht hb).2
    have hh : x+y = 2*w := mul_two_cancel ho (by linear_combination ex + ey - 2 * ew - eq)
    have hw' := (no_3ap_of_valid_odd ho hv hx hy hw hh).1
    subst x
    exact (td t ht).2 ((ex.symm.trans ew) ▸ (ax a t ht ha).1)
  have one (D : Finset (ZMod N)) {t u : ZMod N} (hne : t ≠ u)
      (h : ∀ a ∈ D, 2*a-t ∈ A ∧ 2*a-u ∈ A) : #D ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    have e := (diff_inj_of_valid ho hv (h a ha).1 (h a ha).2 (h b hb).1 (h b hb).2
      (by intro h'; exact hne (by linear_combination -h')) (by ring)).1
    exact mul_two_cancel ho (sub_left_inj.mp e)
  have outside (t) (ht : t ∈ T) (h3 : 3 ≤ #(R t)) : #(R t \ E) ≤ 1 := by
    have hne : t ≠ c := by
      obtain ⟨w,hw,ew⟩ := pre t (td t ht).1
      intro h
      have hh : w = t := mul_two_cancel ho (by linear_combination ew - h)
      exact (td t ht).2 (hh ▸ hw)
    apply one _ hne
    intro a ha
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    exact ⟨high t ht h3 a ha, by_contra fun h => hn (mem_filter.mpr ⟨(ax a t ht ha).1,h⟩)⟩
  have single (t) (ht' : t ∈ T) : #(R t) ≤ #T+1 := by
    by_cases h3 : 3 ≤ #(R t)
    · have he := outside t ht' h3
      have := card_le_card (show R t ∩ E ⊆ E from inter_subset_right)
      have := card_sdiff_add_card_inter (R t) E
      omega
    omega
  apply two_rows _ single
  intro t htt u huu hne
  by_cases h3 : 3 ≤ #(R t)
  · by_cases h4 : 3 ≤ #(R u)
    · have hi : #(R t ∩ R u) ≤ 1 := one _ hne (fun a h =>
        ⟨high t htt h3 _ (mem_inter.mp h).1, high u huu h4 _ (mem_inter.mp h).2⟩)
      have hj : #(R t ∪ R u) ≤ #E + #(R t \ E) + #(R u \ E) := by
        have sub : R t ∪ R u ⊆ E ∪ (R t \ E) ∪ (R u \ E) := by
          intro a ha
          simp only [mem_union,mem_sdiff] at *
          tauto
        exact (card_le_card sub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
      have := outside t htt h3
      have := outside u huu h4
      have := card_union_add_card_inter (R t) (R u)
      omega
    have := single t htt; omega
  have := single u huu; omega

/-- For a translated double X and C = X ∩ A, remove the ordinary pairs
between X ∖ A and C. Each pair left gives two exceptional ordered pairs. -/
private lemma boundary (ho : N % 2 = 1) (hv : IsValidMod A) (c : ZMod N) :
    let X := A.image (fun x => 2*x-c)
    let C := A ∩ X
    let r := #(A \ C)
    let U := #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1-p.2) = u-v)
    2 * r * #C ≤ U + r*(r+3) := by
  classical
  let f (x : ZMod N) := 2*x-c
  let X := A.image f
  let C := A ∩ X
  let T := X \ A
  let P (t a : ZMod N) := ∃ u ∈ A, ∃ v ∈ A, t = a+u-v
  let R t := C.filter fun a => P t a
  let Z := (T ×ˢ C).filter fun p => ¬P p.1 p.2
  let U := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2*(p.1-p.2) = u-v
  have same : #X = #A := card_image_of_injective _ fun _ _ h => mul_two_cancel ho (sub_left_inj.mp h)
  have eq : #(A \ C) = #T := by
    have h := card_sdiff_add_card_eq_card (show C ⊆ A from inter_subset_left)
    have h' := card_sdiff_add_card_inter X A
    rw [inter_comm] at h'
    change #T + #C = #X at h'
    omega
  change 2 * #(A \ C) * #C ≤ #U + #(A \ C)*(#(A \ C)+3)
  rw [eq]
  by_cases ht : #T = 0
  · simp [ht]
  have hm := row_mass ho hv c X rfl (T:=T) (C:=C) rfl rfl (by omega) R
    (fun _ _ => filter_subset _ _) (fun _ _ _ h => (mem_filter.mp h).2)
  have hz : #Z + ∑ t ∈ T, #(R t) = #T * #C := by
    have count : #Z = ∑ t ∈ T, #(C.filter fun a => ¬P t a) := by
      change #((T ×ˢ C).filter _) = _
      rw [show #((T ×ˢ C).filter fun p => ¬P p.1 p.2) = ∑ _ ∈ (T ×ˢ C).filter (fun p => ¬P p.1 p.2), 1 by simp, sum_filter, sum_product]
      apply sum_congr rfl
      intro t _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [count,← sum_add_distrib]
    calc
      _ = ∑ _t ∈ T, #C := sum_congr rfl fun t _ =>
        (Nat.add_comm _ _).trans (card_filter_add_card_filter_not (P t))
      _ = _ := by simp
  have hzs : Z ∪ (Z.image Prod.swap) ⊆ U.image (Prod.map f f) := by
    have pos {t a} (h : (t,a) ∈ Z) : ∃ x ∈ A, ∃ y ∈ A,
        x ≠ y ∧ f x = t ∧ f y = a ∧ ¬ ∃ u ∈ A, ∃ v ∈ A, 2*(x-y) = u-v := by
      obtain ⟨ht,hn⟩ := mem_filter.mp h
      obtain ⟨ht,ha⟩ := mem_product.mp ht
      obtain ⟨hx,ht⟩ := mem_sdiff.mp ht
      obtain ⟨ha,hy⟩ := mem_inter.mp ha
      obtain ⟨x,hx,ex⟩ := mem_image.mp hx
      obtain ⟨y,hy,ey⟩ := mem_image.mp hy
      refine ⟨x,hx,y,hy,?_,ex,ey,?_⟩
      · intro he; subst y
        exact ht ((ey.symm.trans ex) ▸ ha)
      rintro ⟨u,hu,v,hv,h⟩
      refine hn ⟨u,hu,v,hv,?_⟩
      dsimp only [f] at ex ey
      dsimp; linear_combination h - ex + ey
    rintro ⟨t,a⟩ hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨x,hx,y,hy,hne,rfl,rfl,hn⟩ := pos h
      exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hne⟩,hn⟩,rfl⟩
    obtain ⟨⟨a,t⟩,hp,hp2⟩ := mem_image.mp h
    rw [← hp2]
    obtain ⟨x,hx,y,hy,hne,rfl,rfl,hn⟩ := pos hp
    refine mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,hne.symm⟩,?_⟩,rfl⟩
    rintro ⟨u,hu,v,hv,h⟩
    exact hn ⟨v,hv,u,hu,by dsimp at h ⊢; linear_combination -h⟩
  have hd : Disjoint Z (Z.image Prod.swap) := by
    rw [disjoint_left]
    intro p hp hs
    obtain ⟨⟨t,a⟩,h,rfl⟩ := mem_image.mp hs
    have ht : t ∈ T := (mem_product.mp (mem_filter.mp h).1).1
    have ha : t ∈ C := (mem_product.mp (mem_filter.mp hp).1).2
    exact (mem_sdiff.mp ht).2 (mem_inter.mp ha).1
  have hb := (card_le_card hzs).trans card_image_le
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective] at hb
  rw [mul_assoc]
  omega

/- Retain the energy exclusions of the earlier alternatives. The last
Bonferroni line for translated triples is due to @ACabrejas.
Source: https://github.com/lefttosolve2/open-math-agents/pull/114169 -/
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

private lemma triple_energy (hv : IsValidMod A) :
    let R z := (A.powersetCard 3).image fun S => 2*z + ∑ x ∈ S, x
    let I := ∑ p ∈ A.offDiag, #(R p.1 ∩ R p.2)
    6 * (#A).choose 5 + 4 * (#A * (#A).choose 3) ≤ 6 * #(A + A + A + A + A) + I ∧
    12 * (#A).choose 5 + 6 * (#A * (#A).choose 3) ≤ 12 * #(A + A + A + A + A) + I := by
  let R (z : ZMod N) := (A.powersetCard 3).image fun S => 2*z + ∑ x ∈ S, x
  have packR : #(A.biUnion R) + (#A).choose 5 ≤ #(A + A + A + A + A) := by
    apply repeated_five hv 0
    intro t ht
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp ht
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    exact ⟨z,hz,S.val.sum,(sum_mono S.val (fun _ h => hs h) (by simpa using hc : S.val.card = 3)).1 rfl,
      by simp⟩
  have card : ∑ z ∈ A, #(R z) = #A * (#A).choose 3 := by
    have eq (z : ZMod N) (hz : z ∈ A) : #(R z) = (#A).choose 3 := by
      unfold R
      rw [card_image_of_injOn,card_powersetCard]
      exact fun S hS T hT h => subset_sum_inj hv 3 hS hT (add_left_cancel h)
    rw [sum_congr rfl eq,sum_const,smul_eq_mul]
  have h := bonferroni_k4 A R
  have h' := bonferroni_34 A R
  rw [card] at h h'
  change 6 * _ + 4 * _ ≤ 6 * _ + ∑ p ∈ A.offDiag, #(R p.1 ∩ R p.2) ∧
    12 * _ + 6 * _ ≤ 12 * _ + ∑ p ∈ A.offDiag, #(R p.1 ∩ R p.2)
  constructor <;> omega

/- The multiset-energy bound is adapted from @jeongminl.
Source: https://github.com/lefttosolve2/open-math-agents/pull/145663 -/
private lemma bonferroni_map45 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (f : α → β) :
    8 * #I ≤ 20 * #(I.image f) + #(I.offDiag.filter fun p => f p.1 = f p.2) := by
  classical
  have h1 : #I = ∑ g ∈ I.image f, #(I.filter fun x => f x = g) := Finset.card_eq_sum_card_image f I
  have h2 : #(I.offDiag.filter fun p => f p.1 = f p.2) =
      ∑ g ∈ I.image f, #((I.filter fun x => f x = g).offDiag) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => f p.1) (t := I.image f)]
    · refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨⟨hx, hy, hxy⟩, he⟩, hg⟩
        exact ⟨⟨hx, hg⟩, ⟨hy, he ▸ hg⟩, hxy⟩
      · rintro ⟨⟨hx, hg⟩, ⟨hy, hg'⟩, hxy⟩
        exact ⟨⟨⟨hx, hy, hxy⟩, hg.trans hg'.symm⟩, hg⟩
    · intro p hp
      have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_offDiag.1 hp').1)
  have key : ∀ m : ℕ, 8 * m ≤ 20 + (m * m - m) := by
    intro m
    rcases Nat.lt_or_ge m 5 with h | h
    · interval_cases m <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
      have e : (k + 5) * (k + 5) = k * k + 10 * k + 25 := by ring
      rw [e]
      omega
  rw [h1, h2, Finset.mul_sum]
  have h20 : 20 * #(I.image f) = ∑ _g ∈ I.image f, 20 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h20, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Finset.offDiag_card]
  exact key _

/-- `#(A.sym 5) = C(#A + 4, 5)` (stars and bars). -/
private lemma card_sym_five {N : ℕ} (A : Finset (ZMod N)) : #(A.sym 5) = (#A + 4).choose 5 := by
  classical
  have h1 := Finset.sym_map (n := 5) (Function.Embedding.subtype (· ∈ A)) A.attach
  rw [Finset.attach_map_val] at h1
  rw [h1, Finset.card_map, Finset.attach_eq_univ, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_coe]
  rfl

/-- At most `C(#A, 5)` of the 5-multisets from `A` have no repeated element. -/
private lemma card_sym_five_nodup_le {N : ℕ} (A : Finset (ZMod N)) :
    #((A.sym 5).filter fun s : Sym (ZMod N) 5 => (s : Multiset (ZMod N)).Nodup) ≤ (#A).choose 5 := by
  classical
  rw [← Finset.card_powersetCard 5 A]
  refine Finset.card_le_card_of_injOn (fun s => (s : Multiset (ZMod N)).toFinset) ?_ ?_
  · intro s hs
    have hs' := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
    refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩)
    · exact Finset.mem_sym_iff.1 hs'.1 x (Multiset.mem_toFinset.1 hx)
    · rw [Multiset.toFinset_card_of_nodup hs'.2]
      exact s.2
  · intro s hs t ht hst
    have hs' := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
    have ht' := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    apply Sym.coe_injective
    have h1 := congrArg Finset.val hst
    simp only [Multiset.toFinset_val, Multiset.dedup_eq_self.2 hs'.2,
      Multiset.dedup_eq_self.2 ht'.2] at h1
    exact h1

/-- The level-five Bonferroni bound. With `P` the number of ordered pairs of distinct
5-multisets from `A` with equal sums,
`20 C(n,5) + 8 C(n+4,5) ≤ 20 |5A| + P + 8 C(n,5)` for every valid `A` (any `N`). -/
private lemma bonferroni_five {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) :
    20 * (#A).choose 5 + 8 * (#A + 4).choose 5 ≤
      20 * #(A + A + A + A + A) +
        #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
          (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) +
        8 * (#A).choose 5 := by
  classical
  let M := (A.sym 5).filter fun s : Sym (ZMod N) 5 => ¬ (s : Multiset (ZMod N)).Nodup
  let K := (A.sym 5).filter fun s : Sym (ZMod N) 5 => (s : Multiset (ZMod N)).Nodup
  have hMK : #K + #M = #(A.sym 5) :=
    Finset.card_filter_add_card_filter_not (s := A.sym 5)
      (fun s : Sym (ZMod N) 5 => (s : Multiset (ZMod N)).Nodup)
  have hK : #K ≤ (#A).choose 5 := card_sym_five_nodup_le A
  have hsym := card_sym_five A
  have hbon := bonferroni_map45 M (fun s : Sym (ZMod N) 5 => (s : Multiset (ZMod N)).sum)
  have hPmono : #(M.offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
        (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) ≤
      #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
        (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2⟩
    rw [Finset.mem_offDiag] at hp ⊢
    exact ⟨(Finset.mem_filter.1 hp.1.1).1, (Finset.mem_filter.1 hp.1.2.1).1, hp.1.2.2⟩
  let R := M.image fun s : Sym (ZMod N) 5 => (s : Multiset (ZMod N)).sum
  have h5 : #R + (#A).choose 5 ≤ #(A + A + A + A + A) := by
    apply pack hv
    · intro t ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      exact ⟨s.val,fun _ hx => mem_sym_iff.mp (mem_filter.mp hs).1 _ hx,s.2,rfl,(mem_filter.mp hs).2⟩
    · intro t ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      exact (sum_mono s.val (fun _ hx => mem_sym_iff.mp (mem_filter.mp hs).1 _ hx) s.2).2 rfl
    · intro S hS
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
      simpa using (sum_mono S.val (fun _ hx => hs hx) (by simpa using hc : S.val.card = 5)).2 rfl
  change 8 * #M ≤ 20 * #R + _ at hbon
  omega

/- Quantitative consequences for a counterexample. The singleton projection
uses c ∈ A, so all repeated four-sums survive, even off the affine image. -/
private lemma sparse (ho : N % 2 = 1) (hv : IsValidMod A) (hn : #A = 9 ∨ #A = 10)
    (hb : #(A + A + A + A + A) < #A + (#A).choose 2 + (#A).choose 3 + (#A).choose 4 + (#A).choose 5) :
    #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1-p.2) = u-v) ≤ if #A = 9 then 64 else 85 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #A by omega)
  have h := (projection ho hv (by omega) (c:=x) (C:={x}) (by
    intro y hy; rw [mem_singleton] at hy; exact ⟨x,hx,by rw [hy];ring⟩)).2
  have eq : #(A \ {x}) = #A - 1 := by rw [← erase_eq,card_erase_of_mem hx]
  rw [if_pos hx,eq] at h
  rcases hn with hn|hn <;> rw [hn] at h hb ⊢ <;> norm_num [Nat.choose] at h hb ⊢ <;> omega

private lemma restrictions (ho : N % 2 = 1) (hv : IsValidMod A) (hn : #A = 9 ∨ #A = 10)
    (hb : #(A + A + A + A + A) < #A + (#A).choose 2 + (#A).choose 3 + (#A).choose 4 + (#A).choose 5) (c : ZMod N) :
    let r := #(A \ (A ∩ A.image (fun x => 2*x-c)))
    let U := #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1-p.2) = u-v)
    4 ≤ r ∧ (r = 4 → U ≤ if #A = 9 then 30 else 26) ∧
      (r = 5 → U ≤ if #A = 9 then 55 else 47) ∧ (r = 6 → U ≤ 78) := by
  let C := A ∩ A.image (fun x => 2*x-c)
  have hc : ∀ x ∈ C, ∃ z ∈ A, x = 2*z-c := by
    intro x hx
    obtain ⟨z,hz,e⟩ := mem_image.mp (mem_inter.mp hx).2
    exact ⟨z,hz,e.symm⟩
  have pos : 0 < #(A \ C) := by
    by_contra! h
    have sub : A ⊆ C := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    exact (not_lt_of_ge (closed_five hv (c:=c) (fun _ hx => hc _ (sub hx)))) hb
  have h := projection ho hv (by omega) hc
  have b := boundary ho hv c
  dsimp only at h b ⊢
  have eq : #C = #A - #(A \ C) := by
    have := card_sdiff_add_card_eq_card (show C ⊆ A from inter_subset_left)
    omega
  change 2 * #(A \ C) * #C ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1-p.2) = u-v) + #(A \ C)*(#(A \ C)+3) at b
  rw [eq] at b
  let r := #(A \ C)
  change 4 ≤ r ∧ (r = 4 → _ ) ∧ (r = 5 → _) ∧ (r = 6 → _)
  by_cases hr : r ≤ 6
  · have hp : 0 < r := pos
    generalize er : #(A \ C) = t at h b pos
    have et : r = t := er
    rw [et] at hr ⊢
    rcases hn with hn|hn <;> rw [hn] at h b hb ⊢ <;>
      interval_cases t <;> norm_num [Nat.choose] at h b hb ⊢ <;> (try split_ifs at h) <;> omega
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Remaining 9-point case: high energy, moderate exceptional count,
and no translate of the doubles missing fewer than four points. -/
def H1 : Prop :=
  ∀ N : ℕ, N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 9 → IsValidMod A →
    1494 < (∑ p ∈ A.offDiag,
      #(((A.powersetCard 3).image fun S => 2*p.1 + ∑ x ∈ S, x) ∩
        ((A.powersetCard 3).image fun S => 2*p.2 + ∑ x ∈ S, x))) →
    4207 < #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
      (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) →
    let U := #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1-p.2) = u-v)
    U ≤ 64 →
    (∀ c : ZMod N, let r := #(A \ (A ∩ A.image (fun x => 2*x-c)))
      4 ≤ r ∧ (r = 4 → U ≤ 30) ∧ (r = 5 → U ≤ 55)) →
    381 ≤ #(A + A + A + A + A)

/-- Remaining 10-point case: high energy, moderate exceptional count,
and no translate of the doubles missing fewer than four points. -/
def H2 : Prop :=
  ∀ N : ℕ, N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 10 → IsValidMod A →
    2580 < (∑ p ∈ A.offDiag,
      #(((A.powersetCard 3).image fun S => 2*p.1 + ∑ x ∈ S, x) ∩
        ((A.powersetCard 3).image fun S => 2*p.2 + ∑ x ∈ S, x))) →
    6319 < #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
      (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) →
    let U := #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1-p.2) = u-v)
    U ≤ 85 →
    (∀ c : ZMod N, let r := #(A \ (A ∩ A.image (fun x => 2*x-c)))
      4 ≤ r ∧ (r = 4 → U ≤ 26) ∧ (r = 5 → U ≤ 47) ∧ (r = 6 → U ≤ 78)) →
    637 ≤ #(A + A + A + A + A)

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.H1 := by
  intro h1 h2 n M hn ho B ha hv
  subst n
  have hi : Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) := by decide
  have goal : (∑ j ∈ Icc 1 5, (#B).choose j) =
      #B + (#B).choose 2 + (#B).choose 3 + (#B).choose 4 + (#B).choose 5 := by
    rw [hi]
    simp [Nat.choose_one_right]
    ring
  rw [goal]
  by_contra! hb
  have hs := sparse ho hv hn hb
  have hr := restrictions ho hv hn hb
  have he := bonferroni_five hv
  have ht := triple_energy hv
  dsimp only at ht
  rcases hn with hn|hn
  · rw [hn] at hs he ht hb
    norm_num [Nat.choose] at hs ht hb
    norm_num only [Nat.choose] at he
    have bound := h1 M ho B hn hv (by omega) (by omega) (by simpa using hs) (by
      intro c
      have h := hr c
      rw [hn] at h
      exact ⟨h.1,h.2.1,h.2.2.1⟩)
    omega
  rw [hn] at hs he ht hb
  norm_num [Nat.choose] at hs ht hb
  norm_num only [Nat.choose] at he
  have bound := h2 M ho B hn hv (by omega) (by omega) (by simpa using hs) (by
    intro c
    have h := hr c
    rw [hn] at h
    exact h)
  omega

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R3
