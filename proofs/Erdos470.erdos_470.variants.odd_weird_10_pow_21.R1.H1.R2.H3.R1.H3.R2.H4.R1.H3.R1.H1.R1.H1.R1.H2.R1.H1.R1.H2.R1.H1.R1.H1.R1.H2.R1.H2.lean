import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Credit: @para1lel

/-
Subset sums of divisors of 111969 cover [36,74646]. For a small
penultimate prefix m=Aq, check the residue of (2A−σ(A))q−σ(A) to
show that 2m−σ(m) ≥ 18. This leaves room for the last lift.
Use the product congruence for the eight remaining gaps, then the
necessary linear and quadratic conditions at the final prime.
-/

namespace TwoPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 36 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 123) : List ℕ :=
  [[], [1], [], [3], [1,3], [], [], [], [], [9], [1,9], [11], [3,9], [1,3,9], [3,11], [1,3,11], [3,13],
    [1,3,13], [], [], [9,11], [1,9,11], [9,13], [3,9,11], [1,3,9,11], [3,9,13], [1,3,9,13], [3,11,13],
    [1,3,11,13], [29], [3,27], [1,3,27], [3,29], [9,11,13], [1,9,11,13], [], [3,9,11,13],
    [1,3,9,11,13], [11,27], [3,9,27], [1,3,9,27], [3,11,27], [1,3,11,27], [3,13,27], [1,3,13,27],
    [3,13,29], [1,3,13,29], [9,11,27], [1,9,11,27], [9,13,27], [3,9,11,27], [1,3,9,11,27], [3,9,13,27],
    [1,3,9,13,27], [3,11,13,27], [1,3,11,13,27], [3,11,13,29], [1,3,11,13,29], [3,9,13,33], [3,27,29],
    [9,11,13,27], [1,9,11,13,27], [9,11,13,29], [3,9,11,13,27], [1,3,9,11,13,27], [3,9,11,13,29],
    [1,3,9,11,13,29], [11,27,29], [3,9,27,29], [1,3,9,27,29], [3,11,27,29], [1,3,11,27,29],
    [3,13,27,29], [1,3,13,27,29], [3,11,27,33], [1,3,11,27,33], [9,11,27,29], [1,9,11,27,29],
    [9,13,27,29], [3,9,11,27,29], [1,3,9,11,27,29], [3,9,13,27,29], [1,3,9,13,27,29], [3,11,13,27,29],
    [1,3,11,13,27,29], [3,9,13,27,33], [1,3,9,13,27,33], [3,11,13,27,33], [1,3,11,13,27,33],
    [9,11,13,27,29], [1,9,11,13,27,29], [3,9,13,27,39], [3,9,11,13,27,29], [1,3,9,11,13,27,29],
    [1,9,11,13,27,33], [9,11,13,29,33], [3,9,11,13,27,33], [1,3,9,11,13,27,33], [3,9,11,13,29,33],
    [1,3,9,11,13,29,33], [11,27,29,33], [3,9,27,29,33], [1,3,9,27,29,33], [3,11,27,29,33],
    [1,3,11,27,29,33], [3,13,27,29,33], [1,3,13,27,29,33], [3,9,27,29,39], [1,3,9,27,29,39],
    [9,11,27,29,33], [1,9,11,27,29,33], [9,13,27,29,33], [3,9,11,27,29,33], [1,3,9,11,27,29,33],
    [3,9,13,27,29,33], [1,3,9,13,27,29,33], [3,11,13,27,29,33], [1,3,11,13,27,29,33],
    [3,9,11,27,29,39], [1,3,9,11,27,29,39], [3,9,13,27,29,39], [1,3,9,13,27,29,39], [9,11,13,27,29,33]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 122) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 8 ∧ t ≠ 18 ∧ t ≠ 19 ∧ t ≠ 35) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 111969 ∧ d ≤ 39) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 123, (i.val ≠ 2 ∧ i.val ≠ 5 ∧ i.val ≠ 6 ∧ i.val ≠ 7 ∧ i.val ≠ 8 ∧ i.val ≠ 18 ∧ i.val ≠ 19 ∧ i.val ≠ 35) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 111969 ∧ d ≤ 39) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 123 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 35 ≤ hi) : Limited m a (hi + a) := by
  intro t hlo hhi
  by_cases ht : t ≤ hi
  · obtain ⟨s, hd, hs⟩ := h t hlo ht
    exact ⟨s, fun d hds => ⟨(hd d hds).1, (hd d hds).2.trans ha.2.1.le⟩, hs⟩
  obtain ⟨s, hd, hs⟩ := h (t - a) (by omega) (by omega)
  have hnot : a ∉ s := fun hm => ha.2.1.not_ge (hd a hm).2
  refine ⟨insert a s, ?_, ?_⟩
  · intro d hds
    rcases mem_insert.mp hds with rfl | hm
    · exact ⟨ha.1, le_rfl⟩
    · exact ⟨(hd d hm).1, (hd d hm).2.trans ha.2.1.le⟩
  · rw [sum_insert hnot, hs]
    omega

private def Represents (m t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m) ∧ ∑ d ∈ s, d = t

private def Covers (m hi : ℕ) : Prop :=
  ∀ t : ℕ, 36 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 111969 74646 := by
  have h : Limited 111969 39 122 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 87 (by decide)
  have h := extend h 99 (by decide)
  have h := extend h 117 (by decide)
  have h := extend h 143 (by decide)
  have h := extend h 261 (by decide)
  have h := extend h 297 (by decide)
  have h := extend h 319 (by decide)
  have h := extend h 351 (by decide)
  have h := extend h 377 (by decide)
  have h := extend h 429 (by decide)
  have h := extend h 783 (by decide)
  have h := extend h 957 (by decide)
  have h := extend h 1131 (by decide)
  have h := extend h 1287 (by decide)
  have h := extend h 2871 (by decide)
  have h := extend h 3393 (by decide)
  have h := extend h 3861 (by decide)
  have h := extend h 4147 (by decide)
  have h := extend h 8613 (by decide)
  have h := extend h 10179 (by decide)
  have h := extend h 12441 (by decide)
  have h := extend h 37323 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 111969 ∣ m) (ht : t ≤ 122) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 8 ∧ t ≠ 18 ∧ t ≠ 19 ∧ t ≠ 35) :
    Represents m t := by
  obtain ⟨s, hd, hs⟩ := seed_cover t ht hg
  exact ⟨s, fun d hds => (hd d hds).1.trans hm, hs⟩

private lemma combine {m v p x y : ℕ} (hp : 0 < p) (hv : v ∣ m) (hvp : ¬p ∣ v)
    (hx : Represents v x) (hy : Represents m y) : Represents (m*p) (x+p*y) := by
  obtain ⟨s, hd, hs⟩ := hx
  obtain ⟨u, hu, ht⟩ := hy
  have hdisj : Disjoint s (u.image (· * p)) := by
    refine disjoint_left.mpr fun d hds hdu => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
    exact hvp (dvd_trans (dvd_mul_left _ _) (hd _ hds))
  refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
  · intro d hds
    rcases mem_union.mp hds with hm | hm
    · exact dvd_mul_of_dvd_left ((hd d hm).trans hv) _
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    exact Nat.mul_dvd_mul_right (hu a ha) p
  · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
      ← sum_mul, ht, hs, mul_comm y]

private def Digits (p m : ℕ) : Prop :=
  ∀ t : ℕ, ∃ d, d ≤ 73 ∧ d % p = t % p ∧ Represents m d

private lemma digits3 : Digits 3 4147 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [11]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 4147) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 3 = i.val := by decide +kernel
  intro t
  let i : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits11 : Digits 11 10179 := by
  let f : Fin 11 → List ℕ := fun i =>
    [[], [1], [1,3,9], [3], [1,3], [3,13], [1,3,13], [29], [3,27], [9], [1,9]][i.val]!
  have h : ∀ i : Fin 11, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 10179) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 11 = i.val := by decide +kernel
  intro t
  let i : Fin 11 := ⟨t % 11, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits13 : Digits 13 8613 := by
  let f : Fin 13 → List ℕ := fun i =>
    [[], [1], [1,3,11], [3], [1,3], [1,3,27], [3,29], [9,11], [1,9,11], [9], [1,9], [11], [3,9]][i.val]!
  have h : ∀ i : Fin 13, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 8613) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 13 = i.val := by decide +kernel
  intro t
  let i : Fin 13 := ⟨t % 13, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits29 : Digits 29 3861 := by
  let f : Fin 29 → List ℕ := fun i =>
    [[], [1], [1,3,27], [3], [1,3], [1,9,11,13], [1,3,9,11,13,27], [3,9,11,13], [1,3,9,11,13], [9], [1,9],
    [11], [3,9], [1,3,9], [3,11], [1,3,11], [3,13], [1,3,13], [9,11,27], [1,9,11,27], [9,11], [1,9,11],
    [9,13], [3,9,11], [1,3,9,11], [3,9,13], [1,3,9,13], [3,11,13], [1,3,11,13]][i.val]!
  have h : ∀ i : Fin 29, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 3861) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 29 = i.val := by decide +kernel
  intro t
  let i : Fin 29 := ⟨t % 29, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 36*p + 73 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨d,dl,de,ds⟩ := hd t
    obtain ⟨u,he⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ t)).mp de
    have ht : d + p*u = t := by omega
    have low : 36 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 36]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 111969 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 5*p + 36 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-36)/p
    let d := (t-36)%p + 36
    have hd : d < p+36 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 36 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-36) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 5 ∧ w ≠ 6 ∧ w ≠ 7 ∧ w ≠ 8 ∧ w ≠ 18 ∧ w ≠ 19 ∧ w ≠ 35) :
        Represents (m*p^e) w := by
      by_cases low : 36 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6 ∧ u ≠ 7 ∧ u ≠ 8 ∧ u ≠ 18 ∧ u ≠ 19 ∧ u ≠ 35
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · let a := if 5 ≤ u ∧ u ≤ 8 then u-4 else if u = 19 then 2 else 1
      have ha : a ≤ 4 ∧ a ≤ u := by unfold a; split_ifs <;> omega
      have he : d + p*a + p*(u-a) = t := by
        rw [add_assoc, ← mul_add, Nat.add_sub_of_le ha.2]
        exact ht
      have hpa : p*a ≤ p*4 := Nat.mul_le_mul_left _ ha.1
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p*a) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by unfold a; split_ifs <;> omega))

private def Good (m : ℕ) := 111969 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = 2 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(5*p + 36) ≤ 2*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def first (a b c d : ℕ) := 3^a*11^b*13^c*29^d
private def core (a b c d e f : ℕ) := first a b c d*31^e*37^f

private lemma first_good {a b c d : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Good (first a b c d) := by
  have g₃ := scale_initial base_cover (by decide : 0 < 3) digits3 (by decide) (by decide)
    (by decide) (a-3)
  have g₁₁ := scale_initial g₃ (by decide : 0 < 11) digits11
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 36*11+73 ≤ 74646) (Nat.le_mul_of_pos_right _ (by positivity))) (b-1)
  have g₁₃ := scale_initial g₁₁ (by decide : 0 < 13) digits13
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (by have h : 0 < 3^(a-3)*11^(b-1) := by positivity
        rw [mul_assoc]; omega) (c-1)
  have g₂₉ := scale_initial g₁₃ (by decide : 0 < 29) digits29
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) (by decide)
    (by have h : 0 < 3^(a-3)*(11^(b-1)*13^(c-1)) := by positivity
        simp only [mul_assoc]; omega) (d-1)
  have hm : 111969*3^(a-3)*11^(b-1)*13^(c-1)*29^(d-1) = first a b c d := by
    have e₃ : 3^a = 3^3*3^(a-3) := by rw [← pow_add,Nat.add_sub_of_le ha]
    have e₁₁ : 11^b = 11^1*11^(b-1) := by rw [← pow_add,Nat.add_sub_of_le hb]
    have e₁₃ : 13^c = 13^1*13^(c-1) := by rw [← pow_add,Nat.add_sub_of_le hc]
    have e₂₉ : 29^d = 29^1*29^(d-1) := by rw [← pow_add,Nat.add_sub_of_le hd]
    unfold first
    rw [e₃,e₁₁,e₁₃,e₂₉]; ring
  rw [hm] at g₂₉
  refine ⟨?_,_,g₂₉,by rw [← hm]; ring⟩
  rw [← hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _

private lemma above {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 0 < a) (hl : a < p) (e : ℕ) :
    p.Coprime (a^e) :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hl)).pow_right e

private lemma first_coprime {p : ℕ} (hp : p.Prime) (hl : 29 < p) (a b c d : ℕ) :
    p.Coprime (first a b c d) :=
  (((above hp 3 (by decide) (by omega) a).mul_right (above hp 11 (by decide) (by omega) b)).mul_right
    (above hp 13 (by decide) (by omega) c)).mul_right (above hp 29 (by decide) hl d)

private lemma pair_coprime {p : ℕ} (hp : p.Prime) (hl : 31 < p) (a b c d e : ℕ) :
    p.Coprime (first a b c d * 31^e) :=
  (first_coprime hp (by omega) a b c d).mul_right (above hp 31 (by decide) hl e)

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 37 < p) (a b c d e f : ℕ) :
    p.Coprime (core a b c d e f) :=
  (pair_coprime hp (by omega) a b c d e).mul_right (above hp 37 (by decide) hl f)

private lemma prefix_good {a b c d : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (e f : ℕ) : Good (core a b c d e f) := by
  have g := first_good ha hb hc hd
  have u := Nat.le_of_dvd (by unfold first; positivity) g.1
  have ge := g.mul (by decide) (first_coprime (by decide : Nat.Prime 31) (by decide) a b c d) (by omega) e
  have v := Nat.le_of_dvd (by unfold first; positivity) ge.1
  exact ge.mul (by decide) (pair_coprime (by decide : Nat.Prime 37) (by decide) a b c d e) (by omega) f

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (u : ℕ) (pl : u + 1 ≤ p) (e : ℕ) :
    u * sigma 1 (p ^ e) ≤ (u+1) * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  have coeff : u * p ≤ (u+1) * (p - 1) := by
    have : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun x => u*x) this]
  calc
    _ = u * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ u * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = u * p * p ^ e := by ring
    _ ≤ (u+1) * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma gap_excess {n t : ℕ} (hwrd : n.Weird) (ht : 0 < t)
    (hs : sigma 1 n = 2*n+t) (gr : Good n) (hu : 3*t ≤ n) :
    t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 18 ∨ t = 19 ∨ t = 35 := by
  by_contra! h
  have hrep : Represents n t := by
    by_cases ge : 36 ≤ t
    · obtain ⟨_,hi',cover,hhi⟩ := gr
      exact cover t ge (by linarith only [hu,hhi,Nat.zero_le n])
    exact small gr.1 (by omega) h
  obtain ⟨z,dz,st⟩ := hrep
  apply represented_excess hwrd hs _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < n)⟩

private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,u,v,a,b =>
    decide (0 < b ∧ b + v*L < M) ||
      smallmod M L fuel v (u%v) b ((a+M-(u/v*b)%M)%M)

private lemma smallmod_sound {M L z : ℕ} (hm : 0 < M) (hz : z ≤ L) (k u v a b : ℕ)
    (hu : M ∣ u*z+a) (hv : M ∣ v*z+b) (hc : smallmod M L k u v a b = true) : False := by
  induction k generalizing u v a b with
  | zero => simp [smallmod] at hc
  | succ k ih =>
    rw [smallmod,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨bp,lt⟩|h
    · have hl := Nat.le_of_dvd (Nat.add_pos_right _ bp) hv
      exact lt.not_ge (hl.trans (by rw [add_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _))
    refine ih _ _ _ _ hv ?_ h
    let w := (u/v*b)%M
    have wl : w ≤ a+M := (Nat.mod_lt _ hm).le.trans (by omega)
    have hw : M ∣ u%v*z+(a+M-w) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv (u/v))).mpr
      have h₁ := congrArg (fun t => t*z) (Nat.mod_add_div u v)
      have h₂ : w+M*(u/v*b/M) = u/v*b := Nat.mod_add_div _ _
      have h₃ := Nat.sub_add_cancel wl
      have h₄ : u%v*z+(a+M-w)+u/v*(v*z+b) = u*z+a + M*(1+u/v*b/M) := by
        linarith only [h₁,h₂,h₃]
      rw [h₄]
      exact dvd_add hu (dvd_mul_right _ _)
    rw [Nat.dvd_iff_mod_eq_zero] at hw ⊢
    rw [Nat.add_mod,Nat.mod_mod]
    rw [Nat.add_mod] at hw
    exact hw

private def geom (p e : ℕ) := (p^(e+1)-1)/(p-1)

private lemma geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) : geom p e = sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp, geom, ← geom_sum_mul_of_one_le hp.one_le,
    Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

private def Q (l : ℕ) := (List.range l).filter (fun q => q.gcd 6469693230 == 1)

private def powers (cap skip p lo hi s a b : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  (List.range (hi+1)).all fun e =>
    decide (e < lo ∨ cap ≤ a*p^e*s ∨ geom p e % 3 = skip) ||
      next (a*p^e) (b*geom p e)

private def primes (cap skip low lo hi : ℕ) (ps : List ℕ) (s a b : ℕ)
    (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  ps.all fun p => decide (p ≤ low) || powers cap skip p lo hi s a b (next p)

private lemma use_power {cap skip p lo hi s a b e : ℕ} {next : ℕ → ℕ → Bool}
    (check : powers cap skip p lo hi s a b next = true) (hp : p.Prime)
    (l : lo ≤ e) (u : e ≤ hi) (size : a*p^e*s < cap) (nd : sigma 1 (p^e) % 3 ≠ skip) :
    next (a*p^e) (b*sigma 1 (p^e)) = true := by
  have h := List.all_eq_true.mp check e (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq,geom_eq hp] at h
  exact h.resolve_left (by omega)

private lemma use_prime {cap skip low lo hi s a b p e : ℕ} {ps : List ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (check : primes cap skip low lo hi ps s a b next = true) (hp : p.Prime)
    (lt : low < p) (mem : p ∈ ps) (l : lo ≤ e) (u : e ≤ hi) (size : a*p^e*s < cap)
    (nd : sigma 1 (p^e) % 3 ≠ skip) : next p (a*p^e) (b*sigma 1 (p^e)) = true := by
  have h := List.all_eq_true.mp check p mem
  rw [Bool.or_eq_true,decide_eq_true_eq] at h
  exact use_power (h.resolve_left lt.not_ge) hp l u size nd

private def gaps := [2,5,6,7,8,18,19,35]
private def test (a b : ℕ) := gaps.all (fun t => smallmod b (10^21/a) 48 b (2*a) 0 t)

private def terminal (q a b : ℕ) : Bool :=
  let D := 2*a-b
  let r := b/D+1
  decide (2*a ≤ b) || (decide (35 < b) && [2,5,6,7,8,18,19,35].all (fun t =>
    decide ((b-t)%D ≠ 0 ∧ ((b*(r+1)-t)%r^2 ≠ 0 ∨ r ≤ q ∨ r%3 = 0))))

private def room (a b : ℕ) := decide (10^11 ≤ a*39 ∨ 17 ≤ (b+17)%(2*a-b))

private def extra (a b : ℕ) :=
  let v := 2*b/(2*a-b)+2
  room a b && (decide (2*a ≤ b) || test a b ||
    (decide (b*(v+1)^2 ≤ 2*a*v^2) &&
     primes (10^21) 3 38 1 7 (Q (v+1)) 39 a b terminal))

private def certificate :=
  powers (10^21) 3 3 3 23 (11*13*29*31*37*39^2) 1 1 fun a b =>
    powers (10^21) 3 11 1 10 (13*29*31*37*39^2) a b fun a b =>
      powers (10^21) 3 13 1 9 (29*31*37*39^2) a b fun a b =>
        powers (10^21) 3 29 1 8 (31*37*39^2) a b fun a b =>
          powers (10^21) 3 31 1 8 (37*39^2) a b fun a b =>
            powers (10^21) 3 37 1 7 (39^2) a b extra

private lemma checked : certificate = true := by decide +kernel

private lemma q_mem {l q : ℕ} (hq : q.Prime) (ql : 29 < q) (qu : q < l) : q ∈ Q l := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr qu, ?_⟩
  apply beq_iff_eq.mpr
  change q.Coprime 6469693230
  apply hq.coprime_iff_not_dvd.mpr
  rw [show 6469693230 = 2*3*5*7*11*13*17*19*23*29 by decide]
  simp only [hq.dvd_mul]
  intro h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma mod_forbid {a b t z w : ℕ} (ha : 0 < a) (ht : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 18 ∨ t = 19 ∨ t = 35)
    (hc : test a b = true) (hn : a*z < 10^21) (eq : b*w=2*(a*z)+t) : False := by
  have mt : t ∈ ([2,5,6,7,8,18,19,35] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
  have hb : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at eq
    omega
  have size : z ≤ 10^21/a := by
    rw [Nat.le_div_iff_mul_le ha,mul_comm]
    exact hn.le
  have hu : b ∣ b*z+0 := by rw [add_zero]; exact dvd_mul_right _ _
  have hv : b ∣ 2*a*z+t := by rw [mul_assoc,← eq]; exact dvd_mul_right _ _
  exact smallmod_sound hb size _ _ _ _ _ hu hv (List.all_eq_true.mp hc _ mt)

private lemma sigma_core (a b c d e f : ℕ) :
    sigma 1 (core a b c d e f) = sigma 1 (3^a)*sigma 1 (11^b)*sigma 1 (13^c)*
      sigma 1 (29^d)*sigma 1 (31^e)*sigma 1 (37^f) := by
  have h₁₁ := ((by decide : Nat.Coprime 3 11).pow_left a).pow_right b
  have h₁₃ := (((by decide : Nat.Coprime 3 13).pow_left a).mul_left
    ((by decide : Nat.Coprime 11 13).pow_left b)).pow_right c
  have h₂₉ := ((((by decide : Nat.Coprime 3 29).pow_left a).mul_left
    ((by decide : Nat.Coprime 11 29).pow_left b)).mul_left
    ((by decide : Nat.Coprime 13 29).pow_left c)).pow_right d
  have h₃₁ := (first_coprime (by decide : Nat.Prime 31) (by decide) a b c d).symm.pow_right e
  have h₃₇ := (pair_coprime (by decide : Nat.Prime 37) (by decide) a b c d e).symm.pow_right f
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime h₃₇,isMultiplicative_sigma.map_mul_of_coprime h₃₁]
  unfold first
  rw [isMultiplicative_sigma.map_mul_of_coprime h₂₉,isMultiplicative_sigma.map_mul_of_coprime h₁₃,
    isMultiplicative_sigma.map_mul_of_coprime h₁₁]

private lemma core_bound {a b c d e f : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) : 128428443 ≤ core a b c d e f := by
  change 3^3*11^1*13^1*29^1*31^1*37^1 ≤ 3^a*11^b*13^c*29^d*31^e*37^f
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)) (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd)) (Nat.pow_le_pow_right (by decide) he)) (Nat.pow_le_pow_right (by decide) hf))

private lemma initial {a b c d e f : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (sz : core a b c d e f * 39^2 < 10^21) :
    extra (core a b c d e f) (sigma 1 (core a b c d e f)) = true := by
  have la := Nat.pow_le_pow_right (by decide : 0 < 3) ha
  have lb := Nat.pow_le_pow_right (by decide : 0 < 11) hb
  have lc := Nat.pow_le_pow_right (by decide : 0 < 13) hc
  have ld := Nat.pow_le_pow_right (by decide : 0 < 29) hd
  have le := Nat.pow_le_pow_right (by decide : 0 < 31) he
  have lf := Nat.pow_le_pow_right (by decide : 0 < 37) hf
  have ua : a ≤ 23 := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (by decide : 0 < 3) h
    exact (by decide : ¬ 3^24*11^1*13^1*29^1*31^1*37^1*39^2 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bad lb) lc) ld) le) lf)).trans_lt sz)
  have ub : b ≤ 10 := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (by decide : 0 < 11) h
    exact (by decide : ¬ 3^3*11^11*13^1*29^1*31^1*37^1*39^2 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul la bad) lc) ld) le) lf)).trans_lt sz)
  have uc : c ≤ 9 := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (by decide : 0 < 13) h
    exact (by decide : ¬ 3^3*11^1*13^10*29^1*31^1*37^1*39^2 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul la lb) bad) ld) le) lf)).trans_lt sz)
  have ud : d ≤ 8 := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (by decide : 0 < 29) h
    exact (by decide : ¬ 3^3*11^1*13^1*29^9*31^1*37^1*39^2 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul la lb) lc) bad) le) lf)).trans_lt sz)
  have ue : e ≤ 8 := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (by decide : 0 < 31) h
    exact (by decide : ¬ 3^3*11^1*13^1*29^1*31^9*37^1*39^2 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul la lb) lc) ld) bad) lf)).trans_lt sz)
  have uf : f ≤ 7 := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (by decide : 0 < 37) h
    exact (by decide : ¬ 3^3*11^1*13^1*29^1*31^1*37^8*39^2 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul la lb) lc) ld) le) bad)).trans_lt sz)
  unfold core first at sz
  have se : 3^a*11^b*13^c*29^d*31^e*(37*39^2) < 10^21 := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lf)).trans_lt sz
  have sd : 3^a*11^b*13^c*29^d*(31*37*39^2) < 10^21 := by
    rw [mul_assoc 31,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)).trans_lt se
  have sc : 3^a*11^b*13^c*(29*31*37*39^2) < 10^21 := by
    rw [mul_assoc 29,mul_assoc 29,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ld)).trans_lt sd
  have sb : 3^a*11^b*(13*29*31*37*39^2) < 10^21 := by
    rw [mul_assoc 13,mul_assoc 13,mul_assoc 13,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lc)).trans_lt sc
  have sa : 3^a*(11*13*29*31*37*39^2) < 10^21 := by
    rw [mul_assoc 11,mul_assoc 11,mul_assoc 11,mul_assoc 11,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lb)).trans_lt sb
  have ta := use_power checked (by decide : Nat.Prime 3) ha ua (by simpa only [one_mul] using sa) (by omega)
  simp only [one_mul] at ta
  have tb := use_power ta (by decide : Nat.Prime 11) hb ub sb (by omega)
  have tc := use_power tb (by decide : Nat.Prime 13) hc uc sc (by omega)
  have td := use_power tc (by decide : Nat.Prime 29) hd ud sd (by omega)
  have te := use_power td (by decide : Nat.Prime 31) he ue se (by omega)
  have tf := use_power te (by decide : Nat.Prime 37) hf uf sz (by omega)
  rw [sigma_core]
  exact tf

private lemma upper_two {a b q r j k v : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qr : q < r) (hv : 0 < v) (coef : b*(v+1)^2 ≤ 2*a*v^2)
    (ab : 2*(a*q^j*r^k) < b*sigma 1 (q^j)*sigma 1 (r^k)) : q < v+1 := by
  by_contra! bad
  have lu := Nat.mul_le_mul (upper_one hq v bad j) (upper_one hr v (by omega) k)
  have la := Nat.mul_lt_mul_of_pos_left ab (pow_pos hv 2)
  linarith only [la,Nat.mul_le_mul_left b lu,Nat.mul_le_mul_right (q^j*r^k) coef]

private lemma last_power {q a b t r k : ℕ} (hc : terminal q a b = true)
    (hb : b < 2*a) (ql : 39 ≤ q) (qr : q < r)
    (hr : r.Prime) (hk : 0 < k) (ht : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 18 ∨ t = 19 ∨ t = 35)
    (eq : b*sigma 1 (r^k) = 2*(a*r^k)+t) : False := by
  let D := 2*a-b
  have ht' : t ∈ ([2,5,6,7,8,18,19,35] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
  simp only [terminal,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨bl,hc⟩ := hc.resolve_left hb.not_ge
  have hD : D+b = 2*a := Nat.sub_add_cancel hb.le
  have dp : 0 < D := Nat.sub_pos_of_lt hb
  obtain ⟨h₁,h₂⟩ := hc t ht'
  change (b-t)%D ≠ 0 at h₁
  change (b*(b/D+1+1)-t)%(b/D+1)^2 ≠ 0 ∨ b/D+1 ≤ q ∨ (b/D+1)%3 = 0 at h₂
  rcases k with _|_|v
  · omega
  · rw [pow_one,sigma_prime hr] at eq
    apply h₁
    rw [← Nat.dvd_iff_mod_eq_zero]
    refine ⟨r, Nat.sub_eq_of_eq_add ?_⟩
    linarith only [eq,congrArg (fun u => u*r) hD]
  have lo : b < D*r := by
    by_contra! bad
    have prev : 1 ≤ ∑ i ∈ range v.succ, r^i := by
      simpa using single_le_sum (f:=fun i => r^i) (fun _ _ => Nat.zero_le _)
        (show 0 ∈ range v.succ by simp)
    rw [sigma_one_apply_prime_pow hr,sum_range_succ,sum_range_succ _ v.succ] at eq
    have hh : t < b := by omega
    change b*((∑ i ∈ range v.succ, r^i)+r^v.succ+r^v.succ.succ) =
      2*(a*r^v.succ.succ)+t at eq
    have hD' := congrArg (fun u => u*r^v.succ.succ) hD
    change (D+b)*r^v.succ.succ=2*a*r^v.succ.succ at hD'
    rw [pow_succ r v.succ] at eq hD'
    linarith only [eq, Nat.mul_le_mul_left b prev,hh,Nat.mul_le_mul_right (r^v.succ) bad,hD']
  have hi : D*(r-1) < b := by
    by_contra! bad
    have upper := Nat.mul_le_mul_left b (upper_one hr (r-1) (by have := hr.one_lt; omega) v.succ.succ)
    have tt : 0 < (r-1)*t := Nat.mul_pos (Nat.sub_pos_of_lt hr.one_lt) (by omega)
    change b*sigma 1 (r^v.succ.succ) = 2*(a*r^v.succ.succ)+t at eq
    linarith only [tt,upper,Nat.mul_le_mul_right (r^v.succ.succ) bad,
      congrArg (fun u => u*(r-1)) eq,congrArg (fun u => u*(r-1)*r^v.succ.succ) hD]
  have rh : b/D+1 = r := by
    have lo' := (Nat.div_lt_iff_lt_mul dp).mpr (by rwa [mul_comm] : b < r*D)
    have hi' := (Nat.le_div_iff_mul_le dp).mpr (by rw [mul_comm]; exact hi.le : (r-1)*D ≤ b)
    omega
  rw [rh] at h₂
  have nd : r%3 ≠ 0 := by
    intro h
    have h₃ := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  apply h₂.resolve_right (by omega)
  rw [← Nat.dvd_iff_mod_eq_zero]
  have h₀ : r^2 ∣ 2*(a*r^v.succ.succ) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow r (by omega)) _) _
  have h₃ : sigma 1 (r^v.succ.succ) = (r+1) + r^2*(∑ i ∈ range v.succ, r^i) := by
    rw [sigma_one_apply_prime_pow hr,sum_range_succ',sum_range_succ' _ v.succ]
    simp only [pow_zero,pow_succ,← sum_mul]
    ring
  rw [h₃,mul_add] at eq
  have hl : t ≤ b*(r+1) := le_trans (by omega : t ≤ b) (Nat.le_mul_of_pos_right _ (by omega))
  apply (Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_right (dvd_mul_right (r^2) (∑ i ∈ range v.succ, r^i)) b)).mpr
  rw [← Nat.sub_add_comm hl,eq,Nat.add_sub_cancel]
  exact h₀

private lemma away {D b p : ℕ} (dp : 0 < D) (lo : b < D*p)
    (rem : 17 ≤ (b+17)%D) : b+17 < D*p := by
  by_contra! bad
  have big := Nat.mod_lt (b+17) dp
  have small : b+17-D*p < D := by omega
  have h : (b+17)%D = b+17-D*p := by
    calc
      _ = (b+17-D*p + D*p)%D := by rw [Nat.sub_add_cancel bad]
      _ = _ := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  omega

private lemma final_room {A B p i r k t : ℕ} (hc : room A B = true) (lb : 128428443 ≤ A)
    (hp : p.Prime) (hr : r.Prime) (pl : 39 ≤ p) (pr : p < r) (hi : 0 < i) (hk : 0 < k)
    (hd : B < 2*A) (hm : B*sigma 1 (p^i) < 2*(A*p^i))
    (eq : B*sigma 1 (p^i)*sigma 1 (r^k) = 2*(A*p^i*r^k)+t) (ht : 0 < t)
    (sz : A*p^i*r^k < 10^21) : 3*(5*r+36) ≤ 2*(A*p^i) := by
  by_cases large : 10^11 ≤ A*p^i
  · have ru : r < 10^10 := by
      by_contra! bad
      exact (by decide : ¬ (10:ℕ)^11*10^10 < 10^21)
        ((Nat.mul_le_mul large (bad.trans (Nat.le_self_pow hk.ne' r))).trans_lt sz)
    omega
  have one : i = 1 := by
    by_contra! h
    have sq := (Nat.pow_le_pow_right (by decide : 0 < 39) (by omega : 2 ≤ i)).trans
      (Nat.pow_le_pow_left pl i)
    exact large ((by decide : 10^11 ≤ (128428443:ℕ)*39^2).trans (Nat.mul_le_mul lb sq))
  subst i
  rw [pow_one,sigma_prime hp] at eq hm
  rw [pow_one] at large ⊢
  rw [room,decide_eq_true_eq] at hc
  have rem := hc.resolve_left (fun h => large (h.trans (Nat.mul_le_mul_left _ pl)))
  have de := Nat.sub_add_cancel hd.le
  have dh : B < (2*A-B)*p := by linarith only [hm,congrArg (fun y => y*p) de]
  have gap := away (Nat.sub_pos_of_lt hd) dh rem
  have better : B*(p+1)+18 ≤ 2*(A*p) := by
    linarith only [gap,congrArg (fun y => y*p) de]
  have hi' : 18*r < 2*(A*p) := by
    have upper := Nat.mul_le_mul_left (B*(p+1)) (upper_one hr (r-1) (by omega) k)
    have tt : 0 < (r-1)*t := Nat.mul_pos (by omega) ht
    have ur := congrArg (fun v => (r-1)*v) eq
    have hu : (r-1)+1 = r := by omega
    rw [hu] at upper
    have pos : 0 < r^k := pow_pos hr.pos k
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r^k))
    linarith only [upper,tt,ur,Nat.mul_le_mul_right (r*r^k) better,
      congrArg (fun y => y*(A*p*r^k)) hu]
  omega

private lemma arithmetic {a b q r j k t : ℕ}
    (cert : extra a b = true) (mn : 128428443 ≤ a)
    (hq : q.Prime) (hr : r.Prime) (pl : 39 ≤ q) (qr : q < r)
    (hj : 0 < j) (hk : 0 < k) (ht : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 18 ∨ t = 19 ∨ t = 35)
    (hn : a*q^j*r^k < 10^21) (ld : b < 2*a) (md : b*sigma 1 (q^j) < 2*(a*q^j))
    (eq : b*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*q^j*r^k)+t) : False := by
  have ap : 0 < a := by omega
  dsimp only [extra] at cert
  rw [Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
  rcases cert.2 with (bad|good)|more
  · exact ld.not_ge bad
  · exact mod_forbid (w:=sigma 1 (q^j)*sigma 1 (r^k)) (z:=q^j*r^k) ap ht good
      (by rw [← mul_assoc]; exact hn) (by rw [← mul_assoc,← mul_assoc a]; exact eq)
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have uq := upper_two (v:=2*b/(2*a-b)+2) hq hr qr (Nat.succ_pos _) more.1 (by rw [eq]; omega)
  have mem := q_mem hq (by omega) uq
  have sj : a*q^j*39 < 10^21 :=
    (Nat.mul_le_mul_left _ ((pl.trans qr.le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have uj : j ≤ 7 := by
    by_contra! h
    have qx := (Nat.pow_le_pow_right (by decide : 0 < 39) h).trans (Nat.pow_le_pow_left pl j)
    exact (by decide : ¬ 128428443*39^8*39 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn qx)).trans_lt sj)
  have h := use_prime more.2 hq (by omega) mem hj uj sj (by omega)
  exact last_power h md pl qr hr hk ht eq

private lemma exclude {a b c d e f q r j k : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hj : 0 < j) (hk : 0 < k) (hq : q.Prime) (hr : r.Prime) (ql : 39 ≤ q) (qr : q < r)
    (hn : core a b c d e f*q^j*r^k < 10^21) (hwrd : (core a b c d e f*q^j*r^k).Weird)
    (hdef : ∀ u ∈ (core a b c d e f*q^j*r^k).properDivisors, u.Deficient) : False := by
  let A := core a b c d e f
  let m := A*q^j
  have cq := prefix_coprime hq (by omega) a b c d e f
  have cr := (prefix_coprime hr (by omega) a b c d e f).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have u : 128428443 ≤ A := core_bound ha hb hc hd he hf
  have ap : 0 < A := by omega
  have qp := ql.trans (Nat.le_self_pow hj.ne' q)
  have rp := (ql.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have sq : A < m := lt_mul_of_one_lt_right ap (by omega : 1 < q^j)
  have sr : m < m*r^k := lt_mul_of_one_lt_right (by omega) (by omega)
  have ls := deficient_bound hdef
    (show A ∣ m*r^k from dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (sq.trans sr)
  have ms := deficient_bound hdef (dvd_mul_right m (r^k)) sr
  have sz : A*39^2 < 10^21 := by
    rw [pow_two,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ qp) rp).trans_lt hn
  have cert := initial ha hb hc hd he hf sz
  have g := prefix_good ha hb hc hd e f
  have qu : q < 4000000 := by
    by_contra! h
    exact (by decide : ¬ 128428443*4000000*4000000 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul u (h.trans (Nat.le_self_pow hj.ne' q)))
        ((h.trans qr.le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
  have gq : Good m := g.mul hq cq (by change 3*(5*q+36) ≤ 2*A; omega) j
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 28 (by omega) k)
    change sigma 1 m * (28*sigma 1 (r^k)) ≤ 2*m*(29*r^k) at upper
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  unfold m A at eq ms
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j)] at eq ms
  have hroom : room A (sigma 1 A) = true := by
    have hc' := cert
    dsimp only [extra] at hc'
    rw [Bool.and_eq_true] at hc'
    exact hc'.1
  have room' := final_room hroom u hq hr ql qr hj hk ls ms eq ht hn
  have gr : Good (m*r^k) := gq.mul hr cr room' k
  have gap := gap_excess hwrd ht hs gr hu
  exact arithmetic cert u hq hr ql qr hj hk gap hn ls ms eq

end TwoPrimes

open TwoPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro xs ys hyp _
  obtain ⟨slot,hy,hl⟩ := hyp
  obtain ⟨⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_two.mp hl
  simp only [List.foldr_cons,List.foldr_nil] at hy
  obtain ⟨ql,ql',hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨u,a⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain ⟨⟨z,e⟩,xs,he,s₅,rfl⟩ := List.forall₂_cons_left_iff.mp s₄
  obtain ⟨⟨s,f⟩,xs,hf,s₆,rfl⟩ := List.forall₂_cons_left_iff.mp s₅
  obtain rfl := List.forall₂_nil_left_iff.mp s₆
  obtain rfl : 3 = u := ha.2.1
  obtain rfl : 11 = v := hb.2.1
  obtain rfl : 13 = w := hc.2.1
  obtain rfl : 29 = y := hd.2.1
  obtain rfl : 31 = z := he.2.1
  obtain rfl : 37 = s := hf.2.1
  intro n hn hw hdef
  have hn' : n = core a b c d e f*q^j*r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude ha.2.2.1 hb.2.2.1 hc.2.2.1 hd.2.2.1 he.2.2.1 hf.2.2.1 hj hk hq hr ql
    (by omega) hn hw hdef
