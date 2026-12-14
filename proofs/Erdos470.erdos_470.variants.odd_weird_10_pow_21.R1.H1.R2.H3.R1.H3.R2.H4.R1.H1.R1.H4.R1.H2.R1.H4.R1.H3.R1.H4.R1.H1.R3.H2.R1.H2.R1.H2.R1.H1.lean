import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1

-- Credit: @para1lel

/-
Divisor sums for 855 cover [57,627]. A second seed handles 19²,
and base-5 and base-19 digits lift both intervals to higher powers.
At the last prime use divisibility by six of the deficiency when 5
occurs once, or a four-variable AM–GM bound if 25 divides the prefix.
The six gaps then force 5² and 19⁴. A finite product congruence
excludes the remaining exponent patterns.
-/

namespace FivePrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 57 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 364) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [3,19], [3,5,15], [1,3,5,15], [1,9,15], [],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [3,9,19], [3,5,9,15], [1,3,5,9,15], [1,5,9,19],
    [1,15,19], [3,5,9,19], [1,3,5,9,19], [1,3,15,19], [5,15,19], [1,5,15,19], [], [3,5,15,19],
    [1,3,5,15,19], [1,9,15,19], [45], [3,9,15,19], [1,3,9,15,19], [5,9,15,19], [1,5,9,15,19], [5,45],
    [3,5,9,15,19], [1,3,5,9,15,19], [3,5,45], [1,3,5,45], [1,9,45], [], [3,9,45], [1,3,9,45], [5,9,45],
    [1,5,9,45], [1,15,45], [3,5,9,45], [1,3,5,9,45], [1,3,15,45], [5,15,45], [1,5,15,45], [3,19,45],
    [3,5,15,45], [1,3,5,15,45], [1,9,15,45], [5,9,57], [3,9,15,45], [1,3,9,15,45], [5,9,15,45],
    [1,5,9,15,45], [3,9,19,45], [3,5,9,15,45], [1,3,5,9,15,45], [1,5,9,19,45], [1,15,19,45],
    [3,5,9,19,45], [1,3,5,9,19,45], [1,3,15,19,45], [5,15,19,45], [1,5,15,19,45], [5,9,15,57],
    [3,5,15,19,45], [1,3,5,15,19,45], [1,9,15,19,45], [1,3,5,9,15,57], [3,9,15,19,45],
    [1,3,9,15,19,45], [5,9,15,19,45], [1,5,9,15,19,45], [1,3,15,19,57], [3,5,9,15,19,45],
    [1,3,5,9,15,19,45], [3,95], [3,5,15,19,57], [1,3,5,15,19,57], [1,9,15,19,57], [45,57],
    [3,9,15,19,57], [1,3,9,15,19,57], [5,9,15,19,57], [1,5,9,15,19,57], [5,45,57], [3,5,9,15,19,57],
    [1,3,5,9,15,19,57], [3,5,45,57], [1,3,5,45,57], [1,9,45,57], [1,3,5,9,95], [3,9,45,57],
    [1,3,9,45,57], [5,9,45,57], [1,5,9,45,57], [1,15,45,57], [3,5,9,45,57], [1,3,5,9,45,57],
    [1,3,15,45,57], [5,15,45,57], [1,5,15,45,57], [3,19,45,57], [3,5,15,45,57], [1,3,5,15,45,57],
    [1,9,15,45,57], [1,3,5,9,15,95], [3,9,15,45,57], [1,3,9,15,45,57], [5,9,15,45,57],
    [1,5,9,15,45,57], [3,9,19,45,57], [3,5,9,15,45,57], [1,3,5,9,15,45,57], [1,5,9,19,45,57],
    [1,15,19,45,57], [3,5,9,19,45,57], [1,3,5,9,19,45,57], [1,3,15,19,45,57], [5,15,19,45,57],
    [1,5,15,19,45,57], [5,9,15,19,95], [3,5,15,19,45,57], [1,3,5,15,19,45,57], [1,9,15,19,45,57],
    [1,3,5,9,15,19,95], [3,9,15,19,45,57], [1,3,9,15,19,45,57], [5,9,15,19,45,57], [1,5,9,15,19,45,57],
    [3,9,45,95], [3,5,9,15,19,45,57], [1,3,5,9,15,19,45,57], [1,5,9,45,95], [1,15,45,95],
    [3,5,9,45,95], [1,3,5,9,45,95], [1,3,15,45,95], [5,15,45,95], [1,5,15,45,95], [3,19,45,95],
    [3,5,15,45,95], [1,3,5,15,45,95], [1,9,15,45,95], [5,9,57,95], [3,9,15,45,95], [1,3,9,15,45,95],
    [5,9,15,45,95], [1,5,9,15,45,95], [3,9,19,45,95], [3,5,9,15,45,95], [1,3,5,9,15,45,95],
    [1,5,9,19,45,95], [1,15,19,45,95], [3,5,9,19,45,95], [1,3,5,9,19,45,95], [1,3,15,19,45,95],
    [5,15,19,45,95], [1,5,15,19,45,95], [5,9,15,57,95], [3,5,15,19,45,95], [1,3,5,15,19,45,95],
    [1,9,15,19,45,95], [1,3,5,9,15,57,95], [3,9,15,19,45,95], [1,3,9,15,19,45,95], [5,9,15,19,45,95],
    [1,5,9,15,19,45,95], [1,3,15,19,57,95], [3,5,9,15,19,45,95], [1,3,5,9,15,19,45,95], [3,19,171],
    [3,5,15,19,57,95], [1,3,5,15,19,57,95], [1,9,15,19,57,95], [45,57,95], [3,9,15,19,57,95],
    [1,3,9,15,19,57,95], [5,9,15,19,57,95], [1,5,9,15,19,57,95], [5,45,57,95], [3,5,9,15,19,57,95],
    [1,3,5,9,15,19,57,95], [3,5,45,57,95], [1,3,5,45,57,95], [1,9,45,57,95], [1,3,5,9,19,171],
    [3,9,45,57,95], [1,3,9,45,57,95], [5,9,45,57,95], [1,5,9,45,57,95], [1,15,45,57,95],
    [3,5,9,45,57,95], [1,3,5,9,45,57,95], [1,3,15,45,57,95], [5,15,45,57,95], [1,5,15,45,57,95],
    [3,19,45,57,95], [3,5,15,45,57,95], [1,3,5,15,45,57,95], [1,9,15,45,57,95], [1,3,5,9,15,19,171],
    [3,9,15,45,57,95], [1,3,9,15,45,57,95], [5,9,15,45,57,95], [1,5,9,15,45,57,95], [3,9,19,45,57,95],
    [3,5,9,15,45,57,95], [1,3,5,9,15,45,57,95], [1,5,9,19,45,57,95], [1,15,19,45,57,95],
    [3,5,9,19,45,57,95], [1,3,5,9,19,45,57,95], [1,3,15,19,45,57,95], [5,15,19,45,57,95],
    [1,5,15,19,45,57,95], [3,19,45,171], [3,5,15,19,45,57,95], [1,3,5,15,19,45,57,95],
    [1,9,15,19,45,57,95], [5,9,57,171], [3,9,15,19,45,57,95], [1,3,9,15,19,45,57,95],
    [5,9,15,19,45,57,95], [1,5,9,15,19,45,57,95], [3,9,19,45,171], [3,5,9,15,19,45,57,95],
    [1,3,5,9,15,19,45,57,95], [1,5,9,19,45,171], [1,15,19,45,171], [3,5,9,19,45,171],
    [1,3,5,9,19,45,171], [1,3,15,19,45,171], [5,15,19,45,171], [1,5,15,19,45,171], [5,9,15,57,171],
    [3,5,15,19,45,171], [1,3,5,15,19,45,171], [1,9,15,19,45,171], [1,3,5,9,15,57,171],
    [3,9,15,19,45,171], [1,3,9,15,19,45,171], [5,9,15,19,45,171], [1,5,9,15,19,45,171],
    [1,3,15,19,57,171], [3,5,9,15,19,45,171], [1,3,5,9,15,19,45,171], [3,95,171], [3,5,15,19,57,171],
    [1,3,5,15,19,57,171], [1,9,15,19,57,171], [45,57,171], [3,9,15,19,57,171], [1,3,9,15,19,57,171],
    [5,9,15,19,57,171], [1,5,9,15,19,57,171], [5,45,57,171], [3,5,9,15,19,57,171],
    [1,3,5,9,15,19,57,171], [3,5,45,57,171], [1,3,5,45,57,171], [1,9,45,57,171], [1,3,5,9,95,171],
    [3,9,45,57,171], [1,3,9,45,57,171], [5,9,45,57,171], [1,5,9,45,57,171], [1,15,45,57,171],
    [3,5,9,45,57,171], [1,3,5,9,45,57,171], [1,3,15,45,57,171], [5,15,45,57,171], [1,5,15,45,57,171],
    [3,19,45,57,171], [3,5,15,45,57,171], [1,3,5,15,45,57,171], [1,9,15,45,57,171],
    [1,3,5,9,15,95,171], [3,9,15,45,57,171], [1,3,9,15,45,57,171], [5,9,15,45,57,171],
    [1,5,9,15,45,57,171], [3,9,19,45,57,171], [3,5,9,15,45,57,171], [1,3,5,9,15,45,57,171],
    [1,5,9,19,45,57,171], [1,15,19,45,57,171], [3,5,9,19,45,57,171], [1,3,5,9,19,45,57,171],
    [1,3,15,19,45,57,171], [5,15,19,45,57,171], [1,5,15,19,45,57,171], [5,9,15,19,95,171],
    [3,5,15,19,45,57,171], [1,3,5,15,19,45,57,171], [1,9,15,19,45,57,171], [1,3,5,9,15,19,95,171],
    [3,9,15,19,45,57,171], [1,3,9,15,19,45,57,171], [5,9,15,19,45,57,171], [1,5,9,15,19,45,57,171],
    [3,9,45,95,171], [3,5,9,15,19,45,57,171], [1,3,5,9,15,19,45,57,171], [1,5,9,45,95,171],
    [1,15,45,95,171], [3,5,9,45,95,171], [1,3,5,9,45,95,171], [1,3,15,45,95,171], [5,15,45,95,171],
    [1,5,15,45,95,171], [3,19,45,95,171], [3,5,15,45,95,171], [1,3,5,15,45,95,171], [1,9,15,45,95,171],
    [5,9,57,95,171], [3,9,15,45,95,171], [1,3,9,15,45,95,171], [5,9,15,45,95,171],
    [1,5,9,15,45,95,171], [3,9,19,45,95,171], [3,5,9,15,45,95,171], [1,3,5,9,15,45,95,171],
    [1,5,9,19,45,95,171], [1,15,19,45,95,171], [3,5,9,19,45,95,171], [1,3,5,9,19,45,95,171],
    [1,3,15,19,45,95,171], [5,15,19,45,95,171], [1,5,15,19,45,95,171], [5,9,15,57,95,171],
    [3,5,15,19,45,95,171], [1,3,5,15,19,45,95,171], [1,9,15,19,45,95,171], [1,3,5,9,15,57,95,171],
    [3,9,15,19,45,95,171], [1,3,9,15,19,45,95,171], [5,9,15,19,45,95,171], [1,5,9,15,19,45,95,171],
    [1,3,15,19,57,95,171], [3,5,9,15,19,45,95,171], [1,3,5,9,15,19,45,95,171]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 363) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 26 ∧ t ≠ 41 ∧ t ≠ 56) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 855 ∧ d ≤ 171) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 364, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 26 ∧ i.val ≠ 41 ∧ i.val ≠ 56) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 855 ∧ d ≤ 171) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 364 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 56 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 57 ≤ t → t ≤ hi → Represents m t

private lemma early (m : ℕ) (hm : 855 ∣ m) : Limited m 285 648 := by
  have h : Limited m 171 363 := by
    intro t hl hu
    obtain ⟨s,hd,he⟩ := seed_cover t hu (by omega)
    exact ⟨s,fun d h => ⟨(hd d h).1.trans hm,(hd d h).2⟩,he⟩
  exact extend h 285 ⟨dvd_trans (by decide) hm, by decide⟩

private lemma base_cover : Covers 855 627 := by
  intro t hl hu
  obtain ⟨s,hd,he⟩ := early 855 (dvd_refl _) t hl (by omega)
  exact ⟨s,fun d h => (hd d h).1,he⟩

private lemma second_cover : Covers 16245 11913 := by
  have h := early 16245 (by decide)
  have h := extend h 361 (by decide)
  have h := extend h 855 (by decide)
  have h := extend h 1083 (by decide)
  have h := extend h 1805 (by decide)
  have h := extend h 3249 (by decide)
  have h := extend h 5415 (by decide)
  intro t hl hu
  obtain ⟨s,hd,he⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s,fun d h => (hd d h).1,he⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 855 ∣ m) (ht : t ≤ 363) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 26 ∧ t ≠ 41 ∧ t ≠ 56) :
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
  ∀ t : ℕ, ∃ d, d ≤ 45 ∧ d % p = t % p ∧ Represents m d

private lemma digits5 : Digits 5 9 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [3,9], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 9) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits19 : Digits 19 45 := by
  let f : Fin 19 → List ℕ := fun i =>
    [[], [1], [1,5,15], [3], [1,3], [5], [1,5], [45], [3,5], [1,3,5], [1,9], [1,5,9,15], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9]][i.val]!
  have h : ∀ i : Fin 19, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 45) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 19 = i.val := by decide +kernel
  intro t
  let i : Fin 19 := ⟨t % 19, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 57*p + 45 ≤ hi) (e : ℕ) :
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
    have low : 57 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 57]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 855 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 57 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-57)/p
    let d := (t-57)%p + 57
    have hd : d < p+57 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 57 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-57) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 11 ∧ w ≠ 26 ∧ w ≠ 41 ∧ w ≠ 56) :
        Represents (m*p^e) w := by
      by_cases low : 57 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 26 ∧ u ≠ 41 ∧ u ≠ 56
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := 855 ∣ m ∧ ∃ hi, Covers m hi ∧ 15 * hi = 11 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 15*(2*p + 57) ≤ 11*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (b c : ℕ) := 9*5^b*19^c

private lemma prefix_good {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Good (core b c) := by
  have base : Good (core 1 c) := by
    rcases hc.eq_or_lt with rfl|hl
    · exact ⟨dvd_refl _,627,base_cover,by decide⟩
    have hm : core 1 c = 16245*19^(c-2) := by
      unfold core
      rw [show 19^c = 19^2*19^(c-2) by rw [← pow_add,Nat.add_sub_of_le hl]]
      ring
    rw [hm]
    exact ⟨dvd_mul_of_dvd_left (by decide) _,_,scale_initial second_cover (by decide : 0 < 19)
      digits19 (by decide) (by decide) (by decide) (c-2),by ring⟩
  obtain ⟨hd,hi,h,eq⟩ := base
  have le : 855 ≤ core 1 c := Nat.le_of_dvd (by unfold core; positivity) hd
  have hm : core b c = core 1 c * 5^(b-1) := by
    unfold core
    rw [show 5^b = 5^1*5^(b-1) by rw [← pow_add,Nat.add_sub_of_le hb]]
    ring
  rw [hm]
  exact ⟨dvd_mul_of_dvd_left hd _,_,scale_initial h (by decide : 0 < 5)
    digits5 (dvd_trans (by decide) hd) (by decide) (by omega) (b-1),
    by rw [← mul_assoc,eq,mul_assoc]⟩

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 19 < p) (b c : ℕ) :
    p.Coprime (core b c) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro ((h|h)|h)
  · change p ∣ 3^2 at h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (b c : ℕ) : sigma 1 (core b c) =
    13*sigma 1 (5^b)*sigma 1 (19^c) := by
  have cp : (9*5^b).Coprime (19^c) := ((by decide : Nat.Coprime 9 19).mul_left
    ((by decide : Nat.Coprime 5 19).pow_left b)).pow_right c
  have sq : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 9 5).pow_right b),sq]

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

private lemma pair_mean (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
  rcases le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (d^2)]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (d^2)]

private lemma four_mean (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 16 * ((4*(a*b))*(4*(c*d))) := by ring
    _ ≤ 16 * ((a+b)^2 * (c+d)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair_mean a b) (pair_mean c d))
    _ = (4*((a+b)*(c+d)))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair_mean _ _) _
    _ = _ := by ring

private lemma four_primes {x p q r b c D L : ℕ} (hx : x.Prime) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (xl : 21 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (sig : sigma 1 (core b c) = D)
    (ratio : L*(2*core b c) ≤ D*(2+L)) (pos : 0 < D)
    (h : sigma 1 (core b c*x*p*q*r) < 2*(core b c*x*p*q*r)) : (2*L)^4 ≤ x*p*q*r := by
  have cx := prefix_coprime hx (by omega) b c
  have cp := (prefix_coprime hp (by omega) b c).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) b c).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  have cr := (((prefix_coprime hr (by omega) b c).mul_right
    ((Nat.coprime_primes hr hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hr hp).mpr (by omega))).mul_right
    ((Nat.coprime_primes hr hq).mpr qr.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cr.symm,
    isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr,sig] at h
  let a := x*p*q*r
  let w := p*q*r+x*q*r+x*p*r+x*p*q
  have res : D*(a+w) < 2*core b c*a := by
    unfold a w
    linarith only [h,Nat.zero_le (D*(x*p)),Nat.zero_le (D*(x*q)),Nat.zero_le (D*(x*r)),
      Nat.zero_le (D*(p*q)),Nat.zero_le (D*(p*r)),Nat.zero_le (D*(q*r)),Nat.zero_le (D*x),
      Nat.zero_le (D*p),Nat.zero_le (D*q),Nat.zero_le (D*r),Nat.zero_le D]
  have hl : L*w ≤ 2*a := by
    apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [Nat.mul_le_mul_left L res.le,Nat.mul_le_mul_right a ratio]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 by decide)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hx.pos hp.pos) hq.pos) hr.pos) 3)
  calc
    _ = L^4*(256*((p*q*r)*(x*q*r)*(x*p*r)*(x*p*q))) := by ring
    _ ≤ L^4*w^4 := Nat.mul_le_mul_left _ (four_mean _ _ _ _)
    _ = (L*w)^4 := (mul_pow _ _ _).symm
    _ ≤ (2*a)^4 := Nat.pow_le_pow_left hl _
    _ = _ := by unfold a; ring

private lemma lower {u v b c : ℕ} (hb : u ≤ b) (hc : v ≤ c) :
    core u v ≤ core b c := Nat.mul_le_mul
      (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
      (Nat.pow_le_pow_right (by decide) hc)

private lemma force {A x p q r s f i j k l : ℕ}
    (al : 29322225 ≤ A) (xl : 23 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hm : 68^4 ≤ x*p*q*r) (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21) :
    A*68^5 < 10^21 ∧ f+i+j+k+l ≤ 8 := by
  have sl : 68 ≤ s := by
    by_contra! ge
    exact (by decide : ¬68^4 ≤ 67*67*67*67) (hm.trans (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)))
  have eq : A*x^f*p^i*q^j*r^k*s^l =
      A*(x*p*q*r*s)*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)*s^(l-1)) := by
    rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
      show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
      show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
      show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk],
      show s^l = s*s^(l-1) by rw [← pow_succ', Nat.sub_add_cancel hl]]
    ring
  rw [eq] at hn
  have bd : A*68^5*23^(f-1+(i-1)+(j-1)+(k-1)+(l-1)) < 10^21 := by
    rw [pow_succ 68 4,pow_add,pow_add,pow_add,pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left A (Nat.mul_le_mul hm sl))
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_left xl _) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _))) hn
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) bd,?_⟩
  by_contra! ge
  exact (by decide : ¬29322225*68^5*23^4 < 10^21)
    (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ al)
      (Nat.pow_le_pow_right (by decide) (by omega))) bd)

private def casesAB (a b : ℕ) : Prop :=
  (a = 29322225 ∧ b = 55437083) ∨
  (a = 10585323225 ∧ b = 20012795023) ∨
  (a = 733055625 ∧ b = 1396656833) ∨
  (a = 264633080625 ∧ b = 504193319773) ∨
  (a = 18326390625 ∧ b = 34927150583) ∨
  (a = 458159765625 ∧ b = 873189494333)

private def total (b c : ℕ) := 13*(∑ i ∈ range (b+1), 5^i : ℕ) *
    (∑ i ∈ range (c+1), 19^i)

private lemma classify {b c : ℕ} (hb : 2 ≤ b) (hc : 4 ≤ c)
    (hn : core b c * 68^5 < 10^21) (hs : ¬3 ∣ sigma 1 (core b c))
    (ht : ¬5 ∣ sigma 1 (core b c)) : casesAB (core b c) (sigma 1 (core b c)) := by
  have bu : b < 9 := by
    by_contra! ge
    exact (by decide : ¬core 9 4 * 68^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge hc)) hn)
  have cu : c < 8 := by
    by_contra! ge
    exact (by decide : ¬core 2 8 * 68^5 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb ge)) hn)
  have sig : sigma 1 (core b c) = total b c := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 19)]
    rfl
  rw [sig] at hs ht ⊢
  have check : ∀ b : Fin 9, ∀ c : Fin 8,
      2 ≤ b.val → 4 ≤ c.val → core b c * 68^5 < 10^21 →
      ¬3 ∣ total b c → ¬5 ∣ total b c → casesAB (core b c) (total b c) := by
    unfold casesAB
    decide +kernel
  exact check ⟨b,bu⟩ ⟨c,cu⟩ hb hc hn hs ht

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

private def simple (a b : ℕ) := smallmod b (10^21/a) 34 b a 0 1

private lemma simple_sound {a b z : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a*z < 10^21)
    (hd : b ∣ a*z+1) (h : simple a b = true) : False := by
  have hz : z ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hu : b ∣ b*z + 0 := by rw [add_zero]; exact dvd_mul_right _ _
  exact smallmod_sound hb hz _ _ _ _ _ hu hd h

private lemma forced {a m z : ℕ} (u : ℕ) (hp : a.Coprime m) (r : u < m)
    (w : m ∣ a*u+1) (bound : 10^21 ≤ a*(u+m)) (hd : ¬u.Coprime 209)
    (hn : a*z < 10^21) (cp : z.Coprime 209) (eq : m ∣ a*z+1) : False := by
  have e : a*z+1 ≡ a*u+1 [MOD m] := by
    change (a*z+1)%m = (a*u+1)%m
    rw [Nat.mod_eq_zero_of_dvd eq,Nat.mod_eq_zero_of_dvd w]
  have h : z ≡ u [MOD m] := Nat.ModEq.cancel_left_of_coprime hp.symm (Nat.ModEq.add_right_cancel' 1 e)
  change z%m = u%m at h
  rw [Nat.mod_eq_of_lt r] at h
  have he := Nat.mod_add_div z m
  rw [h] at he
  by_cases d : z/m = 0
  · rw [d,mul_zero,add_zero] at he
    exact hd (he.symm ▸ cp)
  have lm : m ≤ m*(z/m) := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero d)
  exact hn.not_ge (bound.trans (Nat.mul_le_mul_left _ ((Nat.add_le_add_left lm u).trans he.le)))

private def obstruct (a m : ℕ) : Bool :=
  simple a m || decide ((a=15511457025 ∧ m=61313413798) ∨ (a=10585323225 ∧ m=320204720368))

private lemma obstruct_sound {a m z : ℕ} (ha : 0 < a) (hm : 0 < m) (hn : a*z < 10^21)
    (cp : z.Coprime 209) (hd : m ∣ a*z+1) (h : obstruct a m = true) : False := by
  rw [obstruct,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact simple_sound ha hm hn hd h
  · exact forced 53494443211 (by decide) (by decide) (by decide) (by decide) (by decide) hn cp hd
  · exact forced 79197918823 (by decide) (by decide) (by decide) (by decide) (by decide) hn cp hd

private def test (A B e : ℕ) :=
  (List.range 1263).all fun x =>
    decide (x < 23 ∨ x%2 = 0 ∨ 3 ∣ x ∨ 10^21 ≤ A*x^e*68^4) ||
    obstruct (A*x^e) (2*B*(∑ j ∈ range (e+1), x^j))

private def coeffs (A B : ℕ) :=
  29322225 ≤ A ∧ 0 < B ∧ 3 ∣ A ∧ (B%3 = 2 ∨ obstruct A (16*B) = true) ∧
    test A B 2 = true ∧ test A B 3 = true ∧ test A B 4 = true

private lemma cert29322225 : coeffs 29322225 55437083 := by unfold coeffs; decide +kernel

private lemma cert10585323225 : coeffs 10585323225 20012795023 := by unfold coeffs; decide +kernel

private lemma cert733055625 : coeffs 733055625 1396656833 := by unfold coeffs; decide +kernel

private lemma cert264633080625 : coeffs 264633080625 504193319773 := by unfold coeffs; decide +kernel

private lemma cert18326390625 : coeffs 18326390625 34927150583 := by unfold coeffs; decide +kernel

private lemma cert458159765625 : coeffs 458159765625 873189494333 := by unfold coeffs; decide +kernel

private lemma checked {a b : ℕ} (h : casesAB a b) : coeffs a b := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cert29322225
  · exact cert10585323225
  · exact cert733055625
  · exact cert264633080625
  · exact cert18326390625
  · exact cert458159765625

private lemma even_one {p e : ℕ} (hp : p.Prime) (op : Odd p) (he : e = 1) :
    2 ∣ sigma 1 (p^e) := by
  rw [he,pow_one,sigma_prime hp]
  rw [Nat.odd_iff] at op
  omega

private lemma four {x p q r f i j k : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (deg : f+i+j+k ≤ 6) :
    4 ∣ sigma 1 (x^f) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) := by
  rw [mul_assoc (sigma 1 (x^f) * _)]
  by_cases hl : f=1 ∨ i=1
  · by_cases hr' : j=1 ∨ k=1
    · have l : 2 ∣ sigma 1 (x^f) * sigma 1 (p^i) := by
        rcases hl with h|h
        · exact dvd_mul_of_dvd_left (even_one hx ox h) _
        · exact dvd_mul_of_dvd_right (even_one hp op h) _
      have r' : 2 ∣ sigma 1 (q^j) * sigma 1 (r^k) := by
        rcases hr' with h|h
        · exact dvd_mul_of_dvd_left (even_one hq oq h) _
        · exact dvd_mul_of_dvd_right (even_one hr or' h) _
      exact Nat.mul_dvd_mul l r'
    · exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (even_one hx ox (by omega))
        (even_one hp op (by omega))) _
  · exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (even_one hq oq (by omega))
      (even_one hr or' (by omega))) _

private lemma free {x : ℕ} (hx : x.Prime) (xl : 23 ≤ x) : x.Coprime 209 := by
  apply hx.coprime_iff_not_dvd.mpr
  change ¬x ∣ 11*19
  intro h
  rcases hx.dvd_mul.mp h with h|h <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma repeated {A B x p q r s f i j k l : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 23 ≤ x) (pl : 23 ≤ p) (ql : 23 ≤ q) (rl : 23 ≤ r) (sl : 23 ≤ s)
    (hf : 2 ≤ f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (deg : f+i+j+k+l ≤ 8) (big : 68^4 ≤ p*q*r*s)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+2) : False := by
  obtain ⟨al,bp,_,_,h2,h3,h4⟩ := c
  have run : test A B f = true := by
    rcases (show f=2 ∨ f=3 ∨ f=4 by omega) with rfl|rfl|rfl
    · exact h2
    · exact h3
    · exact h4
  let z := p^i*q^j*r^k*s^l
  have lowerZ : 68^4 ≤ z := big.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.le_self_pow hi.ne' p) (Nat.le_self_pow hj.ne' q)) (Nat.le_self_pow hk.ne' r))
    (Nat.le_self_pow hl.ne' s))
  have cp : z.Coprime 209 := (((((free hp pl).pow_left i).mul_left
    ((free hq ql).pow_left j)).mul_left ((free hr rl).pow_left k)).mul_left ((free hs sl).pow_left l))
  have hn' : A*x^f*z < 10^21 := by simpa only [z,← mul_assoc] using hn
  have hu := lt_of_le_of_lt (Nat.mul_le_mul_left _ lowerZ) hn'
  have xu : x < 1263 := by
    by_contra! ge
    exact (by decide : ¬29322225*1263^2*68^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul al
        ((Nat.pow_le_pow_left ge _).trans (Nat.pow_le_pow_right hx.pos hf)))) hu)
  have nd : ¬3 ∣ x := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hx).mp h
    omega
  have h := List.all_eq_true.mp run x (List.mem_range.mpr xu)
  rw [Bool.or_eq_true,decide_eq_true_eq] at h
  have ok := h.resolve_left (by rw [Nat.odd_iff] at ox; omega)
  rw [← sigma_one_apply_prime_pow hx] at ok
  have dv := Nat.mul_dvd_mul (dvd_refl (B*sigma 1 (x^f)))
    (four hp hq hr hs op oq or' os hi hj hk hl (by omega))
  simp only [← mul_assoc] at dv
  rw [he,show B*sigma 1 (x^f)*4 = 2*(2*B*sigma 1 (x^f)) by ring,
    show 2*(A*x^f*p^i*q^j*r^k*s^l)+2 = 2*(A*x^f*z+1) by unfold z; ring] at dv
  have sp : 0 < sigma 1 (x^f) := by
    rw [sigma_one_apply_prime_pow hx]
    exact sum_pos (fun _ _ => pow_pos hx.pos _) (nonempty_range_iff.mpr (by omega))
  exact obstruct_sound (Nat.mul_pos (by omega) (pow_pos hx.pos f)) (by positivity) hn' cp
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv) ok

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 23 ≤ p) (op : Odd p)
    (bad : ¬3 ∣ p+1) : p%6 = 1 := by
  have np : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  rw [Nat.odd_iff] at op
  have hm : (p%6)%2 = 1 := by rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]; exact op
  have hn : ¬3 ∣ p%6 := by
    simpa [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] using np
  have he : ¬3 ∣ p%6+1 := by
    intro h
    apply bad
    rw [← Nat.mod_add_div p 6,add_right_comm]
    exact dvd_add h (dvd_mul_of_dvd_left (by decide) _)
  have hl : p%6 < 6 := Nat.mod_lt _ (by decide)
  generalize p%6 = u at hm hn he hl ⊢
  interval_cases u <;> omega

private lemma single_res {x : ℕ} (hx : x.Prime) (xl : 23 ≤ x) (ox : Odd x)
    (h : ¬3 ∣ sigma 1 x) : sigma 1 x % 3 = 2 := by
  rw [sigma_prime hx] at h ⊢
  have := residue_one hx xl ox h
  omega

private lemma twice {a : ℕ} (o : Odd a) : 2 ∣ a+1 := by
  obtain ⟨k,h⟩ := o
  omega

private lemma singles {A B x p q r s : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 23 ≤ x) (pl : 23 ≤ p) (ql : 23 ≤ q) (rl : 23 ≤ r) (sl : 23 ≤ s)
    (hn : A*x*p*q*r*s < 10^21)
    (he : B*sigma 1 x*sigma 1 p*sigma 1 q*sigma 1 r*sigma 1 s = 2*(A*x*p*q*r*s)+2) : False := by
  obtain ⟨al,bp,da,h,_⟩ := c
  rcases h with mb|run
  · have d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da x) p) q) r) s
    have bad : ¬3 ∣ B*sigma 1 x*sigma 1 p*sigma 1 q*sigma 1 r*sigma 1 s := by omega
    have mx := single_res hx xl ox (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _))
    have mp := single_res hp pl op (fun h => bad (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
    have mq := single_res hq ql oq (fun h => bad (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
    have mr := single_res hr rl or' (fun h => bad (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h _) _))
    have ms := single_res hs sl os (fun h => bad (dvd_mul_of_dvd_right h _))
    have mod : B*sigma 1 x*sigma 1 p*sigma 1 q*sigma 1 r*sigma 1 s % 3 = 1 := by
      rw [Nat.mul_mod _ (sigma 1 s),Nat.mul_mod _ (sigma 1 r),Nat.mul_mod _ (sigma 1 q),
        Nat.mul_mod _ (sigma 1 p),Nat.mul_mod _ (sigma 1 x),mb,mx,mp,mq,mr,ms]
    omega
  · have cp := ((((free hx xl).mul_left (free hp pl)).mul_left (free hq ql)).mul_left
      (free hr rl)).mul_left (free hs sl)
    rw [sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr,sigma_prime hs] at he
    have dv := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_refl B) (twice ox)) (twice op)) (twice oq)) (twice or')) (twice os)
    rw [he,show B*2*2*2*2*2 = 2*(16*B) by ring,
      show 2*(A*x*p*q*r*s)+2 = 2*(A*(x*p*q*r*s)+1) by ring] at dv
    have hn' : A*(x*p*q*r*s) < 10^21 := by simpa only [← mul_assoc] using hn
    exact obstruct_sound (by omega) (by positivity) hn' cp
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv) run

private lemma any_order {A B x p q r s f i j k l : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 23 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (deg : f+i+j+k+l ≤ 8) (big : 68^4 ≤ x*p*q*r)
    (hn : A*x^f*p^i*q^j*r^k*s^l < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) =
      2*(A*x^f*p^i*q^j*r^k*s^l)+2) : False := by
  have pl := xl.trans xp.le
  have ql := pl.trans pq.le
  have rl := ql.trans qr.le
  have sl := rl.trans rs.le
  by_cases f2 : 2 ≤ f
  · exact repeated c hx hp hq hr hs ox op oq or' os xl pl ql rl sl f2 hi hj hk hl deg
      (big.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul xp.le pq.le) qr.le) rs.le)) hn he
  by_cases i2 : 2 ≤ i
  · exact repeated c hp hx hq hr hs op ox oq or' os pl xl ql rl sl i2 hf hj hk hl (by omega)
      (big.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl pq.le) qr.le) rs.le))
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hn)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using he)
  by_cases j2 : 2 ≤ j
  · exact repeated c hq hx hp hr hs oq ox op or' os ql xl pl rl sl j2 hf hi hk hl (by omega)
      (big.trans (Nat.mul_le_mul (Nat.mul_le_mul le_rfl qr.le) rs.le))
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hn)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using he)
  by_cases k2 : 2 ≤ k
  · exact repeated c hr hx hp hq hs or' ox op oq os rl xl pl ql sl k2 hf hi hj hl (by omega)
      (big.trans (Nat.mul_le_mul le_rfl rs.le))
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hn)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using he)
  by_cases l2 : 2 ≤ l
  · exact repeated c hs hx hp hq hr os ox op oq or' sl xl pl ql rl l2 hf hi hj hk (by omega) big
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hn)
      (by simpa only [mul_assoc,mul_comm,mul_left_comm] using he)
  simp only [show f=1 by omega,show i=1 by omega,show j=1 by omega,show k=1 by omega,
    show l=1 by omega,pow_one] at he hn
  exact singles c hx hp hq hr hs ox op oq or' os xl pl ql rl sl hn he

private lemma two_single {x p q r s f i j k l : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (deg : f+i+j+k+l ≤ 8) :
    4 ∣ sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l) := by
  by_cases ge : 2 ≤ l
  · exact dvd_mul_of_dvd_left (four hx hp hq hr ox op oq or' hf hi hj hk (by omega)) _
  have hs' := even_one hs os (by omega : l=1)
  refine Nat.mul_dvd_mul (show 2 ∣ sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) from ?_) hs'
  by_cases fx : f=1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_one hx ox fx) _) _) _
  by_cases ip : i=1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_one hp op ip) _) _) _
  by_cases jq : j=1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_one hq oq jq) _) _
  exact dvd_mul_of_dvd_right (even_one hr or' (by omega : k=1)) _

private lemma exclude {b c x p q r s f i j k l : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r) (os : Odd s)
    (xl : 21 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (hn : core b c * x^f * p^i * q^j * r^k * s^l < 10^21)
    (hw : (core b c * x^f * p^i * q^j * r^k * s^l).Weird)
    (hdef : ∀ u ∈ (core b c * x^f * p^i * q^j * r^k * s^l).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) b c
  have cp := (prefix_coprime hp (by omega) b c).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) b c).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) b c).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cs := ((((prefix_coprime hs (by omega) b c).mul_right
    (((Nat.coprime_primes hs hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right j)).mul_right
    (((Nat.coprime_primes hs hr).mpr rs.ne').pow_right k)
  let m := core b c * x^f * p^i * q^j * r^k
  have primeRange (u : ℕ) (pr : u.Prime) (lo : 21 ≤ u) (up : u < 37) :
      u = 23 ∨ u = 29 ∨ u = 31 := by
    interval_cases u <;> first | omega | exact absurd pr (by decide)
  have x23 : 23 ≤ x := by by_contra! h; have := primeRange x hx xl (by omega); omega
  have p29 : 29 ≤ p := by by_contra! h; have := primeRange p hp (by omega) (by omega); omega
  have q37 : 37 ≤ q := by
    by_contra! ge
    have := primeRange q hq (by omega) ge
    have := primeRange p hp (by omega) (by omega)
    have := primeRange x hx xl (by omega)
    have dv : 855*23*29*31 ∣ core b c * x^f * p^i * q^j := by
      rw [show (23:ℕ) = x by omega,show (29:ℕ) = p by omega,show (31:ℕ) = q by omega]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (show core 1 1 ∣ core b c from
        Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb)) (pow_dvd_pow 19 hc))
        (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
    have rx := hr.pos
    have qx := hq.pos
    have lt : 855*23*29*31 < core b c*x^f*p^i*q^j*r^k*s^l := by
      have h := Nat.le_of_dvd (by unfold core; positivity : 0 < core b c*x^f*p^i*q^j) dv
      have h' := lt_mul_of_one_lt_right (by unfold core; positivity : 0 < core b c*x^f*p^i*q^j)
        (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))
      exact lt_of_le_of_lt h (lt_trans h' (lt_mul_of_one_lt_right (by unfold core; positivity)
        (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s))))
    have h := deficient_bound hdef (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _) lt
    have sm (a z : ℕ) (ha : sigma 1 a = z) {w : ℕ} (hw : w.Prime) (cp : a.Coprime w) :
        sigma 1 (a*w) = z*(w+1) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime cp, ha, sigma_prime hw]
    have sig₁ : sigma 1 (core 1 1) = 1560 := by
      rw [sigma_core,pow_one,pow_one,sigma_prime (by decide : Nat.Prime 5),
        sigma_prime (by decide : Nat.Prime 19)]
    have he : sigma 1 (855*23*29*31) = 1560*(23+1)*(29+1)*(31+1) :=
      sm _ _ (sm _ _ (sm 855 1560 sig₁ (by decide) (by decide)) (by decide) (by decide))
        (by decide) (by decide)
    rw [he] at h
    exact (by decide : ¬1560*(23+1)*(29+1)*(31+1) < 2*(855*23*29*31)) h
  have lx := x23.trans (Nat.le_self_pow hf.ne' x)
  have lp := p29.trans (Nat.le_self_pow hi.ne' p)
  have lq := q37.trans (Nat.le_self_pow hj.ne' q)
  have lr := (q37.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have lm : 855 ≤ core b c := lower hb hc
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have qu : q < 130000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans (qr.trans rs).le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬855*23*29*130000*130000*130000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) hn)
  have ru : r < 7000000 := by
    by_contra! ge
    have rr := ge.trans (Nat.le_self_pow hk.ne' r)
    have ss := (ge.trans rs.le).trans (Nat.le_self_pow hl.ne' s)
    exact (by decide : ¬855*23*29*37*7000000*7000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) hn)
  have initial : core 1 1 ∣ core b c := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 hb)) (pow_dvd_pow 19 hc)
  have mp' : 0 < m := by unfold m core; positivity
  have cutoff (b' c' : ℕ) (hdiv : core b' c' ∣ core b c) :
      sigma 1 (core b' c'*x*p*q*r) < 2*(core b' c'*x*p*q*r) := by
    have dv : core b' c'*x*p*q*r ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul hdiv (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne'))
        (dvd_pow_self _ hj.ne')) (dvd_pow_self _ hk.ne')
    exact deficient_bound hdef (dvd_mul_of_dvd_left dv (s^l))
      (lt_of_le_of_lt (Nat.le_of_dvd mp' dv)
        (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s))))
  have ab : m*s^l < ∑ u ∈ (m*s^l).properDivisors, u := hw.1
  obtain ⟨t, ht, he⟩ : ∃ t, 0 < t ∧ sigma 1 (m*s^l) = 2*(m*s^l)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*s^l).properDivisors, u) - m*s^l, by omega, by omega⟩
  have eq := he
  rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right l)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) mr
  have ms := deficient_bound hdef (dvd_mul_right m (s^l))
    (lt_mul_of_one_lt_right mp' (hs.one_lt.trans_le (Nat.le_self_pow hl.ne' s)))
  have hu : 3*t ≤ m*s^l := by
    have upper := Nat.mul_le_mul ms.le (upper_one hs 20 (by omega) l)
    change sigma 1 m * (20 * sigma 1 (s^l)) ≤ 2 * m * (21 * s^l) at upper
    change sigma 1 m * sigma 1 (s^l) = 2*(m*s^l)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*s^l)]
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k),
    isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have xu : x < 150 := by
    by_contra! ge
    have up := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 13)
        (upper_one (by decide : Nat.Prime 5) 4 (by decide) b))
        (upper_one (by decide : Nat.Prime 19) 18 (by decide) c))
        (upper_one hx 149 ge f)) (upper_one hp 149 (by omega) i))
        (upper_one hq 149 (by omega) j)) (upper_one hr 149 (by omega) k))
        (upper_one hs 149 (by omega) l)
    have eq' := eq
    rw [sigma_core] at eq'
    unfold core at eq'
    linarith only [eq',ht,up,Nat.zero_le (5^b*19^c*x^f*p^i*q^j*r^k*s^l)]
  have pu : p < 2000 := by
    by_contra! ge
    have up := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 13)
        (upper_one (by decide : Nat.Prime 5) 4 (by decide) b))
        (upper_one (by decide : Nat.Prime 19) 18 (by decide) c))
        (upper_one hx 22 x23 f)) (upper_one hp 1999 ge i))
        (upper_one hq 1999 (by omega) j)) (upper_one hr 1999 (by omega) k))
        (upper_one hs 1999 (by omega) l)
    have eq' := eq
    rw [sigma_core] at eq'
    unfold core at eq'
    linarith only [eq',ht,up,Nat.zero_le (5^b*19^c*x^f*p^i*q^j*r^k*s^l)]
  have su : 15*(2*s+57) ≤ 11*m := by
    rcases hb.eq_or_lt with hb1|hb2
    · have six : 6 ∣ sigma 1 m := by
        unfold m
        rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k),
          isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
          isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
          isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f),sigma_core,← hb1,
          pow_one,sigma_prime (by decide : Nat.Prime 5)]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left 6 13) _) _) _) _) _
      have two : 6 ∣ 2*m := by
        have dm : 3 ∣ m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_trans (by decide) initial) _) _) _) _
        exact Nat.mul_dvd_mul (dvd_refl 2) dm
      have strong : sigma 1 m + 6 ≤ 2*m := by omega
      have hi' := Nat.mul_le_mul (le_refl (sigma 1 m)) (upper_one hs (s-1) (by omega) l)
      have src := he
      rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right l)] at src
      rw [Nat.sub_add_cancel hs.one_le] at hi'
      have aux : 6*(s-1) ≤ 2*m := by
        apply Nat.le_of_mul_le_mul_right _ (pow_pos hs.pos l)
        change sigma 1 m*sigma 1 (s^l) = 2*(m*s^l)+t at src
        have hstrong := Nat.mul_le_mul_right (s*s^l) strong
        have hpos := Nat.mul_le_mul_left (s-1) (show 2*(m*s^l) ≤ sigma 1 m*sigma 1 (s^l) by omega)
        have hss := congrArg (fun z => 2*m*z*s^l) (Nat.sub_add_cancel hs.one_le)
        linarith only [hi',hpos,hss,hstrong,Nat.mul_le_mul_right (6*s^l) (Nat.sub_le s 1)]
      change 855*23*29*37*37 ≤ m at mr
      omega
    · have dv : core 2 1 ∣ core b c := Nat.mul_dvd_mul
        (Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 hb2)) (pow_dvd_pow 19 hc)
      have sig : sigma 1 (core 2 1) = 8060 := by
        rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
          pow_one,sigma_prime (by decide : Nat.Prime 19)]; decide
      have prod : 64^4 ≤ x*p*q*r := four_primes (L := 32) hx hp hq hr xl xp pq qr
        sig (by decide) (by decide) (cutoff 2 1 dv)
      have mr' : 4275*64^4 ≤ m := by
        have h := Nat.mul_le_mul (show 4275 ≤ core b c from lower hb2 hc)
          (prod.trans (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.le_self_pow hf.ne' x) (Nat.le_self_pow hi.ne' p))
            (Nat.le_self_pow hj.ne' q)) (Nat.le_self_pow hk.ne' r)))
        simpa only [← mul_assoc] using h
      have lim : s < 20000000000 := by
        by_contra! ge
        exact (by decide : ¬4275*64^4*20000000000 < 10^21)
          (lt_of_le_of_lt (Nat.mul_le_mul mr' (ge.trans (Nat.le_self_pow hl.ne' _))) hn)
      omega
  have gx := (prefix_good hb hc).mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr := gq.mul hr cr (by omega) k
  have gs : Good (m*s^l) := gr.mul hs cs su l
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 26 ∨ t = 41 ∨ t = 56 := by
    by_contra! exc
    have hrep : Represents (m*s^l) t := by
      by_cases ge : 57 ≤ t
      · obtain ⟨_,hi',cover,hhi⟩ := gs
        exact cover t ge (by omega)
      exact small gs.1 (by omega) (by omega)
    obtain ⟨z,dz,st⟩ := hrep
    apply represented_excess hw he _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < m*s^l)⟩
  have nodiv (a : ℕ) (dv : a ∣ core b c) (h : ¬a ∣ t) : ¬a ∣ sigma 1 (core b c) := by
    intro bad
    have dn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv (x^f)) (p^i)) (q^j)) (r^k)) (s^l)
    have ds := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left bad (sigma 1 (x^f))) (sigma 1 (p^i)))
      (sigma 1 (q^j))) (sigma 1 (r^k))) (sigma 1 (s^l))
    rw [eq] at ds
    exact h ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dn 2)).mpr ds)
  have nd3 := nodiv 3 (dvd_trans (by decide) initial) (by omega)
  have nd5 := nodiv 5 (dvd_trans (by decide) initial) (by omega)
  have b2 : 2 ≤ b := by
    by_contra! lt
    apply nd3
    rw [sigma_core,show b=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 5)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 3 ∣ 5+1) _) _
  have c4 : 4 ≤ c := by
    by_contra! lt
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 19)] at nd3 nd5
    rcases (show c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl
    · exact nd5 (dvd_mul_of_dvd_right (by decide) _)
    · exact nd3 (dvd_mul_of_dvd_right (by decide) _)
    · exact nd5 (dvd_mul_of_dvd_right (by decide) _)
  have major : core 2 4 ∣ core b c := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 b2)) (pow_dvd_pow 19 c4)
  have sig₂ : sigma 1 (core 2 4) = 55437083 := by
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 19)]; decide
  have hd₂ := cutoff 2 4 major
  have big : 68^4 ≤ x*p*q*r := four_primes (L := 34) hx hp hq hr xl xp pq qr
    sig₂ (by decide) (by decide) hd₂
  obtain ⟨size,deg⟩ := force (show 29322225 ≤ core b c from lower b2 c4)
    x23 xp pq qr rs hf hi hj hk hl big hn
  have cert := checked (classify b2 c4 size nd3 nd5)
  have two := two_single hx hp hq hr hs ox op oq or' os hf hi hj hk hl deg
  have ev := dvd_mul_of_dvd_right two (sigma 1 (core b c))
  simp only [← mul_assoc] at ev
  rw [eq] at ev
  have tt : t = 2 := by
    by_contra ne
    have ht' : t = 26 ∨ t = 56 := by omega
    have repr : Represents 4275 t := by
      rcases ht' with rfl|rfl
      · exact ⟨{1,25},by decide,by decide⟩
      · exact ⟨{3,9,19,25},by decide,by decide⟩
    have hd : 4275 ∣ m*s^l := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans (by decide) major) _) _) _) _) _
    obtain ⟨z,dz,st⟩ := repr.lift hd
    apply represented_excess hw he _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨dz u h,lt_of_le_of_lt ul (by omega : t < m*s^l)⟩
  rw [tt] at eq
  exact any_order cert hx hp hq hr hs ox op oq or' os x23 xp pq qr rs hf hi hj hk hl deg big hn eq
end FivePrimes

open FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro xs ys h _
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨p,i⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain rfl := List.forall₂_nil_left_iff.mp s₃
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 19 = w := hc.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c * x^f * p^i * q^j * r^k * s^l := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hf hi hj hk hl' hx hp hq hr hs ox op oq or' os xl
    (by omega) (by omega) (by omega) (by omega) hn hw hdef
