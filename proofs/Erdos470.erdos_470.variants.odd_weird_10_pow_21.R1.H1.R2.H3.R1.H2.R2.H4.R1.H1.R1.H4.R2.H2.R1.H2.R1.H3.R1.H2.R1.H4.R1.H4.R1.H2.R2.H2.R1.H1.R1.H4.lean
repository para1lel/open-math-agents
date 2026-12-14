import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1

-- Credit: @para1lel

/-
Lift intervals of divisor sums from 6885 and 5175. For small prefixes,
a common divisor of the prefix and its divisor sum gives the deficiency
needed to lift to the next prime. For large prefixes the size bound suffices.

Only 2, 7, 11 and 22 can survive as excesses. Test divisibility by the
prefix divisor sum, then use geometric bounds on later primes. If the
deficiency is especially small, one more prime would already force the
remaining primes to occur to the first power, permitting a residue test.
-/

namespace PairCases

open Finset ArithmeticFunction

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 104) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [9], [1,9], [], [3,9], [1,3,9], [5,9], [15],
    [1,15], [3,5,9], [3,15], [1,3,15], [5,15], [1,5,15], [], [23], [1,23], [25], [1,25], [1,3,23],
    [3,25], [1,3,25], [5,25], [1,5,25], [9,23], [1,9,23], [9,25], [1,9,25], [1,3,9,23], [3,9,25],
    [15,23], [1,15,23], [15,25], [1,15,25], [1,3,15,23], [3,15,25], [1,3,15,25], [45], [1,45],
    [9,15,23], [3,45], [1,3,45], [5,45], [1,5,45], [1,3,23,25], [3,5,45], [9,45], [1,9,45],
    [3,5,23,25], [3,9,45], [1,3,9,45], [5,9,45], [15,45], [1,15,45], [3,5,9,45], [3,15,45],
    [1,3,15,45], [5,15,45], [1,5,15,45], [1,3,15,23,25], [23,45], [1,23,45], [25,45], [1,25,45],
    [1,3,23,45], [3,25,45], [1,3,25,45], [5,25,45], [1,5,25,45], [9,23,45], [1,9,23,45], [9,25,45],
    [1,9,25,45], [1,3,9,23,45], [3,9,25,45], [15,23,45], [1,15,23,45], [15,25,45], [1,15,25,45],
    [1,3,15,23,45], [3,15,25,45], [1,3,15,25,45], [5,15,25,45], [1,5,15,25,45], [9,15,23,45],
    [23,25,45], [1,23,25,45], [1,9,15,25,45], [3,23,25,45], [1,3,23,25,45], [5,23,25,45],
    [1,5,23,25,45], [1,5,9,15,25,45], [3,5,23,25,45], [9,23,25,45], [1,9,23,25,45]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 5175 ∧ d ≤ 45) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 104, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 5175 ∧ d ≤ 45) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 104 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 22 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 23 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 5175 4140 := by
  have h : Limited 5175 45 103 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 69 (by decide)
  have h := extend h 75 (by decide)
  have h := extend h 115 (by decide)
  have h := extend h 207 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 345 (by decide)
  have h := extend h 575 (by decide)
  have h := extend h 1035 (by decide)
  have h := extend h 1725 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private def simpleSeed (i : Fin 104) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [5,17], [3,5,15], [1,3,5,15], [1,9,15],
    [1,3,5,17], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [5,9,17], [3,5,9,15], [1,3,5,9,15],
    [3,5,9,17], [1,3,5,9,17], [1,3,15,17], [5,15,17], [1,5,15,17], [3,9,27], [3,5,15,17],
    [1,3,5,15,17], [1,9,15,17], [1,15,27], [3,9,15,17], [1,3,9,15,17], [5,9,15,17], [1,5,9,15,17],
    [1,5,15,27], [3,5,9,15,17], [1,3,5,9,15,17], [1,3,5,15,27], [1,9,15,27], [1,3,5,17,27],
    [3,9,15,27], [1,3,9,15,27], [5,9,15,27], [1,5,9,15,27], [5,9,17,27], [3,5,9,15,27],
    [1,3,5,9,15,27], [3,5,9,17,27], [1,3,5,9,17,27], [1,3,15,17,27], [5,15,17,27], [1,5,15,17,27],
    [1,5,15,45], [3,5,15,17,27], [1,3,5,15,17,27], [1,9,15,17,27], [1,9,15,45], [3,9,15,17,27],
    [1,3,9,15,17,27], [5,9,15,17,27], [1,5,9,15,17,27], [1,5,9,15,45], [3,5,9,15,17,27],
    [1,3,5,9,15,17,27], [1,3,5,9,15,45], [3,5,9,17,45], [1,3,5,9,17,45], [1,3,15,17,45], [5,15,17,45],
    [1,5,15,17,45], [3,9,27,45], [3,5,15,17,45], [1,3,5,15,17,45], [1,9,15,17,45], [1,15,27,45],
    [3,9,15,17,45], [1,3,9,15,17,45], [5,9,15,17,45], [1,5,9,15,17,45], [1,5,15,27,45],
    [3,5,9,15,17,45], [1,3,5,9,15,17,45], [1,3,5,15,27,45], [1,9,15,27,45], [1,3,5,17,27,45],
    [3,9,15,27,45], [1,3,9,15,27,45], [5,9,15,27,45], [1,5,9,15,27,45], [5,9,17,27,45]][i.val]!

private lemma simpleSeed_cover (t : ℕ) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 6885 ∧ d ≤ 51) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 104, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22) →
      (simpleSeed i).Nodup ∧ (∀ d ∈ simpleSeed i, d ∣ 6885 ∧ d ≤ 51) ∧ (simpleSeed i).sum = i.val := by
    decide +kernel
  let i : Fin 104 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(simpleSeed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (simpleSeed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma base17 : Covers 6885 5508 := by
  have h : Limited 6885 51 103 := fun t hl hu => simpleSeed_cover t hu (by omega)
  have h := extend h 81 (by decide)
  have h := extend h 85 (by decide)
  have h := extend h 135 (by decide)
  have h := extend h 153 (by decide)
  have h := extend h 255 (by decide)
  have h := extend h 405 (by decide)
  have h := extend h 459 (by decide)
  have h := extend h 765 (by decide)
  have h := extend h 1377 (by decide)
  have h := extend h 2295 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private def Seed (m : ℕ) := 5175 ∣ m ∨ 6885 ∣ m

private lemma Seed.mul {m : ℕ} (h : Seed m) (k : ℕ) : Seed (m*k) :=
  h.imp (fun u => dvd_mul_of_dvd_left u _) (fun u => dvd_mul_of_dvd_left u _)

private lemma small {m t : ℕ} (hm : Seed m) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    Represents m t := by
  rcases hm with hm|hm
  · obtain ⟨s, hd, hs⟩ := seed_cover t ht hg
    exact ⟨s, fun d hds => (hd d hds).1.trans hm, hs⟩
  obtain ⟨s, hd, hs⟩ := simpleSeed_cover t ht hg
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

private lemma digits3 : Digits 3 5 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [5]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 5) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 3 = i.val := by decide +kernel
  intro t
  let i : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits_five : Digits 5 207 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [3,9], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 207) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits_twenty_three : Digits 23 225 := by
  let f : Fin 23 → List ℕ := fun i =>
    [[], [1], [25], [3], [1,3], [5], [1,5], [5,25], [3,5], [9], [1,9], [9,25], [3,9], [1,3,9], [5,9],
    [15], [1,15], [3,5,9], [3,15], [1,3,15], [5,15], [1,5,15], [45]][i.val]!
  have h : ∀ i : Fin 23, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 23 = i.val := by decide +kernel
  intro t
  let i : Fin 23 := ⟨t % 23, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits5 : Digits 5 1377 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [3,9], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1377) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits17 : Digits 17 405 := by
  let f : Fin 17 → List ℕ := fun i =>
    [[], [1], [1,3,15], [3], [1,3], [5], [1,5], [1,3,5,15], [3,5], [1,3,5], [1,9], [1,3,9,15], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15]][i.val]!
  have h : ∀ i : Fin 17, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 405) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 17 = i.val := by decide +kernel
  intro t
  let i : Fin 17 := ⟨t % 17, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 23*p + 45 ≤ hi) (e : ℕ) :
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
    have low : 23 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 23]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : Seed m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 23 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-23)/p
    let d := (t-23)%p + 23
    have hd : d < p+23 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 23 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-23) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 11 ∧ w ≠ 22) :
        Represents (m*p^e) w := by
      by_cases low : 23 ≤ w
      · exact ih w low (hw.trans high)
      exact small (hm.mul _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := Seed m ∧ ∃ hi, Covers m hi ∧ 5 * hi = 4*m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 5*(2*p + 23) ≤ 4*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨hm.mul _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (s b c : ℕ) := 81*5^b*s^c

private lemma above {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 0 < a) (hl : a < p) (e : ℕ) :
    p.Coprime (a^e) :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hl)).pow_right e

private lemma cp {p s : ℕ} (hp : p.Prime) (hs : s = 17 ∨ s = 23) (hl : 23 < p) (b c : ℕ) :
    p.Coprime (core s b c) :=
  ((above hp 3 (by decide) (by omega) 4).mul_right
    (above hp 5 (by decide) (by omega) b)).mul_right (above hp s (by omega) (by omega) c)

private lemma prefix_good {s b c : ℕ} (sb : (s = 17 ∧ 1 ≤ b) ∨ (s = 23 ∧ 2 ≤ b)) (hc : 1 ≤ c) :
    Good (core s b c) := by
  rcases sb with ⟨rfl,hb⟩|⟨rfl,hb⟩
  · have h₁ := scale_initial base17 (by decide : 0 < 5) digits5 (by decide) (by decide)
      (by decide) (b-1)
    have h₂ := scale_initial h₁ (by decide : 0 < 17) digits17
      (dvd_mul_of_dvd_left (by decide) _) (by decide)
      (le_trans (by decide : 23*17+45 ≤ 5508) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
    have hm : 6885 * 5^(b-1) * 17^(c-1) = 81 * 5^b * 17^c := by
      have h₅ : 5^b = 5^1*5^(b-1) := by rw [← pow_add,Nat.add_sub_of_le hb]
      have h₁₇ : 17^c = 17^1*17^(c-1) := by rw [← pow_add,Nat.add_sub_of_le hc]
      rw [h₅,h₁₇]; ring
    rw [hm] at h₂
    have hd : 6885 ∣ 81*5^b*17^c := by
      rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact ⟨Or.inr hd,_,h₂,by unfold core; rw [← hm]; ring⟩
  have h₀ := scale_initial base_cover (by decide : 0 < 3) digits3
    (by decide) (by decide) (by decide) 2
  have h₁ := scale_initial h₀ (by decide : 0 < 5) digits_five (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 23) digits_twenty_three
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 23*23+45 ≤ 4140*3^2) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 5175 * 3^2 * 5^(b-2) * 23^(c-1) = 81 * 5^b * 23^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add,Nat.add_sub_of_le hb]
    have h₂₃ : 23^c = 23^1*23^(c-1) := by rw [← pow_add,Nat.add_sub_of_le hc]
    rw [h₅,h₂₃]; ring
  rw [hm] at h₂
  have hd : 5175 ∣ 81*5^b*23^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  exact ⟨Or.inl hd,_,h₂,by unfold core; rw [← hm]; ring⟩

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

private def gaps := [2,7,11,22]
private def test (a b : ℕ) := gaps.all (fun t => smallmod b (10^21/a) 48 b (2*a) 0 t)

private def terminal (q a b : ℕ) : Bool :=
  let D := 2*a-b
  let r := b/D+1
  decide (2*a ≤ b) || (decide (22 < b) && [2,7,11,22].all (fun t =>
    decide ((b-t)%D ≠ 0 ∧ ((b*(r+1)-t)%r^2 ≠ 0 ∨ r ≤ q ∨ r%3 = 0))))

private def candidates (d b v : ℕ) :=
  let lo := b/d+1
  ((List.range (v+1-lo)).map (· + lo)).filter (fun q => q.gcd 6469693230 == 1)

private def powersFrom (p s a b : ℕ) (next : ℕ → ℕ → Bool) (l : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (10^21 ≤ a*p^l*s) ||
    (next (a*p^l) (b*geom p l) && powersFrom p s a b next (l+1) n)

private def validPrimes (d v low s a b : ℕ) (next : ℕ → ℕ → ℕ → Bool) :=
  (candidates d b v).all (fun p => decide (p ≤ low) || powersFrom p s a b (next p) 1 7)

private def late (p a b : ℕ) : Bool :=
  let d := 2*a-b
  let v := 2*b/d+2
  decide (2*a ≤ b) || test a b ||
    decide (d*15000 ≤ b ∧ 10^21 ≤ a*15000^3 ∧ a%3 = 0 ∧ b%3 = 1 ∧
      b%2 = 0 ∧ b%11 = 0 ∧ a%11 ≠ 0) ||
    (decide (b*(v+1)^2 ≤ 2*a*v^2) &&
      validPrimes d v p 61 a b terminal)

private def step (x a b : ℕ) : Bool :=
  let d := 2*a-b
  let v := 3*b/d+3
  decide (2*a ≤ b) || test a b || decide (d*50000 ≤ b ∧ 10^21 ≤ a*50000^3) ||
    (decide (b*(v+1)^3 ≤ 2*a*v^3) &&
      validPrimes d v x (61^2) a b late)

private def first (a b : ℕ) :=
  let v := 4*b/(2*a-b)+4
  test a b || (decide (b*(v+1)^4 ≤ 2*a*v^4) &&
    primes (10^21) 3 60 1 7 (Q (v+1)) (61^3) a b step)

private def certificate (s : ℕ) :=
  powers (10^21) 3 5 2 16 (s^2*61^4) 81 121 fun a b =>
    powers (10^21) 3 s 2 9 (61^4) a b first

private lemma checked17 : certificate 17 = true := by decide +kernel
private lemma checked23 : certificate 23 = true := by decide +kernel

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

private lemma mod_forbid {a b t z w : ℕ} (ha : 0 < a) (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hc : test a b = true) (hn : a*z < 10^21) (eq : b*w=2*(a*z)+t) : False := by
  have mt : t ∈ ([2,7,11,22] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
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

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private lemma gap_excess {n t : ℕ} (hwrd : n.Weird) (ht : 0 < t)
    (hs : sigma 1 n = 2*n+t) (gr : Good n) (hu : 3*t ≤ n) :
    t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
  by_contra! h
  have hrep : Represents n t := by
    by_cases ge : 23 ≤ t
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

private lemma last_power {q a b t r k : ℕ} (hc : terminal q a b = true)
    (hb : b < 2*a) (ql : 61 ≤ q) (qr : q < r)
    (hr : r.Prime) (hk : 0 < k) (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (eq : b*sigma 1 (r^k) = 2*(a*r^k)+t) : False := by
  let D := 2*a-b
  have ht' : t ∈ ([2,7,11,22] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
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

private lemma upper_two {a b q r j k v : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qr : q < r) (hv : 0 < v) (coef : b*(v+1)^2 ≤ 2*a*v^2)
    (ab : 2*(a*q^j*r^k) < b*sigma 1 (q^j)*sigma 1 (r^k)) : q < v+1 := by
  by_contra! bad
  have lu := Nat.mul_le_mul (upper_one hq v bad j) (upper_one hr v (by omega) k)
  have la := Nat.mul_lt_mul_of_pos_left ab (pow_pos hv 2)
  linarith only [la,Nat.mul_le_mul_left b lu,Nat.mul_le_mul_right (q^j*r^k) coef]

private lemma upper_three {a b p q r i j k v : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (hv : 0 < v) (coef : b*(v+1)^3 ≤ 2*a*v^3)
    (ab : 2*(a*p^i*q^j*r^k) < b*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) : p < v+1 := by
  by_contra! bad
  have lu := Nat.mul_le_mul (Nat.mul_le_mul (upper_one hp v bad i)
    (upper_one hq v (by omega) j)) (upper_one hr v (by omega) k)
  have la := Nat.mul_lt_mul_of_pos_left ab (pow_pos hv 3)
  linarith only [la,Nat.mul_le_mul_left b lu,Nat.mul_le_mul_right (p^i*q^j*r^k) coef]

private lemma lower_geo {q : ℕ} (hq : q.Prime) {j : ℕ} (hj : 0 < j) :
    (q+1)*q^j ≤ q*sigma 1 (q^j) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [sigma_one_apply_prime_pow hq,sum_range_succ,sum_range_succ]
    have h := Nat.zero_le (∑ i ∈ range j, q^i)
    rw [pow_succ]
    linarith only [Nat.mul_le_mul_left q h]

private lemma next_lower {a b p i : ℕ} (hp : p.Prime) (hi : 0 < i)
    (ab : b < 2*a) (low : b*sigma 1 (p^i) < 2*(a*p^i)) : b < (2*a-b)*p := by
  have h := Nat.mul_lt_mul_of_pos_left low hp.pos
  have sub := Nat.sub_add_cancel ab.le
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (p^i))
  linarith only [h, Nat.mul_le_mul_left b (lower_geo hp hi),congrArg (fun t => t*p*p^i) sub]

private lemma fromPower {p s a b : ℕ} {next : ℕ → ℕ → Bool} {l n i : ℕ}
    (cert : powersFrom p s a b next l n = true) (hp : p.Prime) (ll : l ≤ i) (ul : i < l+n)
    (sz : a*p^i*s < 10^21) : next (a*p^i) (b*sigma 1 (p^i)) = true := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    have lt := (Nat.mul_le_mul_right s (Nat.mul_le_mul_left a
      (Nat.pow_le_pow_right hp.pos ll))).trans_lt sz
    rw [powersFrom,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at cert
    have h := cert.resolve_left lt.not_ge
    rcases ll.eq_or_lt with rfl|h'
    · rw [← geom_eq hp]; exact h.1
    exact ih h.2 h' (by omega)

private lemma valid {a b v low s p i : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (cert : validPrimes (2*a-b) v low s a b next = true) (hp : p.Prime) (pl : 29 < p)
    (ll : low < p) (pu : p < v+1) (hi : 0 < i) (iu : i ≤ 7) (sz : a*p^i*s < 10^21)
    (ab : b < 2*a) (lo : b*sigma 1 (p^i) < 2*(a*p^i)) :
    next p (a*p^i) (b*sigma 1 (p^i)) = true := by
  have lt := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt ab)).mpr
    (by rw [mul_comm p]; exact next_lower hp hi ab lo)
  have mem : p ∈ candidates (2*a-b) b v := by
    refine List.mem_filter.mpr ⟨?_,(List.mem_filter.mp (q_mem hp pl pu)).2⟩
    refine List.mem_map.mpr ⟨p - (b/(2*a-b)+1),List.mem_range.mpr (by omega),?_⟩
    exact Nat.sub_add_cancel lt
  have g := List.all_eq_true.mp cert p mem
  rw [Bool.or_eq_true,decide_eq_true_eq] at g
  exact fromPower (g.resolve_left ll.not_ge) hp hi (by omega) sz

private lemma single {a b q r t : ℕ} (hq : q.Prime) (hr : r.Prime) (ql : 61 ≤ q) (qr : q < r)
    (ar : a%3 = 0) (br : b%3 = 1) (ev : b%2 = 0) (el : b%11 = 0) (an : a%11 ≠ 0)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (eq : b*(q+1)*(r+1) = 2*(a*q*r)+t) : False := by
  have qn : q%3 ≠ 0 := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have rn : r%3 ≠ 0 := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have mt (p : ℕ) (h : b%p = 0) (h' : t%p = 0) : p ∣ 2*(a*q*r) := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_iff_mod_eq_zero.mpr h')).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr h) _) _
  have tp : 2 ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right 2 (a*q*r))).mpr
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr ev) _) _
  have t2 : t = 2 := by
    by_contra h
    have td := mt 11 el (by omega)
    have h₁ : Nat.Prime 11 := by decide
    simp only [h₁.dvd_mul] at td
    rcases td with h|((h|h)|h)
    · exact (by decide : ¬11 ∣ 2) h
    · exact an (Nat.dvd_iff_mod_eq_zero.mp h)
    · have := (Nat.prime_dvd_prime_iff_eq h₁ hq).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq h₁ hr).mp h; omega
  subst t
  have m := congrArg (· % 3) eq
  have u : 3 ∣ 2*(a*q*r) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr ar) _) _) _
  rw [Nat.add_mod _ 2,Nat.dvd_iff_mod_eq_zero.mp u,Nat.mul_mod _ (r+1),Nat.mul_mod _ (q+1),br] at m
  rcases (show (q+1)%3 = 0 ∨ (q+1)%3 = 2 by omega) with h|h <;>
    rcases (show (r+1)%3 = 0 ∨ (r+1)%3 = 2 by omega) with h'|h' <;>
    norm_num [h,h'] at m

private lemma late_false {a b p q r j k t : ℕ}
    (cert : late p a b = true) (mn : 585225*61*61 ≤ a)
    (hq : q.Prime) (hr : r.Prime) (pl : 61 ≤ p) (pq : p < q) (qr : q < r)
    (hj : 0 < j) (hk : 0 < k) (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : a*q^j*r^k < 10^21) (ld : b < 2*a) (md : b*sigma 1 (q^j) < 2*(a*q^j))
    (eq : b*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*q^j*r^k)+t) : False := by
  have ap : 0 < a := by omega
  dsimp only [late] at cert
  rw [Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
  rcases cert with ((bad|good)|many)|more
  · exact ld.not_ge bad
  · exact mod_forbid (w:=sigma 1 (q^j)*sigma 1 (r^k)) (z:=q^j*r^k) ap ht good
      (by rw [← mul_assoc]; exact hn) (by rw [← mul_assoc,← mul_assoc a]; exact eq)
  · rw [decide_eq_true_eq] at many
    obtain ⟨d,vol,ar,br,ev,el,an⟩ := many
    have low : 15000 ≤ q := (Nat.le_of_mul_le_mul_left
      (d.trans (next_lower hq hj ld md).le) (Nat.sub_pos_of_lt ld))
    have j1 : j = 1 := by
      by_contra! h
      have sq := (Nat.pow_le_pow_right (by decide : 0 < 15000) (by omega : 2 ≤ j)).trans
        (Nat.pow_le_pow_left low j)
      rw [show (15000:ℕ)^3 = 15000^2*15000 by decide,← mul_assoc] at vol
      exact hn.not_ge (vol.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ sq)
        ((low.trans qr.le).trans (Nat.le_self_pow hk.ne' r))))
    have k1 : k = 1 := by
      by_contra! h
      have sq := (Nat.pow_le_pow_right (by decide : 0 < 15000) (by omega : 2 ≤ k)).trans
        (Nat.pow_le_pow_left (low.trans qr.le) k)
      rw [show (15000:ℕ)^3 = 15000*15000^2 by decide,← mul_assoc] at vol
      exact hn.not_ge (vol.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (low.trans (Nat.le_self_pow hj.ne' q))) sq))
    subst j k
    rw [pow_one,pow_one,sigma_prime hq,sigma_prime hr] at eq
    exact single hq hr (pl.trans pq.le) qr ar br ev el an ht eq
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have uq := upper_two (v:=2*b/(2*a-b)+2) hq hr qr (Nat.succ_pos _) more.1 (by rw [eq]; omega)
  have sj : a*q^j*61 < 10^21 :=
    (Nat.mul_le_mul_left _ ((pl.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have uj : j ≤ 7 := by
    by_contra! h
    have qx := (Nat.pow_le_pow_right (by decide : 0 < 61) h).trans
      (Nat.pow_le_pow_left (pl.trans pq.le) j)
    exact (by decide : ¬ 585225*61*61*61^8*61 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn qx)).trans_lt sj)
  have h := valid more.2 hq (by omega) pq uq hj uj sj ld md
  exact last_power h md (pl.trans pq.le) qr hr hk ht eq

private lemma step_false {a b x p q r i j k t : ℕ}
    (cert : step x a b = true) (mn : 585225*61 ≤ a)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pl : 61 ≤ p) (xp : x < p) (ld : b < 2*a) (pq : p < q) (qr : q < r)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : a*p^i*q^j*r^k < 10^21) (md : b*sigma 1 (p^i) < 2*(a*p^i))
    (hd : b*sigma 1 (p^i)*sigma 1 (q^j) < 2*(a*p^i*q^j))
    (eq : b*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*p^i*q^j*r^k)+t) : False := by
  have ap : 0 < a := by omega
  dsimp only [step] at cert
  rw [Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
  rcases cert with ((bad|good)|many)|more
  · exact ld.not_ge bad
  · exact mod_forbid (w:=sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) (z:=p^i*q^j*r^k) ap ht good
      (by simp only [← mul_assoc]; exact hn) (by simp only [← mul_assoc b,← mul_assoc a]; exact eq)
  · rw [decide_eq_true_eq] at many
    have low := Nat.le_of_mul_le_mul_left
      (many.1.trans (next_lower hp hi ld md).le) (Nat.sub_pos_of_lt ld)
    have vol := many.2
    rw [show (50000:ℕ)^3=50000*50000*50000 by decide,← mul_assoc,← mul_assoc] at vol
    exact hn.not_ge (vol.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (low.trans (Nat.le_self_pow hi.ne' p))) ((low.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
      ((low.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))))
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have up := upper_three (v:=3*b/(2*a-b)+3) hp hq hr pq qr (Nat.succ_pos _) more.1 (by rw [eq]; omega)
  have si : a*p^i*61^2 < 10^21 := by
    rw [pow_two,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((pl.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
      ((pl.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have ui : i ≤ 7 := by
    by_contra! h
    have px := (Nat.pow_le_pow_right (by decide : 0 < 61) h).trans (Nat.pow_le_pow_left pl i)
    exact (by decide : ¬ 585225*61*61^8*61^2 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn px)).trans_lt si)
  have h := valid more.2 hp (by omega) xp up hi ui si ld md
  exact late_false h (Nat.mul_le_mul mn (pl.trans (Nat.le_self_pow hi.ne' p)))
    hq hr pl pq qr hj hk ht hn md hd eq

private lemma core_sigma {s : ℕ} (hs : s = 17 ∨ s = 23) (b c : ℕ) :
    sigma 1 (core s b c) = 121*sigma 1 (5^b)*sigma 1 (s^c) := by
  have h₁ : (81*5^b).Coprime (s^c) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_left
    · rcases hs with rfl|rfl <;> decide
    · apply Nat.Coprime.pow_left; rcases hs with rfl|rfl <;> decide
  have h₂ := (by decide : Nat.Coprime 81 5).pow_right b
  have h₃ : sigma 1 81 = 121 := by
    rw [show 81 = (3:ℕ)^4 from rfl, sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide
  rw [core,isMultiplicative_sigma.map_mul_of_coprime h₁,
    isMultiplicative_sigma.map_mul_of_coprime h₂,h₃]

private lemma lower {s b c u v : ℕ} (hs : s = 17 ∨ s = 23) (hb : u ≤ b) (hc : v ≤ c) :
    81*5^u*17^v ≤ core s b c :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
    ((Nat.pow_le_pow_right (by decide : 0 < 17) hc).trans (Nat.pow_le_pow_left (by omega) c))

private lemma upper_four {a b x p q r f i j k v : ℕ} (hx : x.Prime) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (xp : x < p) (pq : p < q) (qr : q < r)
    (hv : 0 < v) (coef : b*(v+1)^4 ≤ 2*a*v^4)
    (ab : 2*(a*x^f*p^i*q^j*r^k) < b*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) :
    x < v+1 := by
  by_contra! bad
  have lu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (upper_one hx v bad f)
    (upper_one hp v (by omega) i)) (upper_one hq v (by omega) j)) (upper_one hr v (by omega) k)
  have la := Nat.mul_lt_mul_of_pos_left ab (pow_pos hv 4)
  linarith only [la,Nat.mul_le_mul_left b lu,Nat.mul_le_mul_right (x^f*p^i*q^j*r^k) coef]

private lemma small_x {s : ℕ} (hs : s = 17 ∨ s = 23) (b c : ℕ) :
    sigma 1 (core s b c)*(999+1)^4 ≤ 2*core s b c*999^4 := by
  have sp : s.Prime := by rcases hs with rfl|rfl <;> decide
  have h := Nat.mul_le_mul (upper_one (by decide : Nat.Prime 5) 4 le_rfl b)
    (upper_one sp 16 (by omega) c)
  rw [core_sigma hs,core]
  linarith only [h,Nat.zero_le (5^b*s^c)]

private lemma deficient_gap {m b d : ℕ} (hm : d ∣ 2*m) (hb : d ∣ b) (hd : b < 2*m) :
    b+d ≤ 2*m := by
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hd) (Nat.dvd_sub hm hb)
  omega

private lemma big_gap {m b x : ℕ} (xl : 29 ≤ x) (d : b+54 ≤ 2*m)
    (h : 4*m < 5*(2*x+23)) :
    b*(x-1+1)^3 ≤ 2*m*(x-1)^3 ∧ b*(x-1+1)^2 ≤ 2*m*(x-1)^2 := by
  have u : 2*m ≤ 8*x := by omega
  have e : x-1+1 = x := by omega
  set z := x-1
  have ub : b+46 ≤ 8*z := by omega
  have zl : 1 ≤ z := by omega
  have zs : z ≤ z^2 := Nat.le_self_pow (by decide) _
  have zc : z^2 ≤ z^3 := Nat.pow_le_pow_right (by omega : 0 < z) (by decide)
  constructor
  · linarith only [Nat.mul_le_mul_right (z^3) d,Nat.mul_le_mul_right (z^2) ub,
      Nat.mul_le_mul_right z ub,ub,zs,zc,Nat.zero_le z]
  linarith only [Nat.mul_le_mul_right (z^2) d,Nat.mul_le_mul_right z ub,ub,zs,Nat.zero_le z]

private lemma initial {s b c : ℕ} (hs : s = 17 ∨ s = 23) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (sz : core s b c*61^4 < 10^21) : first (core s b c) (sigma 1 (core s b c)) = true := by
  have sp : s.Prime := by rcases hs with rfl|rfl <;> decide
  have cert : certificate s = true := by rcases hs with rfl|rfl; exact checked17; exact checked23
  have bu : b ≤ 16 := by
    by_contra! u
    exact (by decide : ¬ 81*5^17*17^2*61^4 < 10^21)
      ((Nat.mul_le_mul_right _ (lower hs u hc)).trans_lt sz)
  have cu : c ≤ 9 := by
    by_contra! u
    exact (by decide : ¬ 81*5^2*17^10*61^4 < 10^21)
      ((Nat.mul_le_mul_right _ (lower hs hb u)).trans_lt sz)
  have sb : 81*5^b*(s^2*61^4) < 10^21 := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right sp.pos hc))).trans_lt sz
  have tb := use_power cert (by decide : Nat.Prime 5) hb bu sb (by omega)
  rw [core_sigma hs]
  exact use_power tb sp hc cu sz (by omega)

private lemma arithmetic {a b x p q r f i j k t : ℕ} (c : first a b = true)
    (mn : 585225 ≤ a) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 61 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : a*x^f*p^i*q^j*r^k < 10^21)
    (xd : b*sigma 1 (x^f) < 2*(a*x^f))
    (pd : b*sigma 1 (x^f)*sigma 1 (p^i) < 2*(a*x^f*p^i))
    (qd : b*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j) < 2*(a*x^f*p^i*q^j))
    (eq : b*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(a*x^f*p^i*q^j*r^k)+t) : False := by
  dsimp only [first] at c
  rw [Bool.or_eq_true] at c
  rcases c with test|more
  · exact mod_forbid (w:=sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k))
      (z:=x^f*p^i*q^j*r^k) (by omega : 0 < a) ht test
      (by simp only [← mul_assoc]; exact hn) (by simp only [← mul_assoc b,← mul_assoc a]; exact eq)
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have ux := upper_four (v:=4*b/(2*a-b)+4) hx hp hq hr xp pq qr (Nat.succ_pos _)
    more.1 (by rw [eq]; omega)
  have sx : a*x^f*61^3 < 10^21 := by
    rw [show (61:ℕ)^3 = 61*61*61 by decide,← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      ((xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)))
      ((xl.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)))
      ((xl.trans (xp.trans (pq.trans qr)).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have uf : f ≤ 7 := by
    by_contra! u
    have bad := (Nat.pow_le_pow_right (by decide : 0 < 61) u).trans (Nat.pow_le_pow_left xl f)
    exact (by decide : ¬585225*61^8*61^3 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn bad)).trans_lt sx)
  have h := use_prime more.2 hx xl (q_mem hx (by omega) ux) hf uf sx (by omega)
  exact step_false h (Nat.mul_le_mul mn (xl.trans (Nat.le_self_pow hf.ne' x)))
    hp hq hr (xl.trans xp.le) xp xd pq qr hi hj hk ht hn pd qd eq

private lemma force_x {s b c x f n : ℕ} (hs : s = 17 ∨ s = 23) (sx : s = 23 → 61 ≤ x)
    (hb : 2 ≤ b) (hc : 2 ≤ c) (hx : x.Prime) (xl : 29 ≤ x) (hf : 0 < f)
    (dvd : core s b c*x^f ∣ n) (lt : core s b c*x^f < n)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : 61 ≤ x := by
  rcases hs with rfl|rfl
  · have div : core 17 2 2*x ∣ core 17 b c*x^f := Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81) (pow_dvd_pow 5 hb)) (pow_dvd_pow 17 hc))
      (dvd_pow_self _ hf.ne')
    have h := deficient_bound hd (div.trans dvd)
      ((Nat.le_of_dvd (by unfold core; have := hx.pos; positivity) div).trans_lt lt)
    rw [isMultiplicative_sigma.map_mul_of_coprime (cp hx (Or.inl rfl) (by omega) 2 2).symm,
      sigma_prime hx,core_sigma (Or.inl rfl),sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 17),core] at h
    norm_num [sum_range_succ] at h
    omega
  exact sx rfl

private lemma small_gap {m u r k t : ℕ} (hr : r.Prime) (hm : 1000 ≤ m)
    (eq : u*sigma 1 (r^k) = 2*(m*r^k)+t) (ht : 0 < t) (better : u+6 ≤ 2*m) :
    5*(2*r+23) ≤ 4*m := by
  have hi' : 6*r < 2*m := by
    have upper := Nat.mul_le_mul_left u (upper_one hr (r-1) (by have := hr.pos; omega) k)
    have tt : 0 < (r-1)*t := Nat.mul_pos (Nat.sub_pos_of_lt hr.one_lt) ht
    have ur := congrArg (fun v => (r-1)*v) eq
    have hu : (r-1)+1 = r := by have := hr.pos; omega
    rw [hu] at upper
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r^k))
    linarith only [upper,tt,ur,Nat.mul_le_mul_right (r*r^k) better,
      congrArg (fun y => y*(m*r^k)) hu]
  omega

private lemma early {s b c : ℕ} (hs : s = 17 ∨ s = 23) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    34425 ≤ core s b c ∨ (54 ∣ 2*core s b c ∧ 54 ∣ sigma 1 (core s b c)) ∨ s = 23 ∧ b = 1 := by
  by_cases h : 2 ≤ b
  · exact Or.inl (lower hs h hc)
  obtain rfl : b = 1 := by omega
  by_cases h : 2 ≤ c
  · exact Or.inl (le_trans (by decide) (lower hs le_rfl h))
  obtain rfl : c = 1 := by omega
  rcases hs with rfl|rfl
  · right; left
    rw [core_sigma (Or.inl rfl),pow_one,pow_one,sigma_prime (by decide : Nat.Prime 5),
      sigma_prime (by decide : Nat.Prime 17),core]
    decide
  exact Or.inr (Or.inr ⟨rfl,rfl⟩)

private lemma parity {s b c : ℕ} (hs : s = 17 ∨ s = 23) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : b < 2 ∨ c < 2) : 6 ∣ sigma 1 (core s b c) := by
  rw [core_sigma hs]
  rcases h with h|h
  · obtain rfl : b = 1 := by omega
    rw [pow_one,sigma_prime (by decide : Nat.Prime 5)]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain rfl : c = 1 := by omega
  have sp : s.Prime := by rcases hs with rfl|rfl <;> decide
  rw [pow_one,sigma_prime sp]
  exact dvd_mul_of_dvd_right (by rcases hs with rfl|rfl <;> decide) _

private lemma exclude {s b c x p q r f i j k : ℕ}
    (sb : (s = 17 ∧ 1 ≤ b) ∨ (s = 23 ∧ 2 ≤ b)) (hc : 1 ≤ c)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (low : 25 ≤ x) (sx : s = 23 → 61 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core s b c*x^f*p^i*q^j*r^k < 10^21)
    (hwrd : (core s b c*x^f*p^i*q^j*r^k).Weird)
    (hdef : ∀ u ∈ (core s b c*x^f*p^i*q^j*r^k).properDivisors, u.Deficient) : False := by
  have xl : 29 ≤ x := by
    by_contra! h
    interval_cases x <;> norm_num at hx
  have hs : s = 17 ∨ s = 23 := by omega
  have hb : 1 ≤ b := by omega
  have cx := cp hx hs (by omega) b c
  have cp' := (cp hp hs (by omega) b c).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((cp hq hs (by omega) b c).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((cp hr hs (by omega) b c).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core s b c*x^f*p^i*q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hsum⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have cl : 6885 ≤ core s b c := lower hs hb hc
  have x1 := xl.trans (Nat.le_self_pow hf.ne' x)
  have p1 := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have q1 := (xl.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)
  have r1 := (xl.trans (xp.trans (pq.trans qr)).le).trans (Nat.le_self_pow hk.ne' r)
  have a1 := Nat.mul_le_mul cl x1
  have a2 := Nat.mul_le_mul a1 p1
  have a3 : 6885*29*29*29 ≤ m := Nat.mul_le_mul a2 q1
  have l₃ : m < m*r^k := lt_mul_of_one_lt_right (by omega) (by omega)
  have l₂ : core s b c*x^f*p^i < m := lt_mul_of_one_lt_right (by omega) (by omega)
  have l₁ : core s b c*x^f < core s b c*x^f*p^i := lt_mul_of_one_lt_right (by omega) (by omega)
  have d₂ : core s b c*x^f*p^i ∣ m*r^k := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have d₁ := dvd_trans (dvd_mul_right _ (p^i)) d₂
  have xd := deficient_bound hdef d₁ (l₁.trans (l₂.trans l₃))
  have pd := deficient_bound hdef d₂ (l₂.trans l₃)
  have md := deficient_bound hdef (dvd_mul_right m (r^k)) l₃
  have eq := hsum
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have hu : 3*t ≤ m*r^k := by
    have bound := Nat.mul_le_mul md.le (upper_one hr 28 (by omega) k)
    change sigma 1 m * (28*sigma 1 (r^k)) ≤ 2*m*(29*r^k) at bound
    linarith only [eq,bound,Nat.zero_le (m*r^k)]
  unfold m at eq md
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j)] at eq md
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp'.symm.pow_right i)] at eq md pd
  rw [isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq md pd xd
  have xu := upper_four hx hp hq hr xp pq qr (by decide : 0 < 999) (small_x hs b c)
    (f:=f) (i:=i) (j:=j) (k:=k) (by rw [eq]; omega)
  have gl := prefix_good sb hc
  have gx := gl.mul hx cx (by omega) f
  have lifts : 5*(2*p+23) ≤ 4*(core s b c*x^f) ∧ 5*(2*q+23) ≤ 4*(core s b c*x^f*p^i) := by
    rcases early hs hb hc with big|⟨dd,ds⟩|h
    · have u₁ := Nat.mul_le_mul big x1
      have u₂ := Nat.mul_le_mul u₁ p1
      have pu : p < 300000 := by
        by_contra! bad
        exact (by decide : ¬34425*29*300000*300000*300000 < 10^21)
          ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul u₁ (bad.trans (Nat.le_self_pow hi.ne' p)))
            ((bad.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
            ((bad.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
      have qu : q < 10500000 := by
        by_contra! bad
        exact (by decide : ¬34425*29*29*10500000*10500000 < 10^21)
          ((Nat.mul_le_mul (Nat.mul_le_mul u₂ (bad.trans (Nat.le_self_pow hj.ne' q)))
            ((bad.trans qr.le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
      omega
    · have dx : 54 ∣ 2*(core s b c*x^f) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left dd _
      have dp : 54 ∣ 2*(core s b c*x^f*p^i) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left dx _
      have sx' := dvd_mul_of_dvd_left ds (sigma 1 (x^f))
      constructor
      · by_contra! bad
        have coef := (big_gap (by omega : 29 ≤ p) (deficient_gap dx sx' xd) bad).1
        have u := upper_three (i:=i) (j:=j) (k:=k) hp hq hr pq qr (by omega : 0 < p-1) coef
          (by rw [eq]; omega)
        omega
      by_contra! bad
      have coef := (big_gap (by omega : 29 ≤ q)
        (deficient_gap dp (dvd_mul_of_dvd_left sx' _) pd) bad).2
      have u := upper_two (j:=j) (k:=k) hq hr qr (by omega : 0 < q-1) coef (by rw [eq]; omega)
      omega
    · omega
  have gp := gx.mul hp cp' lifts.1 i
  have gq : Good m := gp.mul hq cq lifts.2 j
  have strong (bb : 2 ≤ b) (cc : 2 ≤ c) := force_x hs sx bb cc hx xl hf d₁ (l₁.trans (l₂.trans l₃)) hdef
  have small : b < 2 ∨ c < 2 → 6 ∣ sigma 1 (core s b c)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j) := by
    intro h
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (parity hs hb hc h) _) _) _
  have even : 6 ∣ 2*m := by
    have three : 3 ∣ core s b c := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 81) _) _
    exact Nat.mul_dvd_mul (dvd_refl 2)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left three _) _) _)
  have ru : 5*(2*r+23) ≤ 4*m := by
    by_cases h : b < 2 ∨ c < 2
    · exact small_gap hr (by exact le_trans (by decide) a3) eq ht (deficient_gap even (small h) md)
    have bb : 2 ≤ b := by omega
    have cc : 2 ≤ c := by omega
    have l := strong bb cc
    have u : 585225*61*61*61 ≤ m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (lower hs bb cc) (l.trans (Nat.le_self_pow hf.ne' x)))
      ((l.trans xp.le).trans (Nat.le_self_pow hi.ne' p)))
      ((l.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q))
    have cap : r < 10^10 := by
      by_contra! bad
      exact (by decide : ¬585225*61*61*61*10^10 < 10^21)
        ((Nat.mul_le_mul u (bad.trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
    omega
  have gr : Good (m*r^k) := gq.mul hr cr ru k
  have gap := gap_excess hwrd ht hsum gr hu
  have large : ¬(b < 2 ∨ c < 2) := by
    intro h
    have div := dvd_mul_of_dvd_left (small h) (sigma 1 (r^k))
    rw [eq] at div
    have dt := (Nat.dvd_add_iff_right (show 6 ∣ 2*(core s b c*x^f*p^i*q^j*r^k) by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left even _)).mpr div
    omega
  have bb : 2 ≤ b := by omega
  have cc : 2 ≤ c := by omega
  have l := strong bb cc
  have sz : core s b c*61^4 < 10^21 := by
    rw [show (61:ℕ)^4=61*61*61*61 by decide,← mul_assoc,← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (l.trans (Nat.le_self_pow hf.ne' x))) ((l.trans xp.le).trans (Nat.le_self_pow hi.ne' p)))
      ((l.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)))
      ((l.trans (xp.trans (pq.trans qr)).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have start := initial hs bb cc sz
  exact arithmetic start (lower hs bb cc) hx hp hq hr l xp pq qr hf hi hj hk gap hn xd pd md eq

end PairCases

open PairCases

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1.H4 := by
  constructor
  · intro xs ys h _
    obtain ⟨slot,hy,hl⟩ := h
    rcases ys with _ | ⟨⟨x,f⟩,ys⟩
    · simp at hl
    have hlen : ys.length = 3 := by simpa using hl
    obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
    obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
    obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
    obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
    obtain rfl := List.forall₂_nil_left_iff.mp s₃
    obtain rfl : 3 = a := ha.2.1
    obtain rfl : 5 = v := hb.2.1
    obtain rfl : 23 = w := hc.2.1
    obtain rfl : 4 = u := ha.2.2.2 rfl
    intro n hn hw hdef
    have hn' : n = core 23 b c * x^f * p^i * q^j * r^k := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    rw [hn'] at hn hw hdef
    exact exclude (s:=23) (Or.inr ⟨rfl,hb.2.2.1⟩) hc.2.2.1 hf hi hj hk hx hp hq hr
      (by omega) (by omega) (by omega) (by omega) (by omega) hn hw hdef
  · intro xs ys h _
    obtain ⟨slot,hy,hl⟩ := h
    rcases ys with _ | ⟨⟨x,f⟩,ys⟩
    · simp at hl
    have hlen : ys.length = 3 := by simpa using hl
    obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
    obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
    obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
    obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
    obtain rfl := List.forall₂_nil_left_iff.mp s₃
    obtain rfl : 3 = a := ha.2.1
    obtain rfl : 5 = v := hb.2.1
    obtain rfl : 17 = w := hc.2.1
    obtain rfl : 4 = u := ha.2.2.2 rfl
    intro n hn hw hdef
    have hn' : n = core 17 b c * x^f * p^i * q^j * r^k := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    rw [hn'] at hn hw hdef
    exact exclude (s:=17) (Or.inl ⟨rfl,hb.2.2.1⟩) hc.2.2.1 hf hi hj hk hx hp hq hr
      (by omega) (by omega) (by omega) (by omega) (by omega) hn hw hdef
