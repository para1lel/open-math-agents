import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Credit: @para1lel

/-
Divisor subset sums of 27531 cover [19,18354] and all smaller sums
except 2,5,6,14,15,18. Lift the interval through prime powers.
For the remaining gaps, use the product congruence together with
prime bounds from geometric sums and the last-prime equation.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 19 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 103) : List ℕ :=
  [[], [1], [], [3], [1,3], [], [], [7], [1,7], [9], [3,7], [1,3,7], [3,9], [1,3,9], [], [], [7,9],
    [1,7,9], [], [3,7,9], [1,3,7,9], [21], [3,19], [1,3,19], [3,21], [1,3,21], [7,19], [1,7,19],
    [9,19], [3,7,19], [1,3,7,19], [3,9,19], [1,3,9,19], [3,9,21], [1,3,9,21], [7,9,19], [1,7,9,19],
    [7,9,21], [3,7,9,19], [1,3,7,9,19], [3,7,9,21], [1,3,7,9,21], [3,7,9,23], [3,19,21], [1,3,19,21],
    [3,19,23], [1,3,19,23], [7,19,21], [1,7,19,21], [9,19,21], [3,7,19,21], [1,3,7,19,21], [3,9,19,21],
    [1,3,9,19,21], [3,9,19,23], [1,3,9,19,23], [7,9,19,21], [1,7,9,19,21], [7,9,19,23], [3,7,9,19,21],
    [1,3,7,9,19,21], [3,7,9,19,23], [1,3,7,9,19,23], [3,7,9,21,23], [1,3,7,9,21,23], [1,7,57],
    [3,19,21,23], [1,3,19,21,23], [1,3,7,57], [3,9,57], [7,19,21,23], [1,7,19,21,23], [9,19,21,23],
    [3,7,19,21,23], [1,3,7,19,21,23], [3,9,19,21,23], [1,3,9,19,21,23], [1,3,7,9,57], [21,57],
    [7,9,19,21,23], [1,7,9,19,21,23], [3,21,57], [3,7,9,19,21,23], [1,3,7,9,19,21,23], [1,7,19,57],
    [9,19,57], [3,7,19,57], [1,3,7,19,57], [3,9,19,57], [1,3,9,19,57], [3,9,21,57], [1,3,9,21,57],
    [7,9,19,57], [1,7,9,19,57], [7,9,21,57], [3,7,9,19,57], [1,3,7,9,19,57], [3,7,9,21,57],
    [1,3,7,9,21,57], [3,7,9,23,57], [3,19,21,57], [1,3,19,21,57], [3,19,23,57]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 102) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 18) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 27531 ∧ d ≤ 57) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 103, (i.val ≠ 2 ∧ i.val ≠ 5 ∧ i.val ≠ 6 ∧ i.val ≠ 14 ∧ i.val ≠ 15 ∧ i.val ≠ 18) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 27531 ∧ d ≤ 57) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 103 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 18 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 19 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 27531 18354 := by
  have h : Limited 27531 57 102 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 63 (by decide)
  have h := extend h 69 (by decide)
  have h := extend h 133 (by decide)
  have h := extend h 161 (by decide)
  have h := extend h 171 (by decide)
  have h := extend h 207 (by decide)
  have h := extend h 399 (by decide)
  have h := extend h 437 (by decide)
  have h := extend h 483 (by decide)
  have h := extend h 1197 (by decide)
  have h := extend h 1311 (by decide)
  have h := extend h 1449 (by decide)
  have h := extend h 3059 (by decide)
  have h := extend h 3933 (by decide)
  have h := extend h 9177 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 27531 ∣ m) (ht : t ≤ 102) (hg : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 18) :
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

private lemma digits7 : Digits 7 3933 := by
  let f : Fin 7 → List ℕ := fun i =>
    [[], [1], [9], [3], [1,3], [3,9], [1,3,9]][i.val]!
  have h : ∀ i : Fin 7, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 3933) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 7 = i.val := by decide +kernel
  intro t
  let i : Fin 7 := ⟨t % 7, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits19 : Digits 19 1449 := by
  let f : Fin 19 → List ℕ := fun i =>
    [[], [1], [21], [3], [1,3], [3,21], [1,3,21], [7], [1,7], [9], [3,7], [1,3,7], [3,9], [1,3,9],
    [3,9,21], [1,3,9,21], [7,9], [1,7,9], [7,9,21]][i.val]!
  have h : ∀ i : Fin 19, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1449) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 19 = i.val := by decide +kernel
  intro t
  let i : Fin 19 := ⟨t % 19, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits23 : Digits 23 1197 := by
  let f : Fin 23 → List ℕ := fun i =>
    [[], [1], [1,3,21], [3], [1,3], [9,19], [3,7,19], [7], [1,7], [9], [3,7], [1,3,7], [3,9], [1,3,9],
    [7,9,21], [3,7,9,19], [7,9], [1,7,9], [1,3,7,9,21], [3,7,9], [1,3,7,9], [21], [3,19]][i.val]!
  have h : ∀ i : Fin 23, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 1197) ∧
      (f i).sum ≤ 73 ∧ (f i).sum % 23 = i.val := by decide +kernel
  intro t
  let i : Fin 23 := ⟨t % 23, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 19*p + 73 ≤ hi) (e : ℕ) :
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
    have low : 19 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 19]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 27531 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 6*p + 19 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-19)/p
    let d := (t-19)%p + 19
    have hd : d < p+19 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 19 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-19) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 5 ∧ w ≠ 6 ∧ w ≠ 14 ∧ w ≠ 15 ∧ w ≠ 18) :
        Represents (m*p^e) w := by
      by_cases low : 19 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6 ∧ u ≠ 14 ∧ u ≠ 15 ∧ u ≠ 18
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · let a := if u = 6 ∨ u = 15 then 2 else 1
      have ha : a ≤ 5 ∧ a ≤ u := by unfold a; split <;> omega
      have he : d + p*a + p*(u-a) = t := by
        rw [add_assoc, ← mul_add, Nat.add_sub_of_le ha.2]
        exact ht
      have hpa : p*a ≤ p*5 := Nat.mul_le_mul_left _ ha.1
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p*a) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by unfold a; split <;> omega))

private def Good (m : ℕ) := 27531 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = 2 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(6*p + 19) ≤ 2*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def first (a b c : ℕ) := 9*7^a*19^b*23^c
private def core (a b c d e : ℕ) := first a b c*29^d*41^e

private lemma first_good {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Good (first a b c) := by
  have g₇ := scale_initial base_cover (by decide : 0 < 7) digits7 (by decide) (by decide)
    (by decide) (a-1)
  have g₁₉ := scale_initial g₇ (by decide : 0 < 19) digits19
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 19*19+73 ≤ 18354) (Nat.le_mul_of_pos_right _ (by positivity))) (b-1)
  have g₂₃ := scale_initial g₁₉ (by decide : 0 < 23) digits23
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (by have h : 0 < 7^(a-1)*19^(b-1) := by positivity
        rw [mul_assoc]; omega) (c-1)
  have hm : 27531*7^(a-1)*19^(b-1)*23^(c-1) = first a b c := by
    have e₇ : 7^a = 7^1*7^(a-1) := by rw [← pow_add,Nat.add_sub_of_le ha]
    have e₁₉ : 19^b = 19^1*19^(b-1) := by rw [← pow_add,Nat.add_sub_of_le hb]
    have e₂₃ : 23^c = 23^1*23^(c-1) := by rw [← pow_add,Nat.add_sub_of_le hc]
    unfold first
    rw [e₇,e₁₉,e₂₃]; ring
  rw [hm] at g₂₃
  refine ⟨?_,_,g₂₃,by rw [← hm]; ring⟩
  rw [← hm]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _

private lemma above {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 0 < a) (hl : a < p) (e : ℕ) :
    p.Coprime (a^e) :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hl)).pow_right e

private lemma first_coprime {p : ℕ} (hp : p.Prime) (hl : 23 < p) (a b c : ℕ) :
    p.Coprime (first a b c) :=
  (((show p.Coprime 9 by simpa using above hp 9 (by decide) (by omega) 1).mul_right
    (above hp 7 (by decide) (by omega) a)).mul_right
      (above hp 19 (by decide) (by omega) b)).mul_right (above hp 23 (by decide) hl c)

private lemma pair_coprime {p : ℕ} (hp : p.Prime) (hl : 29 < p) (a b c d : ℕ) :
    p.Coprime (first a b c*29^d) :=
  (first_coprime hp (by omega) a b c).mul_right (above hp 29 (by decide) hl d)

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 41 < p) (a b c d e : ℕ) :
    p.Coprime (core a b c d e) :=
  (pair_coprime hp (by omega) a b c d).mul_right (above hp 41 (by decide) hl e)

private lemma prefix_good {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (d e : ℕ) : Good (core a b c d e) := by
  have g := first_good ha hb hc
  have u := Nat.le_of_dvd (by unfold first; positivity) g.1
  have gd := g.mul (by decide) (first_coprime (by decide : Nat.Prime 29) (by decide) a b c) (by omega) d
  have v := Nat.le_of_dvd (by unfold first; positivity) gd.1
  exact gd.mul (by decide) (pair_coprime (by decide : Nat.Prime 41) (by decide) a b c d) (by omega) e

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
    t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18 := by
  by_contra! h
  have hrep : Represents n t := by
    by_cases ge : 19 ≤ t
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

private def gaps := [2,5,6,14,15,18]
private def test (a b : ℕ) := gaps.all (fun t => smallmod b (10^21/a) 48 b (2*a) 0 t)

private def terminal (q a b : ℕ) : Bool :=
  let D := 2*a-b
  let r := b/D+1
  decide (2*a ≤ b) || (decide (18 < b) && [2,5,6,14,15,18].all (fun t =>
    decide ((b-t)%D ≠ 0 ∧ ((b*(r+1)-t)%r^2 ≠ 0 ∨ r ≤ q ∨ r%3 = 0))))

private def late (p a b : ℕ) :=
  let v := 2*b/(2*a-b)+2
  decide (2*a ≤ b) || test a b ||
    (decide (b*(v+1)^2 ≤ 2*a*v^2) &&
     primes (10^21) 3 p 1 7 (Q (v+1)) 43 a b (fun q u w => terminal q u w || test u w))

private def extra (x a b : ℕ) :=
  let v := 3*b/(2*a-b)+3
  decide (2*a ≤ b) || test a b ||
    (decide (b*(v+1)^3 ≤ 2*a*v^3) &&
     primes (10^21) 3 x 1 7 (Q (v+1)) (43^2) a b late)

private def wide (a b : ℕ) := decide (b*309^4 ≤ 2*a*308^4) &&
  (test a b || primes (10^21) 3 42 1 6 (Q 309) (43^3) a b extra)

private def certificate :=
  powers (10^21) 3 7 1 9 (19*23*29*41*43^4) 9 13 fun a b =>
    powers (10^21) 3 19 1 6 (23*29*41*43^4) a b fun a b =>
      powers (10^21) 3 23 1 6 (29*41*43^4) a b fun a b =>
        powers (10^21) 3 29 1 5 (41*43^4) a b fun a b =>
          powers (10^21) 3 41 1 5 (43^4) a b wide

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

private lemma mod_forbid {a b t z w : ℕ} (ha : 0 < a) (ht : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18)
    (hc : test a b = true) (hn : a*z < 10^21) (eq : b*w=2*(a*z)+t) : False := by
  have mt : t ∈ ([2,5,6,14,15,18] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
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

private lemma sigma_core (a b c d e : ℕ) :
    sigma 1 (core a b c d e) = 13*sigma 1 (7^a)*sigma 1 (19^b)*sigma 1 (23^c)*
      sigma 1 (29^d)*sigma 1 (41^e) := by
  have h₇ := (by decide : Nat.Coprime 9 7).pow_right a
  have h₁₉ := ((by decide : Nat.Coprime 9 19).mul_left
    ((by decide : Nat.Coprime 7 19).pow_left a)).pow_right b
  have h₂₃ := (((by decide : Nat.Coprime 9 23).mul_left
    ((by decide : Nat.Coprime 7 23).pow_left a)).mul_left
    ((by decide : Nat.Coprime 19 23).pow_left b)).pow_right c
  have h₂₉ := (first_coprime (by decide : Nat.Prime 29) (by decide) a b c).symm.pow_right d
  have h₄₁ := (pair_coprime (by decide : Nat.Prime 41) (by decide) a b c d).symm.pow_right e
  have h₉ : sigma 1 9 = 13 := by
    change sigma 1 (3^2) = _
    rw [← geom_eq (by decide : Nat.Prime 3)]
    decide
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime h₄₁,isMultiplicative_sigma.map_mul_of_coprime h₂₉]
  unfold first
  rw [isMultiplicative_sigma.map_mul_of_coprime h₂₃,isMultiplicative_sigma.map_mul_of_coprime h₁₉,
    isMultiplicative_sigma.map_mul_of_coprime h₇,h₉]

private lemma core_bound {a b c d e : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) : 32734359 ≤ core a b c d e := by
  change 9*7^1*19^1*23^1*29^1*41^1 ≤ 9*7^a*19^b*23^c*29^d*41^e
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) ha)) (Nat.pow_le_pow_right (by decide) hb)) (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd)) (Nat.pow_le_pow_right (by decide) he))

private lemma initial {a b c d e : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) (sz : core a b c d e * 43^4 < 10^21) :
    wide (core a b c d e) (sigma 1 (core a b c d e)) = true := by
  have la := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 7) ha)
  have lb := Nat.pow_le_pow_right (by decide : 0 < 19) hb
  have lc := Nat.pow_le_pow_right (by decide : 0 < 23) hc
  have ld := Nat.pow_le_pow_right (by decide : 0 < 29) hd
  have le := Nat.pow_le_pow_right (by decide : 0 < 41) he
  have ua : a ≤ 9 := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (by decide : 0 < 7) h
    exact (by decide : ¬ 9*7^10*19^1*23^1*29^1*41^1*43^4 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 bad) lb) lc) ld) le)).trans_lt sz)
  have ub : b ≤ 6 := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (by decide : 0 < 19) h
    exact (by decide : ¬ 9*7^1*19^7*23^1*29^1*41^1*43^4 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul la bad) lc) ld) le)).trans_lt sz)
  have uc : c ≤ 6 := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (by decide : 0 < 23) h
    exact (by decide : ¬ 9*7^1*19^1*23^7*29^1*41^1*43^4 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul la lb) bad) ld) le)).trans_lt sz)
  have ud : d ≤ 5 := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (by decide : 0 < 29) h
    exact (by decide : ¬ 9*7^1*19^1*23^1*29^6*41^1*43^4 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul la lb) lc) bad) le)).trans_lt sz)
  have ue : e ≤ 5 := by
    by_contra! h
    have bad := Nat.pow_le_pow_right (by decide : 0 < 41) h
    exact (by decide : ¬ 9*7^1*19^1*23^1*29^1*41^6*43^4 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul la lb) lc) ld) bad)).trans_lt sz)
  unfold core first at sz
  have sd : 9*7^a*19^b*23^c*29^d*(41*43^4) < 10^21 := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)).trans_lt sz
  have sc : 9*7^a*19^b*23^c*(29*41*43^4) < 10^21 := by
    rw [mul_assoc 29,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ld)).trans_lt sd
  have sb : 9*7^a*19^b*(23*29*41*43^4) < 10^21 := by
    rw [mul_assoc 23,mul_assoc 23,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lc)).trans_lt sc
  have sa : 9*7^a*(19*23*29*41*43^4) < 10^21 := by
    rw [mul_assoc 19,mul_assoc 19,mul_assoc 19,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lb)).trans_lt sb
  have ta := use_power checked (by decide : Nat.Prime 7) ha ua sa (by omega)
  have tb := use_power ta (by decide : Nat.Prime 19) hb ub sb (by omega)
  have tc := use_power tb (by decide : Nat.Prime 23) hc uc sc (by omega)
  have td := use_power tc (by decide : Nat.Prime 29) hd ud sd (by omega)
  have te := use_power td (by decide : Nat.Prime 41) he ue sz (by omega)
  rw [sigma_core]
  exact te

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

private lemma last_power {q a b t r k : ℕ} (hc : terminal q a b = true)
    (hb : b < 2*a) (ql : 43 ≤ q) (qr : q < r)
    (hr : r.Prime) (hk : 0 < k) (ht : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18)
    (eq : b*sigma 1 (r^k) = 2*(a*r^k)+t) : False := by
  let D := 2*a-b
  have ht' : t ∈ ([2,5,6,14,15,18] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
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

private lemma late_false {a b p q r j k t : ℕ}
    (cert : late p a b = true) (mn : 1407577437*43 ≤ a)
    (hq : q.Prime) (hr : r.Prime) (pl : 43 ≤ p) (pq : p < q) (qr : q < r)
    (hj : 0 < j) (hk : 0 < k) (ht : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18)
    (hn : a*q^j*r^k < 10^21) (ld : b < 2*a) (md : b*sigma 1 (q^j) < 2*(a*q^j))
    (eq : b*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*q^j*r^k)+t) : False := by
  have ap : 0 < a := by omega
  dsimp only [late] at cert
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
  rcases cert with (bad|good)|more
  · exact ld.not_ge bad
  · exact mod_forbid (w:=sigma 1 (q^j)*sigma 1 (r^k)) (z:=q^j*r^k) ap ht good
      (by rw [← mul_assoc]; exact hn) (by rw [← mul_assoc,← mul_assoc a]; exact eq)
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have uq := upper_two (v:=2*b/(2*a-b)+2) hq hr qr (Nat.succ_pos _) more.1 (by rw [eq]; omega)
  have mem := q_mem hq (by omega) uq
  have sj : a*q^j*43 < 10^21 :=
    (Nat.mul_le_mul_left _ ((pl.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have uj : j ≤ 7 := by
    by_contra! h
    have qx := (Nat.pow_le_pow_right (by decide : 0 < 43) h).trans
      (Nat.pow_le_pow_left (pl.trans pq.le) j)
    exact (by decide : ¬ 1407577437*43*43^8*43 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn qx)).trans_lt sj)
  have h := use_prime more.2 hq pq mem hj uj sj (by omega)
  rw [Bool.or_eq_true] at h
  rcases h with t₁|t₂
  · exact last_power t₁ md (pl.trans pq.le) qr hr hk ht eq
  exact mod_forbid (z:=r^k) (w:=sigma 1 (r^k)) (by have := hq.pos; positivity) ht t₂ hn eq

private lemma arithmetic {a b x p q r i j k t : ℕ}
    (cert : extra x a b = true) (mn : 1407577437 ≤ a) (defic : b < 2*a) (xp : x < p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pl : 43 ≤ p) (pq : p < q) (qr : q < r)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ht : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 14 ∨ t = 15 ∨ t = 18)
    (hn : a*p^i*q^j*r^k < 10^21) (md : b*sigma 1 (p^i) < 2*(a*p^i))
    (hd : b*sigma 1 (p^i)*sigma 1 (q^j) < 2*(a*p^i*q^j))
    (eq : b*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*p^i*q^j*r^k)+t) : False := by
  have ap : 0 < a := by omega
  dsimp only [extra] at cert
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
  rcases cert with (bad|good)|more
  · exact defic.not_ge bad
  · exact mod_forbid (w:=sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) (z:=p^i*q^j*r^k) ap ht good
      (by simp only [← mul_assoc]; exact hn) (by simp only [← mul_assoc b,← mul_assoc a]; exact eq)
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have up := upper_three (v:=3*b/(2*a-b)+3) hp hq hr pq qr (Nat.succ_pos _) more.1 (by rw [eq]; omega)
  have mem := q_mem hp (by omega) up
  have si : a*p^i*43^2 < 10^21 := by
    rw [pow_two,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((pl.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
      ((pl.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have ui : i ≤ 7 := by
    by_contra! h
    have px := (Nat.pow_le_pow_right (by decide : 0 < 43) h).trans (Nat.pow_le_pow_left pl i)
    exact (by decide : ¬ 1407577437*43^8*43^2 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn px)).trans_lt si)
  have h := use_prime more.2 hp xp mem hi ui si (by omega)
  exact late_false h (Nat.mul_le_mul mn (pl.trans (Nat.le_self_pow hi.ne' p)))
    hq hr pl pq qr hj hk ht hn md hd eq

private lemma upper_four {a b x p q r e i j k v : ℕ} (hx : x.Prime) (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (xp : x < p) (pq : p < q) (qr : q < r)
    (hv : 0 < v) (coef : b*(v+1)^4 ≤ 2*a*v^4)
    (ab : 2*(a*x^e*p^i*q^j*r^k) < b*sigma 1 (x^e)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) :
    x < v+1 := by
  by_contra! bad
  have lu := Nat.mul_le_mul (Nat.mul_le_mul (upper_one hx v bad e)
    (upper_one hp v (by omega) i)) (Nat.mul_le_mul (upper_one hq v (by omega) j)
    (upper_one hr v (by omega) k))
  have la := Nat.mul_lt_mul_of_pos_left ab (pow_pos hv 4)
  linarith only [la,Nat.mul_le_mul_left b lu,Nat.mul_le_mul_right (x^e*p^i*q^j*r^k) coef]

private lemma start_case {a b x p q r e i j k : ℕ} (hw : wide a b = true)
    (mn : 32734359 ≤ a) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (he : 0 < e)
    (sz : a*x^e*43^3 < 10^21)
    (ab : 2*(a*x^e*p^i*q^j*r^k) < b*sigma 1 (x^e)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) :
    x < 309 ∧ (test a b = true ∨ extra x (a*x^e) (b*sigma 1 (x^e)) = true) := by
  rw [wide,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hw
  have xu := upper_four (v:=308) hx hp hq hr xp pq qr (by decide) hw.1 ab
  refine ⟨xu,hw.2.imp_right fun cert => ?_⟩
  have ue : e ≤ 6 := by
    by_contra! h
    have m := (Nat.pow_le_pow_right (by decide : 0 < 43) h).trans (Nat.pow_le_pow_left xl e)
    exact (by decide : ¬ 32734359*43^7*43^3 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn m)).trans_lt sz)
  exact use_prime cert hx xl (q_mem hx (by omega) xu) he ue sz (by omega)

private lemma exclude {a b c d e x f p q r i j k : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 0 < f)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core a b c d e*x^f*p^i*q^j*r^k < 10^21)
    (hwrd : (core a b c d e*x^f*p^i*q^j*r^k).Weird)
    (hdef : ∀ u ∈ (core a b c d e*x^f*p^i*q^j*r^k).properDivisors, u.Deficient) : False := by
  have pl := xl.trans xp.le
  have cp := (prefix_coprime hp (by omega) a b c d e).mul_right (above hp x (by omega) xp f)
  have cq := ((prefix_coprime hq (by omega) a b c d e).mul_right (above hq x (by omega) (xp.trans pq) f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) a b c d e).mul_right (above hr x (by omega) (xp.trans (pq.trans qr)) f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let A := core a b c d e*x^f
  let m := A*p^i*q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have lb := core_bound ha hb hc hd he
  have xx := xl.trans (Nat.le_self_pow hf.ne' x)
  have u : 1407577437 ≤ A := Nat.mul_le_mul lb xx
  have pp := pl.trans (Nat.le_self_pow hi.ne' p)
  have qp := (pl.trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have rp := (pl.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r)
  have u₁ : 60525829791 ≤ A*p^i := Nat.mul_le_mul u pp
  have sq : A*p^i < m := lt_mul_of_one_lt_right (by omega) (by omega : 1 < q^j)
  have sr : m < m*r^k := lt_mul_of_one_lt_right (by omega) (by omega)
  have ps := deficient_bound hdef
    (show A*p^i ∣ m*r^k from dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (sq.trans sr)
  have ms := deficient_bound hdef (dvd_mul_right m (r^k)) sr
  have sz : A*43^3 < 10^21 := by
    rw [show (43:ℕ)^3 = 43*43*43 by decide,← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ pp) qp) rp).trans_lt hn
  have sz₀ : core a b c d e*43^4 < 10^21 := by
    rw [show (43:ℕ)^4 = 43*43^3 by decide,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ xx)).trans_lt sz
  have c₀ := initial ha hb hc hd he sz₀
  have cx := prefix_coprime hx (by omega) a b c d e
  have high : sigma 1 A = sigma 1 (core a b c d e)*sigma 1 (x^f) :=
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)
  have eq' := eq
  unfold m at eq'
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),high] at eq'
  obtain ⟨xu,cert⟩ := start_case (e:=f) (i:=i) (j:=j) (k:=k) c₀ lb hx hp hq hr xl xp pq qr hf sz
    (by rw [eq']; exact Nat.lt_add_of_pos_right ht)
  have g : Good A := (prefix_good ha hb hc d e).mul hx cx (by omega) f
  have pu : p < 100000 := by
    by_contra! h
    exact (by decide : ¬ 1407577437*100000*100000*100000 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul u (h.trans (Nat.le_self_pow hi.ne' p)))
        ((h.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
        ((h.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
  have qu : q < 5000000 := by
    by_contra! h
    exact (by decide : ¬ 60525829791*5000000*5000000 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul u₁ (h.trans (Nat.le_self_pow hj.ne' q)))
        ((h.trans qr.le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
  have gp : Good (A*p^i) := g.mul hp cp (by omega) i
  have gq : Good m := gp.mul hq cq (by omega) j
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 28 (by omega) k)
    change sigma 1 m * (28*sigma 1 (r^k)) ≤ 2*m*(29*r^k) at upper
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  unfold m A at eq ms
  unfold A at ps
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j)] at eq ms
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i)] at eq ms ps
  have um : 2602610681013 ≤ m := Nat.mul_le_mul u₁ qp
  have ru : r < 10^9 := by
    by_contra! bad
    exact (by decide : ¬ (2602610681013:ℕ)*10^9 < 10^21)
      ((Nat.mul_le_mul um (bad.trans (Nat.le_self_pow hk.ne' r))).trans_lt hn)
  have gr : Good (m*r^k) := gq.mul hr cr (by omega) k
  have gap := gap_excess hwrd ht hs gr hu
  rcases cert with ce|ce
  · exact mod_forbid (w:=sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k))
      (z:=x^f*p^i*q^j*r^k) (by omega) gap ce
      (by simp only [← mul_assoc]; exact hn)
      (by simp only [← mul_assoc (sigma 1 (core a b c d e)),← mul_assoc (core a b c d e)]; exact eq')
  rw [← high] at ce
  have deficient : sigma 1 A < 2*A := deficient_bound hdef
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    ((lt_mul_of_one_lt_right (by omega) (by omega : 1 < p^i)).trans (sq.trans sr))
  exact arithmetic ce u deficient xp hp hq hr pl pq qr hi hj hk gap hn ps ms eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys hyp _
  obtain ⟨slot,hy,hl⟩ := hyp
  obtain ⟨⟨x,f⟩,⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_four.mp hl
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl,xl',hx,ox,hf,xp,pl,hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨s,g⟩,xs,hs,t₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨u,a⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp t₁
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain ⟨⟨z,e⟩,xs,he,s₅,rfl⟩ := List.forall₂_cons_left_iff.mp s₄
  obtain rfl := List.forall₂_nil_left_iff.mp s₅
  obtain rfl : 3 = s := hs.2.1
  obtain rfl : 2 = g := hs.2.2.2 rfl
  obtain rfl : 7 = u := ha.2.1
  obtain rfl : 19 = v := hb.2.1
  obtain rfl : 23 = w := hc.2.1
  obtain rfl : 29 = y := hd.2.1
  obtain rfl : 41 = z := he.2.1
  intro n hn hw hdef
  have hn' : n = core a b c d e*x^f*p^i*q^j*r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude ha.2.2.1 hb.2.2.1 hc.2.2.1 hd.2.2.1 he.2.2.1 hf hi hj hk hx hp hq hr
    xl (by omega) (by omega) (by omega) hn hw hdef
