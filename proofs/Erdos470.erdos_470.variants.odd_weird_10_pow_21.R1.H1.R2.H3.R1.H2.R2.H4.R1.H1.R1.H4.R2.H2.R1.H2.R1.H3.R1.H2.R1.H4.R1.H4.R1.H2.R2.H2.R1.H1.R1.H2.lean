import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1

-- Credit: @para1lel

/-
Write s for the first prime after 5. Geometric bounds give s < 73 and
x < 275 for the next prime. If 5 occurs once, we propagate multiples
of three from 405. Otherwise a divisor-sum interval from 2025 leaves
only 2,7,11,22 as possible excesses. The factor 121 of sigma(81)
excludes the last two. We check short-prefix deficiencies to justify
the two final interval extensions. For the remaining excesses we use
modular descent on prefixes, geometric bounds for the next prime,
and necessary divisibilities at the final prime power.
-/

namespace FourthCases

open Finset ArithmeticFunction

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 104) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [1,25],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25],
    [1,9,25], [1,3,5,27], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25],
    [1,3,5,9,25], [1,3,15,25], [5,15,25], [1,5,15,25], [5,15,27], [3,5,15,25], [1,3,5,15,25],
    [1,9,15,25], [1,3,5,15,27], [3,9,15,25], [1,3,9,15,25], [5,9,15,25], [1,5,9,15,25], [5,9,15,27],
    [3,5,9,15,25], [1,3,5,9,15,25], [3,5,9,15,27], [1,3,5,9,15,27], [1,3,5,25,27], [1,9,25,27],
    [1,3,5,9,45], [3,9,25,27], [1,3,9,25,27], [5,9,25,27], [1,5,9,25,27], [1,15,25,27], [3,5,9,25,27],
    [1,3,5,9,25,27], [1,3,15,25,27], [5,15,25,27], [1,5,15,25,27], [5,9,15,45], [3,5,15,25,27],
    [1,3,5,15,25,27], [1,9,15,25,27], [1,3,5,9,15,45], [3,9,15,25,27], [1,3,9,15,25,27],
    [5,9,15,25,27], [1,5,9,15,25,27], [1,3,9,25,45], [3,5,9,15,25,27], [1,3,5,9,15,25,27],
    [1,15,25,45], [3,5,9,25,45], [1,3,5,9,25,45], [1,3,15,25,45], [5,15,25,45], [1,5,15,25,45],
    [5,15,27,45], [3,5,15,25,45], [1,3,5,15,25,45], [1,9,15,25,45], [1,3,5,15,27,45], [3,9,15,25,45],
    [1,3,9,15,25,45], [5,9,15,25,45], [1,5,9,15,25,45], [5,9,15,27,45], [3,5,9,15,25,45],
    [1,3,5,9,15,25,45]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 2025 ∧ d ≤ 45) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 104, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 2025 ∧ d ≤ 45) ∧ (seed i).sum = i.val := by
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

private lemma base_cover : Covers 2025 1620 := by
  have h : Limited 2025 45 103 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 75 (by decide)
  have h := extend h 81 (by decide)
  have h := extend h 135 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 405 (by decide)
  have h := extend h 675 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 2025 ∣ m) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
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

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 2025 ∣ m)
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
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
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

private def Good (m : ℕ) := 2025 ∣ m ∧ ∃ hi, Covers m hi ∧ 5 * hi = 4*m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 5*(2*p + 23) ≤ 4*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def Thirds (m hi : ℕ) : Prop := ∀ t ≤ hi, Represents m (3*t)

private def Triple (m : ℕ) : Prop := ∃ hi, Thirds m hi ∧ 405*hi = m*107

private lemma base_three : Triple 405 := by
  let f : Fin 108 → List ℕ := fun i =>
    [[], [3], [1,5], [1,3,5], [3,9], [1,5,9],
     [1,3,5,9], [1,5,15], [1,3,5,15], [3,9,15], [1,5,9,15], [1,3,5,9,15],
     [1,3,5,27], [3,9,27], [1,5,9,27], [1,3,5,9,27], [1,5,15,27], [1,3,5,15,27],
     [3,9,15,27], [1,5,9,15,27], [1,3,5,9,15,27], [1,3,5,9,45], [1,5,15,45], [1,3,5,15,45],
     [3,9,15,45], [1,5,9,15,45], [1,3,5,9,15,45], [1,3,5,27,45], [3,9,27,45], [1,5,9,27,45],
     [1,3,5,9,27,45], [1,5,15,27,45], [1,3,5,15,27,45], [3,9,15,27,45], [1,5,9,15,27,45], [1,3,5,9,15,27,45],
     [3,9,15,81], [1,5,9,15,81], [1,3,5,9,15,81], [1,3,5,27,81], [3,9,27,81], [1,5,9,27,81],
     [1,3,5,9,27,81], [1,5,15,27,81], [1,3,5,15,27,81], [3,9,15,27,81], [1,5,9,15,27,81], [1,3,5,9,15,27,81],
     [1,3,5,9,45,81], [1,5,15,45,81], [1,3,5,15,45,81], [3,9,15,45,81], [1,5,9,15,45,81], [1,3,5,9,15,45,81],
     [1,3,5,27,45,81], [3,9,27,45,81], [1,5,9,27,45,81], [1,3,5,9,27,45,81], [1,5,15,27,45,81], [1,3,5,15,27,45,81],
     [3,9,15,27,45,81], [1,5,9,15,27,45,81], [1,3,5,9,15,27,45,81], [3,9,15,27,135], [1,5,9,15,27,135], [1,3,5,9,15,27,135],
     [1,3,5,9,45,135], [1,5,15,45,135], [1,3,5,15,45,135], [3,9,15,45,135], [1,5,9,15,45,135], [1,3,5,9,15,45,135],
     [1,3,5,27,45,135], [3,9,27,45,135], [1,5,9,27,45,135], [1,3,5,9,27,45,135], [1,5,15,27,45,135], [1,3,5,15,27,45,135],
     [3,9,15,27,45,135], [1,5,9,15,27,45,135], [1,3,5,9,15,27,45,135], [3,9,15,81,135], [1,5,9,15,81,135], [1,3,5,9,15,81,135],
     [1,3,5,27,81,135], [3,9,27,81,135], [1,5,9,27,81,135], [1,3,5,9,27,81,135], [1,5,15,27,81,135], [1,3,5,15,27,81,135],
     [3,9,15,27,81,135], [1,5,9,15,27,81,135], [1,3,5,9,15,27,81,135], [1,3,5,9,45,81,135], [1,5,15,45,81,135], [1,3,5,15,45,81,135],
     [3,9,15,45,81,135], [1,5,9,15,45,81,135], [1,3,5,9,15,45,81,135], [1,3,5,27,45,81,135], [3,9,27,45,81,135], [1,5,9,27,45,81,135],
     [1,3,5,9,27,45,81,135], [1,5,15,27,45,81,135], [1,3,5,15,27,45,81,135], [3,9,15,27,45,81,135], [1,5,9,15,27,45,81,135], [1,3,5,9,15,27,45,81,135]][i.val]!
  have h : ∀ i : Fin 108, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 405) ∧ (f i).sum = 3*i.val := by
    decide +kernel
  refine ⟨107,?_,rfl⟩
  intro t ht
  let i : Fin 108 := ⟨t,by omega⟩
  obtain ⟨hn,hd,he⟩ := h i
  refine ⟨(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]
  exact he

private lemma Triple.mul {m p : ℕ} (h : Triple m) (hp : p.Prime) (cp : p.Coprime m)
    (le : 405*p ≤ m*107) (e : ℕ) : Triple (m*p^e) := by
  obtain ⟨hi,cover,hh⟩ := h
  have pl : p ≤ hi := by omega
  refine ⟨hi*p^e,?_,by rw [← mul_assoc,hh]; ring⟩
  induction e with
  | zero => simpa using cover
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t ht
    have hu : t/p ≤ hi*p^e := Nat.le_of_mul_le_mul_right
      (le_trans (by rw [mul_comm]; exact Nat.mul_div_le t p) ht) hp.pos
    have hr : t%p ≤ hi := (Nat.mod_lt t hp.pos).le.trans pl
    have hr' := combine hp.pos (dvd_mul_right m (p^e)) (hp.coprime_iff_not_dvd.mp cp)
      (cover _ hr) (ih _ hu)
    rw [show 3*(t%p)+p*(3*(t/p))=3*t by
      rw [show 3*(t%p)+p*(3*(t/p))=3*(t%p+p*(t/p)) by ring, Nat.mod_add_div]] at hr'
    exact hr'

private def Reach (b m : ℕ) := (b = 1 ∧ Triple m) ∨ (2 ≤ b ∧ Good m)

private lemma Reach.mul {b m p : ℕ} (h : Reach b m) (hp : p.Prime) (cp : p.Coprime m)
    (ml : 405 ≤ m) (pl : 405*p ≤ m*107) (e : ℕ) : Reach b (m*p^e) := by
  rcases h with ⟨a,h⟩|⟨a,h⟩
  · exact Or.inl ⟨a,h.mul hp cp pl e⟩
  exact Or.inr ⟨a,h.mul hp cp (by omega) e⟩

private lemma start_reach {b : ℕ} (hb : 1 ≤ b) : Reach b (81*5^b) := by
  rcases hb.eq_or_lt with h|h
  · subst b; exact Or.inl ⟨rfl,base_three⟩
  have v := scale_initial base_cover (by decide : 0 < 5) digits5 (by decide) (by decide) (by decide) (b-2)
  have hm : 2025 * 5^(b-2) = 81*5^b := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add,Nat.add_sub_of_le h]
    rw [h₅]; ring
  rw [← hm]
  exact Or.inr ⟨h,dvd_mul_right _ _,_,v,by ring⟩

private def core (s b c : ℕ) := 81*5^b*s^c

private lemma above {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 0 < a) (hl : a < p) (e : ℕ) :
    p.Coprime (a^e) :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hl)).pow_right e

private lemma cp {x s : ℕ} (hx : x.Prime) (sl : 19 ≤ s) (sx : s < x) (b c : ℕ) :
    x.Coprime (core s b c) :=
  ((above hx 3 (by decide) (by omega) 4).mul_right (above hx 5 (by decide) (by omega) b)).mul_right
    (above hx s (by omega) sx c)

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

private lemma core_sigma {s : ℕ} (hs : s.Prime) (sl : 19 ≤ s) (b c : ℕ) :
    sigma 1 (core s b c) = 121*sigma 1 (5^b)*sigma 1 (s^c) := by
  have h₁ : (81*5^b).Coprime (s^c) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_left
    · exact (above hs 3 (by decide) (by omega) 4).symm
    · apply Nat.Coprime.pow_left; exact (Nat.coprime_primes (by decide : Nat.Prime 5) hs).mpr (by omega)
  have h₂ := (by decide : Nat.Coprime 81 5).pow_right b
  have h₃ : sigma 1 81 = 121 := by
    rw [show 81 = (3:ℕ)^4 from rfl, sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide
  rw [core,isMultiplicative_sigma.map_mul_of_coprime h₁,
    isMultiplicative_sigma.map_mul_of_coprime h₂,h₃]

private lemma lower {s b c u v : ℕ} (hs : 19 ≤ s) (hb : u ≤ b) (hc : v ≤ c) :
    81*5^u*19^v ≤ core s b c :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
    ((Nat.pow_le_pow_right (by decide : 0 < 19) hc).trans (Nat.pow_le_pow_left (by omega) c))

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

private lemma deficient_gap {m b d : ℕ} (hm : d ∣ 2*m) (hb : d ∣ b) (hd : b < 2*m) :
    b+d ≤ 2*m := by
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hd) (Nat.dvd_sub hm hb)
  omega

private lemma small_gap {m u r k t : ℕ} (hr : r.Prime)
    (eq : u*sigma 1 (r^k) = 2*(m*r^k)+t) (ht : 0 < t) (better : u+8 ≤ 2*m) :
    405*r ≤ m*107 := by
  have hi' : 8*r < 2*m := by
    have upper := Nat.mul_le_mul_left u (upper_one hr (r-1) (by have := hr.pos; omega) k)
    have tt : 0 < (r-1)*t := Nat.mul_pos (Nat.sub_pos_of_lt hr.one_lt) ht
    have ur := congrArg (fun v => (r-1)*v) eq
    have hu : (r-1)+1 = r := by have := hr.pos; omega
    rw [hu] at upper
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (r^k))
    linarith only [upper,tt,ur,Nat.mul_le_mul_right (r*r^k) better,
      congrArg (fun y => y*(m*r^k)) hu]
  omega

private lemma pair_move {m b q r j k : ℕ} (hq : q.Prime) (hr : r.Prime) (qr : q < r)
    (hm : 10000 ≤ m) (d : b+16 ≤ 2*m)
    (ab : 2*(m*q^j*r^k) < b*sigma 1 (q^j)*sigma 1 (r^k)) :
    405*q ≤ m*107 := by
  by_contra! bad
  have h : 2*m ≤ 8*(q-1) := by omega
  have ub : b+16 ≤ 8*(q-1) := d.trans h
  have c : b*(q-1+1)^2 ≤ 2*m*(q-1)^2 := by
    linarith only [Nat.mul_le_mul_right ((q-1)^2) d, Nat.mul_le_mul_right (q-1) ub,
      ub,Nat.zero_le (q-1)]
  have u := upper_two hq hr qr (by omega) c ab
  omega

private lemma limits {b c s x p q r f i j k : ℕ}
    (hs : s.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (sl : 19 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (ab : 2*(core s b c*x^f*p^i*q^j*r^k) <
      sigma 1 (core s b c)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) :
    s < 73 ∧ x < 275 ∧ (b = 1 → p < 275) := by
  rw [core_sigma hs sl,core] at ab
  have bound {u v a d e g l : ℕ} (uv : u*sigma 1 (5^b) ≤ v*5^b) (uv' : 0 < u)
      (h : 0 < a*d*e*g*l)
      (coeff : 121*v*(a+1)*(d+1)*(e+1)*(g+1)*(l+1) ≤ 162*u*a*d*e*g*l)
      (ha : a+1 ≤ s) (hd : d+1 ≤ x) (he : e+1 ≤ p) (hg : g+1 ≤ q) (hl : l+1 ≤ r) : False := by
    have U := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul uv (upper_one hs a ha c)) (upper_one hx d hd f))
      (upper_one hp e he i)) (upper_one hq g hg j)) (upper_one hr l hl k)
    have W := Nat.mul_le_mul_right (5^b*s^c*x^f*p^i*q^j*r^k) coeff
    have A := Nat.mul_lt_mul_of_pos_left ab (Nat.mul_pos uv' h)
    linarith only [W,A,U]
  have adv := upper_one (by decide : Nat.Prime 5) 4 le_rfl b
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    exact bound (a:=72) (d:=73) (e:=73) (g:=73) (l:=73) adv (by decide) (by decide)
      (by decide) bad (by omega) (by omega) (by omega) (by omega)
  · by_contra! bad
    exact bound (a:=18) (d:=274) (e:=274) (g:=274) (l:=274) adv (by decide) (by decide)
      (by decide) sl bad (by omega) (by omega) (by omega)
  intro be
  have lim : 5*sigma 1 (5^b) ≤ 6*5^b := by rw [be,pow_one,sigma_prime (by decide)]
  have xl : 23 ≤ x := by
    by_contra! bad
    have h : 20 ≤ x := by omega
    interval_cases x <;> norm_num at hx
  by_contra! bad
  exact bound (a:=18) (d:=22) (e:=274) (g:=274) (l:=274) lim (by decide) (by decide)
    (by decide) sl xl bad (by omega) (by omega)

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

private def Q (l : ℕ) := (List.range l).filter (fun q => q.gcd 510510 == 1)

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

private def gaps := [2,7]
private def test (a b : ℕ) := gaps.all (fun t => decide (t%(Nat.gcd b (2*a)) ≠ 0) || smallmod b (10^21/a) 48 b (2*a) 0 t)

private def terminal (q a b : ℕ) : Bool :=
  let D := 2*a-b
  let r := b/D+1
  decide (2*a ≤ b) || (decide (7 < b) && [2,7].all (fun t =>
    decide ((b-t)%D ≠ 0 ∧ ((b*(r+1)-t)%r^2 ≠ 0 ∨ r ≤ q ∨ r%3 = 0))))

private def candidates (d b v : ℕ) :=
  let lo := b/d+1
  ((List.range (v+1-lo)).map (· + lo)).filter (fun q => q.gcd 510510 == 1)

private def powersFrom (p s a b : ℕ) (next : ℕ → ℕ → Bool) (l : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (10^21 ≤ a*p^l*s) ||
    (next (a*p^l) (b*geom p l) && powersFrom p s a b next (l+1) n)

private def validPrimes (d v low s a b : ℕ) (next : ℕ → ℕ → ℕ → Bool) :=
  (candidates d b v).all (fun p => decide (p ≤ low) || powersFrom p s a b (next p) 1 9)

private def late (p a b : ℕ) : Bool :=
  let d := 2*a-b
  let v := 2*b/d+2
  decide (2*a ≤ b) || test a b || 
    (decide (b*(v+1)^2 ≤ 2*a*v^2) && validPrimes d v p 19 a b (fun q u w => terminal q u w || test u w))

private def step (x a b : ℕ) : Bool :=
  let d := 2*a-b
  let v := 3*b/d+3
  decide (2*a ≤ b) || test a b ||
    (decide (b*(v+1)^3 ≤ 2*a*v^3) && validPrimes d v x (19^2) a b late)

private def first (s a b : ℕ) :=
  let v := 4*b/(2*a-b)+4
  test a b || (decide (b*(v+1)^4 ≤ 2*a*v^4) &&
    primes (10^21) 3 s 1 9 (Q (min (v+1) 275)) (19^3) a b step)

private def certificate (s : ℕ) :=
  powers (10^21) 0 5 2 19 (s*19^4) 81 121 fun a b =>
    powers (10^21) 3 s 1 10 (19^4) a b (first s)

private def roomPair (p a b : ℕ) :=
  decide (2*a ≤ b) || (decide (30000000 ≤ a ∨ b+16 ≤ 2*a) &&
  (decide (8 ≤ (2*a).gcd b) ||
   decide (10^11 ≤ a*19^2 ∧ 7 ≤ (b+7)%(2*a-b)) ||
   primes (10^11) 3 p 1 4 (Q (10^11/a+1)) 1 a b
     (fun _ m w => decide (2*m ≤ w ∨ w+8 ≤ 2*m))))

private def roomFirst (x a b : ℕ) :=
  let v := 3*b/(2*a-b)+3
  decide (2*a ≤ b) || decide (16 ≤ (2*a).gcd b ∨ (30000000 ≤ a*19 ∧ 8 ≤ (2*a).gcd b)) ||
    (decide (b*(v+1)^3 ≤ 2*a*v^3) &&
      primes (10^11) 3 x 1 4 (Q (v+1)) 19 a b roomPair)

private def rooms (s : ℕ) :=
  powers (10^11) 3 5 1 5 (s*19^3) 81 121 fun a b =>
    powers (10^11) 3 s 1 3 (19^3) a b fun u v =>
      primes (10^11) 3 s 1 3 (Q 275) (19^2) u v roomFirst

private def verified (s : ℕ) : Bool := rooms s && certificate s

private lemma check19 : verified 19 = true := by decide +kernel
private lemma check29 : verified 29 = true := by decide +kernel
private lemma check31 : verified 31 = true := by decide +kernel
private lemma check37 : verified 37 = true := by decide +kernel
private lemma check41 : verified 41 = true := by decide +kernel
private lemma check43 : verified 43 = true := by decide +kernel
private lemma check47 : verified 47 = true := by decide +kernel
private lemma check53 : verified 53 = true := by decide +kernel
private lemma check59 : verified 59 = true := by decide +kernel
private lemma check61 : verified 61 = true := by decide +kernel
private lemma check67 : verified 67 = true := by decide +kernel
private lemma check71 : verified 71 = true := by decide +kernel
private lemma cases_done {s : ℕ} (hs : s.Prime) (sl : 19 ≤ s) (ne : s ≠ 23) (su : s < 73) :
    rooms s = true ∧ certificate s = true := by
  rw [← Bool.and_eq_true]
  change verified s = true
  have hs' : s = 19 ∨ s = 29 ∨ s = 31 ∨ s = 37 ∨ s = 41 ∨ s = 43 ∨ s = 47 ∨ s = 53 ∨ s = 59 ∨ s = 61 ∨ s = 67 ∨ s = 71 := by
    interval_cases s <;> first | omega | norm_num at hs
  rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check19
  · exact check29
  · exact check31
  · exact check37
  · exact check41
  · exact check43
  · exact check47
  · exact check53
  · exact check59
  · exact check61
  · exact check67
  · exact check71

private lemma q_mem {l q : ℕ} (hq : q.Prime) (ql : 17 < q) (qu : q < l) : q ∈ Q l := by
  refine List.mem_filter.mpr ⟨List.mem_range.mpr qu, ?_⟩
  apply beq_iff_eq.mpr
  change q.Coprime 510510
  apply hq.coprime_iff_not_dvd.mpr
  rw [show 510510 = 2*3*5*7*11*13*17 by decide]
  simp only [hq.dvd_mul]
  intro h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h) <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma mod_forbid {a b t z w : ℕ} (ha : 0 < a) (ht : t = 2 ∨ t = 7)
    (hc : test a b = true) (hn : a*z < 10^21) (eq : b*w=2*(a*z)+t) : False := by
  have mt : t ∈ ([2,7] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
  have hb : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at eq
    omega
  have size : z ≤ 10^21/a := by
    rw [Nat.le_div_iff_mul_le ha,mul_comm]
    exact hn.le
  have hu : b ∣ b*z+0 := by rw [add_zero]; exact dvd_mul_right _ _
  have hv : b ∣ 2*a*z+t := by rw [mul_assoc,← eq]; exact dvd_mul_right _ _
  have u := List.all_eq_true.mp hc _ mt
  rw [Bool.or_eq_true,decide_eq_true_eq] at u
  rcases u with u|u
  · have d := Nat.gcd_dvd_left b (2*a)
    have w := Nat.gcd_dvd_right b (2*a)
    have g := dvd_trans d hv
    have t' := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left w z)).mpr g
    exact u (Nat.dvd_iff_mod_eq_zero.mp t')
  exact smallmod_sound hb size _ _ _ _ _ hu hv u

private lemma initial_room {s b c x f : ℕ} (sp : s.Prime) (sl : 19 ≤ s) (cert : rooms s = true)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hx : x.Prime) (sx : s < x) (xl : 19 ≤ x)
    (xu : x < 275) (hf : 0 < f) (sz : core s b c*x^f*19^2 < 10^11) :
    roomFirst x (core s b c*x^f) (sigma 1 (core s b c)*sigma 1 (x^f)) = true := by
  have sc : 81*5^b*s^c*19^3 < 10^11 := by
    rw [show (19:ℕ)^3 = 19*19^2 by decide,← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (xl.trans (Nat.le_self_pow hf.ne' x)))).trans_lt sz
  have sb : 81*5^b*(s*19^3) < 10^11 := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : c ≠ 0) s))).trans_lt sc
  have bu : b ≤ 5 := by
    by_contra! u
    exact (by decide : ¬ 81*5^6*19^1*19^3 < 10^11)
      ((Nat.mul_le_mul_right _ (lower sl u hc)).trans_lt sc)
  have cu : c ≤ 3 := by
    by_contra! u
    exact (by decide : ¬ 81*5^1*19^4*19^3 < 10^11)
      ((Nat.mul_le_mul_right _ (lower sl hb u)).trans_lt sc)
  have fu : f ≤ 3 := by
    by_contra! u
    have bad := (Nat.pow_le_pow_right (by decide : 0 < 19) u).trans (Nat.pow_le_pow_left xl f)
    exact (by decide : ¬ 7695*19^4*19^2 < 10^11)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul (lower sl hb hc) bad)).trans_lt sz)
  have tb := use_power cert (by decide : Nat.Prime 5) hb bu sb (by omega)
  have tc := use_power tb sp hc cu sc (by omega)
  rw [core_sigma sp sl]
  exact use_prime tc hx sx (q_mem hx (by omega) xu) hf fu sz (by omega)

private lemma room_step {x p q r i j k a b : ℕ} (cert : roomFirst x a b = true)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (xp : x < p)
    (pl : 19 ≤ p) (pq : p < q) (qr : q < r) (hi : 0 < i)
    (al : 7695*19 ≤ a) (sz : a*p^i*19 < 10^11) (da : b < 2*a)
    (dp : b*sigma 1 (p^i) < 2*(a*p^i))
    (ab : 2*(a*p^i*q^j*r^k) < b*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) :
    roomPair p (a*p^i) (b*sigma 1 (p^i)) = true := by
  rw [roomFirst,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at cert
  rcases cert with (bad|g)|more
  · exact (da.not_ge bad).elim
  · let d := (2*a).gcd b
    have hd : d ∣ 2*(a*p^i) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have he : d ∣ b*sigma 1 (p^i) := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    have big : d ≤ (2*(a*p^i)).gcd (b*sigma 1 (p^i)) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hd he)
    have diff := deficient_gap hd he dp
    have ub := Nat.mul_le_mul_left a (pl.trans (Nat.le_self_pow hi.ne' p))
    change 16 ≤ d ∨ (30000000 ≤ a*19 ∧ 8 ≤ d) at g
    rw [roomPair,Bool.or_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    exact Or.inr ⟨by omega,Or.inl (Or.inl (by omega))⟩
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have u := upper_three hp hq hr pq qr (Nat.succ_pos _) more.1 ab
  have iu : i ≤ 4 := by
    by_contra! h
    have d := (Nat.pow_le_pow_right (by decide : 0 < 19) h).trans (Nat.pow_le_pow_left pl i)
    exact (by decide : ¬7695*19*19^5*19 < 10^11)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul al d)).trans_lt sz)
  exact use_prime more.2 hp xp (q_mem hp (by omega) u) hi iu sz (by omega)

private lemma away {D b p : ℕ} (dp : 0 < D) (lo : b < D*p)
    (rem : 7 ≤ (b+7)%D) : b+7 < D*p := by
  by_contra! bad
  have big := Nat.mod_lt (b+7) dp
  have small : b+7-D*p < D := by omega
  have h : (b+7)%D = b+7-D*p := by
    calc
      _ = (b+7-D*p + D*p)%D := by rw [Nat.sub_add_cancel bad]
      _ = _ := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  omega

private lemma last_gap {m b p q j : ℕ} (ck : roomPair p m b = true) (hq : q.Prime)
    (pl : 19 ≤ p) (pq : p < q) (hj : 0 < j) (dl : b < 2*m)
    (md : b*sigma 1 (q^j) < 2*(m*q^j)) (ml : 7695*19^2 ≤ m) (sz : m*q^j < 10^11) :
    b*sigma 1 (q^j)+8 ≤ 2*(m*q^j) := by
  rw [roomPair,Bool.or_eq_true,decide_eq_true_eq] at ck
  have cert := ck.resolve_left dl.not_ge
  rw [Bool.and_eq_true] at cert
  have c := cert.2
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at c
  rcases c with (d|d)|d
  · have e : (2*m).gcd b ∣ 2*(m*q^j) := by
      rw [← mul_assoc]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have u := deficient_gap e (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _) md
    omega
  · have j1 : j = 1 := by
      by_contra! h
      have u := (Nat.pow_le_pow_right (by decide : 0 < 19) (by omega : 2 ≤ j)).trans
        (Nat.pow_le_pow_left (pl.trans pq.le) j)
      exact sz.not_ge (d.1.trans (Nat.mul_le_mul_left _ u))
    subst j
    rw [pow_one,sigma_prime hq] at md ⊢
    have de := Nat.sub_add_cancel dl.le
    have lo : b < (2*m-b)*q := by linarith only [md,congrArg (fun t => t*q) de]
    have gap := away (Nat.sub_pos_of_lt dl) lo d.2
    linarith only [gap,congrArg (fun t => t*q) de]
  have ju : j ≤ 4 := by
    by_contra! u
    have bad := (Nat.pow_le_pow_right (by decide : 0 < 19) u).trans (Nat.pow_le_pow_left (pl.trans pq.le) j)
    exact (by decide : ¬ 7695*19^2*19^5 < 10^11) ((Nat.mul_le_mul ml bad).trans_lt sz)
  have qu : q < 10^11/m+1 := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le (by omega : 0 < m),mul_comm q]
    exact (Nat.mul_le_mul_left _ (Nat.le_self_pow hj.ne' q)).trans sz.le
  have sz' : m*q^j*1 < 10^11 := by rw [mul_one]; exact sz
  have u := use_prime d hq pq (q_mem hq (by omega) qu) hj ju sz' (by omega)
  rw [decide_eq_true_eq] at u
  exact u.resolve_left md.not_ge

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
    (cert : validPrimes (2*a-b) v low s a b next = true) (hp : p.Prime) (pl : 17 < p)
    (ll : low < p) (pu : p < v+1) (hi : 0 < i) (iu : i ≤ 9) (sz : a*p^i*s < 10^21)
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

private lemma last_power {q a b t r k : ℕ} (hc : terminal q a b = true)
    (hb : b < 2*a) (ql : 19 ≤ q) (qr : q < r)
    (hr : r.Prime) (hk : 0 < k) (ht : t = 2 ∨ t = 7)
    (eq : b*sigma 1 (r^k) = 2*(a*r^k)+t) : False := by
  let D := 2*a-b
  have ht' : t ∈ ([2,7] : List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact ht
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
    (cert : late p a b = true) (mn : 38475*19*19 ≤ a)
    (hq : q.Prime) (hr : r.Prime) (pl : 19 ≤ p) (pq : p < q) (qr : q < r)
    (hj : 0 < j) (hk : 0 < k) (ht : t = 2 ∨ t = 7)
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
  have sj : a*q^j*19 < 10^21 :=
    (Nat.mul_le_mul_left _ ((pl.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have uj : j ≤ 9 := by
    by_contra! h
    have qx := (Nat.pow_le_pow_right (by decide : 0 < 19) h).trans
      (Nat.pow_le_pow_left (pl.trans pq.le) j)
    exact (by decide : ¬ 38475*19*19*19^10*19 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn qx)).trans_lt sj)
  have h := valid more.2 hq (by omega) pq uq hj uj sj ld md
  rw [Bool.or_eq_true] at h
  rcases h with h|h
  · exact last_power h md (pl.trans pq.le) qr hr hk ht eq
  exact mod_forbid (w:=sigma 1 (r^k)) (z:=r^k) (Nat.mul_pos ap (pow_pos hq.pos _)) ht h hn eq

private lemma step_false {a b x p q r i j k t : ℕ}
    (cert : step x a b = true) (mn : 38475*19 ≤ a)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pl : 19 ≤ p) (xp : x < p) (ld : b < 2*a) (pq : p < q) (qr : q < r)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ht : t = 2 ∨ t = 7)
    (hn : a*p^i*q^j*r^k < 10^21) (md : b*sigma 1 (p^i) < 2*(a*p^i))
    (hd : b*sigma 1 (p^i)*sigma 1 (q^j) < 2*(a*p^i*q^j))
    (eq : b*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*p^i*q^j*r^k)+t) : False := by
  have ap : 0 < a := by omega
  dsimp only [step] at cert
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
  rcases cert with (bad|good)|more
  · exact ld.not_ge bad
  · exact mod_forbid (w:=sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)) (z:=p^i*q^j*r^k) ap ht good
      (by simp only [← mul_assoc]; exact hn) (by simp only [← mul_assoc b,← mul_assoc a]; exact eq)
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have up := upper_three (v:=3*b/(2*a-b)+3) hp hq hr pq qr (Nat.succ_pos _) more.1 (by rw [eq]; omega)
  have si : a*p^i*19^2 < 10^21 := by
    rw [pow_two,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((pl.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
      ((pl.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have ui : i ≤ 9 := by
    by_contra! h
    have px := (Nat.pow_le_pow_right (by decide : 0 < 19) h).trans (Nat.pow_le_pow_left pl i)
    exact (by decide : ¬ 38475*19*19^10*19^2 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn px)).trans_lt si)
  have h := valid more.2 hp (by omega) xp up hi ui si ld md
  exact late_false h (Nat.mul_le_mul mn (pl.trans (Nat.le_self_pow hi.ne' p)))
    hq hr pl pq qr hj hk ht hn md hd eq

private lemma initial {s b c : ℕ} (sp : s.Prime) (sl : 19 ≤ s) (cert : certificate s = true) (nd : sigma 1 (5^b)%3 ≠ 0) (hb : 2 ≤ b) (hc : 1 ≤ c)
    (sz : core s b c*19^4 < 10^21) : first s (core s b c) (sigma 1 (core s b c)) = true := by
  have bu : b ≤ 19 := by
    by_contra! u
    exact (by decide : ¬ 81*5^20*19^1*19^4 < 10^21)
      ((Nat.mul_le_mul_right _ (lower (show 19 ≤ s by omega) u hc)).trans_lt sz)
  have cu : c ≤ 10 := by
    by_contra! u
    exact (by decide : ¬ 81*5^2*19^11*19^4 < 10^21)
      ((Nat.mul_le_mul_right _ (lower (show 19 ≤ s by omega) hb u)).trans_lt sz)
  have sb : 81*5^b*(s*19^4) < 10^21 := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : c ≠ 0) s))).trans_lt sz
  have tb := use_power cert (by decide : Nat.Prime 5) hb bu sb nd
  rw [core_sigma sp (by omega)]
  exact use_power tb sp hc cu sz (by omega)

private lemma arithmetic {s a b x p q r f i j k t : ℕ} (c : first s a b = true)
    (mn : 38475 ≤ a) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 19 ≤ x) (sl : s < x) (ux : x < 275) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ht : t = 2 ∨ t = 7)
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
  have sx : a*x^f*19^3 < 10^21 := by
    rw [show (19:ℕ)^3 = 19*19*19 by decide,← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      ((xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)))
      ((xl.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)))
      ((xl.trans (xp.trans (pq.trans qr)).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt hn
  have uf : f ≤ 9 := by
    by_contra! u
    have bad := (Nat.pow_le_pow_right (by decide : 0 < 19) u).trans (Nat.pow_le_pow_left xl f)
    exact (by decide : ¬38475*19^10*19^3 < 10^21)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul mn bad)).trans_lt sx)
  rw [Bool.and_eq_true,decide_eq_true_eq] at more
  have u := upper_four hx hp hq hr xp pq qr (Nat.succ_pos _) more.1 (f:=f) (i:=i) (j:=j) (k:=k)
    (by rw [eq]; omega)
  have h := use_prime more.2 hx sl (q_mem hx (by omega) (lt_min u ux)) hf uf sx (by omega)
  exact step_false h (Nat.mul_le_mul mn (xl.trans (Nat.le_self_pow hf.ne' x)))
    hp hq hr (xl.trans xp.le) xp xd pq qr hi hj hk ht hn pd qd eq

private lemma lift_bounds {a b x p q r i j k t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (al : 7695*19 ≤ a) (xl : 19 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ht : 0 < t)
    (cert : a*19^2 < 10^11 → roomFirst x a b = true)
    (da : b < 2*a) (dp : b*sigma 1 (p^i) < 2*(a*p^i))
    (dq : b*sigma 1 (p^i)*sigma 1 (q^j) < 2*(a*p^i*q^j))
    (eq : b*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) = 2*(a*p^i*q^j*r^k)+t)
    (sz : a*p^i*q^j*r^k < 10^21) :
    405*q ≤ a*p^i*107 ∧ 405*r ≤ a*p^i*q^j*107 := by
  have pl := xl.trans xp.le
  have p1 := pl.trans (Nat.le_self_pow hi.ne' p)
  have q1 := (pl.trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have a₁ := Nat.mul_le_mul al p1
  have aux (h : a*p^i*19 < 10^11) : roomPair p (a*p^i) (b*sigma 1 (p^i)) = true := by
    have q := cert (by rw [pow_two,← mul_assoc]; exact (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ p1)).trans_lt h)
    exact room_step q hp hq hr xp pl pq qr hi (j:=j) (k:=k) al h da dp (by rw [eq]; omega)
  constructor
  · by_cases big : 30000000 ≤ a*p^i
    · have cap : q < 6000000 := by
        by_contra! bad
        exact (by decide : ¬30000000*6000000*6000000 < 10^21)
          ((Nat.mul_le_mul (Nat.mul_le_mul big (bad.trans (Nat.le_self_pow hj.ne' q)))
            ((bad.trans qr.le).trans (Nat.le_self_pow hk.ne' r))).trans_lt sz)
      omega
    have h := aux (by omega)
    rw [roomPair,Bool.or_eq_true,decide_eq_true_eq] at h
    have u := h.resolve_left dp.not_ge
    rw [Bool.and_eq_true,decide_eq_true_eq] at u
    exact pair_move hq hr qr (by omega) (u.1.resolve_left big) (j:=j) (k:=k) (by rw [eq]; omega)
  by_cases large : 10^11 ≤ a*p^i*q^j
  · have ru : r < 10^10 := by
      by_contra! bad
      exact (by decide : ¬(10:ℕ)^11*10^10 < 10^21)
        ((Nat.mul_le_mul large (bad.trans (Nat.le_self_pow hk.ne' r))).trans_lt sz)
    omega
  have h := aux ((Nat.mul_le_mul_left _ q1).trans_lt (lt_of_not_ge large))
  exact small_gap hr eq ht (last_gap h hq pl pq hj dp dq a₁ (lt_of_not_ge large))

private lemma odd_factor {p : ℕ} (hp : p.Prime) (pl : 19 ≤ p) (e : ℕ) :
    ¬11 ∣ p^e := by
  intro h
  have pr : Nat.Prime 11 := by decide
  have := (Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow h)
  omega

private lemma only_gap {m t b u : ℕ} (g : Reach b m) (hw : m.Weird) (ht : 0 < t)
    (hu : 3*t ≤ m) (hm : 3 ∣ m) (el : ¬11 ∣ m) (he : sigma 1 m = 2*m+t)
    (form : sigma 1 m = 121*sigma 1 (5^b)*u) :
    2 ≤ b ∧ sigma 1 (5^b)%3 ≠ 0 ∧ (t = 2 ∨ t = 7) := by
  have no : ¬ Represents m t := by
    rintro ⟨w,dw,st⟩
    apply represented_excess hw he _ st
    intro d h
    have ul : d ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun a => a) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨dw d h,lt_of_le_of_lt ul (by omega)⟩
  have three (d : 3 ∣ sigma 1 (5^b)) : 3 ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hm 2)).mpr
    rw [← he,form]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
  rcases g with ⟨eb,hi,cover,hhi⟩|⟨eb,h₀,hi,cover,hhi⟩
  · obtain ⟨v,ev⟩ := three (by rw [eb,pow_one,sigma_prime (by decide)]; decide)
    exact (no (ev.symm ▸ cover v (by omega))).elim
  have h : t = 2 ∨ t = 7 := by
    by_contra! bad
    have en : ¬11 ∣ t := by
      intro dt
      have dn : 11 ∣ 2*m+t := by
        rw [← he,form]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 11 ∣ 121) _) _
      have pr : Nat.Prime 11 := by decide
      exact el ((pr.dvd_mul.mp ((Nat.dvd_add_iff_left dt).mpr dn)).resolve_left (by decide))
    by_cases big : 23 ≤ t
    · exact no (cover t big (by omega))
    exact no (small h₀ (by omega) (by omega))
  exact ⟨eb,fun u => by have := three (Nat.dvd_iff_mod_eq_zero.mpr u); omega,h⟩

private lemma factor_bound {s x p q r b c f i j k : ℕ}
    (sp : s.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (sl : 19 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r) :
    ¬ 11 ∣ core s b c*x^f*p^i*q^j*r^k := by
  have h₀ : ¬ 11 ∣ 5^b := fun h => (by decide : ¬ 11 ∣ 5) ((by decide : Nat.Prime 11).dvd_of_dvd_pow h)
  have pr : Nat.Prime 11 := by decide
  rw [core,pr.dvd_mul,pr.dvd_mul,pr.dvd_mul,pr.dvd_mul,pr.dvd_mul,pr.dvd_mul]
  simp only [odd_factor sp sl c,odd_factor hx (by omega) f,odd_factor hp (by omega) i,
    odd_factor hq (by omega) j,odd_factor hr (by omega) k,h₀,or_false]
  decide

private lemma bound_p {s x p q r b c f i j k : ℕ} (sl : 19 ≤ s) (hx : x.Prime)
    (sx : s < x) (pq : p < q) (qr : q < r) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (h : b = 1 → p < 275)
    (sz : core s b c*x^f*p^i*q^j*r^k < 10^21) : 405*p ≤ core s b c*x^f*107 := by
  rcases hb.eq_or_lt with eb|bb
  · have bound := h eb.symm
    have ml : 7695*19 ≤ core s b c*x^f := Nat.mul_le_mul (lower sl hb hc)
      ((sl.trans sx.le).trans (Nat.le_self_pow hf.ne' x))
    omega
  have xl : 23 ≤ x := by
    by_contra! bad
    have h : 20 ≤ x := by omega
    interval_cases x <;> norm_num at hx
  have ml : 38475*23 ≤ core s b c*x^f := Nat.mul_le_mul (lower sl (show 2 ≤ b from bb) hc)
    (xl.trans (Nat.le_self_pow hf.ne' x))
  have pu : p < 110000 := by
    by_contra! bad
    exact (by decide : ¬ 38475*23*110000*110000*110000 < 10^21)
      ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ml (bad.trans (Nat.le_self_pow hi.ne' p)))
        ((bad.trans pq.le).trans (Nat.le_self_pow hj.ne' q)))
        ((bad.trans (pq.trans qr).le).trans (Nat.le_self_pow hk.ne' r))).trans_lt sz)
  omega

private lemma exclude {s b c x p q r f i j k : ℕ}
    (sp : s.Prime) (sl : 19 ≤ s) (ne : s ≠ 23) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 19 ≤ x) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core s b c*x^f*p^i*q^j*r^k < 10^21)
    (hwrd : (core s b c*x^f*p^i*q^j*r^k).Weird)
    (hdef : ∀ u ∈ (core s b c*x^f*p^i*q^j*r^k).properDivisors, u.Deficient) : False := by
  have cx := cp hx sl (by omega) b c
  have cp' := (cp hp sl (by omega) b c).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((cp hq sl (by omega) b c).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((cp hr sl (by omega) b c).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core s b c*x^f*p^i*q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hsum⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have cl : 7695 ≤ core s b c := lower sl hb hc
  have x1 := xl.trans (Nat.le_self_pow hf.ne' x)
  have p1 := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have q1 := (xl.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)
  have r1 := (xl.trans (xp.trans (pq.trans qr)).le).trans (Nat.le_self_pow hk.ne' r)
  have a1 := Nat.mul_le_mul cl x1
  have a2 := Nat.mul_le_mul a1 p1
  have a3 : 7695*19*19*19 ≤ m := Nat.mul_le_mul a2 q1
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
    have bound := Nat.mul_le_mul md.le (upper_one hr 18 (by omega) k)
    change sigma 1 m * (18*sigma 1 (r^k)) ≤ 2*m*(19*r^k) at bound
    linarith only [eq,bound,Nat.zero_le (m*r^k)]
  unfold m at eq md
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j)] at eq md
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp'.symm.pow_right i)] at eq md pd
  rw [isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq md pd xd
  obtain ⟨su,xu,pu⟩ := limits (b:=b) (c:=c) (f:=f) (i:=i) (j:=j) (k:=k)
    sp hx hp hq hr sl sx xp pq qr (by rw [eq]; omega)
  obtain ⟨short,wide⟩ := cases_done sp sl ne su
  have ca := initial_room sp sl short hb hc hx sx xl xu hf
  obtain ⟨qu,ru⟩ := lift_bounds hp hq hr a1 xl xp pq qr hi hj hk ht ca xd pd md eq hn
  have base : 405 ≤ 81*5^b := Nat.mul_le_mul_left 81 (Nat.le_self_pow (by omega : b ≠ 0) 5)
  have gs : Reach b (core s b c) := (start_reach hb).mul sp
    ((above sp 3 (by decide) (by omega) 4).mul_right (above sp 5 (by decide) (by omega) b))
    base (by linarith only [su,base]) c
  have gx := gs.mul hx cx (by linarith only [cl]) (by linarith only [xu,cl]) f
  have bp := bound_p sl hx sx pq qr hb hc hf hi hj hk pu hn
  have gp := gx.mul hp cp' (by linarith only [a1]) bp i
  have gq : Reach b m := gp.mul hq cq (by linarith only [a2]) qu j
  have gr : Reach b (m*r^k) := gq.mul hr cr (by linarith only [a3]) ru k
  have d3 : 3 ∣ m*r^k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 81) _) _) _) _) _) _
  have d11 : ¬ 11 ∣ m*r^k := factor_bound sp hx hp hq hr sl sx xp pq qr
  have form : sigma 1 (m*r^k) = 121*sigma 1 (5^b)*(sigma 1 (s^c)*sigma 1 (x^f)*sigma 1 (p^i)*
      sigma 1 (q^j)*sigma 1 (r^k)) := by
    rw [hsum]
    unfold m
    rw [← eq,core_sigma sp sl]
    simp only [mul_assoc]
  obtain ⟨bb,nd,gap⟩ := only_gap gr hwrd ht hu d3 d11 hsum form
  have sz : core s b c*19^4 < 10^21 := by
    rw [show (19:ℕ)^4=19*19*19*19 by decide,← mul_assoc,← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ x1) p1) q1) r1).trans_lt hn
  have start := initial sp sl wide nd bb hc sz
  exact arithmetic start (lower sl bb hc) hx hp hq hr xl sx xu xp pq qr hf hi hj hk gap hn xd pd md eq

end FourthCases

open FourthCases

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1.H2 := by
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
    obtain rfl : 19 = w := hc.2.1
    have hs : Nat.Prime 19 := by decide
    obtain rfl : 4 = u := ha.2.2.2 rfl
    intro n hn hw hdef
    have hn' : n = core 19 b c * x^f * p^i * q^j * r^k := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    rw [hn'] at hn hw hdef
    exact exclude hs (by decide) (by decide) hb.2.2.1 hc.2.2.1 hf hi hj hk hx hp hq hr
      (by omega) (by omega) (by omega) (by omega) (by omega) hn hw hdef
  · intro xs ys h _
    obtain ⟨slot,hy,hl⟩ := h
    rcases ys with _ | ⟨⟨s,c⟩,ys⟩
    · simp at hl
    rcases ys with _ | ⟨⟨x,f⟩,ys⟩
    · simp at hl
    have hlen : ys.length = 3 := by simpa using hl
    obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨sl,sl',hs,os,hc,sx,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
    obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
    obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
    obtain rfl := List.forall₂_nil_left_iff.mp s₂
    obtain rfl : 3 = a := ha.2.1
    obtain rfl : 5 = v := hb.2.1
    obtain rfl : 4 = u := ha.2.2.2 rfl
    intro n hn hw hdef
    have hn' : n = core s b c * x^f * p^i * q^j * r^k := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    rw [hn'] at hn hw hdef
    have ll : 29 ≤ s := by
      by_contra! h
      interval_cases s <;> norm_num at hs
    exact exclude hs (by omega) (by omega) hb.2.2.1 hc hf hi hj hk hx hp hq hr
      (by omega) (by omega) (by omega) (by omega) (by omega) hn hw hdef
