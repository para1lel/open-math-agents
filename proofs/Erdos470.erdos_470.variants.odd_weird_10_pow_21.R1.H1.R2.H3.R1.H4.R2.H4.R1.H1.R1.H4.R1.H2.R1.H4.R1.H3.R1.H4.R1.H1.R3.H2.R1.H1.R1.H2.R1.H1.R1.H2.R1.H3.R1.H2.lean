import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Credit: @para1lel

/-
The divisor sums of 202275 cover an interval starting at 23, and
only 2, 7, 11, 22 are missing below it. At these gaps, 3 and 31
cannot divide σ(n). The resulting minimal prefix times the three
smallest free primes is a deficient proper divisor. AM-GM forces
the product of all four free primes to be at least 327^4. This
leaves just the minimal exponents and a contradiction modulo 3 or 11.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 104) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [1,25],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25],
    [1,9,25], [5,31], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25], [1,3,5,9,25],
    [1,3,15,25], [5,15,25], [1,5,15,25], [1,3,5,9,29], [3,5,15,25], [1,3,5,15,25], [1,9,15,25],
    [5,15,31], [3,9,15,25], [1,3,9,15,25], [5,9,15,25], [1,5,9,15,25], [3,9,15,29], [3,5,9,15,25],
    [1,3,5,9,15,25], [1,5,9,15,29], [1,5,25,29], [3,5,9,15,29], [1,3,5,9,15,29], [1,3,5,25,29],
    [1,9,25,29], [1,3,5,25,31], [3,9,25,29], [1,3,9,25,29], [5,9,25,29], [1,5,9,25,29], [1,15,25,29],
    [3,5,9,25,29], [1,3,5,9,25,29], [1,3,15,25,29], [5,15,25,29], [1,5,15,25,29], [5,15,25,31],
    [3,5,15,25,29], [1,3,5,15,25,29], [1,9,15,25,29], [1,3,5,15,25,31], [3,9,15,25,29],
    [1,3,9,15,25,29], [5,9,15,25,29], [1,5,9,15,25,29], [5,9,15,25,31], [3,5,9,15,25,29],
    [1,3,5,9,15,25,29], [3,5,9,15,25,31], [1,3,5,9,15,25,31], [1,5,9,15,29,31], [1,5,25,29,31],
    [3,5,9,15,29,31], [1,3,5,9,15,29,31], [1,3,5,25,29,31], [1,9,25,29,31], [5,15,31,45],
    [3,9,25,29,31], [1,3,9,25,29,31], [5,9,25,29,31], [1,5,9,25,29,31], [1,15,25,29,31],
    [3,5,9,25,29,31], [1,3,5,9,25,29,31]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 202275 ∧ d ≤ 45) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 104, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 202275 ∧ d ≤ 45) ∧ (seed i).sum = i.val := by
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

private lemma base_cover : Covers 202275 67425 := by
  have h : Limited 202275 45 103 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 75 (by decide)
  have h := extend h 87 (by decide)
  have h := extend h 93 (by decide)
  have h := extend h 145 (by decide)
  have h := extend h 155 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 261 (by decide)
  have h := extend h 279 (by decide)
  have h := extend h 435 (by decide)
  have h := extend h 465 (by decide)
  have h := extend h 725 (by decide)
  have h := extend h 775 (by decide)
  have h := extend h 899 (by decide)
  have h := extend h 1305 (by decide)
  have h := extend h 1395 (by decide)
  have h := extend h 2175 (by decide)
  have h := extend h 2325 (by decide)
  have h := extend h 2697 (by decide)
  have h := extend h 4495 (by decide)
  have h := extend h 6525 (by decide)
  have h := extend h 6975 (by decide)
  have h := extend h 8091 (by decide)
  have h := extend h 13485 (by decide)
  have h := extend h 22475 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 202275 ∣ m) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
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
  ∀ t : ℕ, ∃ d, d ≤ 65 ∧ d % p = t % p ∧ Represents m d

private lemma digits5 : Digits 5 9 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [3,9], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 9) ∧
      (f i).sum ≤ 65 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits29 : Digits 29 225 := by
  let f : Fin 29 → List ℕ := fun i =>
    [[], [1], [1,5,25], [3], [1,3], [5], [1,5], [5,15,45], [3,5], [1,3,5], [1,9], [1,5,9,25], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [1,5,45],
    [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15]][i.val]!
  have h : ∀ i : Fin 29, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 65 ∧ (f i).sum % 29 = i.val := by decide +kernel
  intro t
  let i : Fin 29 := ⟨t % 29, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits31 : Digits 31 225 := by
  let f : Fin 31 → List ℕ := fun i =>
    [[], [1], [1,3,5,9,15], [3], [1,3], [5], [1,5], [1,3,9,25], [3,5], [1,3,5], [1,9], [3,5,9,25], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [1,3,9,15,25],
    [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15]][i.val]!
  have h : ∀ i : Fin 31, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 65 ∧ (f i).sum % 31 = i.val := by decide +kernel
  intro t
  let i : Fin 31 := ⟨t % 31, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 23*p + 65 ≤ hi) (e : ℕ) :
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

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 202275 ∣ m)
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

private def Good (m : ℕ) := 202275 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 23) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c d : ℕ) := 9*5^b*29^c*31^d

private lemma cp31 (b c : ℕ) : Nat.Coprime 31 (9*5^b*29^c) :=
  (((by decide : Nat.Coprime 31 9).mul_right
    ((by decide : Nat.Coprime 31 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 31 29).pow_right c))

private lemma prefix_good {b c d : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Good (core b c d) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 29) digits29
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 23*29+65 ≤ 67425) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have h₃ := scale_initial h₂ (by decide : 0 < 31) digits31
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (le_trans (by decide : 23*31+65 ≤ 67425)
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity)))) (d-1)
  have hm : 202275 * 5^(b-2) * 29^(c-1) * 31^(d-1) = core b c d := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₂₉ : 29^c = 29^1*29^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    have h₃₁ : 31^d = 31^1*31^(d-1) := by rw [← pow_add, Nat.add_sub_of_le hd]
    rw [core,h₅,h₂₉,h₃₁]; ring
  rw [hm] at h₃
  have div : 202275 ∣ core b c d := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  exact ⟨div,_,h₃,by rw [← hm]; ring⟩

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 31 < p) (b c d : ℕ) :
    p.Coprime (core b c d) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (b c d : ℕ) : sigma 1 (core b c d) =
    13*sigma 1 (5^b)*sigma 1 (29^c)*sigma 1 (31^d) := by
  have cp : (9*5^b).Coprime (29^c) := ((by decide : Nat.Coprime 9 29).mul_left
    ((by decide : Nat.Coprime 5 29).pow_left b)).pow_right c
  have sq : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime ((cp31 b c).symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime cp,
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

private lemma cubic_am (a b c : ℕ) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  zify
  have ha := mul_nonneg (sq_nonneg ((a:ℤ)-b)) (show (0:ℤ) ≤ c by positivity)
  have hb := mul_nonneg (sq_nonneg ((a:ℤ)+b-2*c))
    (show (0:ℤ) ≤ 4*(a+b)+c by positivity)
  linarith only [ha,hb]

private lemma triple_lower {L p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : L*(p*q+p*r+q*r) ≤ p*q*r) : 27*L^3 ≤ p*q*r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (p*q*r)^2 by positivity)
  linarith only [Nat.pow_le_pow_left h 3, Nat.mul_le_mul_left (L^3) (cubic_am (p*q) (p*r) (q*r))]

private def stem (b d e : ℕ) := core b 2 d * 37^e

private lemma lower {b d e u v w : ℕ} (hb : u ≤ b) (hd : v ≤ d) (he : w ≤ e) :
    stem u v w ≤ stem b d e :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 5) hb))) (Nat.pow_le_pow_right (by decide) hd))
      (Nat.pow_le_pow_right (by decide) he)

private lemma coprime_stem {p : ℕ} (hp : p.Prime) (hl : 37 < p) (b d e : ℕ) :
    p.Coprime (stem b d e) :=
  (prefix_coprime hp (by omega) b 2 d).mul_right
    (((Nat.coprime_primes hp (by decide : Nat.Prime 37)).mpr hl.ne').pow_right e)

private lemma sigma_stem (b d e : ℕ) : sigma 1 (stem b d e) =
    13*sigma 1 (5^b)*sigma 1 (29^2)*sigma 1 (31^d)*sigma 1 (37^e) := by
  rw [stem,isMultiplicative_sigma.map_mul_of_coprime
    ((prefix_coprime (by decide : Nat.Prime 37) (by decide) b 2 d).symm.pow_right e),sigma_core]

private lemma sigma_min : sigma 1 (stem 4 1 1) = 10753407808 := by
  rw [sigma_stem,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 29),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 37)]
  decide

private lemma minimum {b d e : ℕ} (hb : 2 ≤ b)
    (h : ¬3 ∣ sigma 1 (stem b d e)) (h₃₁ : ¬31 ∣ sigma 1 (stem b d e)) :
    b = 4 ∨ 6 ≤ b := by
  rw [sigma_stem] at h h₃₁
  have b₂ : b ≠ 2 := by
    intro h'
    have hp : 31 ∣ sigma 1 (5^b) := by
      rw [h',sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      decide
    exact h₃₁ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _) _) _)
  have hs : ¬3 ∣ sigma 1 (5^b) := fun hp => h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _) _) _)
  have b₃ : b ≠ 3 := by
    intro h'
    apply hs
    rw [h',sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have b₅ : b ≠ 5 := by
    intro h'
    apply hs
    rw [h',sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  omega

private lemma mean_bound {x p q r : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (xl : 39 ≤ x)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : sigma 1 (stem 4 1 1*x*p*q) < 2*(stem 4 1 1*x*p*q)) : 327^4 ≤ x*p*q*r := by
  have cx := coprime_stem hx (by omega) 4 1 1
  have cp := (coprime_stem hp (by omega) 4 1 1).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((coprime_stem hq (by omega) 4 1 1).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_min] at hd
  change 10753407808*(x+1)*(p+1)*(q+1) < 2*(5426026875*x*p*q) at hd
  have h : 109*(x*p+x*q+p*q) ≤ x*p*q := by
    linarith only [hd,Nat.zero_le (x*p*q),Nat.zero_le x,Nat.zero_le p,Nat.zero_le q]
  have ht : 327^3 ≤ x*p*q := triple_lower hx.pos hp.pos hq.pos h
  have hr : 327 ≤ r := by
    by_contra! ge
    have hl : x*p*q ≤ 326*326*326 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (by decide : ¬327^3 ≤ 326*326*326) (ht.trans hl)
  exact Nat.mul_le_mul ht hr

private lemma force {x p q r b d e f i j k : ℕ}
    (hb : b = 4 ∨ 6 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (xl : 39 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hl : 327^4 ≤ x*p*q*r) (hn : stem b d e*x^f*p^i*q^j*r^k < 10^21) :
    b = 4 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by
  have small : stem b d e * 327^4 * 39^(f-1+(i-1)+(j-1)+(k-1)) < 10^21 := by
    apply lt_of_le_of_lt _ hn
    simp only [pow_add]
    have eq : stem b d e*x^f*p^i*q^j*r^k =
        stem b d e*(x*p*q*r)*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)) := by
      rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
        show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
        show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
        show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      ring
    rw [eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left xl _) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
  have bl : 4 ≤ b := by omega
  have base : stem b d e * 327^4 < 10^21 := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) small
  have hb' : b=4 := by
    rcases hb with h|h
    · exact h
    exfalso
    exact (by decide : ¬stem 6 1 1 * 327^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower h hd he)) base)
  have hd' : d=1 := by
    by_contra! ge
    exact (by decide : ¬stem 4 2 1 * 327^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower bl (by omega) he)) base)
  have he' : e=1 := by
    by_contra! ge
    exact (by decide : ¬stem 4 1 2 * 327^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower bl hd (by omega))) base)
  have hz : f-1+(i-1)+(j-1)+(k-1) = 0 := by
    by_contra! ge
    exact (by decide : ¬stem 4 1 1 * 327^4 * 39 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (lower bl hd he))
        (Nat.le_self_pow ge 39)) small)
  omega

private lemma prime_residue {a : ℕ} (ha : a.Prime) (al : 39 ≤ a) (hh : ¬3 ∣ a+1) :
    (a+1)%3=2 := by
  have ne : ¬3 ∣ a := fun h => (by omega : 3 ≠ a)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp h)
  omega

private lemma small_gap {n s t : ℕ} (h : s=2*n+t)
    (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22) (dn : 3 ∣ n) (ds : 2 ∣ s)
    (sm : s%3=1) : t=22 := by omega

private lemma not_three {n s t : ℕ} (h : s=2*n+t) (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22)
    (dn : 3 ∣ n) : ¬3 ∣ s := by omega

private lemma mod_prod {a b c d : ℕ} (ha : a%3=2) (hb : b%3=2) (hc : c%3=2) (hd : d%3=2) :
    (10753407808*a*b*c*d)%3=1 := by
  rw [Nat.mul_mod _ d, Nat.mul_mod _ c, Nat.mul_mod _ b, Nat.mul_mod _ a, ha,hb,hc,hd]

private lemma no_factor {a : ℕ} (ha : a.Prime) (hl : 39 ≤ a) : ¬11 ∣ a := by
  intro h
  exact (by omega : 11 ≠ a) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) ha).mp h)

private lemma forbidden {x p q r t : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 39 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (eq : 10753407808*(x+1)*(p+1)*(q+1)*(r+1) = 2*(5426026875*x*p*q*r)+t) : False := by
  have h₃ : 3 ∣ 5426026875*x*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 5426026875) _) _) _) _
  have even : 2 ∣ 10753407808*(x+1)*(p+1)*(q+1)*(r+1) := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 2 ∣ 10753407808) _) _) _) _
  have bad : ¬3 ∣ 10753407808*(x+1)*(p+1)*(q+1)*(r+1) := not_three eq ht h₃
  have mx := prime_residue hx xl (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mp := prime_residue hp (by omega) (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mq := prime_residue hq (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have mr := prime_residue hr (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  have sm : (10753407808*(x+1)*(p+1)*(q+1)*(r+1))%3 = 1 :=
    mod_prod mx mp mq mr
  have h₁₁ : 11 ∣ 10753407808*(x+1)*(p+1)*(q+1)*(r+1) := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 11 ∣ 10753407808) _) _) _) _
  have tt := small_gap eq ht h₃ even sm
  have dv : 11 ∣ 2*(5426026875*x*p*q*r) := by
    rw [eq,tt] at h₁₁
    exact (Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h₁₁
  have prime : Nat.Prime 11 := by decide
  have d₁ := (prime.dvd_mul.mp dv).resolve_left (by decide)
  have d₂ := (prime.dvd_mul.mp d₁).resolve_right (no_factor hr (by omega))
  have d₃ := (prime.dvd_mul.mp d₂).resolve_right (no_factor hq (by omega))
  have d₄ := (prime.dvd_mul.mp d₃).resolve_right (no_factor hp (by omega))
  exact (by decide : ¬11 ∣ 5426026875) ((prime.dvd_mul.mp d₄).resolve_right (no_factor hx xl))

private lemma exclude {b d e x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 39 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : stem b d e * x^f * p^i * q^j * r^k < 10^21)
    (hw : (stem b d e * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (stem b d e * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cx := coprime_stem hx (by omega) b d e
  have cp := (coprime_stem hp (by omega) b d e).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((coprime_stem hq (by omega) b d e).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((coprime_stem hr (by omega) b d e).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := stem b d e * x^f * p^i * q^j
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have lm : 217041075 ≤ stem b d e := lower hb hd he
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬217041075*39*39*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 1000000000 := by
    by_contra! ge
    exact (by decide : ¬217041075*39*39*39*1000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have g := (prefix_good hb (by decide : 1 ≤ 2) hd).mul (by decide : Nat.Prime 37)
    (prefix_coprime (by decide : Nat.Prime 37) (by decide) b 2 d)
    (le_trans (by decide : 3*(2*37+23) ≤ 5865975) (Nat.mul_le_mul
      (Nat.mul_le_mul_right (29^2) (Nat.mul_le_mul_left 9
        (Nat.pow_le_pow_right (by decide : 0 < 5) hb)))
          (Nat.pow_le_pow_right (by decide : 0 < 31) hd))) e
  change Good (stem b d e) at g
  have gx := g.mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr : Good (m*r^k) := gq.mul hr cr (by omega) k
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hw.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) mq
  have ms := deficient_bound hdef (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 38 (by omega) k)
    change sigma 1 m * (38 * sigma 1 (r^k)) ≤ 2 * m * (39 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m*r^k) t := by
      by_cases hl : 23 ≤ t
      · obtain ⟨_,hi',cover,hhi⟩ := gr
        exact cover t hl (by omega)
      exact small gr.1 (by omega) exc
    obtain ⟨s,ds,st⟩ := hrep
    apply represented_excess hw hs _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨ds u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have nd {v : ℕ} (ha : v ∣ stem b d e) (ht : ¬v ∣ t) : ¬v ∣ sigma 1 (stem b d e) := by
    intro hv
    have ha' : v ∣ 2*(stem b d e*x^f*p^i*q^j*r^k) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _) _) _) _
    apply ht
    apply (Nat.dvd_add_iff_right ha').mpr
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _) _) _
  have ds : 3 ∣ stem b d e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _
  have dv : 31 ∣ stem b d e := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self 31 (by omega : d ≠ 0)) _) _
  have bb := minimum hb (nd ds (by omega)) (nd dv (by omega))
  have sd : stem 4 1 1 ∣ stem b d e := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 (by omega)))
      (dvd_refl (29^2))) (pow_dvd_pow 31 hd)) (pow_dvd_pow 37 he)
  have sm : stem 4 1 1*x*p*q ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul sd (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have dl := deficient_bound hdef (dvd_mul_of_dvd_left sm (r^k))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' sm)
      (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))))
  have bound := mean_bound hx hp hq xl xp pq qr dl
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := force bb hd he xl xp pq qr hf hi hj hk bound hn
  rw [pow_one,pow_one,pow_one,pow_one,sigma_min,sigma_prime hx,sigma_prime hp,
    sigma_prime hq,sigma_prime hr] at eq
  exact forbidden hx hp hq hr xl xp pq qr gaps eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro xs ys h _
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
  obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain ⟨⟨z,e⟩,xs,he,s₅,rfl⟩ := List.forall₂_cons_left_iff.mp s₄
  obtain rfl := List.forall₂_nil_left_iff.mp s₅
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 29 = w := hc.2.1
  obtain rfl : 31 = y := hd.2.1
  obtain rfl : 37 = z := he.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  obtain rfl : 2 = c := hc.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = stem b d e * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hd.2.2.1 he.2.2.1 hf hi hj hk hx hp hq hr xl
    (by omega) (by omega) (by omega) hn hw hdef
