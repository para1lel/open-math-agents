import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1

-- Credit: @para1lel

/-
For the three families, lift the seed interval of divisor sums for 2475,
reserving digits prime to each new radix. When the last prime is too
large, deficiency before adjoining it bounds the excess. For an excess
in the three gaps, use congruences and weighted arithmetic-geometric
mean inequalities to bound exponent patterns, then certify the remaining
products by congruence and discriminant tests.
-/

namespace ThreeFamilies

open Finset ArithmeticFunction

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 80) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [9], [1,9], [11], [1,11], [1,3,9], [3,11], [15],
    [1,15], [1,5,11], [3,15], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [9,15], [25], [1,25],
    [1,11,15], [3,25], [1,3,25], [5,25], [1,5,25], [1,5,11,15], [33], [1,33], [1,9,25], [3,33],
    [1,3,33], [5,33], [1,5,33], [15,25], [3,5,33], [9,33], [1,9,33], [11,33], [1,11,33], [1,3,9,33],
    [3,11,33], [15,33], [1,15,33], [1,5,11,33], [3,15,33], [1,3,15,33], [5,15,33], [1,5,15,33],
    [1,3,11,15,25], [3,5,15,33], [9,15,33], [25,33], [1,25,33], [1,11,15,33], [3,25,33], [1,3,25,33],
    [5,25,33], [1,5,25,33], [1,5,11,15,33], [3,5,25,33], [9,25,33], [1,9,25,33], [11,25,33],
    [1,11,25,33], [1,3,9,25,33], [3,11,25,33], [15,25,33], [1,15,25,33], [1,5,11,25,33], [3,15,25,33],
    [1,3,15,25,33], [5,15,25,33], [1,5,15,25,33]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 79) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 2475 ∧ d ≤ 33) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 80, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 2475 ∧ d ≤ 33) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 80 := ⟨t, by omega⟩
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

private lemma base_cover : Covers 2475 2200 := by
  have h : Limited 2475 33 79 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 45 (by decide)
  have h := extend h 55 (by decide)
  have h := extend h 75 (by decide)
  have h := extend h 99 (by decide)
  have h := extend h 165 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 275 (by decide)
  have h := extend h 495 (by decide)
  have h := extend h 825 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 2475 ∣ m) (ht : t ≤ 79) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22) :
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
  ∀ t : ℕ, ∃ d, d ≤ 20 ∧ d % p = t % p ∧ Represents m d

private lemma digits_five : Digits 5 99 := by
  let f : Fin 5 → List ℕ := fun i => [[],[1],[1,11],[3],[1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 99) ∧
      (f i).sum ≤ 20 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits_eleven : Digits 11 225 := by
  let f : Fin 11 → List ℕ := fun i =>
    [[],[1],[1,3,9],[3],[1,3],[5],[1,5],[3,15],[3,5],[9],[1,9]][i.val]!
  have h : ∀ i : Fin 11, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 20 ∧ (f i).sum % 11 = i.val := by decide +kernel
  intro t
  let i : Fin 11 := ⟨t % 11, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 23*p + 20 ≤ hi) (e : ℕ) :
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

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 2475 ∣ m)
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
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 22) :
        Represents (m*p^e) w := by
      by_cases low : 23 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 22
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := ∃ hi, Covers m hi ∧ 9 * hi = 8 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hm : 2475 ∣ m) (hp : 0 < p)
    (hpm : ¬ p ∣ m) (hl : 9*(2*p + 23) ≤ 8*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hi,h,he⟩ := h
  refine ⟨hi*p^e, scale h hm hp hpm (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (x b c e : ℕ) := 9 * 5^b * 11^c * x^e

private lemma prefix_dvd {x a b c d e f : ℕ} (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    core x a c e ∣ core x b d f :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ ab))
    (Nat.pow_dvd_pow _ cd)) (Nat.pow_dvd_pow _ ef)

private lemma prefix_good {x b c e : ℕ} (hx : x.Prime) (xl : 97 ≤ x) (xu : x ≤ 700) (hb : 2 ≤ b) (hc : 1 ≤ c) : Good (core x b c e) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits_five (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 11) digits_eleven
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 23*11+20 ≤ 2200) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 2475 * 5^(b-2) * 11^(c-1) = 9 * 5^b * 11^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₁₁ : 11^c = 11^1*11^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₁₁]; ring
  rw [hm] at h₂
  have good : Good (9 * 5^b * 11^c) := ⟨_,h₂,by rw [← hm]; ring⟩
  have hd : 2475 ∣ 9*5^b*11^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hl := Nat.le_of_dvd (by positivity) hd
  apply good.mul hd hx.pos _ (by omega) e
  simp only [hx.dvd_mul]
  rintro ((h|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private lemma sigma_mul {a b x y : ℕ} (h : a.Coprime b) (ha : sigma 1 a = x)
    (hb : sigma 1 b = y) : sigma 1 (a * b) = x * y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h, ha, hb]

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

private lemma prefix_coprime {p x : ℕ} (xl : 97 ≤ x) (hp : p.Prime) (hl : x < p) (b c e : ℕ) :
    p.Coprime (core x b c e) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h | h) | h) | h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_prefix {x : ℕ} (hx : x.Prime) (xl : 97 ≤ x) (b c e : ℕ) : sigma 1 (core x b c e) =
    13 * sigma 1 (5^b) * sigma 1 (11^c) * sigma 1 (x^e) := by
  have hs : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  have hb := sigma_mul ((by decide : Nat.Coprime 9 5).pow_right b) hs rfl
  have hc := sigma_mul (((by decide : Nat.Coprime 9 11).mul_left
    ((by decide : Nat.Coprime 5 11).pow_left b)).pow_right c) hb rfl
  apply sigma_mul _ hc rfl
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hx.coprime_iff_not_dvd.mpr
  simp only [hx.dvd_mul]
  rintro ((h|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)

private lemma sig5_2 : sigma 1 (5^2) = 31 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig5_3 : sigma 1 (5^3) = 156 :=
  (sigma_one_apply_prime_pow (i := 3) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig11_1 : sigma 1 (11^1) = 12 :=
  (sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_2 : sigma 1 (11^2) = 133 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig5_4 : sigma 1 (5^4) = 781 :=
  (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 5)).trans (by decide)

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma prefix_bound {x a b c d e f p q r : ℕ}
    (hx : x.Prime) (xl : 97 ≤ x) (hp : p.Prime) (pl : x < p) (hq : 1 < q) (hr : 0 < r)
    {i : ℕ} (hi : 0 < i)
    (hd : ∀ u ∈ (core x b d f * p^i * q * r).properDivisors, u.Deficient)
    (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    13 * sigma 1 (5^a) * sigma 1 (11^c) * sigma 1 (x^e) * (p+1) < 2 * core x a c e * p := by
  have hdiv := Nat.mul_dvd_mul (prefix_dvd (x := x) ab cd ef) (dvd_pow_self p hi.ne')
  have ha : 0 < core x b d f * p^i := by have := hp.pos; have := hx.pos; unfold core; positivity
  have hl : core x a c e * p < core x b d f * p^i * q * r := lt_of_le_of_lt (Nat.le_of_dvd ha hdiv)
    (lt_of_lt_of_le (lt_mul_of_one_lt_right ha hq) (Nat.le_mul_of_pos_right _ hr))
  have hs := deficient_bound hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _) hl
  rw [sigma_mul (prefix_coprime xl hp pl a c e).symm (sigma_prefix hx xl a c e) (sigma_prime hp),
    ← mul_assoc] at hs
  exact hs

private lemma lower_size {x a b c d e f p q r i j k : ℕ}
    (xl : 97 ≤ x) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (pq : p < q) (qr : q < r)
    (hn : core x b d f * p^i * q^j * r^k < 10^21) (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f)
    {w : ℕ} (hx : w ≤ p) : core x a c e * w * w * w < 10^21 := by
  have hl := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd (x := x) ab cd ef)
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl
    (hx.trans (Nat.le_self_pow hi.ne' _))) ((hx.trans pq.le).trans (Nat.le_self_pow hj.ne' _)))
      (((hx.trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' _))) hn

private lemma last {m r k t : ℕ} (hgood : Good m) (hm : 2475 ∣ m)
    (hbig : 2000000000 ≤ m) (hr : r.Prime) (hrm : r.Coprime m) (hk : 0 < k)
    (hn : m*r^k < 10^21) (hd : ∀ u ∈ (m*r^k).properDivisors, u.Deficient)
    (hm3 : m < 47800000000 → 3 ∣ sigma 1 m)
    (he : sigma 1 (m*r^k) = 2*(m*r^k)+t) (ht : 23 ≤ t)
    (hbound : 9*t ≤ 8*(m*r^k)) : Represents (m*r^k) t := by
  by_cases hl : 9*(2*r+23) ≤ 8*m
  · obtain ⟨hi,h,hh⟩ := hgood.mul hm hr.pos (hr.coprime_iff_not_dvd.mp hrm) hl k
    exact h t ht (by omega)
  have rl : 800000000 ≤ r := by omega
  have mm : m < 47800000000 := by
    by_contra! ml
    exact (by decide : ¬47800000000*21000000000 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul ml ((by omega : 21000000000 ≤ r).trans (Nat.le_self_pow hk.ne' r))) hn)
  have k1 : k = 1 := by
    by_contra h
    have h' : 2 ≤ k := by omega
    exact (by decide : ¬2000000000*800000000^2 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul hbig ((Nat.pow_le_pow_left rl 2).trans
        (Nat.pow_le_pow_right hr.pos h'))) hn)
  subst k
  rw [pow_one] at hd he ⊢
  have ms := deficient_bound hd (dvd_mul_right m r)
    (lt_mul_of_one_lt_right (by omega) hr.one_lt)
  have md : 3 ∣ m := (by decide : 3 ∣ 2475).trans hm
  have md' := hm3 mm
  have more : sigma 1 m + 3 ≤ 2*m := by omega
  rw [isMultiplicative_sigma.map_mul_of_coprime hrm.symm, sigma_prime hr] at he
  have ht' := Nat.mul_le_mul_right r more
  obtain ⟨hi,h,hh⟩ := hgood
  exact (h t ht (by linarith only [he, ht', ms, hl, hbig, hh])).lift (dvd_mul_right _ _)

private lemma first_two {x b c e p q r i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 97 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core x b c e * p^i * q^j * r^k < 10^21) (ht : 0 < t)
    (h : sigma 1 (core x b c e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (core x b c e * p^i * q^j * r^k) + t) :
    x ≤ 700 ∧ 9*(2*p+23) ≤ 8 * core x b c e := by
  have xu : x ≤ 700 := by
    by_contra! hh
    have hu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (upper_one (by decide : Nat.Prime 5) 4 le_rfl b)
        (upper_one (by decide : Nat.Prime 11) 10 le_rfl c))
      (upper_one hx 700 hh e)) (upper_one hp 700 (by omega) i))
      (upper_one hq 700 (by omega) j)) (upper_one hr 700 (by omega) k)
    rw [sigma_prefix hx xl,core] at h
    linarith only [hu,h,ht,Nat.zero_le (5^b*11^c*x^e*p^i*q^j*r^k)]
  refine ⟨xu,?_⟩
  by_cases hc' : 2 ≤ c
  · have m : 331650 ≤ core x b c e := by
      have hd := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd (x := x) hb hc' he)
      simp only [core,pow_one] at hd ⊢
      omega
    have ph : p < 144500 := by
      by_contra! ph
      exact (by decide : ¬331650*144500*144500*144500 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m ph) ph) ph)
          (lower_size xl hi hj hk pq qr hn le_rfl le_rfl le_rfl le_rfl))
    omega
  have h₁ : c = 1 := by omega
  subst c
  have ml := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd (x := x) hb le_rfl he (c := 1))
  rw [sigma_prefix hx xl, sig11_1, core] at h
  simp only [core,pow_one] at ml ⊢
  have h₅ := upper_one (by decide : Nat.Prime 5) 4 le_rfl b
  by_contra! hh
  have hu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₅
    (upper_one hx 96 xl e)) (upper_one hp 50000 (by omega) i))
    (upper_one hq 50000 (by omega) j)) (upper_one hr 50000 (by omega) k)
  linarith only [hu,h,ht,Nat.zero_le (5^b*x^e*p^i*q^j*r^k)]

private lemma cover_large {x b c e p q r i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 97 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (bound : 2 ≤ c → 107 ≤ x ∧ 129 ≤ p)
    (hn : core x b c e * p^i * q^j * r^k < 10^21)
    (hd : ∀ u ∈ (core x b c e * p^i * q^j * r^k).properDivisors, u.Deficient)
    (ht : 23 ≤ t) (hs : sigma 1 (core x b c e * p^i * q^j * r^k) =
      2*(core x b c e * p^i * q^j * r^k)+t)
    (h : sigma 1 (core x b c e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (core x b c e * p^i * q^j * r^k) + t)
    (hu : 9*t ≤ 8*(core x b c e * p^i * q^j * r^k)) :
    Represents (core x b c e * p^i * q^j * r^k) t := by
  obtain ⟨xu,sp⟩ := first_two hb hc he hi hj hk hx hp hq hr xl xp pq qr hn (by omega) h
  have h2475 : 2475 ∣ core x b c e := by
    have hd := prefix_dvd (x := x) hb hc (Nat.zero_le e)
    rw [show core x 2 1 0 = 2475 by unfold core; rw [pow_zero]; rfl] at hd
    exact hd
  have mp : 0 < core x b c e := by unfold core; positivity
  have hm : 240075 ≤ core x b c e := by
    have h₁ := Nat.le_of_dvd mp (prefix_dvd hb hc he)
    simp only [core,pow_one] at h₁ ⊢
    omega
  have pl : 98 ≤ p := by omega
  have cp := prefix_coprime xl hp (by omega) b c e
  have cq := (prefix_coprime xl hq (by omega) b c e).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := ((prefix_coprime xl hr (by omega) b c e).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have gp := (prefix_good (e := e) hx xl xu hb hc).mul h2475 hp.pos (hp.coprime_iff_not_dvd.mp cp) sp i
  have hl := Nat.mul_le_mul hm (pl.trans (Nat.le_self_pow hi.ne' p))
  have qu : q < 7200000 := by
    by_contra! qh
    exact (by decide : ¬240075*98*7200000*7200000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hl (qh.trans (Nat.le_self_pow hj.ne' q)))
        ((qh.trans qr.le).trans (Nat.le_self_pow hk.ne' r))) hn)
  have dm := dvd_mul_of_dvd_left h2475 (p^i)
  have gq := gp.mul dm hq.pos (hq.coprime_iff_not_dvd.mp cq) (by omega) j
  have ml := Nat.mul_le_mul hl ((pl.trans pq.le).trans (Nat.le_self_pow hj.ne' q))
  apply last gq (dvd_mul_of_dvd_left dm _) (by omega) hr cr hk hn hd _ hs ht hu
  intro smallm
  have c1 : c = 1 := by
    by_contra cn
    have cl : 2 ≤ c := by omega
    obtain ⟨x₁,p₁⟩ := bound cl
    have cm : 2913075 ≤ core x b c e := by
      have h₁ := Nat.le_of_dvd mp (prefix_dvd hb cl he)
      simp only [core,pow_one] at h₁ ⊢
      omega
    exact (by decide : ¬2913075*129*129 < 47800000000) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul cm (p₁.trans (Nat.le_self_pow hi.ne' _)))
        ((p₁.trans pq.le).trans (Nat.le_self_pow hj.ne' _))) smallm)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i), sigma_prefix hx xl, c1, sig11_1]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (by decide) _) _) _) _

private lemma lower_one {p i : ℕ} (hp : p.Prime) (hi : 0 < i) :
    (p+1) * p^i ≤ sigma 1 (p^i) * p := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [sigma_one_apply_prime_pow hp,sum_range_succ]
  have hl : p^i ≤ ∑ h ∈ range (i+1), p^h :=
    single_le_sum (f := fun h => p^h) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self i))
  rw [pow_succ]
  linarith only [Nat.mul_le_mul_right p hl]

private lemma inverse_bound {A B L p q r i j k t : ℕ}
    (hb : 22 ≤ B) (hs : 2*A*L ≤ (L+1)*B)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ht : t ≤ 22)
    (h : B * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (A * p^i * q^j * r^k) + t) :
    L * (p*q+p*r+q*r) ≤ p*q*r := by
  have hu : B*(p+1)*(q+1)*(r+1) ≤ 2*A*p*q*r + 22 := by
    have h₁ := Nat.mul_le_mul_left B (Nat.mul_le_mul (Nat.mul_le_mul (lower_one hp hi)
      (lower_one hq hj)) (lower_one hr hk))
    have h₂ := Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow hi.ne' p)
      (Nat.le_self_pow hj.ne' q)) (Nat.le_self_pow hk.ne' r))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^i*q^j*r^k by
      have := hp.pos; have := hq.pos; have := hr.pos; positivity)
    linarith only [h₁,h₂,congrArg (fun a => a*(p*q*r)) h]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B by omega)
  linarith only [Nat.mul_le_mul_left L hu, Nat.mul_le_mul_right (p*q*r) hs,
    Nat.mul_le_mul_left L hb, Nat.zero_le (B*L*(p+q+r))]

private lemma pair_lower {L p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : L*(p*q+p*r+q*r) ≤ p*q*r) : 4*L^2 ≤ q*r := by
  have hl : L*(q+r) ≤ q*r := by
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [h,Nat.zero_le (L*q*r)]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hr)
  have am : 4*q*r ≤ (q+r)^2 := by zify; nlinarith [sq_nonneg ((q:ℤ) - r)]
  linarith only [Nat.mul_le_mul_left (L^2) am,Nat.mul_le_mul hl hl]

/- Applying AM-GM to 1/(3p), 1/(3p), 1/(3p), 1/q, 1/r gives
3125·L⁵ ≤ 27·p³qr. The factorization below avoids real powers. -/
private lemma weighted {L p q r : ℕ} (hl : 117 ≤ L) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : L*(p*q+p*r+q*r) ≤ p*q*r) : 3125 * L^5 ≤ 27 * (p^3*q*r) := by
  have lp : L < p := by
    apply Nat.lt_of_mul_lt_mul_right (show L*(q*r) < p*(q*r) from ?_)
    linarith only [h, show 0 < L*p*q by positivity, Nat.zero_le (L*p*r)]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lp.le
  have dp : 0 < d := by omega
  have he : L*p*(q+r) ≤ d*(q*r) := by
    linarith only [h,congrArg (fun z => z*(q*r)) hd]
  have hl' : 4*L^2*p^2 ≤ d^2*(q*r) := by
    have am : 4*q*r ≤ (q+r)^2 := by zify; nlinarith [sq_nonneg ((q:ℤ) - r)]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hr)
    linarith only [Nat.mul_le_mul_left (L^2*p^2) am,Nat.mul_le_mul he he]
  have hp' : 3125*L^3*d^2 ≤ 108*p^5 := by
    rw [hd]
    zify
    have hh := mul_nonneg (sq_nonneg (3*(d:ℤ)-2*L))
      (show (0:ℤ) ≤ 27*(L:ℤ)^3 + 216*L^2*d + 76*L*d^2 + 12*d^3 by positivity)
    linarith only [hh]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*p^2 by positivity)
  linarith only [Nat.mul_le_mul_left (3125*L^3) hl', Nat.mul_le_mul_right (q*r) hp']

private lemma weighted_six {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : 123*(p*q+p*r+q*r) ≤ p*q*r) : 729*123^6 ≤ 4*(p^4*q*r) := by
  have lp : 123 < p := by
    apply Nat.lt_of_mul_lt_mul_right (show 123*(q*r) < p*(q*r) from ?_)
    linarith only [h, Nat.mul_pos hp hq, Nat.zero_le (p*r)]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lp.le
  have he : 123*p*(q+r) ≤ d*(q*r) := by
    linarith only [h,congrArg (fun z => z*(q*r)) hd]
  have hl' : 4*123^2*p^2 ≤ d^2*(q*r) := by
    have am : 4*q*r ≤ (q+r)^2 := by zify; nlinarith [sq_nonneg ((q:ℤ) - r)]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hr)
    linarith only [Nat.mul_le_mul_left (123^2*p^2) am,Nat.mul_le_mul he he]
  have hp' : 27*123^2*d ≤ 4*p^3 := by
    rw [hd]
    zify
    have hh := mul_nonneg (sq_nonneg (2*(d:ℤ)-123)) (show (0:ℤ) ≤ d+492 by positivity)
    linarith only [hh]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
  linarith only [hl', Nat.mul_le_mul_right (q*r) (Nat.mul_le_mul hp' hp')]

private lemma cubic_am (a b c : ℕ) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  zify
  have ha := mul_nonneg (sq_nonneg ((a:ℤ)-b)) (show (0:ℤ) ≤ c by positivity)
  have hb := mul_nonneg (sq_nonneg ((a:ℤ)+b-2*c))
    (show (0:ℤ) ≤ 4*(a+b)+c by positivity)
  linarith only [ha,hb]

private lemma inverse_four {A B x p q r e i j k t : ℕ}
    (hb : 22 ≤ B) (hs : 2*A*123 ≤ 124*B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (he : 0 < e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ht : t ≤ 22)
    (h : B * sigma 1 (x^e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (A * x^e * p^i * q^j * r^k) + t) :
    123*(p*q*r+x*q*r+x*p*r+x*p*q) ≤ x*p*q*r := by
  have hu : B*(x+1)*(p+1)*(q+1)*(r+1) ≤ 2*A*x*p*q*r + 22 := by
    have h₁ := Nat.mul_le_mul_left B (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (lower_one hx he) (lower_one hp hi)) (lower_one hq hj)) (lower_one hr hk))
    have h₂ := Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.le_self_pow he.ne' x) (Nat.le_self_pow hi.ne' p))
      (Nat.le_self_pow hj.ne' q)) (Nat.le_self_pow hk.ne' r))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x^e*p^i*q^j*r^k by
      have := hx.pos; have := hp.pos; have := hq.pos; have := hr.pos; positivity)
    linarith only [h₁,h₂,congrArg (fun a => a*(x*p*q*r)) h]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B by omega)
  linarith only [hu, Nat.mul_le_mul_right (x*p*q*r) hs,hb,
    Nat.zero_le (B*(x*p+x*q+x*r+p*q+p*r+q*r+x+p+q+r))]

private lemma separate {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : 123*(a*d+b*c) ≤ b*d) : 4*123^2*(a*c) ≤ b*d := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hb hd)
  have am : 4*(a*d)*(b*c) ≤ (a*d+b*c)^2 := by
    zify
    nlinarith [sq_nonneg ((a:ℤ)*d-b*c)]
  linarith only [Nat.mul_le_mul h h,am]

private lemma triple_lower {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : 123*(p*q+p*r+q*r) ≤ p*q*r) : 27*123^3 ≤ p*q*r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (p*q*r)^2 by positivity)
  linarith only [Nat.pow_le_pow_left h 3, cubic_am (p*q) (p*r) (q*r)]

private lemma four_lower {x p q r : ℕ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : 123*(p*q*r+x*q*r+x*p*r+x*p*q) ≤ x*p*q*r) :
    256*123^4 ≤ x*p*q*r ∧ 1728*123^6 ≤ x^3*p*q*r := by
  have first := separate (a := x+p) (c := q+r) (Nat.mul_pos hx hp) (Nat.mul_pos hq hr)
    (by linarith only [h])
  have second := separate (a := 1) (c := p*q+p*r+q*r) hx (Nat.mul_pos (Nat.mul_pos hp hq) hr)
    (by linarith only [h])
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < x*p*q*r by positivity)
    have am : 4*x*p ≤ (x+p)^2 := by zify; nlinarith [sq_nonneg ((x:ℤ)-p)]
    have an : 4*q*r ≤ (q+r)^2 := by zify; nlinarith [sq_nonneg ((q:ℤ)-r)]
    linarith only [Nat.mul_le_mul first first, Nat.mul_le_mul am an]
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < (p*q*r)^2 by positivity)
    linarith only [Nat.pow_le_pow_left second 3, cubic_am (p*q) (p*r) (q*r)]

/- The last two single primes q,r are 1 mod 6. For z=q*r, the
identity a*z+c=b*(q+1)*(r+1)/2 implies that (a+17*b)*z + c+17*b
is zero modulo 18*b. Each row certifies the least possible residue
and excludes every small enough term of the progression. -/
private abbrev nonSquare (a b c z w : ℕ) : Prop :=
  let s := 2 * ((a*z+c)/b) - z - 1
  s*s < 4*z ∨ (w*w+4*z < s*s ∧ s*s < (w+1)*(w+1)+4*z)

private def checkProgression (a b c d : ℕ) : ℕ → List ℕ → Bool
  | z, [] => decide (10^21 ≤ a*z)
  | z, w :: ws => decide (nonSquare a b c z w) && checkProgression a b c d (z+d) ws

private def row (a b c : ℕ) : List ℕ → Bool
  | [] => decide (¬(18*b).gcd (a+17*b) ∣ (c+17*b))
  | z :: ws =>
    let d := (18*b) / (18*b).gcd (a+17*b)
    decide (z < d ∧ ((a+17*b)*z+(c+17*b)) % (18*b) = 0) && checkProgression a b c d z ws

private lemma progression_sound {a b c d z t : ℕ} {ws : List ℕ}
    (h : checkProgression a b c d z ws = true) (ht : a*t < 10^21)
    (k : ℕ) (he : t = z + d*k) : ∃ w, nonSquare a b c t w := by
  induction ws generalizing z k with
  | nil =>
    simp only [checkProgression, decide_eq_true_eq] at h
    exact False.elim (ht.not_ge (h.trans (Nat.mul_le_mul_left _ (by omega))))
  | cons w ws ih =>
    simp only [checkProgression, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simp only [Nat.mul_zero, add_zero] at he; exact ⟨w, he.symm ▸ h.1⟩
    | succ k => exact ih h.2 k (by rw [he, Nat.mul_succ]; ac_rfl)

private lemma row_sound {a b c t : ℕ} {ws : List ℕ}
    (h : row a b c ws = true) (hb : 0 < b) (ht : a*t < 10^21)
    (hd : 18*b ∣ (a+17*b)*t+(c+17*b)) : ∃ w, nonSquare a b c t w := by
  let m := 18*b
  let r := a+17*b
  let e := c+17*b
  change m ∣ r*t+e at hd
  cases ws with
  | nil =>
    simp only [row, decide_eq_true_eq] at h
    exact False.elim (h ((Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right m r) t)).mpr ((Nat.gcd_dvd_left m r).trans hd)))
  | cons z ws =>
    simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
    have h₁ : r*z+e ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero h.1.2)
    have h₂ := Nat.modEq_zero_iff_dvd.mpr hd
    have h₃ : r*z ≡ r*t [MOD m] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl e) (h₁.trans h₂.symm)
    have he : z = t % (m/m.gcd r) :=
      (Nat.mod_eq_of_lt h.1.1).symm.trans (Nat.ModEq.cancel_left_div_gcd (by positivity) h₃)
    exact progression_sound h.2 ht (t/(m/m.gcd r)) (by rw [he, Nat.mod_add_div])

private lemma no_square {q r w : ℕ} (qr : q < r)
    (h : (q+r)*(q+r) < 4*(q*r) ∨ (w*w + 4*(q*r) < (q+r)*(q+r) ∧
      (q+r)*(q+r) < (w+1)*(w+1) + 4*(q*r))) : False := by
  have eq : (q+r)*(q+r) = (r-q)*(r-q) + 4*(q*r) := by
    have := Nat.sub_add_cancel qr.le
    nlinarith [congrArg (fun a => a*a) this, congrArg (fun a => q*a) this]
  rw [eq] at h
  rcases h with h | ⟨hl, hu⟩
  · omega
  by_cases le : r-q ≤ w
  · have := Nat.mul_le_mul le le
    omega
  · have lt : w+1 ≤ r-q := by omega
    have := Nat.mul_le_mul lt lt
    omega

private def gap (b : ℕ) := if b%3 = 1 then 11 else 1

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 127 ≤ p) (op : Odd p)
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

private lemma obstruction {a b t q r : ℕ} {ws : List ℕ}
    (good : row a b (gap b) ws = true) (ha : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (oq : Odd q) (or' : Odd r) (ql : 127 ≤ q) (qr : q < r)
    (ht : t = 2 ∨ t = 7 ∨ t = 22) (hn : a*(q*r) < 10^21)
    (h : b*(q+1)*(r+1) = 2*(a*(q*r))+t) : False := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro hh; rw [hh,zero_mul,zero_mul] at h; omega)
  have bn : ¬3 ∣ b*(q+1)*(r+1) := by
    have := dvd_mul_of_dvd_left ha (q*r)
    omega
  have qe := residue_one hq ql oq
    (fun h => bn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have re := residue_one hr (ql.trans qr.le) or' (fun h => bn (dvd_mul_of_dvd_right h _))
  obtain ⟨u,hu⟩ : ∃ u, q = 6*u+1 := ⟨q/6,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, r = 6*v+1 := ⟨r/6,by omega⟩
  have tt : t = 2*gap b := by
    have be : b*(q+1)*(r+1) = 6*(b*(6*u*v+2*u+2*v))+4*b := by rw [hu,hv]; ring
    have := dvd_mul_of_dvd_left ha (q*r)
    unfold gap
    split <;> omega
  rw [tt] at h
  have hdiv : a*(q*r)+gap b = b*(18*u*v+6*u+6*v+2) := by
    rw [hu,hv] at h ⊢
    linarith only [h]
  have hm : 18*b ∣ (a+17*b)*(q*r)+(gap b+17*b) := by
    refine ⟨35*u*v+6*u+6*v+2,?_⟩
    rw [hu,hv] at h ⊢
    linarith only [h]
  obtain ⟨w,hw⟩ := row_sound good hb hn hm
  have he : 2 * ((a*(q*r)+gap b) / b) - q*r - 1 = q+r := by
    rw [hdiv,Nat.mul_div_cancel_left _ hb,hu,hv]
    have eq : 2*(18*u*v+6*u+6*v+2) = (6*u+1)*(6*v+1)+1+((6*u+1)+(6*v+1)) := by ring
    omega
  apply no_square (w := w) qr
  rw [← he]
  exact hw

private def start (e : ℕ) := if e = 2 then 131 else 127

private def sieve (e n : ℕ) : List ℕ :=
  ((List.range (n/6+1)).map fun i => start e + 6*i).filter fun p =>
    decide (p ≤ n ∧ p.gcd 961380175077106319535 = 1)

private lemma residue {p e : ℕ} (hp : p.Prime) (op : Odd p) (lo : 127 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) :
    (if e=2 then p%6 = 5 else p%6 = 1) := by
  have np : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  rw [sigma_one_apply_prime_pow hp] at bad
  rcases (by omega : e=1 ∨ e=2 ∨ e=3) with rfl|rfl|rfl
  · apply residue_one hp lo op
    simpa [sum_range_succ,add_comm] using bad
  · simp only [if_true]
    rw [Nat.odd_iff] at op
    by_contra hb
    obtain ⟨u,rfl⟩ : ∃ u, p = 3*u+1 := ⟨p/3,by omega⟩
    apply bad
    refine ⟨3*u^2+3*u+1,?_⟩
    simp only [sum_range_succ,sum_range_zero]
    ring
  · apply residue_one hp lo op
    intro h
    apply bad
    have eq : ∑ i ∈ range (3+1), p^i = (p+1)*(p^2+1) := by
      simp only [sum_range_succ,sum_range_zero]
      ring
    rw [eq]
    exact dvd_mul_of_dvd_left h _

private lemma sieve_mem {p e n : ℕ} (hp : p.Prime) (op : Odd p) (lo : 127 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) (hi : p ≤ n) : p ∈ sieve e n := by
  have hm := residue hp op lo he bad
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(p - start e) / 6, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · unfold start
    split <;> split at hm <;> omega
  apply decide_eq_true
  refine ⟨hi,?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59
  simp only [hp.dvd_mul]
  intro h
  rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private def coeff (A p e : ℕ) := A*p^e
private def rsigma (B p e : ℕ) := B*(∑ i ∈ range (e+1), p^i)

private def rows (A B e : ℕ) : List ℕ → List (List ℕ) → Bool
  | [], [] => true
  | [], _::_ | _::_, [] => false
  | p :: ps, ws :: data => row (coeff A p e) (rsigma B p e) (gap (rsigma B p e)) ws && rows A B e ps data

private lemma rows_sound {A B p e : ℕ} {ps : List ℕ} {data : List (List ℕ)}
    (h : rows A B e ps data = true) (hp : p ∈ ps) :
    ∃ ws, row (coeff A p e) (rsigma B p e) (gap (rsigma B p e)) ws = true := by
  induction ps generalizing data with
  | nil => simp at hp
  | cons u us ih =>
    cases data with
    | nil => simp [rows] at h
    | cons w ws =>
      simp only [rows, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨w,h.1⟩
      · exact ih h.2 hp

private def Check (A B e lo hi : ℕ) : Prop :=
  ∃ data, rows A B e ((sieve e hi).filter (lo < ·)) data = true

private lemma check_sound {A B p q r t e lo hi : ℕ}
    (check : Check A B e lo hi) (ha : 3 ∣ A)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 127 ≤ p) (ql : 127 ≤ q) (qr : q < r) (el : 1 ≤ e ∧ e ≤ 3) (low : lo < p) (pu : p ≤ hi)
    (ht : t = 2 ∨ t = 7 ∨ t = 22) (hn : A*p^e*q*r < 10^21)
    (h : B*sigma 1 (p^e)*(q+1)*(r+1) = 2*(A*p^e*q*r)+t) : False := by
  have ap := dvd_mul_of_dvd_left ha (p^e)
  have bad : ¬3 ∣ sigma 1 (p^e) := by
    intro d
    have hi := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d B) (q+1)) (r+1)
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ap q) r
    omega
  obtain ⟨data,hdata⟩ := check
  obtain ⟨ws,good⟩ := rows_sound hdata (List.mem_filter.mpr
    ⟨sieve_mem hp op pl el bad pu,decide_eq_true low⟩)
  rw [sigma_one_apply_prime_pow hp,mul_assoc (A*p^e)] at h
  rw [mul_assoc] at hn
  exact obstruction good ap hq hr oq or' ql qr ht hn h

private def fits (A B n : ℕ) : Prop :=
  10^21 ≤ A*(n+1)^3 ∨ B*(n+1)^3 ≤ 2*A*n^3

private instance (A B n : ℕ) : Decidable (fits A B n) := by unfold fits; infer_instance

private lemma fit_bound {A B p q r t n : ℕ} (fit : fits A B n) (pq : p < q) (qr : q < r)
    (ht : 0 < t) (hn : A*p*q*r < 10^21)
    (h : B*(p+1)*(q+1)*(r+1) = 2*(A*p*q*r)+t) : p ≤ n := by
  by_contra! ph
  rcases fit with hu|hu
  · have lb := Nat.mul_le_mul (Nat.mul_le_mul ph (ph.trans_le pq.le)) (ph.trans_le (pq.trans qr).le)
    linarith only [hu,hn,Nat.mul_le_mul_left A lb]
  · have uu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu
      (by linarith : n*(p+1) ≤ (n+1)*p)) (by linarith : n*(q+1) ≤ (n+1)*q))
      (by linarith : n*(r+1) ≤ (n+1)*r)
    have pos : 0 < n^3*t := by
      have np : 0 < n := by
        by_contra! nh
        obtain rfl : n = 0 := by omega
        simp at hu
        simp [hu] at h
        omega
      positivity
    linarith only [uu,congrArg (fun u => u*(n^3*(n+1)^3)) h,
      Nat.mul_pos pos (show 0 < (n+1)^3 by positivity)]

private lemma single {A B p q r t lo hi : ℕ}
    (fit : fits A B hi) (check : Check A B 1 lo hi) (ha : 3 ∣ A)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 127 ≤ p) (pq : p < q) (qr : q < r) (low : lo < p) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (hn : A*p*q*r < 10^21) (h : B*(p+1)*(q+1)*(r+1) = 2*(A*p*q*r)+t) : False := by
  have pu := fit_bound fit pq qr (by omega) hn h
  apply check_sound check ha hp hq hr op oq or' pl (pl.trans pq.le) qr (by decide) low pu ht
  · rwa [pow_one]
  · rwa [pow_one,sigma_prime hp]

private def nested (A B e : ℕ) : List ℕ → List (ℕ × List (List ℕ)) → Bool
  | [], [] => true
  | [], _::_ | _::_, [] => false
  | x :: xs, (n,ws) :: data =>
    let a := coeff A x e
    let b := rsigma B x e
    (decide (2*a ≤ b) || (decide (fits a b n) && rows a b 1
      ((sieve 1 n).filter ((if e = 1 then x else 0) < ·)) ws)) && nested A B e xs data

private def Outer (A B e hi : ℕ) : Prop := ∃ data, nested A B e (sieve e hi) data = true

private lemma nested_sound {A B e x : ℕ} {xs : List ℕ} {data : List (ℕ × List (List ℕ))}
    (h : nested A B e xs data = true) (hx : x ∈ xs) (hd : rsigma B x e < 2 * coeff A x e) :
    ∃ n, fits (coeff A x e) (rsigma B x e) n ∧
      Check (coeff A x e) (rsigma B x e) 1 (if e = 1 then x else 0) n := by
  induction xs generalizing data with
  | nil => simp at hx
  | cons u us ih =>
    cases data with
    | nil => simp [nested] at h
    | cons w ws =>
      obtain ⟨n,ys⟩ := w
      simp only [nested, Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl|hx
      · have hh := h.1.resolve_left hd.not_ge
        exact ⟨n, hh.1, ys, hh.2⟩
      · exact ih h.2 hx

private lemma outer_sound {A B x p q r e t hi : ℕ}
    (outer : Outer A B e hi) (ha : 3 ∣ A)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 127 ≤ x) (pl : 127 ≤ p) (pq : p < q) (qr : q < r)
    (el : 1 ≤ e ∧ e ≤ 3) (xp : e = 1 → x < p) (xu : x ≤ hi)
    (ht : t = 2 ∨ t = 7 ∨ t = 22) (hn : A*x^e*p*q*r < 10^21)
    (h : B*sigma 1 (x^e)*(p+1)*(q+1)*(r+1) = 2*(A*x^e*p*q*r)+t) : False := by
  have ap := dvd_mul_of_dvd_left ha (x^e)
  have bad : ¬3 ∣ sigma 1 (x^e) := by
    intro d
    have hi := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right d B) (p+1)) (q+1)) (r+1)
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ap p) q) r
    omega
  have bpos : 0 < B*sigma 1 (x^e) := by
    by_contra! small
    rw [show B*sigma 1 (x^e) = 0 by omega,zero_mul,zero_mul,zero_mul] at h
    omega
  have hd : B*sigma 1 (x^e) < 2*(A*x^e) := by
    by_contra! hl
    linarith only [h,Nat.mul_le_mul_right (p*q*r) hl,
      Nat.mul_le_mul bpos pl,Nat.zero_le ((B*sigma 1 (x^e))*(p*q+p*r+q*r+q+r+1)),
      show t ≤ 22 by omega]
  obtain ⟨data,good⟩ := outer
  rw [sigma_one_apply_prime_pow hx] at hd h
  obtain ⟨n,fit,check⟩ := nested_sound good (sieve_mem hx ox xl el bad xu) hd
  exact single fit check ap hp hq hr op oq or' pl pq qr (by split <;> omega) ht hn h

private def Base (A B : ℕ) : Prop :=
  3457575 ≤ A ∧ 22 ≤ B ∧ 3 ∣ A ∧ 2*A*123 ≤ 124*B ∧ fits A B 600 ∧ Check A B 1 0 600 ∧
  (10^21 ≤ A*127^2*(4*123^2) ∨ ∃ n, 10^21 ≤ A*(n+1)^2*(4*123^2) ∧ Check A B 2 0 n) ∧
  (311699025 ≤ A ∨ A = 3457575 ∧ B = 6860672 ∧ Check A B 3 0 1700)

private def Large (A B : ℕ) : Prop :=
  680625 ≤ A ∧ 22 ≤ B ∧ 3 ∣ A ∧ 2*A*123 ≤ 124*B ∧ B*601^4 ≤ 2*A*600^4 ∧
  Outer A B 1 600 ∧ (11 ∣ B ∧ B%3 = 1 ∨ 425390625 ≤ A ∨ 17015625 ≤ A ∧ Outer A B 2 1100)

/- If two primes occur twice, the remaining prime occurs once.
The excess equation is linear in this last prime. -/
private def pairOK (p q : ℕ) : Bool :=
  let a := 3457575 * p^2 * q^2
  let b := 6860672 * (1+p+p^2) * (1+q+q^2)
  decide (2*a ≤ b ∨ (¬(2*a-b) ∣ b-2 ∧ ¬(2*a-b) ∣ b-7 ∧ ¬(2*a-b) ∣ b-22))

private def testPair (p : ℕ) :=
  (sieve 2 (1510000/p)).all (fun q => decide (q ≤ p) || pairOK p q)

private lemma pairsOK : (sieve 2 1250).all testPair = true := by decide +kernel

private lemma pair_exclude {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (pl : 127 ≤ p) (rl : 127 ≤ r) (pq : p < q)
    (ht : t = 2 ∨ t = 7 ∨ t = 22) (hn : 3457575*p^2*q^2*r < 10^21)
    (h : 6860672*sigma 1 (p^2)*sigma 1 (q^2)*(r+1) = 2*(3457575*p^2*q^2*r)+t) : False := by
  have bad : ¬3 ∣ 6860672*sigma 1 (p^2)*sigma 1 (q^2)*(r+1) := by
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 3 ∣ 3457575) (p^2)) (q^2)) r
    omega
  have pu : p*q ≤ 1510000 := by
    by_contra! hu
    linarith only [hn, Nat.mul_le_mul (Nat.mul_le_mul hu hu) rl]
  have pl' : p ≤ 1250 := by
    by_contra! hu
    have := Nat.mul_le_mul hu (hu.trans_le pq.le)
    omega
  have in₁ := sieve_mem hp op pl (by decide : 1 ≤ 2 ∧ 2 ≤ 3) (fun h => bad
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)) pl'
  have in₂ := sieve_mem hq oq (pl.trans pq.le) (by decide : 1 ≤ 2 ∧ 2 ≤ 3) (fun h => bad
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
    (show q ≤ 1510000/p from (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm]))
  have ok := List.all_eq_true.mp pairsOK p in₁
  unfold testPair at ok
  have pr := List.all_eq_true.mp ok q in₂
  simp only [pairOK, Bool.or_eq_true,decide_eq_true_eq] at pr
  let a := 3457575*p^2*q^2
  let b := 6860672*(1+p+p^2)*(1+q+q^2)
  have bb : 22 < b := by
    unfold b
    nlinarith [Nat.zero_le ((1+p+p^2)*(1+q+q^2))]
  have eq : b*(r+1) = 2*(a*r)+t := by
    rw [sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hq] at h
    simpa only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add] using h
  have less : b < 2*a := by
    by_contra! hu
    linarith only [Nat.mul_le_mul_right r hu,bb,eq,show t ≤ 22 by omega]
  have d : 2*a-b ∣ b-t := by
    refine ⟨r,?_⟩
    rw [Nat.sub_mul]
    linarith only [eq, Nat.sub_add_cancel (show t ≤ b by omega),
      Nat.sub_add_cancel (Nat.mul_le_mul_right r less.le)]
  have pr' := (pr.resolve_left pq.not_ge).resolve_left less.not_ge
  rcases ht with rfl|rfl|rfl
  · exact pr'.1 d
  · exact pr'.2.1 d
  · exact pr'.2.2 d

private lemma repeated {A B p q r e t : ℕ} (cert : Base A B)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 127 ≤ p) (ql : 127 ≤ q) (qr : q < r) (el : e = 2 ∨ e = 3) (small : e = 3 → A = 3457575 ∧ B = 6860672)
    (prod : 4*123^2 ≤ q*r) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (hn : A*p^e*q*r < 10^21)
    (h : B*sigma 1 (p^e)*(q+1)*(r+1) = 2*(A*p^e*q*r)+t) : False := by
  obtain ⟨ha,_,ad,_,_,_,ck,cm⟩ := cert
  have hn' : A*p^e*(4*123^2) < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ prod) (by rwa [← mul_assoc])
  have low : 0 < p := hp.pos
  rcases el with rfl | rfl
  · obtain ⟨n,hu,cc⟩ := ck.resolve_left (not_le.mpr (lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (Nat.pow_le_pow_left pl 2))) hn'))
    have le : p ≤ n := by
      by_contra! hgt
      exact hn'.not_ge (hu.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hgt 2))))
    exact check_sound cc ad hp hq hr op oq or' pl ql qr (by decide) low le ht hn h
  · have upper : p ≤ 1700 := by
      by_contra! hgt
      exact hn'.not_ge (le_trans (by decide : 10^21 ≤ 3457575*1701^3*(4*123^2))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha (Nat.pow_le_pow_left hgt 3))))
    obtain ⟨rfl,rfl⟩ := small rfl
    have cc := (cm.resolve_left (by decide)).2.2
    exact check_sound cc ad hp hq hr op oq or' pl ql qr (by decide) low upper ht hn h

private lemma gap_upper {t : ℕ} (ht : t = 2 ∨ t = 7 ∨ t = 22) : t ≤ 22 := by omega

private lemma fixed {A B p q r i j k t : ℕ} (cert : Base A B)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 127 ≤ p) (pq : p < q) (qr : q < r)
    (hn : A*p^i*q^j*r^k < 10^21) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (h : B*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) = 2*(A*p^i*q^j*r^k)+t) : False := by
  obtain ⟨ha,hb,ad,hs,fit,check,_,cm⟩ := id cert
  have htupper := gap_upper ht
  have inv := inverse_bound (t := t) hb hs hp hq hr hi hj hk htupper h
  have sm (d : ℕ) (large : d+2 ≤ i+j+k) : p^d*q*r ≤ p^i*q^j*r^k := by
    have ps : p^(d-1) ≤ p^(i-1)*q^(j-1)*r^(k-1) := by
      have he := Nat.pow_le_pow_right hp.pos (by omega : d-1 ≤ i-1+(j-1)+(k-1))
      rw [pow_add,pow_add] at he
      exact he.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pq.le _))
        (Nat.pow_le_pow_left (pq.trans qr).le _))
    have hi' : p^(i-1)*p = p^i := by rw [← pow_succ,Nat.sub_add_cancel hi]
    have hj' : q^(j-1)*q = q^j := by rw [← pow_succ,Nat.sub_add_cancel hj]
    have hk' : r^(k-1)*r = r^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
    have hd : p^d ≤ p^(d-1)*p := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    rw [← hi',← hj',← hk']
    linarith only [Nat.mul_le_mul_right (p*q*r) ps,Nat.mul_le_mul_right (q*r) hd]
  have su : i+j+k ≤ 5 := by
    by_contra! large
    have hh := weighted_six hp.pos hq.pos hr.pos inv
    linarith only [Nat.mul_le_mul ha hh, Nat.mul_le_mul_left A (sm 4 large), hn]
  have st : 5 ≤ i+j+k → A = 3457575 ∧ B = 6860672 := by
    intro large
    rcases cm with hl | ⟨a,b,_⟩
    · have hh := weighted (by decide) hp.pos hq.pos hr.pos inv
      linarith only [Nat.mul_le_mul hl hh,Nat.mul_le_mul_left A (sm 3 large),hn]
    · exact ⟨a,b⟩
  have prod₁ := pair_lower hp.pos hq.pos hr.pos inv
  have prod₂ := pair_lower hq.pos hp.pos hr.pos (L := 123) (by linarith only [inv])
  have prod₃ := pair_lower hr.pos hp.pos hq.pos (L := 123) (by linarith only [inv])
  have ql := pl.trans pq.le
  have rl := ql.trans qr.le
  have opts : (i=1 ∧ j=1 ∧ k=1) ∨ (2 ≤ i ∧ j=1 ∧ k=1) ∨ (i=1 ∧ 2 ≤ j ∧ k=1) ∨
      (i=1 ∧ j=1 ∧ 2 ≤ k) ∨ (i=2 ∧ j=2 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=2) ∨
      (i=1 ∧ j=2 ∧ k=2) := by omega
  rcases opts with ⟨rfl,rfl,rfl⟩|⟨h₂,rfl,rfl⟩|⟨rfl,h₂,rfl⟩|⟨rfl,rfl,h₂⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp only [pow_one,sigma_prime hp,sigma_prime hq,sigma_prime hr] at hn h
  · exact single fit check ad hp hq hr op oq or' pl pq qr hp.pos ht hn h
  · exact repeated cert hp hq hr op oq or' pl ql qr (by omega) (fun _ => st (by omega)) prod₁ ht hn h
  · rw [mul_right_comm _ p] at hn
    rw [mul_right_comm _ p, mul_right_comm _ (p+1)] at h
    exact repeated cert hq hp hr oq op or' ql pl (pq.trans qr) (by omega) (fun _ => st (by omega)) prod₂ ht hn h
  · rw [mul_right_comm _ q, mul_right_comm _ p] at hn
    rw [mul_right_comm _ q, mul_right_comm _ p, mul_right_comm _ (q+1), mul_right_comm _ (p+1)] at h
    exact repeated cert hr hp hq or' op oq rl pl pq (by omega) (fun _ => st (by omega)) prod₃ ht hn h
  · obtain ⟨rfl,rfl⟩ := st (by decide)
    exact pair_exclude hp hq op oq pl rl pq ht hn h
  · obtain ⟨rfl,rfl⟩ := st (by decide)
    rw [mul_right_comm _ q] at hn
    rw [mul_right_comm _ q,mul_right_comm _ (q+1)] at h
    exact pair_exclude hp hr op or' pl ql (pq.trans qr) ht hn h
  · obtain ⟨rfl,rfl⟩ := st (by decide)
    rw [mul_right_comm _ p,mul_right_comm _ p] at hn
    rw [mul_right_comm _ p,mul_right_comm _ p,mul_right_comm _ (p+1),mul_right_comm _ (p+1)] at h
    exact pair_exclude hq hr oq or' ql pl qr ht hn h

private lemma divisible_eleven {A B x p q r t : ℕ}
    (ad : 3 ∣ A) (ae : 11 ∣ A) (bd : 11 ∣ B) (bm : B%3 = 1)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 127 ≤ x) (pl : 127 ≤ p) (pq : p < q) (qr : q < r)
    (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (h : B*sigma 1 (x^2)*(p+1)*(q+1)*(r+1) = 2*(A*x^2*p*q*r)+t) : False := by
  have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ad (x^2)) p) q) r
  have tt : t = 22 := by
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ae (x^2)) p) q) r
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left bd (sigma 1 (x^2))) (p+1)) (q+1)) (r+1)
    omega
  have bad : ¬3 ∣ B*sigma 1 (x^2)*(p+1)*(q+1)*(r+1) := by omega
  have sx := residue hx ox xl (by decide : 1 ≤ 2 ∧ 2 ≤ 3)
    (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h _) _) _) _))
  have sp := residue_one hp pl op (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have sq := residue_one hq (pl.trans pq.le) oq (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right h _) _))
  have sr := residue_one hr (pl.trans (pq.trans qr).le) or' (fun h => bad (dvd_mul_of_dvd_right h _))
  have h₁ : B ≡ 1 [MOD 3] := bm
  have h₂ : sigma 1 (x^2) ≡ 1 [MOD 3] := by
    change x%6 = 5 at sx
    rw [sigma_one_apply_prime_pow hx]
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add]
    have hh : x ≡ 2 [MOD 3] := show x%3 = 2 by omega
    exact ((Nat.ModEq.refl 1).add hh).add (hh.pow 2) |>.trans (by decide)
  have h₃ : p+1 ≡ 2 [MOD 3] := show (p+1)%3 = 2 by omega
  have h₄ : q+1 ≡ 2 [MOD 3] := show (q+1)%3 = 2 by omega
  have h₅ : r+1 ≡ 2 [MOD 3] := show (r+1)%3 = 2 by omega
  have hh := (((h₁.mul h₂).mul h₃).mul h₄).mul h₅
  rw [h] at hh
  change (2*(A*x^2*p*q*r)+t)%3 = 2 at hh
  omega

private lemma free_square {A B x p q r t : ℕ} (cert : Large A B) (ae : 11 ∣ A)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 127 ≤ x) (pl : 127 ≤ p) (pq : p < q) (qr : q < r)
    (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (hn : A*x^2*p*q*r < 10^21)
    (h : B*sigma 1 (x^2)*(p+1)*(q+1)*(r+1) = 2*(A*x^2*p*q*r)+t) : False := by
  obtain ⟨_,hb,ad,hs,_,_,opts⟩ := cert
  have inv := inverse_four (x := x) (p := p) (q := q) (r := r) (e := 2) (i := 1) (j := 1)
    (k := 1) (t := t) hb hs hx hp hq hr (by decide) (by decide) (by decide) (by decide)
    (by omega) (by simpa only [pow_one,sigma_prime hp,sigma_prime hq,sigma_prime hr] using h)
  rcases opts with ⟨bd,bm⟩|big|⟨al,check⟩
  · exact divisible_eleven ad ae bd bm hx hp hq hr ox op oq or' xl pl pq qr ht h
  · have lo := (four_lower hx.pos hp.pos hq.pos hr.pos inv).1
    linarith only [Nat.mul_le_mul (Nat.mul_le_mul big xl) lo,hn]
  · have tr := triple_lower hp.pos hq.pos hr.pos (by
      apply Nat.le_of_mul_le_mul_left _ hx.pos
      linarith only [inv, Nat.zero_le (p*q*r)])
    have xu : x ≤ 1100 := by
      by_contra! gt
      linarith only [hn,Nat.mul_le_mul (Nat.mul_le_mul al (Nat.pow_le_pow_left gt 2)) tr]
    exact outer_sound check ad hx hp hq hr ox op oq or' xl pl pq qr (by decide)
      (by simp) xu ht hn h

private lemma free {A B x p q r e i j k t : ℕ} (cert : Large A B) (ae : 11 ∣ A)
    (he : 0 < e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 127 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : A*x^e*p^i*q^j*r^k < 10^21) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (h : B*sigma 1 (x^e)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(A*x^e*p^i*q^j*r^k)+t) : False := by
  obtain ⟨ha,hb,ad,hs,hx',check,_⟩ := id cert
  have inv := inverse_four (t := t) hb hs hx hp hq hr he hi hj hk (by omega) h
  have pl := xl.trans xp.le
  have su : e+i+j+k ≤ 5 := by
    by_contra! large
    have sm : x^3*p*q*r ≤ x^e*p^i*q^j*r^k := by
      have ps : x^2 ≤ x^(e-1)*p^(i-1)*q^(j-1)*r^(k-1) := by
        have hl := Nat.pow_le_pow_right hx.pos (by omega : 2 ≤ e-1+(i-1)+(j-1)+(k-1))
        rw [pow_add,pow_add,pow_add] at hl
        exact hl.trans (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xp.le _)) (Nat.pow_le_pow_left (xp.trans pq).le _))
          (Nat.pow_le_pow_left (xp.trans (pq.trans qr)).le _))
      have he' : x^(e-1)*x = x^e := by rw [← pow_succ,Nat.sub_add_cancel he]
      have hi' : p^(i-1)*p = p^i := by rw [← pow_succ,Nat.sub_add_cancel hi]
      have hj' : q^(j-1)*q = q^j := by rw [← pow_succ,Nat.sub_add_cancel hj]
      have hk' : r^(k-1)*r = r^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
      rw [← he',← hi',← hj',← hk']
      linarith only [Nat.mul_le_mul_right (x*p*q*r) ps]
    have hh := (four_lower hx.pos hp.pos hq.pos hr.pos inv).2
    linarith only [Nat.mul_le_mul ha hh,Nat.mul_le_mul_left A sm,hn]
  have opts : (e=1 ∧ i=1 ∧ j=1 ∧ k=1) ∨ (e=2 ∧ i=1 ∧ j=1 ∧ k=1) ∨
      (e=1 ∧ i=2 ∧ j=1 ∧ k=1) ∨ (e=1 ∧ i=1 ∧ j=2 ∧ k=1) ∨
      (e=1 ∧ i=1 ∧ j=1 ∧ k=2) := by omega
  rcases opts with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    simp only [pow_one,sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at hn h
  · have xu : x ≤ 600 := by
      by_contra! gt
      have uu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx'
        (by omega : 600*(x+1) ≤ 601*x)) (by omega : 600*(p+1) ≤ 601*p))
        (by omega : 600*(q+1) ≤ 601*q)) (by omega : 600*(r+1) ≤ 601*r)
      linarith only [uu,h,show 0 < t by omega]
    apply outer_sound check ad hx hp hq hr ox op oq or' xl pl pq qr (by decide)
      (fun _ => xp) xu ht
    · rwa [pow_one]
    · rwa [pow_one,sigma_prime hx]
  · exact free_square cert ae hx hp hq hr ox op oq or' xl pl pq qr ht hn h
  · apply free_square cert ae hp hx hq hr op ox oq or' pl xl (xp.trans pq) qr ht
    · rw [mul_right_comm _ (p^2)]; exact hn
    · convert h using 1 <;> ac_rfl
  · apply free_square cert ae hq hx hp hr oq ox op or' (pl.trans pq.le) xl xp (pq.trans qr) ht
    · convert hn using 1; ac_rfl
    · convert h using 1 <;> ac_rfl
  · apply free_square cert ae hr hx hp hq or' ox op oq (pl.trans (pq.trans qr).le) xl xp pq ht
    · convert hn using 1; ac_rfl
    · convert h using 1 <;> ac_rfl

private def cert311699025_1data : List (List ℕ) :=
  [[], [], [737444182249], [1498993064347], [1661069112181], [482894488987], [1632919729747], [],
    [268599726373], [2210543398225], [], [], [605099643649], [992989746271], [2115066576541], [],
    [1440055375147], [2248959675133], [2197471090387], [], [1480758344641], [], [],
    [3010185061531], [], [1271758486627], [1158643802527], [], [1938607372747], [3672870875617],
    [489475784761], [], [4135918196869], [211477204375], [1582501454533], [], [2594273620255]]

private lemma cert311699025_1 : Check 311699025 619443643 1 0 600 :=
  ⟨cert311699025_1data, by decide +kernel⟩

private def cert311699025_2s0 : List (List ℕ) :=
  [[73207100390920], [28485933295321], [81861404033716], [96961398300826], [54592223883553],
    [151274657973640], [76631207168053], [205026815404561], [142022219458348], [175820904136282],
    [270519199016272], [157565641034560], [248433264500245], [108841966751719], [63824772552637],
    [191474629347844], [424528460790325], [529177947747685], [448022069143543], [170233485708382],
    [280872049406527], [293567603254456], [355364981302183], [6243906689893], [130564129537771],
    [883839084550558], [587310731572234], [351215162147800], [691445321066209], [515430243481681],
    [137786295704917], [116657116059790], [775432549570633], [1029615820664917],
    [1019098648378285], [1448195900046313], [1553006211040408], [1116402089691166],
    [1516179871592119], [36247230820405], [1382570698450108], [861919266361480],
    [1304326623589972], [11698857509617], [468401236442977], [1285972529196634],
    [1603766459039230], [2331667532939968], [2016822644656321], [1855497316360495],
    [2382771838963144], [1764430545293566], [97669497273928], [2454173236337233],
    [3020210055702052], [120168383920240], [1917653048878132], [2719818321318850],
    [944797746428245], [1729641197103328], [11643895929469], [1648291917470971], [486407562345529],
    [564921624131308], [4118067278610319], [1086534907111834], [2288258866204786],
    [1583992731533971], [1380973690048126], [2881207541671765], [1879355991670246],
    [5378150977840591], [3848919721862941], [4364809308528388], [82622957755642],
    [4364634732331963], [3441764900106613], [2657925147269650], [3626397014581465],
    [988506645288076], [7057505158402837], [3376011113119900], [3923356062758698],
    [4634075445599605], [1455738845249617], [1301598754408522], [4211129718674374],
    [557346079833226], [2346253122095851], [7068191216920762], [5711969134206691],
    [6258066575411710], [9374769386679868], [7312079750514391], [3322006449411697],
    [47524752093187], [6986371854315055], [8941333849341190], [4702919360531650],
    [231714698895907], [2975788784137357], [3717398230145878], [400930985582749],
    [7161983638858375], [888594129177571], [443688756198799], [2723853880047877],
    [10660059952782376], [4923438913455823], [11396583488161672], [9121335082116571],
    [11059983638932534], [4814700792758356], [8702643331581583], [6832983633292087],
    [9412083288218665], [3581075968563946], [8168825795438479], [1050664530603187],
    [345600700173412], [11412719405361256], [452918130671485], [9549063950774353],
    [12312403021132612], [1554857658972883], [5140569139685089], [14826203189590600],
    [8625014087964133], [16975257996924979], [17232168360164152], [19902720815686000],
    [19395950037571021], [18994700088504979], [7116129881816938], [9816393937650172],
    [7374563051025124], [2972477667312796], [21789352066793296], [15414874733261356],
    [20418400212656500], [21559722604413559], [17867861288151958], [11495803987183549],
    [22903309318325932], [16227403594331548], [20131432601227111], [11679081928611550],
    [12430115355185755], [12835620547885894], [20468415585536371], [2270650447640035],
    [4210668772843396], [11843685092707522], [14898049282669600], [20047604906455150],
    [6155616451670251], [8008344243472240], [27053410669281475], [16388103303976438],
    [11260538465766124], [21794646302126848], [15252836980496926], [23963268428578447],
    [12339937004567161], [2656760537444866], [9919085770707160], [23709389015277097],
    [3153031430058352], [4900943520077338], [12705693983129803], [21994069754269360],
    [11284720924744522], [8003905428243457], [17028156688689859], [22936767222541798],
    [25833518358690859], [36340007071918945], [2261517361745179], [976486112716294],
    [5807678275495897], [28780077922762528], [14635111212944437], [4086893814028693],
    [30338709593961880], [25880278778785156], [9268336666900891], [36099353021495662],
    [20981473060123609], [40034617666604203], [38308112815362739], [34499970115355974],
    [11718607853966905], [19600859449314163], [18090546920322337], [35097038687814862],
    [6497908923829000], [24807688972694662], [26107463294603932], [2645475005510602],
    [27007337040636790], [15791664798215911], [34954259949677239], [997525620581173],
    [43699825057533868], [9787564800942043], [14769218669357521], [9428276235453190],
    [42144303682674994], [28377810908917069], [1091337328691188], [7252455805390144],
    [10486706361165088], [44470530775126942], [55351283791323973], [26680567780449565],
    [40772327463448033], [19261941449877250], [56031709241486569], [52960548418618258],
    [41418031495188928], [4790802151517479], [14365007993217412], [58424397925331947],
    [51138703601954041], [57613378311125479], [33867521596626541], [23543486871494803],
    [49545002555488663], [16622218130385187], [985418241036949], [53720240194547764],
    [34010424838455967], [15525430928573782], [55420531198394575], [62922987324569014],
    [1245020739553792], [64379030108156515], [64432440685744906], [2989268001125209],
    [69233426982845950], [22646064085874962], [72773362433925187], [47898477250398409],
    [28771024036834645], [56937056597692354], [72145200079280278], [44915272198490686],
    [42647336815975027], [58280332536705037], [40175750785828621], [60217797761955322],
    [77698913235798571], [72747601847110678], [24491576135996833], [19009019318487166],
    [52295221321409386], [66087784482706825], [63251436818033560], [29838794088181279],
    [55673418415270480], [30684304085575255], [62375476513518136], [19239074052660754],
    [57482624824015501], [55354422595265968], [41354702210758723], [65544595047139801],
    [26509397132102461], [19340553109267396], [6752294619625105], [75444065273374117],
    [32445717039952543], [79927797556916203], [63169081602821239], [8045355299661643],
    [50414049070119187], [82454244488709124], [76098303198298972], [38072464108153963],
    [40504786854038596], [2362093011858562], [82714374884445286], [68301047699212642],
    [19682378757255871], [86096724588664060], [68625397662939424], [37276587853925314],
    [84099522007948180], [85607126271579958], [71656459645414612], [42091886049337360],
    [51665424146266318], [32851902910937221], [71815724292374158], [48304156435979566],
    [88119114292832374], [73174179384196834], [110371477181581150], [82263461859446068],
    [90677739160318708], [1167733815754420], [107225616590237074], [76216392607715566],
    [48113028571700503], [95249343907853644], [105105235052103436], [118299511172435092],
    [74120921328387967], [31648731364645384], [51112042637629189], [16678180768460902],
    [70547449391386285], [80610228438327853], [74768507140812427], [1672917467200507],
    [51516848190597184], [32945649063907873], [112712483083700827], [27848395937162149],
    [12303718680131338], [50401284479092735], [35730654777439030], [58618554302188480],
    [100238168216690278], [64345420882633729], [34659917239001605], [98058436474140967],
    [15253515568240519], [50983801548190012], [86074618522533766], [18195327635018866],
    [129226644474220558], [31256098612365373], [5296364202638641], [50712192728877067],
    [146158486433614843], [13908768899586475], [81341573081345233], [18656889572748412],
    [103874482805682739], [125900703171601909], [120522278201480140], [14606663367734791],
    [16873767722373505], [102170252753780356], [119430485958975007], [112827109595367121],
    [105395883273230002], [107085552125207242], [72812788996724593], [107840378489957965],
    [117135508344623761], [139444054075168510], [148143880032329179], [5477593492911301],
    [147435335154778522], [37401470788593553], [125034478482262537], [46855045768065958],
    [10363950539492080], [161572883714939107], [20521133118287602], [172184176409808127],
    [118677006933835654], [13624774920918748], [23203060000569028], [103441464582926398],
    [34896674445940390], [119355145121748868], [32155786761423223], [52106237424881044],
    [70609009415114383], [111888894026037862], [182167921069870396], [142953629741272591],
    [64165945889325832], [111652314368524480], [38606396682109198], [151960350115716085],
    [181003843110314551], [13637113642361593], [153744587380024672], [19623670294894165],
    [124790358391483510], [114379754573951635], [192011298419584321], [36155159727585295],
    [160116941494943737], [57606896842526995], [124417412277599566], [105182403379857607],
    [156938876323911688], [53535086355842878], [44393600916055285], [164313500603707873],
    [64611046331704897], [96304898181518941], [16618738386839959], [112717023648853375],
    [79921193344163764], [169045990769691934], [171940312058592955], [10100829587735788],
    [20658545135370838], [178119220385025226], [26862652136544346], [21585821167973614],
    [28071368330486227], [5132645069462116], [58229293954481905], [150807571606746010],
    [114049419793889998], [93986011355437186], [42457657369050892], [188848988872028581],
    [180523200345772408], [215847139239439105], [39564518151096889], [184893760014471640],
    [6283797061707703], [123604073767537681], [40347810876605776], [210297903372123166],
    [48735969884357017], [81776738517285706], [145241275554232345], [30389690398796734],
    [30276467113457701], [125750595295044523], [127653791843683306], [64014713858728912],
    [84589695026787088], [55851096620105548], [45620945463188518], [81592039896371296],
    [177542501802199705], [85354941242887987], [93202962768867817], [232673520916932847],
    [104732310558697762], [63739457950165927], [260287197638440087], [3496371162972826],
    [224006930251443484], [90944791536645577], [106089311939863843], [22606640430918277],
    [209683043936492677], [88118328369780967], [162485321608011391]]

private def cert311699025_2s450 : List (List ℕ) :=
  [[94581511220018821], [223563491657634250], [149657315143624333], [80885812381320484],
    [165788731367431933], [32465060353927183], [59495945614849180], [156268826716720486],
    [209405750471020864], [38111668109473003], [49211359690160338], [253823168881813789],
    [169012240856829130], [19442113555492270], [141006704975931658], [230643188408231926],
    [165079585867493734], [6871044765821074], [166957754770813375], [161113679492837284],
    [125280298666924624], [90364788570893689], [175137797283990439], [175594796742335626],
    [87150084565464364], [249417369069616600], [188541652118427376], [252322609755732001],
    [234904594033727911], [257568822172766695], [154422885759080062], [182399166344021794],
    [240025839296657266], [149208912767311906], [86074415025121270], [113184096922946458],
    [314543843135608351], [266668596944224963], [43550271220021789], [235980337641530191],
    [161491217024527645], [191298939846636529], [7225769420129839], [246377709825265465],
    [80992518255555679]]

private def cert311699025_2data : List (List ℕ) :=
  cert311699025_2s0 ++
  cert311699025_2s450

private lemma cert311699025_2 : Check 311699025 619443643 2 0 7600 :=
  ⟨cert311699025_2data, by decide +kernel⟩

private def cert3568642137225_1data : List (List ℕ) :=
  [[6915269480491321], [], [4179448003007665], [13728106621085035], [4554680567430013],
    [187406234016199], [23747851590266695], [], [], [12566254763813977], [], [], [165678853187401],
    [32694627164780395], [29522306572854421], [], [26663327499384703], [22800615598537237],
    [17749799249231299], [], [38723932700164009], [], [], [15970128983869327], [],
    [21716644598647507], [43544567772921679], [], [18595839013109623], [39429448245208201],
    [45488553858596257], [], [44154850175098909], [9542771897512111], [5188333771955773], [],
    [70402934036456179]]

private lemma cert3568642137225_1 : Check 3568642137225 7092016057399 1 0 600 :=
  ⟨cert3568642137225_1data, by decide +kernel⟩

private def cert4563585425025_1data : List (List ℕ) :=
  [[], [], [5572170258562057], [25585843327466335], [5354384577644773], [1153758769389235],
    [27146680268359039], [], [17506313697995197], [2044149246753889], [], [], [39077464222723249],
    [10585569592947415], [39378596230948237], [], [39475055029893799], [38238507251908501],
    [51792679414349935], [], [25451066891955793], [], [], [63085494770873947], [],
    [55356423782155879], [18843076392801103], [], [50527440134264407], [33870191697059569],
    [30856495089322297], [], [3901589110772389], [65048992682950387], [28320078570931957], [],
    [94288443677673823]]

private lemma cert4563585425025_1 : Check 4563585425025 9076092914707 1 0 600 :=
  ⟨cert4563585425025_1data, by decide +kernel⟩

private def cert3457575_1v0 : List ℕ :=
  [12776412157, 813507, 1858435, 2903136, 3947790, 4992426, 6037054, 7081677, 8126297, 9170916,
    10215533, 11260149, 12304764, 13349379, 14393994, 15438608, 16483222, 17527836, 18572449,
    19617062, 20661675, 21706289, 22750902, 23795514, 24840127, 25884740, 26929353, 27973965,
    29018578, 30063190, 31107803, 32152415, 33197028, 34241640, 35286253, 36330865, 37375477,
    38420090, 39464702, 40509314, 41553927, 42598539, 43643151, 44687763, 45732376, 46776988,
    47821600, 48866212, 49910824, 50955437, 52000049, 53044661, 54089273, 55133885, 56178498,
    57223110, 58267722, 59312334, 60356946, 61401558, 62446170, 63490782, 64535395, 65580007,
    66624619, 67669231, 68713843, 69758455, 70803067, 71847679, 72892291, 73936903, 74981516,
    76026128, 77070740, 78115352, 79159964, 80204576, 81249188, 82293800, 83338412, 84383024,
    85427636, 86472248, 87516860, 88561472, 89606085, 90650697, 91695309, 92739921, 93784533,
    94829145, 95873757, 96918369, 97962981, 99007593, 100052205, 101096817, 102141429, 103186041,
    104230653, 105275265, 106319877, 107364489, 108409101, 109453713, 110498326, 111542938,
    112587550, 113632162, 114676774, 115721386, 116765998, 117810610, 118855222, 119899834,
    120944446, 121989058, 123033670, 124078282, 125122894, 126167506, 127212118, 128256730,
    129301342, 130345954, 131390566, 132435178, 133479790, 134524402, 135569014, 136613626,
    137658238, 138702850, 139747462, 140792074, 141836686, 142881298, 143925910, 144970522,
    146015135, 147059747, 148104359, 149148971, 150193583]

private def cert3457575_1v2 : List ℕ :=
  [2233765621, 2923438, 27502546, 52081654, 76660762, 101239870, 125818978, 150398086, 174977194,
    199556302, 224135410, 248714518, 273293626, 297872734, 322451842, 347030950, 371610058,
    396189166, 420768274, 445347382, 469926490, 494505598, 519084706, 543663814, 568242922,
    592822030, 617401138, 641980246, 666559354, 691138462, 715717570, 740296678, 764875786,
    789454894, 814034002, 838613110, 863192218, 887771326, 912350434, 936929542, 961508650,
    986087758, 1010666866, 1035245974, 1059825082, 1084404190, 1108983298, 1133562406, 1158141514,
    1182720622, 1207299730, 1231878838, 1256457946, 1281037054, 1305616162, 1330195270, 1354774378,
    1379353486, 1403932594, 1428511702, 1453090810, 1477669918, 1502249026, 1526828134, 1551407242,
    1575986350, 1600565458, 1625144566, 1649723674, 1674302782, 1698881890, 1723460998, 1748040106,
    1772619214, 1797198322, 1821777430, 1846356538, 1870935646, 1895514754, 1920093862, 1944672970,
    1969252078, 1993831186, 2018410294, 2042989402, 2067568510, 2092147618, 2116726726, 2141305834,
    2165884942, 2190464050, 2215043158, 2239622266, 2264201374, 2288780482, 2313359590, 2337938698,
    2362517806, 2387096914, 2411676022, 2436255130, 2460834238, 2485413346]

private def cert3457575_1v3 : List ℕ :=
  [9439938463, 14736826, 45199558, 75662290, 106125022, 136587754, 167050486, 197513218, 227975950,
    258438682, 288901414, 319364146, 349826878, 380289610, 410752342, 441215074, 471677806,
    502140538, 532603270, 563066002, 593528734, 623991466, 654454198, 684916930, 715379662,
    745842394, 776305126, 806767858, 837230590, 867693322, 898156054, 928618786, 959081518,
    989544250, 1020006982, 1050469714, 1080932446, 1111395178, 1141857910, 1172320642, 1202783374,
    1233246106, 1263708838, 1294171570, 1324634302, 1355097034, 1385559766, 1416022498, 1446485230,
    1476947962, 1507410694, 1537873426, 1568336158, 1598798890, 1629261622, 1659724354, 1690187086,
    1720649818, 1751112550, 1781575282, 1812038014, 1842500746, 1872963478, 1903426210, 1933888942,
    1964351674, 1994814406, 2025277138, 2055739870, 2086202602, 2116665334, 2147128066, 2177590798,
    2208053530, 2238516262, 2268978994, 2299441726, 2329904458, 2360367190, 2390829922, 2421292654,
    2451755386, 2482218118, 2512680850, 2543143582, 2573606314, 2604069046, 2634531778, 2664994510,
    2695457242, 2725919974, 2756382706, 2786845438, 2817308170, 2847770902]

private def cert3457575_1v4 : List ℕ :=
  [15594352801, 27985167, 64331523, 100677879, 137024235, 173370591, 209716947, 246063303,
    282409659, 318756015, 355102371, 391448727, 427795083, 464141439, 500487795, 536834151,
    573180507, 609526863, 645873219, 682219575, 718565931, 754912287, 791258643, 827604999,
    863951355, 900297711, 936644067, 972990423, 1009336779, 1045683135, 1082029491, 1118375847,
    1154722203, 1191068559, 1227414915, 1263761271, 1300107627, 1336453983, 1372800339, 1409146695,
    1445493051, 1481839407, 1518185763, 1554532119, 1590878475, 1627224831, 1663571187, 1699917543,
    1736263899, 1772610255, 1808956611, 1845302967, 1881649323, 1917995679, 1954342035, 1990688391,
    2027034747, 2063381103, 2099727459, 2136073815, 2172420171, 2208766527, 2245112883, 2281459239,
    2317805595, 2354151951, 2390498307, 2426844663, 2463191019, 2499537375, 2535883731, 2572230087,
    2608576443, 2644922799, 2681269155, 2717615511, 2753961867, 2790308223, 2826654579, 2863000935,
    2899347291, 2935693647, 2972040003, 3008386359, 3044732715, 3081079071, 3117425427, 3153771783]

private def cert3457575_1v5 : List ℕ :=
  [8219618647, 19746687, 73743915, 127741143, 181738371, 235735599, 289732827, 343730055,
    397727283, 451724511, 505721739, 559718967, 613716195, 667713423, 721710651, 775707879,
    829705107, 883702335, 937699563, 991696791, 1045694019, 1099691247, 1153688475, 1207685703,
    1261682931, 1315680159, 1369677387, 1423674615, 1477671843, 1531669071, 1585666299, 1639663527,
    1693660755, 1747657983, 1801655211, 1855652439, 1909649667, 1963646895, 2017644123, 2071641351,
    2125638579, 2179635807, 2233633035, 2287630263, 2341627491, 2395624719, 2449621947, 2503619175,
    2557616403, 2611613631, 2665610859, 2719608087, 2773605315, 2827602543, 2881599771, 2935596999,
    2989594227, 3043591455, 3097588683, 3151585911, 3205583139, 3259580367, 3313577595, 3367574823,
    3421572051, 3475569279, 3529566507, 3583563735, 3637560963, 3691558191, 3745555419, 3799552647]

private def cert3457575_1v6 : List ℕ :=
  [3933407299, 10796675, 76561151, 142325627, 208090103, 273854579, 339619055, 405383531,
    471148007, 536912483, 602676959, 668441435, 734205911, 799970387, 865734863, 931499339,
    997263815, 1063028291, 1128792767, 1194557243, 1260321719, 1326086195, 1391850671, 1457615147,
    1523379623, 1589144099, 1654908575, 1720673051, 1786437527, 1852202003, 1917966479, 1983730955,
    2049495431, 2115259907, 2181024383, 2246788859, 2312553335, 2378317811, 2444082287, 2509846763,
    2575611239, 2641375715, 2707140191, 2772904667, 2838669143, 2904433619, 2970198095, 3035962571,
    3101727047, 3167491523, 3233255999, 3299020475, 3364784951, 3430549427, 3496313903, 3562078379,
    3627842855, 3693607331, 3759371807, 3825136283, 3890900759, 3956665235, 4022429711, 4088194187]

private def cert3457575_1v8 : List ℕ :=
  [10932467089, 34832230, 118247578, 201662926, 285078274, 368493622, 451908970, 535324318,
    618739666, 702155014, 785570362, 868985710, 952401058, 1035816406, 1119231754, 1202647102,
    1286062450, 1369477798, 1452893146, 1536308494, 1619723842, 1703139190, 1786554538, 1869969886,
    1953385234, 2036800582, 2120215930, 2203631278, 2287046626, 2370461974, 2453877322, 2537292670,
    2620708018, 2704123366, 2787538714, 2870954062, 2954369410, 3037784758, 3121200106, 3204615454,
    3288030802, 3371446150, 3454861498, 3538276846, 3621692194, 3705107542, 3788522890, 3871938238,
    3955353586, 4038768934, 4122184282, 4205599630, 4289014978]

private def cert3457575_1v9 : List ℕ :=
  [10501445341, 36133700, 131316296, 226498892, 321681488, 416864084, 512046680, 607229276,
    702411872, 797594468, 892777064, 987959660, 1083142256, 1178324852, 1273507448, 1368690044,
    1463872640, 1559055236, 1654237832, 1749420428, 1844603024, 1939785620, 2034968216, 2130150812,
    2225333408, 2320516004, 2415698600, 2510881196, 2606063792, 2701246388, 2796428984, 2891611580,
    2986794176, 3081976772, 3177159368, 3272341964, 3367524560, 3462707156, 3557889752, 3653072348,
    3748254944, 3843437540, 3938620136, 4033802732, 4128985328, 4224167924, 4319350520, 4414533116]

private def cert3457575_1v12 : List ℕ :=
  [10085037901, 42709233, 184960821, 327212409, 469463997, 611715585, 753967173, 896218761,
    1038470349, 1180721937, 1322973525, 1465225113, 1607476701, 1749728289, 1891979877, 2034231465,
    2176483053, 2318734641, 2460986229, 2603237817, 2745489405, 2887740993, 3029992581, 3172244169,
    3314495757, 3456747345, 3598998933, 3741250521, 3883502109, 4025753697, 4168005285, 4310256873,
    4452508461]

private def cert3457575_1v13 : List ℕ :=
  [1434352951, 6188676, 154323888, 302459100, 450594312, 598729524, 746864736, 894999948,
    1043135160, 1191270372, 1339405584, 1487540796, 1635676008, 1783811220, 1931946432, 2080081644,
    2228216856, 2376352068, 2524487280, 2672622492, 2820757704, 2968892916, 3117028128, 3265163340,
    3413298552, 3561433764, 3709568976, 3857704188, 4005839400, 4153974612, 4302109824, 4450245036]

private def cert3457575_1v14 : List ℕ :=
  [35055756985, 153948122, 307966958, 461985794, 616004630, 770023466, 924042302, 1078061138,
    1232079974, 1386098810, 1540117646, 1694136482, 1848155318, 2002174154, 2156192990, 2310211826,
    2464230662, 2618249498, 2772268334, 2926287170, 3080306006, 3234324842, 3388343678, 3542362514,
    3696381350, 3850400186, 4004419022, 4158437858, 4312456694, 4466475530]

private def cert3457575_1v15 : List ℕ :=
  [2120418673, 9897869, 26039081, 42180293, 58321505, 74462717, 90603929, 106745141, 122886353,
    139027565, 155168777, 171309989, 187451201, 203592413, 219733625, 235874837, 252016049,
    268157261, 284298473, 300439685, 316580897, 332722109, 348863321, 365004533, 381145745,
    397286957, 413428169, 429569381, 445710593, 461851805, 477993017, 494134229, 510275441,
    526416653, 542557865, 558699077, 574840289, 590981501, 607122713, 623263925, 639405137,
    655546349, 671687561, 687828773, 703969985, 720111197, 736252409, 752393621, 768534833,
    784676045, 800817257, 816958469, 833099681, 849240893, 865382105, 881523317, 897664529,
    913805741, 929946953, 946088165, 962229377, 978370589, 994511801, 1010653013, 1026794225,
    1042935437, 1059076649, 1075217861, 1091359073, 1107500285, 1123641497, 1139782709, 1155923921,
    1172065133, 1188206345, 1204347557, 1220488769, 1236629981, 1252771193, 1268912405, 1285053617,
    1301194829, 1317336041, 1333477253, 1349618465, 1365759677, 1381900889, 1398042101, 1414183313,
    1430324525, 1446465737, 1462606949, 1478748161, 1494889373, 1511030585, 1527171797, 1543313009,
    1559454221, 1575595433, 1591736645, 1607877857, 1624019069, 1640160281, 1656301493, 1672442705,
    1688583917, 1704725129, 1720866341, 1737007553, 1753148765, 1769289977, 1785431189, 1801572401,
    1817713613, 1833854825, 1849996037, 1866137249, 1882278461, 1898419673, 1914560885, 1930702097,
    1946843309, 1962984521, 1979125733, 1995266945, 2011408157, 2027549369, 2043690581, 2059831793,
    2075973005, 2092114217, 2108255429, 2124396641, 2140537853, 2156679065, 2172820277, 2188961489,
    2205102701, 2221243913, 2237385125, 2253526337, 2269667549, 2285808761, 2301949973, 2318091185,
    2334232397, 2350373609, 2366514821, 2382656033, 2398797245, 2414938457, 2431079669, 2447220881,
    2463362093, 2479503305, 2495644517, 2511785729, 2527926941, 2544068153, 2560209365, 2576350577,
    2592491789, 2608633001, 2624774213, 2640915425, 2657056637, 2673197849, 2689339061, 2705480273,
    2721621485, 2737762697, 2753903909, 2770045121, 2786186333, 2802327545, 2818468757, 2834609969,
    2850751181, 2866892393, 2883033605, 2899174817, 2915316029, 2931457241, 2947598453, 2963739665,
    2979880877, 2996022089, 3012163301, 3028304513, 3044445725, 3060586937, 3076728149, 3092869361,
    3109010573, 3125151785, 3141292997, 3157434209, 3173575421, 3189716633, 3205857845, 3221999057,
    3238140269, 3254281481, 3270422693, 3286563905, 3302705117, 3318846329, 3334987541, 3351128753,
    3367269965, 3383411177, 3399552389, 3415693601, 3431834813, 3447976025, 3464117237, 3480258449,
    3496399661, 3512540873, 3528682085, 3544823297, 3560964509, 3577105721, 3593246933, 3609388145,
    3625529357, 3641670569, 3657811781, 3673952993, 3690094205, 3706235417, 3722376629, 3738517841,
    3754659053, 3770800265, 3786941477, 3803082689, 3819223901, 3835365113, 3851506325, 3867647537,
    3883788749, 3899929961, 3916071173, 3932212385, 3948353597, 3964494809, 3980636021, 3996777233,
    4012918445, 4029059657, 4045200869, 4061342081, 4077483293, 4093624505, 4109765717, 4125906929,
    4142048141, 4158189353, 4174330565, 4190471777, 4206612989, 4222754201, 4238895413, 4255036625,
    4271177837, 4287319049, 4303460261, 4319601473, 4335742685, 4351883897, 4368025109, 4384166321]

private def cert3457575_1v16 : List ℕ :=
  [29379021211, 138980549, 322417505, 505854461, 689291417, 872728373, 1056165329, 1239602285,
    1423039241, 1606476197, 1789913153, 1973350109, 2156787065, 2340224021, 2523660977, 2707097933,
    2890534889, 3073971845, 3257408801, 3440845757, 3624282713, 3807719669, 3991156625, 4174593581,
    4358030537]

private def cert3457575_1v17 : List ℕ :=
  [9403060393, 46118366, 247206194, 448294022, 649381850, 850469678, 1051557506, 1252645334,
    1453733162, 1654820990, 1855908818, 2056996646, 2258084474, 2459172302, 2660260130, 2861347958,
    3062435786, 3263523614, 3464611442, 3665699270, 3866787098, 4067874926, 4268962754]

private def cert3457575_1v18 : List ℕ :=
  [5681859475, 28173372, 235144824, 442116276, 649087728, 856059180, 1063030632, 1270002084,
    1476973536, 1683944988, 1890916440, 2097887892, 2304859344, 2511830796, 2718802248, 2925773700,
    3132745152, 3339716604, 3546688056, 3753659508, 3960630960, 4167602412]

private def cert3457575_1v20 : List ℕ :=
  [12556265005, 65312941, 301702513, 538092085, 774481657, 1010871229, 1247260801, 1483650373,
    1720039945, 1956429517, 2192819089, 2429208661, 2665598233, 2901987805, 3138377377, 3374766949,
    3611156521, 3847546093, 4083935665]

private def cert3457575_1v21 : List ℕ :=
  [3905176855, 20484586, 42509422, 64534258, 86559094, 108583930, 130608766, 152633602, 174658438,
    196683274, 218708110, 240732946, 262757782, 284782618, 306807454, 328832290, 350857126,
    372881962, 394906798, 416931634, 438956470, 460981306, 483006142, 505030978, 527055814,
    549080650, 571105486, 593130322, 615155158, 637179994, 659204830, 681229666, 703254502,
    725279338, 747304174, 769329010, 791353846, 813378682, 835403518, 857428354, 879453190,
    901478026, 923502862, 945527698, 967552534, 989577370, 1011602206, 1033627042, 1055651878,
    1077676714, 1099701550, 1121726386, 1143751222, 1165776058, 1187800894, 1209825730, 1231850566,
    1253875402, 1275900238, 1297925074, 1319949910, 1341974746, 1363999582, 1386024418, 1408049254,
    1430074090, 1452098926, 1474123762, 1496148598, 1518173434, 1540198270, 1562223106, 1584247942,
    1606272778, 1628297614, 1650322450, 1672347286, 1694372122, 1716396958, 1738421794, 1760446630,
    1782471466, 1804496302, 1826521138, 1848545974, 1870570810, 1892595646, 1914620482, 1936645318,
    1958670154, 1980694990, 2002719826, 2024744662, 2046769498, 2068794334, 2090819170, 2112844006,
    2134868842, 2156893678, 2178918514, 2200943350, 2222968186, 2244993022, 2267017858, 2289042694,
    2311067530, 2333092366, 2355117202, 2377142038, 2399166874, 2421191710, 2443216546, 2465241382,
    2487266218, 2509291054, 2531315890, 2553340726, 2575365562, 2597390398, 2619415234, 2641440070,
    2663464906, 2685489742, 2707514578, 2729539414, 2751564250, 2773589086, 2795613922, 2817638758,
    2839663594, 2861688430, 2883713266, 2905738102, 2927762938, 2949787774, 2971812610, 2993837446,
    3015862282, 3037887118, 3059911954, 3081936790, 3103961626, 3125986462, 3148011298, 3170036134,
    3192060970, 3214085806, 3236110642, 3258135478, 3280160314, 3302185150, 3324209986, 3346234822,
    3368259658, 3390284494, 3412309330, 3434334166, 3456359002, 3478383838, 3500408674, 3522433510,
    3544458346, 3566483182, 3588508018, 3610532854, 3632557690, 3654582526, 3676607362, 3698632198,
    3720657034, 3742681870, 3764706706, 3786731542, 3808756378, 3830781214, 3852806050, 3874830886,
    3896855722, 3918880558, 3940905394, 3962930230, 3984955066, 4006979902, 4029004738, 4051029574]

private def cert3457575_1v23 : List ℕ :=
  [8812836943, 47660398, 313468090, 579275782, 845083474, 1110891166, 1376698858, 1642506550,
    1908314242, 2174121934, 2439929626, 2705737318, 2971545010, 3237352702, 3503160394, 3768968086]

private def cert3457575_1v25 : List ℕ :=
  [24638972167, 136798579, 426140767, 715482955, 1004825143, 1294167331, 1583509519, 1872851707,
    2162193895, 2451536083, 2740878271, 3030220459, 3319562647, 3608904835]

private def cert3457575_1v26 : List ℕ :=
  [49125708403, 275996604, 577106040, 878215476, 1179324912, 1480434348, 1781543784, 2082653220,
    2383762656, 2684872092, 2985981528, 3287090964, 3588200400]

private def cert3457575_1v28 : List ℕ :=
  [54907055083, 315159439, 639803371, 964447303, 1289091235, 1613735167, 1938379099, 2263023031,
    2587666963, 2912310895, 3236954827, 3561598759]

private def cert3457575_1v29 : List ℕ :=
  [47835806989, 275932647, 606460203, 936987759, 1267515315, 1598042871, 1928570427, 2259097983,
    2589625539, 2920153095, 3250680651, 3581208207]

private def cert3457575_1v30 : List ℕ :=
  [15617144581, 91753029, 445815081, 799877133, 1153939185, 1508001237, 1862063289, 2216125341,
    2570187393, 2924249445, 3278311497]

private def cert3457575_1v32 : List ℕ :=
  [26620300393, 160175897, 549539693, 938903489, 1328267285, 1717631081, 2106994877, 2496358673,
    2885722469, 3275086265]

private def cert3457575_1v33 : List ℕ :=
  [25488526111, 154994187, 562008855, 969023523, 1376038191, 1783052859, 2190067527, 2597082195,
    3004096863]

private def cert3457575_1v34 : List ℕ :=
  [28437799969, 173507614, 586405906, 999304198, 1412202490, 1825100782, 2237999074, 2650897366,
    3063795658]

private def cert3457575_1v35 : List ℕ :=
  [3505215577, 21656606, 61332314, 101008022, 140683730, 180359438, 220035146, 259710854,
    299386562, 339062270, 378737978, 418413686, 458089394, 497765102, 537440810, 577116518,
    616792226, 656467934, 696143642, 735819350, 775495058, 815170766, 854846474, 894522182,
    934197890, 973873598, 1013549306, 1053225014, 1092900722, 1132576430, 1172252138, 1211927846,
    1251603554, 1291279262, 1330954970, 1370630678, 1410306386, 1449982094, 1489657802, 1529333510,
    1569009218, 1608684926, 1648360634, 1688036342, 1727712050, 1767387758, 1807063466, 1846739174,
    1886414882, 1926090590, 1965766298, 2005442006, 2045117714, 2084793422, 2124469130, 2164144838,
    2203820546, 2243496254, 2283171962, 2322847670, 2362523378, 2402199086, 2441874794, 2481550502,
    2521226210, 2560901918, 2600577626, 2640253334, 2679929042, 2719604750, 2759280458, 2798956166,
    2838631874, 2878307582, 2917983290, 2957658998, 2997334706, 3037010414, 3076686122, 3116361830]

private def cert3457575_1v36 : List ℕ :=
  [1556671939, 9646029, 451962441, 894278853, 1336595265, 1778911677, 2221228089, 2663544501,
    3105860913]

private def cert3457575_1data : List (List ℕ) :=
  [cert3457575_1v0, [], cert3457575_1v2, cert3457575_1v3, cert3457575_1v4, cert3457575_1v5,
    cert3457575_1v6, [], cert3457575_1v8, cert3457575_1v9, [], [], cert3457575_1v12,
    cert3457575_1v13, cert3457575_1v14, cert3457575_1v15, cert3457575_1v16, cert3457575_1v17,
    cert3457575_1v18, [], cert3457575_1v20, cert3457575_1v21, [], cert3457575_1v23, [],
    cert3457575_1v25, cert3457575_1v26, [], cert3457575_1v28, cert3457575_1v29, cert3457575_1v30,
    [], cert3457575_1v32, cert3457575_1v33, cert3457575_1v34, cert3457575_1v35, cert3457575_1v36]

private lemma cert3457575_1 : Check 3457575 6860672 1 0 600 :=
  ⟨cert3457575_1data, by decide +kernel⟩

private def cert3457575_2s0 : List (List ℕ) :=
  [[376323645025], [979629256345], [1266583909681], [2579776308217], [2704755151489],
    [3515767121473], [2806211764201], [3070273693777], [2460499369249], [6057477998809],
    [1461883240009], [3690504327121], [2386594688617], [7971528905401], [1911243003073],
    [8447205346681], [9483625020817], [6666510033433], [4427757253345], [10553941811089],
    [11009680484521], [14447832197497], [9077301504361], [10706888732881], [11547039755593],
    [8392933505953], [6499843216585], [18849751098961], [4148434145257], [17235584906305],
    [14423240109697], [3437031205417], [9046727748145], [19591393173145], [9497277173089],
    [32385088877209], [21706500448897], [20697058324801], [439842910009], [39492480556273],
    [25654442068681], [9567307447129], [11148207185881], [18909175727209], [32508625984441],
    [51744488688577], [5970485584129], [53677854098833], [19858951793329], [23899426549729],
    [37907462498569], [46925676755065], [50371608671929], [8641242480337], [36479623883041],
    [32252008753753], [30690629756401], [40372985860945], [29076806342713], [14402203779577],
    [23073658356265], [23812084306825], [71234377516441], [85730040298633], [38493326041897],
    [80444904875137], [72821011750465], [16350837475129], [96551479091185], [10920478525129],
    [73802358565465], [38894377798513], [66923944143313], [32207227089337], [99925320286585],
    [130264379847313], [130053989927137], [99849792096025], [129542078285065], [46637538203569],
    [19993817827177], [160769633345905], [15188731954465], [160252045238689], [148889963694169],
    [39918958195945], [158312562592057], [29398555925569], [105271219577905], [126544070707297],
    [81022343437153], [], [120207469279537], [167127294619921], [13081389166585], [23722099254985],
    [58623244743769], [227005902170785], [86873898219625], [9001494823681], [210780585623929],
    [240899968069801], [59579731546033], [82542370183705], [152207642440201], [31288925811121],
    [163152930539665], [230420647755385], [223600239687361], [166807584066889], [225552028072153],
    [282005894902177], [13018732073161], [243582620786665], [46391425264441], [177024682657345],
    [91844390709889], [63072229794577], [128435637919585], [122179978826281], [92759714844289],
    [343804878231097], [30527997748561], [67698375718609], [157610520297985], [335944735014313],
    [262771903014169], [356724672294409], [253442055744433], [143489748331177], [258292602004225],
    [9390835746241], [24184900663993], [438167638360945], [418733587374625], [167447263038961],
    [326833521558865], [107330988185665], [350516869174657], [495408308253745], [28340966902681],
    [70222765189513], [486597823940401], [12991764052777], [452421785878009], [541815285059905],
    [290501138199529], [281049653969353], [92334881936545], [527078712836569], [546067905294505],
    [99010594471057], [577619660809441], [168468656348641], [372840738542737], [110103333743017],
    [475950909513145], [183960814536145], [72519962278945], [253285583561377], [52770449214409],
    [643907401618417], [26775129718081], [], [239386408878889], [443707405022257],
    [160531555116169], [544494159788953], [239097463370905], [497889435951241], [165171750508561],
    [89233498402177], [382908764428321], [298757644455241], [519741180793201], [385177425092353],
    [15498609465769], [170153210599945], [238665796460257], [744381133706521], [733900652726953],
    [375745379333497], [436843983806569], [122568876996817], [63357470230129], [5217730934233],
    [919500740980825], [337130917202161], [133199455858153], [824128360243705], [377966576125969],
    [292371556669321], [258392022379105], [838415392687921], [760386269694481], [765353344071553],
    [149746071258601], [658879883442889], [208791213964633], [482006844962977], [681772596847177],
    [1047852494865361], [37086224359105], [282794796991489], [311977721187961], [915024370172953],
    [916502672774881], [692998106507017], [402725879564713], [744905843638129], [302889888399433],
    [917784961547977], [1341633894121], [452042274750505], [498393623664793], [88769258046817],
    [1107147894886297], [1069094192314417], [55888987144513], [111742377645625], [243985038370849],
    [633072226239697], [175973373174121], [387094852633345], [303223837141417], [557064328712113],
    [767311525764577], [1216744871226121], [355108897095601], [345656953689529], [94836195929809],
    [219900108131185], [137285854300321], [884770655468857], [142500260052289], [402481044377473],
    [999692604829201], [369644519347297], [62080895898265], [439902238845481], [1477595259312121],
    [273840900557041], [716948999825497], [968389036458913], [1355116046919025],
    [1108001362427833], [276948014520841], [1142804393760025], [454782194142433],
    [1600536347384497], [462044174040721], [111472856333569], [471221261030329], [10851303996529],
    [1224009664896217], [1116570531276121], [172248764236345], [], [798957952946305],
    [1709243825002489], [725065388346673], [213914898238513], [356862641722921],
    [1733797771758841], [863096638664833], [1966910467012417], [1108420433930185],
    [147824505488089], [1277740975501129], [953916470015185], [742379757459625], [155919132106897],
    [641358638544049], [1665534039064801], [594834023790529], [269323094748601],
    [2098801818104785], [301064495757385], [2214033764857633], [715629161435809],
    [410051504387017], [468836435219281], [1738520818285033], [104904109705009], [],
    [1723750209517153], [1177285937977393], [680226420326137], [1021184732926081],
    [756592074923065], [157503168629329], [924719236522273], [2243051652138457],
    [1088104275013705], [2329252451568745], [2363166117331393], [216112601760145],
    [85522579843249], [1745575967214049], [2028084006470521], [1972124352685345],
    [593367462241441], [2053314193108825], [978168237613033], [], [2096218554750337],
    [2010659106825001], [516354744327049], [1259629576476001], [1947188926655881],
    [1486092695018545], [344166613164097], [2710460796027193], [974903032357609],
    [185318076381385], [1946463891126457], [2920546341258433], [2803137771981433],
    [1900072288616473], [2510804166834913], [1290127449229849], [2188906007461897],
    [745683314467705], [122113667718145], [519325984073329], [2365935456573001],
    [1753096935038497], [126406393927369], [1951426320360529], [491769191345977],
    [611115375391993], [2898156332234281], [], [2854100032299025], [2468885046294313],
    [1869404614954561], [1209695831823337], [950140508283217], [2276301311323465],
    [3372721556658289], [3021781203380161], [2861965209437305], [2807064970337449],
    [1474371189054217], [1287776392065049], [105500857551073], [2400614665127857],
    [1854899181243001], [3346444368442321], [1361637494528113], [1616163099919177],
    [1353605460214489], [2877760934070361], [1763121372622321], [], [2114146177985833],
    [1384356744151057], [883926794658865], [1610717049595489], [3399739981021537],
    [3153178665751945], [1573751607260689], [50707050138169], [962001878734417],
    [3390844000218457], [1330388956418521], [1886255778772153], [859818228681985],
    [1542843503305849], [1602213240666769], [678572408809441], [22672270869769], [36246700423345],
    [1056908028201217], [3035707541434585], [2168378337910105], [564575588029129],
    [4053907966176241], [1231071587739265], [1379161316966137], [], [1593611365824817],
    [1898481465087385], [412293554173849], [1633560728371081], [1445103316335097],
    [955475849083201], [3686928146679025], [1771998749449633], [1371167068754209],
    [3663879721795537], [1676467490868673], [3642711319316905], [1753681819085713],
    [2628304322212273], [4327468656105241], [2338666636957873], [2143823787373225],
    [48092901871297], [4455764548916329], [3466822509851977], [1638575494114849],
    [1314383970876913], [], [1139313473541697], [1408064975688073], [2714393860331929],
    [3853146919187809], [1225077543095689], [2602444253583121], [3190885891376377],
    [1041617876459137], [302627112277825], [1279271842819897], [4853297141142217],
    [1075576393353817], [1693309848151921], [2881419981861385], [2494576708968217],
    [284228556667537], [4224757273169065], [1523081949804217], [2965729390985065],
    [1341710654185177], [3939660124623649], [3330653361400993], [3387954979517785],
    [2080768892568817], [4889517572456761], [4520722133273953], [4300485546212449],
    [2984849088863017], [1689803218175617], [4639683616749289], [4303598992548553],
    [4426937268764377], [4933889098098505], [3344282906889937], [3800567067600313],
    [1137948438202369], [5112572633296561], [56744958051337], [5298436668754969],
    [3683238765801481], [4027546620879025], [2775733701256057], [4557708752589313],
    [3243121751742913], [5875011857884777], [1102371927349969]]

private def cert3457575_2s450 : List (List ℕ) :=
  [[2293263896871841], [4873089555239881], [4853220828905809], [5175529887179497],
    [3063476005696825], [265557456234745], [2497431973293841], [702102864318001],
    [5868170778521497], [5559380718859873], [5056241465604601], [4256583997141993],
    [272337874872145], [6253001853562057], [4404851138283865], [1911965722124617],
    [4407436848743785], [4837340778628609], [6140564207808889], [1531138771297201],
    [79575112853473], [559064291321353], [5977614742803889], [1322906329933249],
    [2919781260257137], [564363406437193], [4307755731746977], [5328490076378353],
    [5019501815367745], [420680816807065], [3545387531968273], [4359677507161129],
    [575947177776697], [1952015183908585], [5316192629896945], [1902111443930785],
    [62361931456033], [6337450998075097], [953788522804081], [5610561234735313],
    [1584859829353657], [7017690619407361], [3982061098838905], [4954397267620009],
    [1821108182375569], [1889832438707737], [1877376111916945], [817064701298089],
    [3629270170577593], [62551887508081], [6766478515502809], [], [2905297281491281],
    [4735191046807105], [3887942683852681], [514605805597537], [5777177100551065],
    [2011686313696393], [4474934418738481], [4767835652834089], [4974030851808385],
    [5331033479709265], [4800848705485297], [1061476889610913], [2692064462725153],
    [625487720499529], [1150342626852457], [1245495364729537], [3349102264020145],
    [6548427687870745], [6602965615247641], [5820962403085177], [5110909629388993],
    [2960440798305745], [5803489320506953], [2463385479994585], [6194933975680033],
    [6170556240467401], [451833494503921], [3138766936385617], [], [7215640604721457],
    [5379151905704209], [2113551334916857], [5232703999163521], [2299592142650689],
    [1132051030215481], [6425612180319433], [3231273236450593], [3953092933900249],
    [2170268217004177], [3615517562620081], [2442944538062089], [3970912117359841],
    [7102851633705337], [1149574111342849], [2030252422178665], [2021555126386129],
    [1636336048945393], [1516235905417705], [6916611565666297], [7926078040775977],
    [3836931194594833], [3186753155733601], [5341305188756785], [5929983498009385],
    [1589268523309633], [8446800524889145], [8464294623588697], [2833530340359073],
    [1870196554137817], [4732756311040369], [8843524221142225], [2933025759312529],
    [8063904882629041], [4191788956280329], [7025276514001945], [8180740038955273],
    [7363698588655993], [6480283501894849], [2937263101976425], [4066250677355473],
    [2190281785031497], [8302632610247713], [6104719256967841], [1855587942709801],
    [2823448624435729], [6435684915224473], [8039431556946529], [156122849274265],
    [2045889076916473], [3119632487012929], [8554240054301497], [9651891719269201],
    [645353873027785], [8252209964993881], [374604658802209], [1176736829584489],
    [6427780140047881], [3161169811010329], [6372247376461321], [1362415022377393],
    [4746351367551121], [7785772849854145], [2974355463408313], [1018689347417041],
    [1900925674069873], [3993474613144537], [9376862745200473], [4771735518940393],
    [9143589727114561], [6232362098588713], [1776515465213233], [2604746987666017],
    [6530885711497489], [736073003313961], [7796501370751057], [7927805746322929],
    [8159382752129881], [2360904033062305], [966575252135281], [6911214210374353],
    [5397743621351017], [2457338637259705], [6852298101034753], [6031493377903993],
    [9066992509450249], [2502206995982305], [5941588889480929], [6402476682957577],
    [7669791858060433], [6259989225355969], [11057839051943641], [4426615322536993],
    [337590581007937], [7219052446787065], [7978552428428305], [6912081498190489],
    [3633246442276489], [7967285768497], [217104713232889], [1045468479774697], [790783581438289],
    [9914547897144049], [4174158499061977], [3455835478335049], [2894300075889361],
    [8832457978835305], [5340582649923265], [9066614151198889], [10050351959752417],
    [4561836649361689], [2409959709958321], [4001928279523177], [7962105238468681],
    [10638512162424025], [4395962972970481], [4161264781768513], [3326665874560129],
    [1620955062910249], [7782062733957937], [8417674496014489], [12048466996162609],
    [3717912538714897], [10151283195341305], [11538058916940097], [4421977978266169],
    [12324808925559121], [3013670282570737], [3254069408430025], [2691208354715425],
    [3404569025296969], [9648165187496377], [3518116826278081], [2506850481949441],
    [8788016406925993], [4765829358876169], [1727214044043745], [3919108092887833],
    [10963835003316625], [946192632925609], [11908432183389817], [11211852655233025],
    [10473563782783345], [12558072819845593], [5739106007631265], [4305705173316433], [],
    [4740113622036985], [4184258772323881], [2774466923381401], [10266151351356001],
    [10493005567287337], [10295088290050945], [6893916136230457], [135656776184809],
    [5563689101769889], [6063187590083545], [10733327048996425], [7021662673926001],
    [12504822303848377], [6243698069553073], [1653972658079713], [4458730526389681],
    [7362429423249577], [7580627473333249], [12248594846076865], [2166725286574369],
    [703761254406601], [1041738378848569], [6119684354387497], [1032737914916881],
    [5487422113837873], [1710434825614945], [3872558585414497], [5274369210662809],
    [6972928561132537], [719939049753145], [4822569714751057], [8402972809822153],
    [9222325913514145], [12485971295483425], [13478544262963153], [7110465491786089],
    [6670076566242241], [4121715725213953], [3490734697318153], [14331822851074273],
    [13355977311305737], [3367896552422065], [4187309529144577], [4825470125857393],
    [11140182852375769], [13705718557563553], [8893368800774233], [7306246703733745],
    [464969626663489], [555048541287985], [5664832647484513], [4339311067542169],
    [6716300411447689], [4599548553880825], [4733746878634297], [12291086346361177],
    [9400896020787673], [14159420123237737], [6468373711325881], [9798948943256833],
    [704395698660265], [7493271076961305], [15223958139361033], [10480450132368529],
    [8112823117927849], [14499278964782953], [], [769756019421217], [10629549704558833],
    [7115692872040273], [15879593385713977], [552880852352065], [7509700458869521],
    [9702923359977865], [9401438846668441], [12078529191238753], [313845429098137],
    [11640086346864265], [12381573147894313], [14405346855763009], [16529750703190609],
    [13148610871663825], [14406628361483881], [9701299954956217], [1169678376666817],
    [10026134081158009], [2370503111086249], [12597706682265745], [6166026643798297],
    [9947164475391121], [17250767334106297], [5869550833077097], [426606618755281],
    [5198569446902233], [887360795842849], [2998540766897569], [14238102015729385],
    [15941806248979777], [5455884032278657], [14872992362383609], [12426314035324465],
    [833646218445193], [7240291264609945], [3901349593950457], [14709442439372113],
    [10865926513773553], [15707247494810569], [841994842725721], [819522401753929],
    [6605885851807345], [11783921647851625], [10709736451092649], [8627600944091281],
    [17531874522178225], [10419141441555937], [1738255121926153], [2601525127994257],
    [15528260865209977], [1516329831889921], [7316313867198649], [15217499081408545],
    [13380909618041761], [1368544759272025], [7891112223649105], [10654047909714817],
    [179342794030585], [12871187814025609], [14404749046759777], [5378046517302577],
    [5826204096729145], [401705082984169], [5227782119147761], [6423435936512713],
    [14523507349283929], [8619218674681417], [18656601410186353], [4409789275345],
    [10497372032868985], [14072604002828257], [5668171797237169], [12286467853029289],
    [2568517285801081], [13774996232544769], [12999956727821761], [13304590123322473],
    [11333981438214217], [15040718980886689], [5820531092134489], [9262485804725305],
    [810343235188633], [11755995350973793], [17847083850801817], [807448008106801],
    [16803267557930257], [3221523909962305], [18788230386901153], [18658570131676705],
    [15511082270927689], [5653657541623153], [10512827344988881], [655148877298369],
    [978465423002233], [18937426525318825], [4094410387892761], [14106069718314265],
    [11758871802498313], [6564926227826041], [3216542141571841], [5518666910377921],
    [9113950336639417], [5714087158014577], [1639178036022985], [15765335781733873],
    [10311911124501481], [15298609959206713], [9539332007964457], [16379434074872881],
    [16161509597978209], [13949800723092121], [13259734405134985], [15847814998215721],
    [20896614642201217], [15458543949118009], [18036208586070769], [1291282035204313],
    [20780698187793001], [11601476515817473], [14238703897236601], [19245199145660185],
    [14085098743009969], [7602231898357249], [12341333036377705], [19486615107538801],
    [8080309191429193], [5048234756289241], [8133477453564193], [22001336506903753],
    [6964938286822129], [22257736945096273], [5446496857113217], [8260759255070713],
    [10618433784651913], [21282729235116697], [14308019479356721], [11279716814503297],
    [21048554406711361], [17260216719484105], [14642107345191457], [8605160208024649],
    [18464152990861777], [6915232683071593], [17277082322489785], [9700261869233857],
    [19161541728013177], [12452492425349401], [23321152908665569], [14481569688280033],
    [1507041082509745], [7398525260312185], [17951052799004113], [19769027622673993],
    [21452300951194585]]

private def cert3457575_2s900 : List (List ℕ) :=
  [[21375700377862561], [23138955203314417], [10225878840776017], [10773559539961921],
    [4812557152556929], [18563911884439801], [19461955880969521], [18228114388947865],
    [23007547332126601], [12508522969438513], [5673002094634369], [13387892235032377],
    [11055276643046089], [5387388301062745], [21394478475093793], [19687057946633689],
    [3625209587626345], [11616167403222457], [18074311916972713], [17500828764306697],
    [11355547407736801], [14317673437528345], [13190754555982345], [7774603568498857],
    [19629520544360809], [474866492762065], [], [17788852505838937], [12840013166110777],
    [3943961965035049], [6837715765070473], [20359862238801049], [19584894682882441],
    [25361762843814697], [21014871949205377], [4044760640241985], [9717834249770737],
    [4958258746569049], [66976621485385], [21001151920346737], [13667091808148089],
    [23041476846445489], [9284720626775065], [9940914477639193], [11752139973227785],
    [19333401253590961], [2290820832910249], [4304645537498305], [3291726600005737],
    [17744469373122337], [3700140746710945], [6593048050593625], [11613848107082185],
    [23793465865984489], [9568228116190273], [8670004326150961], [18334862462819425],
    [16803057180204385], [6292277176288561], [19467414556493329], [18327658212053545],
    [24570988366422265], [2761911436021825], [8695185088752361], [8200785697450657],
    [3723726672563785], [14708633489804497], [12895428201384193], [21951621726068089],
    [18650891896684969], [11019100033590193], [14208421846713097], [7397263528080817],
    [14087325039901585], [23775711374647417], [8178881094387457], [20793070292830393],
    [14625020520738001], [19337454806703193], [19019210527615945], [22755730837631041],
    [16883778378435601], [17188474815432241], [5628322095863689], [11158217955698785],
    [5009083793214049], [16012342273210897], [6518413913100073], [25579599508175233],
    [9010325894944825], [17727788456855377], [5577693527533273], [14371931087661265],
    [14593943112003433], [22088183447808001], [19827247554528937], [19559552673590929],
    [11626715688879385], [5217826207609825], [22164345969615625], [13646627376818089], [],
    [23990369837493097], [25988832944402761], [9395216318945497], [18807869033989465],
    [5465337496292593], [11245559165913985], [20605406806048273], [19963732057281073],
    [1781168259844489], [25159151176691353], [5374639917943033], [4441625904463081],
    [22582859740634353], [25316992025501641], [18552109658406817], [18453995403386833],
    [4923537352569793], [11264620571652985], [25344266896054441], [6080864159445529],
    [11820320031249889], [18655231784195809], [15475964773716625], [7016083480427713],
    [22935723446322361], [13336297749510865], [12580207630480201], [], [15298919039458081],
    [19010569610003401], [10945698720431089], [28485104105830993], [1733892597894889],
    [6743308202356729], [12127914183359113], [5900454055804825], [17273175555531145],
    [17782855488482881], [18476547017955673], [22744682102765089], [25383580086115177],
    [23351899817401273], [18063274385433793], [24846617427307009], [14303531776594609],
    [317426236867297], [30705860718976225], [27329943284934937], [19279098375519121],
    [25652407959407017], [14712757045127545], [], [8553186511535977], [5766667080224881],
    [29177813453459233], [26336692144373329], [26329127127918313], [28030094433810745],
    [18752636219118073], [30549983188635433], [23750207885196049], [21907140308843401],
    [4916776716336481], [15854583611838817], [32237864531285377], [30223854466479337],
    [20380802572117153], [29818704415571161], [27289244067904633], [21574913437610641],
    [33128818102313905], [27050425592814601], [10718362620565729], [11960651723079433],
    [22088404192575145], [27152776740384889], [6464866429022977], [24904441594821073], [],
    [9786886100984737], [3244960334612569], [23899728321612625], [28075572004011817],
    [7125724525830193], [15450549093574297], [17033978004298849], [29850869399027353],
    [13009001096632369], [32077289785316905], [18140173315718977], [32685100007310313],
    [32347190880311761], [6748415679607489], [33506923640676097], [25961117681747881],
    [3209675185197745], [11741298418411273], [25141833754844953], [12465728101372129], [],
    [5970585564715201], [3133846067756473], [34217078468080849], [25534260254481313],
    [16702743209449561], [28877198362351561], [18586224306640513], [21886025884199305],
    [31714105239025249], [21021185733292897], [34651031903617177], [4182403984323577],
    [16112477641193041], [16660946156350705], [5587049033484889], [18547590661121185],
    [21067114575647521], [30175747560939889], [3244332226254265], [32522976902784889],
    [30919417643848873], [3606111245813137], [14302016913849097], [30278378669718553],
    [7161843067541473], [2992302188314633], [], [1392405215301721], [10664778354229705],
    [13438711968450289], [34809309393790777], [15169818271916929], [12500599816095793],
    [17578530862956937], [2715201841690777], [28717509077430169], [4428240107059753],
    [36483110002025209], [31165594292701417], [5056321621237585], [1139340761163505],
    [3957058367008969], [13765069742507737], [21365998396056649], [37444878211668625],
    [37422096359725489], [12314684602559713], [15061254658724377], [24470140530797233],
    [3664955475558289], [23746540580816569], [31743617538476497], [26332780759520329],
    [9078973759621321], [20382463208015593], [27404121695809], [5265881846521729],
    [27446429626634905], [18581448520121185], [37577355889340809], [21195682476388369],
    [3947897175432577], [26000162803102921], [37920582809526049], [10096519795272265],
    [34905151996223857], [2785742193753193], [9056943741751489], [35083060546561537],
    [7605697047306385], [1341699528532705], [29733911960960737], [1657099338600313],
    [2504046575148985], [2847502164249193], [9108479653940593], [9855793037413153],
    [16063029336204889], [18408293810156857], [35446075543981441], [10517950208066857],
    [38881144477819153], [24905930331252361], [33892595830090513], [34971362890779433],
    [10190013635082553], [9572679876202225], [7846386618107593], [27196616913666721],
    [27209833402672345], [30033720070872649], [24826985830976185], [26196942267034369],
    [13884039199120249], [17442020748553873], [37661306141774857], [6757518642384865],
    [3881691482023081], [21841273940587897], [34342598343033601], [16846302412767169],
    [34137856228323025], [9007038487699825], [17213704766559265], [40757379040565305],
    [39818309585806657], [37712275950907897], [35672265364757545], [30372430750616113],
    [1167647407331089], [12114363594490153], [14640265752075577], [26877760148130121],
    [26938587715514305], [30926625925943929], [23065903626527401], [42399494625147313],
    [35093699228697625], [40969272091894753], [1258665179130649], [1692564211413169],
    [22291164187506577], [15066729084907009], [34392277779614401], [34480967817490801],
    [27760185046769881], [4623169121742937], [2786155831204849], [32345714351244265],
    [42555620349776257], [40312595834150953], [3563946640367377], [42813183058354225],
    [31629068173312609], [13453369511501449], [33560939899692817], [42629063635399225],
    [35924441128732393], [1315348590866257], [31569379532431705], [43017686649331105],
    [39744518708774689], [42031476007857769], [23533538189293753], [11560322809212817],
    [17097075636166153], [21262949099036641], [], [18345382020247441], [25298549363930881],
    [37144107927289705], [31610668793310577], [8111160971956825], [14520117879591505],
    [18362820030136825], [41808430258247953], [8831194184505241], [19316960007915673],
    [41987641198413049], [41695699876977025], [3183098825404993], [37059536997655273],
    [37776226945331185], [34620946320854689], [42080331490954273], [23276005998122713],
    [36963301818237289], [19643253092593849], [12474083910601921], [13034942659772305],
    [15965631910050073], [33029411614298545], [40776824610644905], [13467962574729337],
    [7283237145271489], [], [28087262548560745], [26360066835569353], [27907753980531697],
    [30313042146301249], [3396910537220737], [34074987687180025], [10208762131111561],
    [36461733718892641], [21352490479957129], [14090507144075281], [43864497468442873],
    [27200529954567745], [6556254688128337], [35731639913826505], [30041346928410481],
    [39098498452814953], [27593406075551161], [1573832582255041], [7295632626326281],
    [25882951371421465], [], [47207108525439145], [47514084880313089], [1635742929454009],
    [6883581771379921], [9555537882861169], [25465097811279577], [25976794153335073],
    [27488411261659297], [13112333249111281], [47093155682239105], [14214227706757417],
    [36278262499178593], [12586128645350497], [9759488286634033], [37245331896390673],
    [13762783021710889], [6800369391422785], [22519948106274505], [31462959517055065],
    [14170785806297305], [34016585235296977], [47878569069089209], [27757877463089017],
    [40202495439552913], [40503072586682593], [39306736898808601], [35513645892854281],
    [50730383777533561], [18145464976445953], [50407066089937105], [32883410683425865],
    [5198021867815201], [3474415068962137], [13056351798349513], [7306356072550993],
    [42751723487665657], [18122665210694929], [25453745152701025], [44337565028293729],
    [37128624868540945], [21906202107456553], [47310868899525097], [11789398410009169],
    [48474869505354841], [22845347254040065], [44210525008982953], [29693889008995249],
    [9964519951516441], [], [17847869267252233], [40171696596250033]]

private def cert3457575_2s1350 : List (List ℕ) :=
  [[52950669989488249], [14778222539435521], [39856637058403441], [13410300099637321],
    [40227032388997081], [13654648034766241], [13786853983014745], [34853319198545137],
    [22246692953490745], [15512649451586689], [21262259087274001], [48404637897106825],
    [27779342480661145], [44074280073581449], [28832924185522729], [382115537690617],
    [38489689719137593], [30013381269426673], [25218626693362465], [4716009336352369],
    [45841148554901761], [4982869550009209], [51975245437802665], [44014077457142497],
    [33912629043558313], [], [45760733500983745], [4442579797954009], [10365153368165665],
    [6218093432584393], [31921759511979601], [47231356596165433], [24632849859372793],
    [55011237160290577], [42675526833833521], [5235789469919641], [49700048573536609],
    [19578895682745649], [34536854463188353], [33654027275629801], [4579622261857873],
    [8668509001732849], [17813730910081441], [36742785116294689], [54925128067263193],
    [20498475693237097], [12567588883067833], [24595943175430849], [8439632609295481],
    [31987778754687913], [46787893472940721], [19344881917324057], [2541465967162513],
    [5340447892742569], [12017239475709121], [24404375986054249], [37997704595750353],
    [25613803776131401], [11954290828921633], [1008232708266481], [29812687695849553],
    [2387213023084777], [14452573067086465], [14138934169975081], [4114005179910961],
    [52848279296651401], [42198333198632329], [28112211708032065], [23280435216062545],
    [12062841364909513], [42716301402204121], [18649070350861753], [43887623380298689],
    [51501300409188241], [28752612986313649], [58149480491825161], [8832577722149089],
    [10028040651212041], [56790230320723345], [], [23262956175221689], [29382314430611665],
    [55765312882924657], [44920642423111129], [21605202079749721], [52723783773909121],
    [21860588966137], [694280947562593], [54339553129078369], [43733061270514825],
    [50733811271116081], [35847869088890689], [33797351453201209], [18471658906257385],
    [22003265402791921], [2549008826331553], [35160903491489905], [57436089482832577],
    [50635552479083017], [4515937185934873], [9594266917633033], [20020063605414577],
    [20092940898758521], [52905607527400897], [3868529992430185], [51104043706094545],
    [11142027576029041], [57341475913318561], [32494842700996945], [23815811601664057],
    [24785203202432833], [54177716384917033], [261597964526233], [60097650297982561],
    [33375006745319833], [50810481286928425], [35608377669435217], [15929410325237449],
    [20648889610307929], [9422921050283425], [21882634107648289], [12263059825427785],
    [17233870161566161], [6917182354132417], [3118840466620849], [2053713310688521],
    [56559832653412633], [53917964205717169], [54196577556766609], [28477761550747393],
    [28237460152440769], [3175873088147161], [38397798422263201], [55521154962554713],
    [20479753426066633], [3319112840048113], [41134517191956457], [1193150315102521],
    [58453107346271041], [27274427123780737], [13309099643311657], [45653500745489545],
    [48555598643484001], [22710014212348945], [46932590199394345], [34176371615426641],
    [52578276365394673], [18387179389082713], [51894232250165665], [1902969503642737],
    [10793403612344785], [47362315831379065], [22360214251198633], [48754664872326409],
    [34497970217132257], [62368487896741129], [966600776661649], [30129800409199105],
    [42130832841519553], [6976714718098537], [8979419690304073], [17022727848637657],
    [26981012722138201], [62143629295778761], [229415423392081], [6909882887195713],
    [8527834649762809], [38022984766796305], [94085232066097], [55766339749101721],
    [55830104044927369], [39149790636152881], [27817799946758953], [46781488865811073],
    [49586073145786057], [3322776542646601], [28213994233016017], [9532778914179433],
    [31983887554963321], [43935242915234473], [9437653638268561], [63584780199880369],
    [15594508583977441], [55485808070198497], [52765783981625881], [27161795130499249],
    [41524941700569001], [28601668780488313], [47837329015193017], [41526955849737433],
    [45072657940699297], [55775119379556841], [53078653020440641], [37672724370732337],
    [37189077479404681], [7421214672263521], [32378083976582809], [12418226124969097],
    [38597003975207233], [33256636228679737], [23105715512948977], [48038083545814729],
    [67906093907397409], [2914382418016585], [32722468428479857], [4097067838363321],
    [33681496592912041], [], [1282281530896609], [18711428501536993], [12058957603574041],
    [40949703126580225], [54752356002267577], [59865638625824209], [26881437527889265],
    [1483623443044825], [3132370381206433], [15335034996816625], [59636601352688617],
    [2834950428573241], [24009202862967313], [22919825272775833], [63681387356805937],
    [6419425875977089], [61285670996127289], [36043495894468585], [58052453173638745],
    [57441229317509281], [61144071920646217], [9532798248376945], [70266044433134521],
    [1560108491329729], [24989934172657921], [2714265475449265], [53458843871446537],
    [70247697690145561], [9662070813209881], [11697714407692225], [4121058173104081],
    [60997883312757361], [5138908272743881], [64925792880838993], [58242464990730985],
    [24535833163614457], [39681001370891305], [43460873538366049], [62308711940691865],
    [61634093805503281], [62404895997167377], [56899061715933433], [40112089564312897],
    [69863623935872857], [15661313113710241], [46597938450671137], [42994068789597649],
    [56083122160974529], [13528999908718969], [21720642988915225], [11004791542878433],
    [27408907492139785], [2198888342327473], [52261288537053049], [27296250345588409],
    [73107769927875913], [7059420629769889], [53388143136852313], [27293859885268681],
    [19787831904546625], [49013844291576961], [34854084092487721], [37857508897748497],
    [35346232843876657], [302446070617081], [70843257229356673], [22081140731430889],
    [33883293833443057], [60274899571014049], [44268198149072089], [74105173157823601],
    [11520992501667841], [75581081746838281], [39951488285128369], [57278150037889681],
    [2810728639268521], [26064917109068473], [65190839009430385], [75879724387289161],
    [25340934723232033], [57915144201505009], [25880481064289617], [70895502473441593],
    [34941296449142593], [74887521067539073], [52300275259057801], [32699427628333465],
    [16607489742158377], [71851869345300217], [26103910805319409], [16453245910264777],
    [52211606287763233], [19566158350454089], [35374085934579817], [58042721091815617],
    [64734398580166825], [], [14038240921459681], [55084860434696881], [9894986179752337],
    [42849853728046273], [15314805427845481], [40174751404987345], [44085385307342809],
    [64000558532267041], [79177716808521673], [55634794104137713], [23366296183163881],
    [38872233305855785], [25249649666640265], [66962072591677849], [35226637695403873],
    [10663102817660569], [52088758599880441], [23680065770657089], [64174452060048721],
    [24953315328055897], [73043698013477593], [5896627199470153], [60999507287993713],
    [63213875012015209], [76634618721879217], [28765299783560161], [30478957198687969], [],
    [19934859030974473], [46896896483853433], [68739525416166097], [31502190738879649],
    [56134625499488857], [50796663856941649], [68129961455202793], [71015801571096121],
    [33467287776916873], [63197548966309273], [11041105885711201], [55903669460043313],
    [61913339186733865], [32916718913724985], [75953493625935337], [38159148755895025],
    [41198306957030233], [78550179742668241], [43359359914669249], [78305519280055297],
    [38372210160826513], [51725281562465761], [76718947760740633], [40218960822233353],
    [22311117241049521], [8409550815346945], [10682635577781697], [10701365847785833],
    [81655248347751025], [64428656779879201], [39652061970828121], [18005380828405585],
    [64363922312766697], [75460769145098041], [80766235275943489], [22743085048746793],
    [40018027022793265], [15992814958900321], [79754146147302553], [45043254307119409],
    [42528204893833489], [54109971984730945], [41754217222241593], [6447479859323473],
    [41000272442607817], [3247364478219553], [51972033745211761], [59998490269711873],
    [35467018674411385], [36920850277689769], [10821081606315529], [50152536877367833],
    [5526373365520153], [35077978459180177], [68027012131477369], [66405597535355329],
    [27162001312554937], [79151542707210193], [77130519587040841], [16825684577416945],
    [58901974920972265], [50198585941809217], [10328338392657193], [35530344285292561],
    [43512349482184033], [18360652566823321], [37148298809789569], [63618112042964281],
    [75724741860429289], [22016357919570769], [18164771751222001], [56243063666758489],
    [75153438024184225], [25007822924293921], [72786922788229081], [12111958569946297], [],
    [42264756189594025], [51143684510844169], [28000557842020321], [82552638919955881],
    [44342683197083137], [41639083786522561], [21788590889235817], [87308870770127473],
    [821614610641369], [21432199571787553], [59755923738722137], [42394677079242697],
    [86813604985219129], [51278289677423353], [52015875150712849], [51443255592812593],
    [44952313709271433], [51576327633594721], [36913872471672985], [69815612778444937],
    [66957496176096049], [63177434026532929], [82872704278844497], [89316979797333193],
    [73818296704020769], [51555476430009529], [60761947590707065], [65565475758779569],
    [20833885358186521], [], [55289981047940785], [88090777335158953], [37065214961127289],
    [24291173701292473], [24336384983844457], [57358123275491401], [27919185595676833],
    [76235993855611729], [37461223180497385], [40964023327063849]]

private def cert3457575_2s1800 : List (List ℕ) :=
  [[15056164046188849], [44501632427938969], [45339103045485409], [37247802428866441],
    [85617289036883761], [81292675638414841], [473137891802497], [50482674823265593],
    [61420563590769865], [53861472366469465], [22432348833944689], [83667844969726393], [],
    [34030581269948329], [41814424020683233], [6748207058342545], [20693933135673769],
    [6321539530387129], [3972704207590249], [88240143001469905], [26548696590365017],
    [1274740827517681], [3425562527094865], [52768670479020025], [59724443115744553],
    [38698732151082769], [34885752708626329], [29468111661174625], [92832856357122145],
    [6379609370842249], [10390639174490641], [48173125682710825], [73209196437288001],
    [50874815270745073], [28059648309780169], [81555874560373321], [92662273186876273],
    [48822675439720129], [58652083257320593], [163891088399281], [9480377890567177], [],
    [54919771816074721], [27857479795175449], [51720653205137929], [27270996784544425],
    [55140598326051073], [30535228496091073], [34776177335087977], [73825158681268825],
    [24680007436929001], [72206807430457657], [39472642851726145], [75221219174165497],
    [34718162864501401], [66905323491036001], [82242448945242673], [85700809082154769],
    [6789576267886585], [64358163595983169], [92224407394819153], [40275820501455985],
    [42952181974245073], [33470722027357033], [27635237335538689], [69028211324135593],
    [38368352929392097], [87333940839234073], [6466313658132481], [62213045541139393],
    [33435555254355385], [8126324557491409], [11883015854927689], [76218242781518809],
    [28474557096279241], [28194598651285561], [33785820771010369], [91634166216733825],
    [665347240877329], [84704100234948193], [72043689892020577], [75090878897143945],
    [50074643039686417], [12214967671378681], [61776882215819497], [78266839754981617],
    [88049118704347993], [43655740500801313], [61071133568630233], [62461880721937009],
    [98128522412802769], [16895094819339385], [53768623784331433], [92385283521237769],
    [99757871032844209], [81995330947353529], [69714278494932553], [16481304220917793],
    [61746224991058009], [37987937587714897], [49876805703691321], [49958558919157825],
    [39512944482133009], [8578434412075057], [101736632996632969], [46579319839219249],
    [87087312173743657], [36684397004086009], [102025738624073281], [39514532944673617],
    [15097652027455945], [65937673064820385], [20605585168158241], [73693499499364057],
    [31701480665787721], [], [101986394966174689], [71439595790066713], [102143250678304657],
    [34055533914674089], [96742534934485177], [58576759314269257], [32775648120747481],
    [4085688977850913], [38690602760979361], [42216148344402889], [68060392891006801],
    [68585431758573817], [49426245445433737], [77981516426699161], [73587569505001369],
    [1867219169760649], [4322281507225393], [96782413823283985], [95831533431316801],
    [61128880093865713], [30787028199969625], [79606425528340513], [31610379246885193],
    [69646957465389937], [93453150930916033], [67630557819313921], [], [18285685697411809],
    [107107807977507217], [18239550125264809], [81788241149382505], [89353987734534865],
    [27973157047420633], [23387729513328361], [79262988600618553], [51199866952912513],
    [47128485997733929], [16338329054861329], [101764448636262793], [59899835891076145],
    [37331662050050833], [102353487601788289], [58334882904323905], [40352759883701305],
    [107906539413444841], [93800254471444897], [24829662872235217], [44818174098402241],
    [92778190844887729], [8436233364118537], [97358743583880217], [77444399956246753],
    [90778406017516201], [51132914539928185], [44829917989903465], [84110717359103137],
    [44991422784264025], [33496308332494537], [102924044632062289], [105740567290085185],
    [1987414405682473], [30717338286664753], [99592373044588441], [1742172814984033],
    [56237020124468377], [93362827340463145], [40007919716089849], [108650963764119097],
    [25038933647910601], [19300748624509273], [94863208216265761], [91493463183755377],
    [8406933721781713], [83156681154375937], [76900123577607433], [104631651522086881],
    [14934285760394521], [73916102242379185], [106804440434036929], [49479375667117009],
    [85080462235129969], [50690465158491721], [61829599422072817], [40306062502426153],
    [6276114375875977], [83429572386459745], [19409607114017377], [110260238576719633],
    [65316560253711913], [81171142110886273], [57764355127123441], [46743982180926553],
    [58136762875249057], [], [65233917289924969], [29405636810372521], [55782537958189201],
    [30946285831446025], [101087674910560945], [19496717249224081], [13275093457258153],
    [106576073797723585], [84650171376909241], [113816799077262193], [10288396188921049],
    [24639926304213793], [45255209604751345], [115236069570688897], [75254342440726777],
    [16066560575632537], [12735029069376865], [52673986338007345], [105667649196250153],
    [85742534615307001], [87794480219688577], [69278886668184553], [87562497360760777],
    [85917377146863265], [28356500377773385], [81967247438293201], [47844696335111017],
    [297524746287289], [], [108759909170411665], [102409424578186417], [110188452040081945],
    [42465059050310833], [32795058021580921], [83008468383189697], [15452309809144393],
    [98422566101714209], [105835333981831585], [74918983356997321], [108827703071638249],
    [83738248171624513], [16694939096301049], [5892477008823193], [117245566156052617],
    [7386316731820081], [66274998380750353], [46786243446879481], [94974669177649537],
    [32602897332537913], [9077120743459921], [60144032449035505], [31587373626621385],
    [35838391778293849], [101322445913507545], [88798312966893505], [36835989951796993],
    [31897437730140841], [110188714157095825], [49477761814005769], [115918210624736425],
    [64898863576628857], [46279896371534593], [113790789540492217], [48474333293284057],
    [111998703399224353], [56422124900585713], [66832166520689233], [102995568446405353],
    [52652399282130049], [115995660895609897], [93747416959387273], [96494157386142361],
    [63350100329740129], [43573169612789521], [8773091675446825], [103595145392842561],
    [101860693839141865], [52232742660199897], [37446623573452105], [14009831868037561], [],
    [116023828819950481], [111596651580964105], [36097463380236313], [52874005230578713],
    [35464086291063673], [63657398512683457], [96277480661265361], [46412388630176113],
    [52192712432141473], [86354435351546857], [43643065809700369], [87179391620580145],
    [70146171441943705], [54399082196641633], [26697624087296665], [83314945352082961],
    [25479541684613929], [7865102029410625], [12556563052981561], [59264535506297833],
    [55427580799552849], [81313361338563745], [91445166173288737], [], [84463951052821105],
    [39900994248490177], [116470421795846569], [61968238451177497], [86391802875598561],
    [19950275667408817], [38707665884107897], [121810887484931329], [32964443038000081],
    [116336192192010073], [7555016099107273], [124298750203815409], [41901702429035497],
    [25152104856513337], [42435090998578561], [83347504609246513], [86254210237172617],
    [120348680252235361], [100422134802329185], [101260796845287049], [79687467301245457],
    [2848109191124473], [65229756928141441], [67524350785151545], [101263110650717161],
    [81428462427531985], [], [118685941648245625], [11325460819393033], [109884018677919457],
    [62027947132173025], [114688581944622481], [74139589672569769], [76950171224499457],
    [68703605863897273], [51756393692833129], [4313045426244721], [122718437471617753],
    [75376888834068169], [68953555487120113], [110258898009109825], [20581231058737249],
    [86630784186701977], [112017090149091721], [92275562500941361], [37347164582356009],
    [33313582986115561], [34686365535387121], [111709933729157833], [], [84210081014763625],
    [124073303708551105], [6016281053601937], [11189794627429297], [6659939458480153],
    [99267959978467297], [34031811368758297], [86878759946442385], [122029418348759977],
    [97218462121801849], [89262344131365817], [58279106382102121], [51888680282596561],
    [131520932198629921], [104820226786530505], [21167904722689105], [6556572230021953],
    [34249782900018817], [17631717967873273], [112018109082360361], [99554250347153761],
    [73752029696525977], [55232252317303057], [5046672488228089], [52482764737300609],
    [112515926499773761], [106951144595683153], [87884087534957041], [56820920826874825],
    [122113982607805369], [9301336550156713], [4644895337553553], [67910456205140233],
    [117692339981412577], [33931752741577753], [5746654734082057], [81615345211824553],
    [56491896966123265], [125405296747785913], [17966502138427345], [98740779578339545],
    [90894355015194097], [56408944216974649], [46953947860346497], [61910250180018985],
    [9270349766886025], [17328419726556769], [33161897185917457], [58935811539533353],
    [36232038645151873], [107993649753734209], [118989210713405161], [18383718363270601],
    [132813536704628569], [99364530402654625], [23584668726158809], [117002821340312137],
    [14766205711226737], [1750361495120593], [78601375905228433], [79095454577135881],
    [103758206218918369], [5568013154006449], [129853466531848825], [31871880660384001],
    [58098187010276713], [80882990236352209], [139371629806870345], [138497970104927137],
    [47594288421861457], [111846341436536041], [134846761364442937], [120471361601147665],
    [18206413357007665], [75246925008707737], [59265321060705889], [41503854467397937],
    [141467482062840337], [9806341002738745], [137436660747071521], [40156039363984969],
    [112704390965534065], [86145120040028521], [107849792166948289], [125170433511367345]]

private def cert3457575_2s2250 : List (List ℕ) :=
  [[86790428430572569], [34584475547233561], [29930220789450505], [26282932508220673],
    [54153636909789121], [133883465979584929], [45341906300242009], [11850842688921577],
    [22931178780257089], [111995169987871873], [97263297000344593], [30411316746925105],
    [19492248233497441], [102446407504331929], [4357447575111049], [127309214377818409],
    [119863853872358137], [118048091407386937], [73579397348276713], [64190798301572641],
    [44832481508542321], [74906764947508945], [41241051507230137], [20105615962544761],
    [139352118481003921], [51517869372656665], [18223956681203425], [40812258333357577],
    [78135126165588673], [45213981154963897], [145680888125680753], [69205261183429705],
    [125381924400156121], [19953561785083681], [138479480174292169], [58946662248259057],
    [33462320789675833], [83012950867085305], [95519115799124785], [76840764934496905],
    [30558072483058585], [38928608608376161], [117193429679989129], [131487543601624369],
    [113406063680251177], [23020301534374465], [130953881305547089], [3779128402210801],
    [129993804065391265], [72811202209310137], [129474291685738873], [88400333153023657],
    [96689412155080729], [37280329853099233], [119329100778642145], [10977181098721561],
    [91666907793718417], [110587170405781417], [130050569635882873], [148509908775017065],
    [34333820580926929], [106385861777889097], [132963326601561049], [39132689811338737],
    [48676051370700673], [96647097498441265], [81014591808007777], [139030812968022169],
    [93516038282320657], [146089356796835833], [100656911537310337], [54804511731556921],
    [20175749422826833], [2106622736695753], [], [59292847567217185], [152822016385360969],
    [68410821412017769], [147487045362306961], [126810170155993609], [44872846498664929],
    [33026392665889801], [127976029795310737], [122965329890908777], [48194601347022289],
    [114643918492494193], [2931130732158625], [106777120156600921], [90289227788330737],
    [76545743256999145], [100568031565267705], [78440349515352361], [27502142916562705],
    [62596314030518425], [127407090390798217], [150818684134197889], [39297865552076353],
    [104385579740790001], [143187266195607241], [62939447405832793], [54570644283824497],
    [30729637537189561], [29420735170713025], [147024684331160065], [67079803693574545],
    [95625131695531801], [153438186820373017], [139377347155567993], [63199428337376113],
    [39271574348579401], [129099082892201761], [121168718851634593], [10664814647470681],
    [98558135842233289], [79131850268389201], [62835255299565817], [151954596112153897],
    [43990158491378329], [32681780982835297], [110506055193180001], [1659178605411577],
    [9639788382622009], [139229082191624785], [50864325094986913], [142445494048023841],
    [52789864102762825], [63979963687994065], [81382806533099881], [56925686243400313],
    [18737365347650473], [5850314803327153], [121202193862719241], [15224257796802193],
    [27085767444502465], [97212191247142585], [75819532423953265], [52513337725179553],
    [56531985200596057], [117810407511498985], [22080813109780801], [125941674402423337],
    [131137078356273289], [106714250522713105], [113803158912499705], [153246373849447297],
    [11916548419604713], [159585427803697489], [81662610483868657], [], [37560000275975785],
    [61625008191998905], [113743329767729065], [124561612996875409], [94958244561362185],
    [163243276518935521], [71932280016280753], [50588194388973505], [105700991207387833],
    [163119992891266921], [124666434479242057], [41226681087237337], [143133366782770633],
    [79494128083071313], [108539158727328313], [15961977246797377], [29334742614361729],
    [71140472110362385], [142849800537919537], [16295336231682457], [132049425768619057],
    [66643176560676481], [88940444886329833], [102018220270309201], [], [57397372093397209],
    [36762452272029769], [33031193417588929], [133767570156693625], [72268432590449065],
    [30627215977842865], [133638619013655577], [68716381819617817], [138982175505942961],
    [6916167407965609], [106359780547066297], [166052371636320361], [101297411861131225],
    [99542578004493601], [138135864670203553], [21052856603768401], [15303802753822441],
    [89488809512720257], [37183185487607689], [16586380164469657], [159981365486547505],
    [68820629714385169], [12301734694031929], [79434468128734801], [130542339932714737],
    [156416329859018953], [116701672068824281], [120406990964100025], [107935317009041857],
    [5309674707739393], [127710306280274857], [145272471556967569], [68056058350248673],
    [50658074139384841], [34185761364734353], [137276257001029033], [101633039298004345],
    [3875150706081721], [15235437622822609], [105759398592114721], [31912557936837457],
    [169922830217032681], [53626507591208761], [60684738566414329], [41422908321444649],
    [97734790344885385], [106556275587706465], [130578221371611529], [49325925705391921],
    [130257703514571793], [90015928884453673], [77272041493865305], [168860374647284641],
    [91852396988623729], [1879029567631033], [33786831900920257], [104465155228808449],
    [122694268886282617], [26215391100072625], [120140889643899361], [113187116614966705],
    [22570227411703417], [166972816693851073], [113654081905807057], [136402453663824241],
    [171223245099335497], [64944720688903513], [117103872060885841], [143126453030256121],
    [120777920987875345], [138490667642702233], [158438511386817073], [172121430512618233],
    [50549990884689217], [12222551723942377], [84780178218110665], [79964662887691609],
    [35308790288248993], [145748692959813961], [90451315120400233], [128820728137411777],
    [97319388852183553], [174425295582284977], [19083984396016609], [115417598630975497],
    [13332943500592273], [89445675861199993], [84138258938774785], [60266684881120441],
    [40802850557421265], [47429184344227657], [53877713207680729], [152767734028718065],
    [171902550246024937], [37607692670517553], [55878548848211353], [135027174064040233],
    [137045644076125945], [174355738506954625], [141547164991972921], [33336699930879985],
    [4656648482694745], [170511270150008737], [67172593117398817], [47466582405648241],
    [5107179196968553], [111598962795793849], [144241431142496425], [28939275768053257],
    [133884163016974873], [116711851634747617], [167624961591338761], [147416286492948409],
    [135669813390928753], [1115183075825185], [144209950043386057], [86695166169558001],
    [63349516188230737], [136996936756546369], [44544468158392849], [5148981942028441],
    [157277722831661449], [72950219853550633], [52213121226023161], [112520341100328769],
    [25717740018052081], [59923544980327369], [19575221987693641], [60855057192493009],
    [19384205993728705], [179421916754212753], [140862661688247217], [123752936038435609],
    [20638407784561633], [16620221828415001], [31930599744134545], [170260249401295297],
    [129935122165618537], [53606293794975697], [104606301541643737], [111550119556356337],
    [13344075812438593], [82327405233267073], [92409282821545465], [172093068742652977],
    [65040099177454729], [163707346707835033], [164877929535798937], [135799384396850737],
    [147859312041088129], [185698623869689033], [8392747375145545], [169840846237676137],
    [71735913504824761], [11938211544348673], [167968506640955305], [168742226746059529],
    [90101968174300897], [17948302889145313], [80279395041632281], [94112688683938825],
    [26698326397527697], [168501686276144569], [16694075780732377], [157590340270991521],
    [141064637594410585], [45178455990850129], [99096344539994857], [65691020710216249],
    [48455293397407105], [8606798603384593], [88340474612726881], [31712126247350065],
    [78742202736763921], [156609289819972393], [72612183720821377], [158758409716969],
    [64166160702512881], [3699419697769561], [130037309594185033], [85562831442389713],
    [86335901385047233], [25114809203119873], [80225170071337849], [186686519444992657],
    [31498695233251249], [111553377871920409], [87678227358715657], [104280566575631281],
    [37857109489677481], [46374815309741929], [38962898496418417], [86601158462608201],
    [20994950444091937], [50650514663540713], [10249453879972921], [136594048471588657],
    [152492069392778905], [69372936622637353], [14023182385088761], [], [3624673895052601],
    [46799899712056657], [27288312039913417], [898192014810145], [164498830575313225],
    [64005786114681025], [118035830197795585], [841270539122809], [95979687813484201],
    [60897253732991497], [50160568416230425], [30008013560991457], [92794380850772233],
    [62702056855196281], [70585668832152577], [90662162955510457], [60564422791686217],
    [166613137989096865], [71074723335928777], [58176559489049329], [169089044933002561],
    [933090954747433], [101613087295300369], [167495509727168353], [45862935198255913],
    [192082145910289129], [32126829273661009], [], [97865807719477537], [33932016025755097],
    [80085943822809193], [174768209050208185], [24195951415306753], [131652922545385849],
    [39346483906405129], [106159419284069401], [89283653271988705], [146160961027864033],
    [19613688908630449], [19680385990097041], [128077941451362985], [96084260389609729],
    [92034928758493657], [71048617141477153], [95015508112900441], [116319456224927569],
    [61468782991803409], [79184559176645425], [42870141097293961], [148748426913305593], [],
    [149375443547683393], [101027050984401097], [84154847534536609], [60548442304678873],
    [157922948169778249], [145887018906074473], [58264122316509625], [93113306820694705],
    [92976532711488481], [12159550637822689], [143255836658103217], [71116013822970793],
    [130452719632578745], [76938978390319057], [186034592673083353], [1239935308055713],
    [15068034081264841], [53929586654540113], [53654755794165889], [185115473704794265],
    [93855952334952289], [167108348881726873], [24436160441186185], [16895911386403633]]

private def cert3457575_2s2700 : List (List ℕ) :=
  [[160349701193939521], [], [10003200983814769], [54298104397391209], [179581851764655289],
    [65496160301563585], [32895603039150505], [253150770112945], [53333197932467977],
    [133839861596249233], [148416150751412137], [72774375212125369], [99395951007007849],
    [44843313899982961], [77264738052044833], [190123671717683185], [120394201890854713],
    [111953369172813817], [75495726792093481], [118639727995367953], [18686956006969225],
    [150294710998770841], [88784515887597409], [73070086938510217], [203947819693425937],
    [149670903537465145], [68300764982593009], [87955090421212873], [176453634692346457],
    [47418055587153313], [1313424730135153], [28157800214607313], [27140640099084217],
    [189292009140361921], [10079568652909201], [201438717701080753], [103347808508026393],
    [206980037502041569], [143880609003558937], [171613641836592385], [99090441502066537],
    [98199951094338721], [55149965417453401], [70746842166340297], [31988797124864233],
    [183461257703310649], [107909054774475841], [183858000081205033], [65870171345192497],
    [137946099362994529], [181310130651159649], [129364163377070233], [83975875719500593],
    [27913456615016209], [140786833626685249], [197406087588843241], [45015705416200273],
    [3846949121000137], [151193909842069849], [210345589503554977], [71998093335172969],
    [60832817029430785], [27124478277758377], [85857339692377777], [107623527741933577],
    [211480070661739801], [74502986787998473], [211193607883050673], [173978605538811841],
    [145239456647198905], [159391230369109465], [130098357871113889], [152503956605366617],
    [61118878993775305], [13773160271023417], [205717943584530961], [173503161044807305],
    [36471727644764257], [188792662954803337], [], [161358151240856569], [5754198391134961],
    [52451103713943385], [151751272926191137], [140367823358980825], [83109474849232753],
    [53741218200236545], [26759002302974353], [129314423979345433], [120614474119708897],
    [109245301937770465], [138186396087257521], [174648070327035049], [82690171977609985],
    [198406558557131713], [144601747204497337], [20560346717689705], [143933903633717833],
    [101743421351565913], [181304172812071921], [67914376919618641], [61687102882032001],
    [51110311163871385], [199500751596978985], [36975599831922937], [197908837414439401], [],
    [120823190457523441], [137850768152977057], [220790622041701921], [99135535834719193],
    [8071255574435401], [210269101438671313], [75200292737390785], [202695381869929849],
    [210671603477982097], [176230510194424033], [192723648842290201], [42309479477858473],
    [6679950511981249], [105588333901176649], [199335916530742729], [72786601899106801],
    [57765285029269585], [174984554483665897], [48749808466921537], [111995950977478441],
    [204191039294342281], [123297979849003417], [157240097227655833], [70300891537062793],
    [213299526462855985], [183510177401587585], [123003045288717649], [145210347424289521],
    [183505610202060121], [195277809513391393], [196579985868781129], [129290061014637169],
    [12415841545038697], [11675666279927809], [205492948152015793], [13214176176827401],
    [152268331924808161], [55357387146789913], [214192676127873169], [88700024229735169],
    [61908732371053777], [112158179936986993], [202045039752888097], [165276765481738585],
    [54949709590587985], [183751859374332409], [8766539010331177], [36844215121936225],
    [155361159902570593], [42536214250984585], [119028883348906033], [69646987782898777],
    [25911512493129121], [67231277761962961], [102525003937867705], [169847577999978241],
    [228458904614123641], [178897846301065225], [99724945332867097], [102702008291184865],
    [101454925045742089], [152708061970131121], [231415909735265449], [127889064512611177],
    [203434351674421201], [17914787359453297], [159830313705760585], [155841120579158689],
    [24537103823620177], [85175762172953833], [123147810654977785], [69799759678899241],
    [180514249301682481], [85440329508323425], [79498423165462369], [], [233784498565295401],
    [160863423537634873], [190027676475263065], [37089094035677857], [81499393276694377],
    [208994020254001345], [154474288151789233], [58763490363299809], [155892442190717977],
    [19909447159144969], [195488045750579377], [94440494138952337], [64903996274683513],
    [100910496732394177], [194757737624299729], [18177127333224817], [173610740789316169],
    [150676584231668641], [212775995183943481], [105995622766093633], [195860569776180097],
    [8482452925004425], [102518607058970521], [151141483446404881], [165522104462366713],
    [174710141695569793], [], [235113190791069265], [66241236878819161], [204650093869628833],
    [217077862796032801], [12549309428704369], [46036154865938641], [133844245348209577],
    [7608340057344913], [6005073298939417], [126762474412883209], [112081737062365873],
    [84001072081056913], [37365640224336553], [177413076017812417], [235522250328291001],
    [185095077934107241], [144579055260044401], [17108854146449953], [218209598787568729],
    [7062210659340745], [127594833508102273], [214490665278808057], [39659872143775537],
    [41152833041298313], [135282881607981721], [19461890562573889], [98246631916807657],
    [36913216735413073], [185438787387694753], [242955410505396697], [214412388610900177],
    [158323911009911401], [93309363984103825], [188947387184565985], [121714891489478881],
    [146509363454388913], [214759185497532049], [38088679074547321], [68757480149919937],
    [155396550505704121], [193530373106573929], [154955956642375633], [145713731728437409],
    [141271850010025537], [210253424230719481], [90236770505100337], [103472749011255433],
    [143621408484353929], [12552363828337681], [73137577317016057], [112446792089320321],
    [213957989019980089], [178666428200820817], [106077571153101001], [168702301751173921],
    [198335705791333081], [201734156565367921], [242188915444189801], [43332242250372865],
    [232434047312752297], [136847067277206961], [241699509540596449], [100264561143603169],
    [20411588200496905], [66026477807306617], [175349271876278785], [143354337336282985],
    [133595802049525105], [58415956842567385], [59756753848470433], [241859606018106457],
    [133153117540086097], [67290254528152969], [204822897085875865], [190781413348983649],
    [94592829842516017], [21101737049468689], [111765263336060473], [102970496837972713],
    [136514880303682033], [108735956629878217], [26935840198171609], [185098554699554929],
    [183423044860959697], [41290754018603449], [55184357638797505], [40256548012637449],
    [130958550575235865], [102623202409651465], [20923307565082537], [218800125531019009],
    [75584116244114113], [98941590087889], [212410704450404977], [31340777696174665],
    [140465383054508833], [152023309918561441], [15165396085564105], [252344870342100457],
    [38391613833926209], [213866292862919161], [27291399342329617], [45476381690794393],
    [158970647481302593], [166123797749162041], [109641147742608361], [47151848542408609],
    [172360071131746417], [101680598752495465], [43478937048039169], [227309887333281913],
    [106281961118559145], [20478864037594849], [176423050347482137], [236991186219055537],
    [96521171852407441], [226440464422219129], [6760497117960193], [151958791306605169],
    [29925005004736729], [51463830422988889], [24603718979942857], [256144968716971753],
    [65243829670135609], [253487670616031617], [57773613698274865], [94911841260024673], [],
    [213557110669018009], [226912668141793273], [16867179921428353], [254958444416177641],
    [65364011663107153], [2741051903272297], [135703465536632761], [91120022420819713],
    [195380085206208913], [79704231600879625], [134146649884185865], [136746399394562473],
    [189805175905265665], [171195485993133241], [229575339402788209], [169426536605874649],
    [33654482273004745], [225893039350862833], [180472140522471745], [82955467312724473],
    [109642494264177937], [37976307926953777], [53450069296248985], [19139354856329881],
    [31185077202963505], [], [155400557098929217], [15938345432164585], [46875384755667361],
    [246785088818192161], [24980816503457233], [53222177584593001], [158357967412452289],
    [17582355496553641], [201275823221482897], [194602426894158001], [51452220177170809],
    [244659079153566913], [74866305003511993], [246802923169176169], [152796947524302241],
    [84929202155322313], [226180084673858545], [98656170083869009], [203241559652824705],
    [24239234310325033], [], [44372068526609305], [2556794998693393], [248265591093285505],
    [78591325542871105], [163225306872333625], [216764398823909977], [240249587272367137],
    [75835279519507273], [264919630031169721], [128036520288924841], [262275350723033233],
    [28131149832445105], [25896644314179337], [96828944866907161], [172941136846305169],
    [223055139085540009], [169523701318808833], [146634438352187497], [266743679756594641],
    [268987625226957601], [221658436490001313], [181653455534195545], [38331996550939633],
    [249692618530330681], [24525781108804225], [40446888805868425], [27718448309878681],
    [222582770306064481], [67762580297610337], [59396879671779121], [95417425758885361],
    [122029447948527817], [61836565502655817], [199202098603901041], [74319158949421753],
    [121986225902982913], [8093489642981497], [69509011902188977], [24740521156086025],
    [167939879190360241], [28342562231630713], [119253082712101225], [67594629614197969],
    [42454696804672801], [186805763158272457], [82686210083707369], [197279878591111993],
    [207699677183002177], [81899669219880697], [110975171993508913], [], [199230959183379553],
    [193070487281890609], [45714036622751761], [256594794644999977], [123008831345805625],
    [80762758915946953], [100022488955819041], [23898817489260145], [239701572189476305],
    [168258203111645377], [204474166039240705], [270063210927774073], [108583552255630105],
    [181625959131861529]]

private def cert3457575_2s3150 : List (List ℕ) :=
  [[181227751857141937], [40774728585796729], [99537545163412417], [124679287950588601],
    [268831701420170353], [209125019458979545], [83503475280776281], [246566451233254897],
    [29813803017777385], [265303405550783617], [60746859906977065], [133726526610007057],
    [33626015044939873], [180384890588875657], [214217565910751017], [19435095333378553],
    [76989877072679401], [154083642761781073], [103573946594589169], [206699312302059937],
    [166193312865580321], [60742261474650577], [46555993353863425], [19595129385835897],
    [165594759442028713], [140494656770161417], [54068182667789281], [18387472000902625],
    [157955059809306889], [166678804517509777], [79537737474167209], [230619917166475009],
    [113808115440046921], [243435947508914137], [273981823074063649], [99332747190007873],
    [27089131652569873], [77996474452297777], [229737417902458777], [122722964232044641],
    [275156425048636465], [91970505938090881], [29352555161279041], [246991243790603857],
    [8283273807138721], [19017950455366105], [88862842433419081], [225251554221876601],
    [177405725081103529], [57001201941383857], [261806028900097561], [124183537758345649],
    [277438868010499753], [88014420634138561], [273016938013207657], [19728973863726553],
    [148425240270029089], [236108239865379313], [276278369162943313], [263047982619552745],
    [180678321645412345], [78799383356656681], [81029026617851185], [147752783944137865],
    [206095849400747617], [172903871595211657], [], [105805842965811985], [256057544579171137],
    [169424060076082633], [26049697916365345], [72636299422792153], [186680769575569993],
    [63126743322719593], [277144298822912953], [79894857476604817], [106666137523126705],
    [266279496266491657], [207080690523001489], [107561538188309113], [245798689634801593],
    [188572994922417769], [78416503562199409], [133853814683443417], [231550293250026841],
    [209835479744700913], [104984600019550033], [159040270552868857], [40593310971748393],
    [112352692351178257], [19008915340561249], [144147611228207401], [61465109607058561],
    [228732459044613697], [275647754146719289], [283034717418895081], [267076259800217761],
    [163262665633663441], [284027332259406265], [144927276396278977], [13992451062938113],
    [295574593482725521], [132317164263183793], [191697373657719817], [232623173856727729],
    [98378370480268969], [112500122643291841], [123698864313100753], [123378517337084785],
    [175807120710724681], [188694012864694945], [232148209140657241], [176424046543548361],
    [42628399459037521], [118713614542845241], [202441905974604817], [52953835387469665],
    [41571129324198673], [260767664759416057], [149390842069934401], [124322857815659065],
    [230160821219260753], [257675699950124377], [257826083640148897], [174719288501366857],
    [63075224413766353], [252919382413934185], [243052054689908929], [185446466789162617],
    [171189478344518065], [287298949819518745], [7114162768575001], [159869817407056273],
    [280239711023881153], [114866684625066169], [281556259321847761], [81728281395761521],
    [181632001661211097], [92305840318469833], [220659088934006761], [286850040952352569],
    [172905890024888641], [66587869747690633], [196213829442613345], [243210987655422505],
    [264023619847234537], [164146237991441137], [237209717549817505], [210012379238948569],
    [119286455066528881], [18677148369407953], [137472877508525569], [191640931211577769],
    [161984664131750113], [191340128626045153], [28476166242664201], [202284346111589041],
    [38422549855464337], [268319049409969921], [74329316325723241], [79277140548168265],
    [299031334282956505], [57398510282385697], [108711705419305273], [163335433488335377],
    [66004305755663497], [158198898363565153], [55477335032402737], [273116661250590505],
    [5741200857016057], [266799322077385345], [2438404715843305], [211940699585674225],
    [264230438721461449], [252613266798264865], [31096521717905881], [280469680874524489],
    [175572747304790377], [14285242916258473], [88509321851835793], [88050237605544217],
    [51143470147442713], [173910733768406449], [9497357773526185], [28199902523325049],
    [113159953690019521], [242938805853716041], [139756059915179041], [267783621100070305],
    [60484230722975569], [47769238732386625], [200727445072973185], [], [276288624155960113],
    [307618922461402249], [250822934677342873], [79587226646891617], [134968584993753241],
    [237634917417281929], [259166674129152529], [223403706269299657], [71146400230726105],
    [140856613321228873], [238329059682652273], [305855691203451073], [1520359489287337],
    [45695991057642721], [190969675322098657], [315740662552131337], [165458494711486609],
    [274185908783894953], [76411568073100753], [274376040747594145], [1203691208516593],
    [57580255564925161], [294947049966075961], [293910576732928249], [75693567266260753], [],
    [135491111183954473], [95377369355995009], [52928095598366785], [120342514940514361],
    [206012017964358121], [309367744132807153], [215637096808459609], [23254301679793057],
    [84288368850649417], [271684342994034361], [32389655053795009], [109235965100428921],
    [270808742570735281], [279811054889329417], [259170434233768825], [139606374841788865],
    [273455897140869481], [155815674529742881], [154518791923517017], [92261506230151249],
    [283383720110235625], [1587272527638073], [247134460665821713], [8186662305844273],
    [145420820424874081], [84041056692708961], [7702655573404921], [275812705077294649],
    [273373265672760553], [131463174248178769], [111449791900812889], [65088696174738025],
    [90247857959683009], [213826288995068161], [191318959150219897], [258583997069597449],
    [124977132837862681], [175669905555969289], [98637744454599601], [253148607050755729],
    [9216869857981561], [125203087140777985], [21275821439850169], [319667767919820241],
    [152574054241702729], [257884701867412441], [185212917522642889], [120591256429024489],
    [118800942539089537], [132284014678417705], [140666511189245233], [], [85747599399423841],
    [84252764447631001], [14414653048537993], [314826653113434409], [267042408653666617],
    [92508696052422121], [104603439125993713], [79034677397763673], [262380824977365793],
    [99823511844271465], [208066657226929849], [328671088104632209], [145414785335143945],
    [88591247327524633], [159944220164230921], [236977870466054065], [322636217104433041],
    [323072702899076521], [25997770598245057], [129187957020286057], [165014089954342177],
    [218589647010520561], [19336284784405585], [13072872895834177], [], [51590127841286137],
    [246194568939683857], [76908481875452569], [25640711960180833], [41494200816619417],
    [287944047782309257], [174549320204720425], [83498964370659577], [95990123784228337],
    [306421409667922849], [258735523673144353], [316724105657503417], [66672152148465601],
    [126456414915255673], [233913952666464937], [75399015635323873], [212049422680282801],
    [127710926456154817], [196570794677792617], [191903880779287585], [193905771776316577],
    [303206896490087113], [288370964151734257], [35246614219150057], [224123336755648321],
    [305332750668665593], [35096593173182761], [209907260946133897], [26766138280240537],
    [43662762412342321], [179975861703272977], [270770973557364985], [77177001319405441],
    [235480313386014961], [171555410201889481], [136807159448001241], [173566371991715953],
    [262840940627589817], [260051480868322729], [251081387210180497], [223030482295432969],
    [305518182150393313], [137017457515940377], [137434928247752593], [262656679478309497],
    [82339294713653977], [259247228845784737], [194173497541362769], [273963470771931625],
    [270414727118762113], [243855590160279289], [315110975243004433], [151253986634500489],
    [9122909985164953], [260814429286188385], [139370169281949745], [321178616422348585],
    [293022539784591049], [135611398840269145], [327096752846850769], [143352030566535937],
    [143707412779162489], [279231977295707281], [264154051208929969], [125472029202146329],
    [221780975656893721], [127123267636247977], [107428173685242745], [113346441230323201],
    [250914810084699505], [197370726776228953], [221917797265077073], [295842818491258177],
    [339216808438692649], [289157871175955473], [166403107430581657], [282005212470985825],
    [227882197130563993], [140433141654874129], [221283155479884865], [199201464023997265],
    [82356771135531721], [341436855227693473], [338012621871729481], [84960247882980721],
    [236309796003449089], [329065852071668137], [98126135206298377], [228406330438588441],
    [180929304120935137], [277305121130407705], [28878380675497993], [25421880870014977],
    [200092051231563193], [24908413917507025], [5397178310285425], [168576131711107657],
    [13634053369268953], [329934787956985249], [181415099223821545], [209039533953003841],
    [78694897682054449], [259634596753010569], [319104031572655969], [139382240183940745],
    [223161616711149073], [73012847522202241], [278815977106711537], [317100947413661785],
    [210140599436997025], [245070267608544985], [87861580862585449], [203128412584957369],
    [181846432994799481], [138358862176996009], [119625384256691977], [173725206362610145],
    [293369566744990945], [40393711191175345], [318043741960240897], [259292725818097345],
    [181446217487881321], [201346891405754953], [103799639139332569], [246368600793503473],
    [5105488438825297], [22943749575195193], [332005686708892153], [136416984135191569],
    [187222225531525729], [230817176653657753], [33837627137851897], [60567431881721665],
    [336769144874972137], [122548637898236497], [324872236410260257], [30306579826073305],
    [326014317194998225], [139499693051698873], [270174252016684993], [308012018894921617],
    [340174388814269617], [165705185400929305], [288895436520215521], [97031200610088625],
    [246913683396108433], [323413511247667153], [290768115381882841], [230001065371274833], [],
    [343060709534864257], [134801884929443065], [344869138013499433], [128018015556992305]]

private def cert3457575_2s3600 : List (List ℕ) :=
  [[120539958508424545], [255122173405336201], [210448028448662833], [143893476107615737],
    [277577116674891073], [217368815147162353], [226391910177983521], [70399209983737561],
    [176210404986037873], [125757123538139497], [11028122872794817], [261412015627418113],
    [251655725511528337], [209874142295390641], [277647253023832585], [145416717012640009],
    [217094140970725801], [354932135535680377], [112635080406288313], [338338285128360817],
    [97731855275117857], [29225222697212065], [303280418050647385], [93020850139001329],
    [340553068787265337], [305755619129932417], [247774618689334777], [354604392175120681], [],
    [174855976465122697], [28716410916584089], [277913569733451025], [97933204851978817],
    [219728652693538873], [327034701073593841], [320115882543842761], [206568429655058761],
    [362282198745163633], [253983440015678161], [120222055030348465], [54410134988380681],
    [111585962166213601], [65231804496841225], [62695934190907057], [34284137060667049],
    [251413400753183185], [208807123140590113], [294023481814893913], [295868653758928585],
    [14857481413391161], [356488964027224825], [358169979999812137], [23549694108933529],
    [185864096710231705], [106851288567949873], [174466618899418921], [138925589482782457],
    [263888552709224257], [339633563949007849], [242718251686214737], [161161119849747289],
    [325558495634353225], [29918900498330065], [152167927673393785], [168237920751918601],
    [235123249025152225], [110026164763171081], [212346711916454545], [228996759379536385],
    [56314918672164169], [114267079572462241], [49138626530462041], [161622553019168713],
    [55310106876406849], [22433910480100993], [18497823114968713], [341506488600894049],
    [324605416559484553], [120394579412976937], [100145712868977793], [236116932614391097],
    [70438835524476649], [276725987630748241], [352803238569970009], [253676357850352345],
    [40088935095753073], [208188389964741073], [183302792760066409], [349213316469788161],
    [247080756354412153], [80597346030869905], [56278420462226401], [257690973221128201],
    [114568360249231873], [354120714044651713], [203981654273623225], [75577985465770609],
    [116021049065727049], [95790395943346009], [], [244230217111524433], [341412148492585273],
    [179054713745759617], [383671155209035825], [61463891237307529], [350709328810516633],
    [224801435898617497], [161540112264494473], [174711828225404209], [275151667140629569],
    [144600575243529193], [339116637631827025], [317943910592827081], [273560699140210849],
    [68936791379672137], [153672576179519953], [21943073167690177], [160816685700460921],
    [158222697058606249], [98153174332508305], [22184487410631649], [66034224726006241],
    [15169502193559321], [65072550761552785], [70498985274768553], [26029911260668537],
    [354878037123573577], [229971148008027865], [120430341395700769], [72280424412951457],
    [123689834183928913], [], [252401783450217001], [149113521198266161], [108411043935017353],
    [279712399498705969], [21579629949832321], [55588116946844473], [185982034421122897],
    [187191577467659761], [21420096478152025], [105603763997482273], [86811298875837121],
    [117440657659867825], [244391537333986825], [46302352167571681], [31285911354160921],
    [282791722726193833], [244367342105183233], [55686115754565841], [283733860869863641],
    [290210146478259745], [329349470244446809], [382650051056753905], [184202584613296441],
    [37641575701160833], [383935358131128361], [71012958021893137], [383026523245531273],
    [135870960241670281], [371711126707095601], [140895633106922041], [181220054101471321],
    [22835646558562465], [339700301996276185], [343706793655373641], [186046575446756281],
    [50924303891495425], [329491095155040433], [159239515512582937], [152147348853286153],
    [303943325574675121], [54243952978186921], [352337802821366137], [255249970556721409],
    [226312075728100465], [166717862072757337], [197272171848628561], [347115740766940393],
    [241357021058254657], [352836754346290681], [212347211119305265], [193713564180283801],
    [350810181448043617], [199760466071844193], [370498944005376553], [317796414093850873],
    [47574882441161449], [105233382995176393], [208975444837870681], [265928728803450145],
    [136249490365866097], [249552981161834089], [377199195810710017], [140895678076016041],
    [60961890898759345], [381312946451662105], [94943167629506017], [61844798984756401],
    [222619910608349329], [154683579526282873], [115029494288435905], [123724426924005073],
    [79669953400379761], [166801953061601185], [85380398904145609], [43020067334116081],
    [4655437681150777], [66716699912952361], [84187453922101897], [20472387028899937],
    [298605148182514585], [93190167026518033], [352689211009866793], [46317760879707385],
    [323102796517526401], [318169145517039673], [259369137950506321], [28625027890805233],
    [191496320558824657], [160947187504330681], [346912842337712041], [316424061895474321],
    [293827989507204361], [145892939689290265], [238229741695079137], [232758842220789169],
    [156800274450203905], [50493266378778817], [64965654923890873], [233971801731486313],
    [383380015935881305], [334959699382931185], [29918309568362809], [], [118750503594827257],
    [383134986983414665], [111151592732731801], [313294724404225633], [344044264344125593],
    [355704922062856441], [107639330494631809], [260535929247396841], [31049384478830065],
    [163723202232986569], [49112658548798113], [47134137286173913], [65720425734729289],
    [127667656740743545], [242488039479462313], [34618245117754801], [392843719684519393],
    [346422260910983137], [118943893584919441], [64345835941801657], [390160767324703441],
    [378585028546939681], [338502935392718281], [320882107506239569], [201958289639277289],
    [302946501538560577], [411843383450858113], [295494578762428153], [7308494708411545],
    [94333210000780897], [209035929666120241], [67503212032823545], [193099759584954169],
    [319939516465071697], [248441687392431049], [207753441458346073], [356101630051859233],
    [115111127973733849], [154103319032814961], [293248441922417257], [135001371268446121],
    [276582233038946449], [218267585859895729], [216962729554822369], [197000439955291873],
    [245847928940019481], [319333824279514537], [242953772097064297], [301531154164012657],
    [83708187392864473], [304023880212311713], [97185140054554705], [78551902725225193], [],
    [307089309711885697], [223163413539586441], [388132459497433993], [388184477993158705],
    [102229989955154473], [78902595384921409], [408290511120840409], [152340513306040393],
    [408055263516476785], [284810419538258617], [119224463004981697], [228113851182353785],
    [146956764636870289], [141957791102587417], [337353265407808537], [92125293606733945],
    [415692718642208257], [34542412921335745], [15561922745044945], [149961513120114289],
    [53295976016080801], [227133085771904833], [124464609235984681], [242462091163765009],
    [427402203662763313], [129987107580902809], [402889840157151793], [362593108125545233],
    [374420630591107369], [267902869250602297], [176504881722833641], [412408536803498329],
    [429516845329659169], [385860551343941449], [58673697781647217], [381885634340177257],
    [116619278235207361], [23597510542672897], [209402772587558833], [390541801097489929],
    [19450889926182937], [228603817113332449], [311221306627181233], [162319145588412049],
    [138168809803049665], [413660682945945553], [147797788225672009], [394751321529291481],
    [396951029474656201], [204223782456272953], [396253495819858561], [95073245577705001],
    [123293547526182193], [353137504828132489], [39423786414480025], [244239595402729489],
    [191142385198343809], [357376235019321145], [33767852822209873], [156894979360611673],
    [305255294421497761], [254396990469789145], [268587081048681937], [331668832009885033],
    [209502050186814649], [430204229181578617], [435210776086642321], [92298975315959305],
    [168552160903410457], [338852903105195233], [20890986505416457], [350038483588032697],
    [273976238446945369], [55860013791280585], [348602772867902017], [188391959798545],
    [170143214551308337], [86662599613339489], [395827289311015561], [82589153387614513],
    [359977229928966529], [239207624459155777], [23639539969640689], [151655564038695625],
    [309799645731194401], [162748541045676505], [359455740555118801], [392292734741491897],
    [160095398774506009], [171167403658659217], [372983117505322873], [83435529169138873],
    [227256856723616977], [216389208958815049], [328068386758030369], [288984202890326473],
    [257041933891988209], [], [9816708147925825], [406140647222151553], [391056760270351657],
    [238563076238125705], [281794148720686489], [253531408844316769], [150305354351977369],
    [200117828233345153], [209001932641396033], [251397399703952953], [246622828571782225],
    [29477467557470449], [347094034976100697], [28468956064590625], [426709247560678729],
    [268233881102975857], [134656605374992489], [347617377307780537], [52127403282555145],
    [78041666298259681], [386234784814284433], [133766691876243625], [411692708511999697],
    [274508261654929441], [202531420134311329], [423249987664390897], [46526653978109161],
    [448646065146086785], [257238513420694777], [417056992209050665], [350599930913485153],
    [200318168873544721], [256323425211567145], [320295323159173249], [146531821601572585],
    [268510511815111921], [379731718736833993], [130617257289265057], [389648964544252633],
    [37759072440447049], [360901932567849937], [404704997273642425], [403551414774782977],
    [76030063175337697], [271501221996519961], [388749867392407561], [367745104242896761],
    [160275991438983937], [1113043132155841], [321691752854056777], [312606474220703521],
    [405233760853813849], [47310560597623753], [8721444829883113], [60919688762983417],
    [395212810937514769], [251591536966821169], [38147879326414129], [112368410782092841],
    [184012459283462137], [63720288648924241], [267524498879854681], [120359420530000417]]

private def cert3457575_2s4050 : List (List ℕ) :=
  [[140736735441471601], [172162165896358609], [438681459871837633], [210177831805241977],
    [349071474756176353], [87514859557071385], [315894760136406793], [335395965583858297],
    [166295344351421185], [241356601592690113], [], [36708843109512265], [284517167309637337],
    [392767619230615201], [310109227184106073], [439912534099868905], [213959740169346625],
    [25887717974025001], [426137229556029577], [147682876294768993], [266835689494486033],
    [135499404437660665], [315674577838432489], [236579697222284113], [180803686029538081],
    [353675812696809433], [427041646281817297], [178962742340404993], [434865148072257145],
    [442519844314330537], [310071869097639193], [381177656605015009], [394509071748229777],
    [281313865105465513], [70690410493872601], [24783522663759649], [], [343977330269595889],
    [446455573821695569], [393666942974739769], [326350097897989441], [431070401807755057],
    [353586457384627081], [223973816615883673], [222286919593516441], [366527965152045961],
    [196208151600918313], [367893035199219841], [109324792803733225], [274477686147147601],
    [60493347395981041], [4169874680091553], [258710744808248353], [256936140527395033],
    [149008283156843113], [404835642476111545], [284103982921784497], [220690509735254809],
    [453212539677650401], [262359634610636209], [355143698873793961], [149069324608601281],
    [221705213893183849], [398300066260361929], [418020020461174249], [132872879283477241],
    [249641476881437833], [88631339030813281], [264851973279871129], [410473871683551625],
    [379561823068477969], [188139051172541689], [384995505575901505], [439650106568988241],
    [39096598017539929], [428045018375281369], [282111084030569065], [313871650191403009],
    [3460399236352777], [219497400621480673], [463506666978446857], [297217594262690449],
    [346161019767476905], [468003912254677249], [141107185793498809], [3785668694212201],
    [309197462050258129], [436791329475902833], [92456490370718113], [149729582178576721],
    [183893677753777897], [399754889269514113], [41867622133493497], [401032208820167209],
    [316266708075365785], [180247899677223265], [132382067118510985], [255473187054012721],
    [218983753429287409], [61160170909892809], [158107240442396761], [413096608151635105],
    [377598468830374609], [448874009816717497], [350111260631891905], [187896554852594689],
    [104736975094098577], [478955459031133873], [20724028579951129], [376824421436013745],
    [473118985021800361], [], [337391387532994513], [293221856076951409], [127575887119994953],
    [337425641320127905], [340889704087396441], [52176731352342217], [375999264076457017],
    [131604559172124457], [65644152837901585], [70490915179155553], [294561194398035865],
    [210737673054503209], [436535196078029305], [447688184152986313], [184706395598918233],
    [43635807791232289], [218014755638211913], [70871996780743105], [230641523971447417],
    [382607670742924969], [318222721859721649], [10860344001185545], [396921799691900185],
    [145891833579990553], [60257605330786057], [397141611558749329], [190801720823722753],
    [332197695187620289], [456083499688409017], [48664307647994065], [199475537206915441],
    [245798100898916569], [136817593577016817], [220113293637885241], [181695646061025409],
    [321725523393492529], [56643384974779489], [53706830801923225], [268555612377711889],
    [282260648510076409], [145136859410401921], [19586541500584945], [358072095395223457],
    [138840883667089777], [94024098948950161], [445936140561922825], [442627163483023585],
    [96441692280614113], [442089368933870089], [204498356625954481], [142931553685536769],
    [310188107782809793], [], [491633914703350345], [46187755028414425], [452513524135595809],
    [130168092911848393], [200335326849584209], [224466160186614841], [4216120447739521],
    [72742144943123449], [31028969271770161], [131860589365500553], [248456326564840033],
    [200339203776543529], [474289244394154489], [210868556534256001], [43259364020148457],
    [197538366442418977], [27280403894036809], [447255413830706641], [59309314749794665],
    [393744634294962625], [165438240570063529], [263470265913624241], [462727873115007769],
    [301070884060291609], [421593948191725945], [461636111326330561], [138107972088780217],
    [451561176042695785], [19675557968216905], [], [344523730174934257], [500064734619164497],
    [255791992465906153], [308517416267275393], [171980829535083817], [492390869035393585],
    [401498803044402313], [388461121750465945], [264594153716853145], [456178669024631089],
    [409707886732843513], [473984370470806849], [387849146554708537], [356363614659011545],
    [41404496498098249], [293417520124102513], [54478390204614841], [455705941805581249],
    [307366473369794305], [41219768236099729], [236741803709865697], [31165750879230985],
    [399022000739632273], [347590034454812161], [191519839608159193], [65284923738369313],
    [130376375776328785], [328562237164471033], [424369104447637033], [391267679783095177],
    [374920057249264777], [508874590066568977], [306659414846514817], [17752038655450945],
    [361681576959129145], [417314778784705513], [261174406964805025], [447817727402827081],
    [34756098142797937], [269920199676720577], [370747882371770881], [61260406041203977],
    [347545049436702745], [180384823421674465], [488030641925130433], [183580153112997073],
    [435854599654287217], [489384550787569225], [438163750761803041], [477608052776600665],
    [158454213969189865], [977781687150841], [419211194415936529], [104506066950253153],
    [182382896197367137], [286513642810072369], [358563132017936401], [384053961658531321],
    [311685940427567593], [23438766977831761], [450572962776246985], [11474169964814665],
    [89552408737012945], [441335838027721321], [407637874055857345], [303509273340448633],
    [514872118514853553], [3134110150438153], [512761527053591521], [414813862695805873],
    [85300330637894545], [117904366119680377], [], [80111330239273681], [3196603730935369],
    [332479653120047065], [371667475617576025], [6343848024779977], [1629279333394417],
    [422697695870433409], [131546975898035473], [193727952352845361], [105448121991032161],
    [3665397336082585], [16396954334774569], [164488409236554745], [300576839742802489],
    [346111052334480625], [414096105811582297], [82212023131277857], [313318437329599705],
    [78834955559875441], [161387459914833361], [309683003807546113], [312376242914114473],
    [105890134570916617], [33936072518363161], [517591190555600353], [17726765141254321],
    [311343739852347817], [65134814457713857], [38717040525783409], [481710729392220961],
    [156104898654021721], [499654117967748553], [56556787245027313], [220168579925672017],
    [263916821708033857], [179647053306046849], [31430758721466361], [504000969637555729],
    [293667744207760009], [107532283846044769], [144685997925172105], [508881560426463481],
    [291632876363449921], [363194256186214729], [87414573501768553], [59550390293183929],
    [316514998755718825], [507058021138393009], [387886916625511705], [480940416800497177],
    [390420074224022449], [1613086744479913], [239883016426743745], [52235533751066041],
    [250611134433519313], [370740559358573785], [336555423288353569], [516228448372965025],
    [499867832226744817], [322245712616675305], [502151429263224625], [150432910813514377],
    [532988216955989401], [346439761449366625], [55293610361917177], [250615042573650817],
    [337878565812163393], [261267499844081233], [509026554630133489], [445299401498391145],
    [142977401011596217], [237625315917007105], [144507564538534825], [325869432796164241],
    [171669757015610545], [465060012437579233], [522900144018418969], [181997625747982201],
    [346952124758336257], [383190781971925177], [497719037047846249], [360137902079615449],
    [506383677146075041], [473421896713055065], [411966474956778577], [87822508834905337],
    [148635177592404361], [248491668016483225], [60950228609399905], [219066995249113441],
    [57400886992180105], [56247154989535249], [363656224514765185], [405553183113035065],
    [474765599304291049], [55803807565341169], [320308188017188825], [534579389876412529],
    [405034265235283921], [206475882087416497], [256233954867940633], [201326707580766745],
    [427476946475728393], [525948043841895601], [368491721266995457], [172589111991833449],
    [32130213586970953], [346633402120208545], [235372282689584977], [175597443061894201],
    [399755425482026305], [441832070268510505], [418559260427379217], [357556865747124889],
    [535229943275925145], [30609958027913521], [220561074474959377], [124331631124311337],
    [373615085246734393], [96004903352369233], [91136148843712969], [328767470773593505],
    [375812158302243361], [384831614630466769], [423181447282239169], [360214748296479865],
    [452390182688737705], [422716419277071841], [414000866570413849], [326929989392975881],
    [451755516938752633], [326750359060665601], [395314949867183545], [], [283058461306425817],
    [141355949367230881], [180028944672415177], [142620568086659641], [87928790559531841],
    [305191145205416209], [184397550989348401], [307393701577400161], [392890621722096265],
    [367991114944239121], [171340777269539881], [50576128178974753], [37989223773796825],
    [39656920543078513], [515928797397004393], [240650598202726585], [407126784649835641],
    [339578765836584361], [375881040387939337], [434193692549420257], [458208679135483825],
    [216359636918733481], [56398373151929857], [378669825728472001], [326395316564800369],
    [388060302124588105], [59507182487912137], [216001631493698545], [99663465655201873],
    [317086089301982521], [350859033829486465], [462696404977751545], [169793159158772785],
    [64427917900713097], [6506826684132745], [166314004980477745], [129838115999787649],
    [259926617011436521], [217742853901018057], [461639582034209185], [92466300400719649],
    [391930882929587161], [124754803793907577], [18580990113779089], [342475199711038897],
    [401840855255118361], [229002047906180065], [136884666766730977]]

private def cert3457575_2s4500 : List (List ℕ) :=
  [[215227511400905617], [253080120730804345], [82708851930333625], [246351629567206609],
    [346031905956867913], [165099298957594585], [379549069563847585], [27563039961856201],
    [387763466704281841], [251175372982674409], [392718491842976641], [298193468256989737],
    [283966465055288473], [507279824120412769], [533590732095159961], [309784718996053297],
    [500816477608222201], [141443537304352897], [327295601284630081], [527154158513647705],
    [149403545295407833], [201649375742118769], [44497298085179497], [320326899833691841],
    [372033926583185065], [39345965842479505], [224582008188559537], [381891232805425633],
    [46193550007011865], [527711522713138321], [71246680960640377], [10439647711046329],
    [550885618501470313], [142448858082103249], [366306939310114417], [463978827249936673],
    [385578705891737329], [287802200955474841], [39251730062456161], [244100161131244129],
    [369262443637873033], [504137579165002537], [281135780329878913], [359403959903049025],
    [458620878363794929], [123960298435450825], [274798731203168329], [548045417210596465],
    [456365805411453649], [468205067224486777], [205005547042684561], [8196341655194377],
    [312604481963921689], [222948127094492953], [50228452148617993], [112557424949505457],
    [261384269220751465], [489985005731131249], [492622775517029065], [518964677649343225],
    [351892367291250985], [529289734001917537], [529328433518175073], [154544116915502233],
    [288551878151240497], [284666122637815057], [249221805912131113], [50808797499866689],
    [387060180642826729], [372853068993705817], [434707307145986377], [213417715850048113],
    [574127072563176313], [46370598797455273], [168015825414505225], [517662716859672289],
    [442086138645529369], [], [418983343014991537], [199160640858913681], [354268316181198457],
    [101700582435306937], [544752345954899785], [77425444080896161], [211088648613331033],
    [548102371676506345], [280938470025889849], [408699764160597313], [394008843990798721],
    [383580473055705481], [222316558348010257], [444438001616196649], [250683520982088697],
    [317492481600657793], [59960444615185897], [192310170514336801], [398331139255003345],
    [444840334700711785], [546385955769277441], [192818319309468817], [453393825860309473],
    [195304838146015153], [347084446597919593], [146466958280544625], [575473790188551385],
    [201339460163193889], [157875086047408441], [244688644777803841], [147011835487460737],
    [255067180289510161], [5676556244535433], [312650196110162329], [487369239012569497],
    [81348360359549065], [212101500214346545], [561376456456327417], [591184594846942801],
    [140074257649242097], [400459951004870305], [112844143032887257], [311275955289005521],
    [487231106729051065], [323060017145558209], [294087904114643833], [488657597383382041],
    [51856602976535185], [362029644377459113], [330277547155905985], [210868187014634425],
    [353150001150945241], [365322019505420449], [76170115100123593], [213693100005769201],
    [127420843497249769], [150398131083126265], [557959318451650345], [285985508330678833],
    [423257733179727001], [589491457978865545], [113691577833045553], [358145248691324545],
    [51886643989689913], [471258240770743585], [180300594945779929], [562829361974188105],
    [219378122831092585], [472512526247279545], [572298246215940865], [546439122185558185],
    [153927872365521673], [481637865606337249], [266040345550498273], [285959134719635737],
    [167778265257365929], [], [64651089045217393], [224695292082533593], [386848563529803553],
    [578274717040322137], [433660600322723569], [567961784956660561], [245634815971922233]]

private def cert3457575_2data : List (List ℕ) :=
  cert3457575_2s0 ++
  cert3457575_2s450 ++
  cert3457575_2s900 ++
  cert3457575_2s1350 ++
  cert3457575_2s1800 ++
  cert3457575_2s2250 ++
  cert3457575_2s2700 ++
  cert3457575_2s3150 ++
  cert3457575_2s3600 ++
  cert3457575_2s4050 ++
  cert3457575_2s4500

private lemma cert3457575_2 : Check 3457575 6860672 2 0 70000 :=
  ⟨cert3457575_2data, by decide +kernel⟩

private def cert3457575_3data : List (List ℕ) :=
  [[], [], [1176360606991], [], [], [285958961304013], [], [], [412357456190683], [], [], [],
    [1846398609393895], [], [], [], [], [2184635110300723], [], [], [], [], [], [], [],
    [7785784752976765], [], [], [], [], [], [], [], [343362344830165], [], [], [],
    [6256785242208673], [], [], [], [17036090281024111], [], [32424758595198253], [],
    [40722984315299899], [], [], [], [], [29609385716841031], [], [], [], [48670955816932243], [],
    [], [], [], [], [], [], [], [], [], [92009606764720375], [], [], [48177382525303861], [], [],
    [109173447349271875], [], [], [], [], [], [], [], [], [44705981915452315],
    [145070589682471897], [], [], [], [], [], [249370754052510451], [], [], [277393416227661745],
    [], [108498693679569469], [], [], [], [], [], [], [140281492082432599], [], [],
    [338917098289388707], [], [], [], [], [], [], [89469153641151469], [], [], [], [], [], []]

private lemma cert3457575_3 : Check 3457575 6860672 3 0 1700 :=
  ⟨cert3457575_3data, by decide +kernel⟩

private def cert7082437851225_1data : List (List ℕ) :=
  [[18826764837768067], [], [8395967196233179], [23662861204000141], [20653189829138047],
    [13145648032307317], [9423679529238985], [], [47529924792420943], [43465756071970339], [], [],
    [294543953738707], [53937085711275385], [2577599589563191], [7023578257530319],
    [32598615780941281], [9962721444211927], [53121352186732681], [], [79956255160904371],
    [3373131379192021], [], [33865188430990981], [], [57122748799772353], [32511368921586277], [],
    [92660477427394477], [95706173407122451], [113147538241211995], [], [46932160116986887],
    [95282900758908841], [4711496495757343], [10237518263850391], [93662725622061397]]

private lemma cert7082437851225_1 : Check 7082437851225 14054155252319 1 0 600 :=
  ⟨cert7082437851225_1data, by decide +kernel⟩

private def cert50622355575_1data : List (List ℕ) :=
  [[156573697561741], [], [63050169616645], [75484662302671], [174476910732913], [56218679498503],
    [304015178288563], [], [9962115752545], [112537901763949], [], [], [482956198910173],
    [104747754199783], [288748832736265], [49565437208641], [505325844283531], [541672588469497],
    [245454988748803], [], [133224181263805], [14095475709127], [], [136684118018431], [],
    [364682394825655], [460281872301283], [], [21537527525851], [245101233363613],
    [583371098050069], [], [733704934470841], [184183965620047], [450405790681585],
    [53001083757481], [107095922500915]]

private lemma cert50622355575_1 : Check 50622355575 100522617728 1 0 600 :=
  ⟨cert50622355575_1data, by decide +kernel⟩

private def cert50622355575_2data : List (List ℕ) :=
  [[692687686961713], [6900902927284201], [7880911393048321], [16131695251627849],
    [52650015428672593], [37767631641807889], [38931194655102265], [57993509368150561],
    [6893184175306225], [55547842081591081], [14056017224046745], [102855095509830049],
    [112930222034629561], [25314733952410633], [120645206026071697], [90470789285428681],
    [92209725750333793], [113693689163481961], [92436469682595505], [159811669185674593],
    [70912066593977593], [133663504626341065], [172012090614721465], [137587043083510177],
    [121091610688881817], [236040814276402801], [28192265441741593], [214553705434856737],
    [179133562366998841], [350350458405339409], [81889449956872273], [291534128319297913],
    [44333699703373057], [246559035741103081], [316961504883429169], [298917187485075433],
    [337780552717439569], [464062088971673617], [486769698771256969], [234967925771494081],
    [116550463988584729], [285789765643780009]]

private lemma cert50622355575_2 : Check 50622355575 100522617728 2 0 600 :=
  ⟨cert50622355575_2data, by decide +kernel⟩

private def cert6125305024575_1data : List (List ℕ) :=
  [[13367848113584053], [], [23144119546663405], [23414286249813127], [17706218735256505],
    [3181640894253439], [6634302398641291], [], [31243131429556009], [12011480589533077], [], [],
    [16217845860838021], [55657995024303199], [51371054838007825], [697690474270729],
    [43093988627903011], [15566654535719041], [41302228737015643], [], [15392682979495525],
    [607108629662527], [], [43729372113145783], [], [55980756846465967], [31216813893685051], [],
    [94257629307318259], [93360536173685317], [23230976675533693], [], [18786962028125761],
    [56867422189082119], [26497661544141625], [5036085143194801], [79140424352815627]]

private lemma cert6125305024575_1 : Check 6125305024575 12163237364096 1 0 600 :=
  ⟨cert6125305024575_1data, by decide +kernel⟩

private def free680625_1x127s0 : List (List ℕ) :=
  [[], [40585834813,0], [40760628343,0], [28089053641,0], [31330559215,0], [15428289211,0], [],
    [707547193,0], [54887880037], [], [], [6341220181,0], [44931055567], [13168238497,0], [],
    [12983236051,0], [8893412113,0], [74282695819], [], [96669927733], [], [], [11387448487,0], [],
    [39919509535], [1135161451,0], [], [114512263843], [86126437141], [134216682445], [],
    [7160063185,0], [129443991031], [131420239177], [], [108925887547], [106135703923],
    [51670981861], [92821129183], [], [82875125917], [25674291241], [174698042191], [51354342427],
    [46331129497], [], [130083049597], [112186184119], [], [157669933237], [73560656431], [],
    [44744929657], [128825625457], [217379393629], [], [228406029583], [], [160847297287],
    [21571134553], [215493477457], [], [67066367491], [], [181110219877], [37376389471], [],
    [84170616919], [], [], [158810496673], [136437418765], [], [168112702021], [66424929343],
    [150808912183], [297048549001], [], [217774435195], [321746916601], [54918331243],
    [282009406999], [], [147604613263], [], [], [266390544337], [], [193951729597], [10434307459],
    [296236385269], [266314613983], [], [344501075413], [], [16902933133], [92570310727], [],
    [408966891973], [406366365073], [], [355177882369], [257007828589], [], [188618682277], [],
    [51404352919], [], [414738780175], [], [86956992019], [111876783493], [], [], [],
    [71224928449], [52182295783], [166945855033], [479226083827], [], [], [263464218397], [],
    [463793173219], [277118188045], [477391606591], [129710387473], [195818735755], [],
    [127286457511], [366713534245], [281175848041], [520078691491], [], [566087507809],
    [399463326811], [], [206554006783], [400391971657], [], [417226328635], [379738624441],
    [584669438323], [396069075685], [88676428843], [], [501971377441], [], [], [118943696017], [],
    [131247137347], [], [168774445615], [418457849197], [161326140319], [384659387761],
    [664292932585], [518691141667], [482679683221], [], [410884115071], [8869613257], [7960125955],
    [334077287725], [127245772531], [], [], [624661450327], [358033985947], [], [598194443773], [],
    [141348886069], [548397698479], [], [], [150418138873], [759695911603], [], [735534987505], [],
    [619959709717], [56941473997], [531093959815], [629677098457], [699536399179], [458989939273],
    [309338829187], [516944811181], [782081859295], [491728842595], [132801304609], [839682595411],
    [], [100561529527], [], [711868726063], [55137932545], [], [], [821578082539], [326643419617],
    [], [720416005639], [798268733785], [454617178315], [], [786830049007], [], [361926900781], [],
    [490448294449], [789663932587], [], [704419184809], [], [811192239259], [44827219399],
    [405804560197], [581392359619], [448681483387], [323723660269], [], [], [338796668125],
    [433108194583], [], [], [286395665761], [], [223546349785], [700025250565], [], [186229620727],
    [57082376437], [32751190639], [281655377473], [], [224402393521], [661144667179], [],
    [894547898467], [681292139221], [926026554703], [], [], [298019531275], [460192447669],
    [980590173037], [280065467431], [480898601887], [], [689847691753], [], [216660554977],
    [754445426509], [526328425093], [], [891482810863], [621077433793], [1122938771257],
    [96515009779], [159085306909], [157902355543], [], [4058362453], [], [593471143123], [],
    [31793628043], [], [], [793221264109], [999192918265], [677645743903], [921838053739],
    [312107990947], [926655235789], [], [122385658879], [1092158195665], [609188242093],
    [905582969971], [402466170853], [40430335711], [102506130217], [], [1220534826529],
    [62591577883], [], [], [1278390782731], [568099900285], [854541994933], [], [218302759681],
    [254889078055], [], [469776301681], [498991285483], [], [775494125401], [], [],
    [1183654995829], [], [121820087995], [725858133223], [], [776302817125], [], [1087062716833],
    [1374214565389], [], [1389998234431], [779475184381], [355269292087], [], [898413102721], [],
    [], [909347585017], [1336028836645], [], [], [775050418063], [1203677176711], [936306000601],
    [1389687343507], [], [1389076614901], [], [336840420967], [], [1242618705841], [193664406571],
    [150412578331], [1080888391495], [], [], [410843968777], [356119427749], [408840415135], [],
    [498493203037], [1135462504087], [243584621545], [], [], [223324342405], [], [862164761149],
    [994424944111], [1329397322689], [], [1296871142887], [895785130525], [423547026403],
    [1201571586133], [], [], [297593210905], [], [821902313023], [421800327619], [1238587318837],
    [], [639145492717], [], [679471415845], [1082966354455], [1368433531753], [], [],
    [1514182225243], [], [142692832915], [], [], [633926748745], [918785983291], [171108731293],
    [347915788879], [1090452385825], [1020885555097], [1300177786963], [], [1121064699793],
    [1107969863491], [962510883631], [1480237523053], [1513305672313], [], [1504126756585],
    [999650018083], [], [1184008590043], [], [1295206782853], [1187512265599], [443765474641],
    [863288364151], [], [634994218171], [1246713825325], [1268910881779], [1626463415653],
    [954091871839], [], [1428979699543], [191865492943], [992267307937], [246908615449], [],
    [529281484939], [], [], [258244491769], [1759437422515], [1734413396977], [], [1470543997717],
    [], [243711335815], [], [769525250815], [1179923648587], [], [1336665525577], [920843660533],
    [], [549282965095], [1123603492273], [1425107069143], [278998343779], [327241806733], [], [],
    [254519466109], [1728410808073], [], [227231215663], [], [], [1162922991595], [918671736925],
    [761145975445], [617316454159], [921298297945]]

private def free680625_1x127s450 : List (List ℕ) :=
  [[], [914387314123], [], [76260063235], [], [], [], [1241675412451], [109252442893],
    [635319923911], [], [], [1453229123089], [839928585595], [], [], [466026154675],
    [214097336095], [1753211154397], [], [1042132872289], [2035501801819], [1065193596889],
    [1725509699731], [], [1126340307823], [], [117034949305], [], [799056665899], [],
    [579596619619], [808580736079], [1152521800333], [], [1240254296473], [978296598463], [],
    [435449276341], [], [1296084073723], [464977995373], [], [320264639647], [891502264945],
    [392242481047], [1386392290537], [1504522522915], [], [], [1721010085057], [], [],
    [1619928778411], [40989234973], [1988681238871], [1179268324693], [1206046192591], [],
    [1061762802643], [540145217809], [1145539436683], [], [1403751624367], [], [], [1317298702879],
    [1973154433699], [], [1469155887565], [], [1626161020165], [], [30359753719], [940329663619],
    [8182304173], [], [1283860615909], [], [2172790120093], [511987197655], [], [1839944622619],
    [419217856339], [455426183365], [], [], [1701221463733], [1777120390657], [1714995870247],
    [743671072633], [], [], [410131318819], [1998403567765], [], [868606903897], [2011032867967],
    [], [1491164798665], [], [], [383910489019], [550702974253], [299088515935], [],
    [2416949731753], [1928378523619], [], [566338202785], [1606592744347], [1289497580755], [],
    [1536912263305], [], [], [574591360549], [557418557803], [], [178911007255], [2154093958753],
    [], [382436638855], [2491791954385], [], [1947703942531], [1829262395893], [196612729711],
    [1748937513145], [], [1086418602673], [193850463529], [1246621660117], [], [2242705100941],
    [2485122662983], [], [1307237165503], [2386933670071], [209360137225], [], [483027166465],
    [1266293515315], [1115547497821], [625749123991], [], [], [2503012054747], [], [748722361363],
    [710372414341], [], [], [2501633851765], [], [693678942913], [], [1876786528999],
    [1489054843891], [], [146139581725], [358824443917], [2318382693145], [], [2308309952707],
    [2194606440571], [], [], [479893499173], [1556396907505], [], [2701897557271], [],
    [1800925417051], [117718966675], [], [1803586598143], [], [], [1255826911855], [2729722039873],
    [], [2053386919795], [], [], [2267261334229], [2056396322593], [2671587704647],
    [1719224822425], [361266381457], [], [], [1256170251445], [633788426287], [1578928331629], [],
    [1834107343339], [], [1156020416035], [], [2490523428103], [], [1489186349701],
    [2326503103615], [], [161387244745], [], [907957444027], [2811143233267], [1589567082409],
    [212199448225], [], [2902144726597], [1148773365643], [2326122724663], [1156031265199], [], [],
    [], [2009362379407], [], [1075765971079], [997072024063], [1786505779531], [], [1476780862537],
    [1872433576621], [1319453298535], [], [1123516763359], [], [602861002537], [], [497167441441],
    [625163186971], [27712425613], [481331854789], [1122131917693], [1883825912329], [],
    [76334245627], [1297719327865], [], [137070943069], [1195776056725], [2612525734927],
    [65773169671], [], [2736911955475], [726876123985], [1017461300029], [], [], [],
    [2149105494247], [878175684703], [373913404465], [2132439603883], [1597614909781],
    [2351118725275], [2182217295373], [], [67048473925], [1652920951057], [2249527888579], [], [],
    [], [156870762931], [2379872538655], [], [1484233369441], [], [2277858719449], [1452341585299],
    [2237323225789], [], [408293816053], [1248667078255], [], [2513809656691], [2743638314929],
    [2326670793373], [3164786201935], [1883941194055], [1986556742809], [], [], [2189907735697],
    [840363245833], [625857199171], [1992663507637], [], [430803415717], [335420101609], [],
    [1024467473371], [], [1146833662327], [], [211785707503], [], [1569353536825], [2260643239525],
    [1289775152215], [], [2464598925511], [2812525916185], [3298610714323], [], [],
    [2404775248381], [328676613571], [2042562435637], [], [], [], [181487999263], [1515383715691],
    [], [2269496047465], [1932345947341], [111888723967], [2558640078289], [], [2388372679555],
    [2214685605697], [248571518779], [], [450785918437], [], [1242498590167], [1522894741801],
    [1726269530395], [2284142317465], [2468150731531], [], [1253407821103], [], [], [70614081319],
    [], [3169824325981], [1841299577749], [2297959622671], [], [3340936365133], [1399798795609],
    [], [1686962527615], [1012656470731], [], [634565840131], [3419688527917], [1727221163365], [],
    [1747473921367], [1689666972841], [1215383315683], [2889328534171], [], [], [705257763283],
    [478390854463], [], [2806394006071], [260291768755], [2133320001829], [], [3006641567851], [],
    [1331753562511], [3420530284897], [], [], [], [3172877455549], [], [1019163419779],
    [1964993883247], [988085508013], [3002620967527], [], [1507112340913], [], [1380574859305],
    [3544300227469], [310948911943], [], [291089570449], [], [2880709665859], [1846446634861],
    [1116376291123], [285910413727], [], [2488580506849], [], [1206594096217], [], [474081566341],
    [2347400672119], [], [3318385945717], [], [3494919847399], [691295872825], [1518684689713],
    [946171089835], [], [2642657269333], [3055293763279], [], [2657396872255], [], [1102479160969],
    [1484076919747], [], [2448640287007], [3642861218545], [2220745678243], [2604100578139], [],
    [132967327237], [3400133586877], [1064115003127], [3740168371273], [2387670403393],
    [2353770467131], [], [3613577334571], [3661371903901], [1571862936535], [1598128180693],
    [1573255937569], [], [], [], [731238928309], [2280741367405], [], [1657480805497],
    [3704668533919], [516602752747], [], [], [1282243884763], [1499488356871], [1274208195409], []]

private def free680625_1x127s900 : List (List ℕ) :=
  [[], [], [1879635603649], [1937568849595], [], [1601101633309], [995715368617], [],
    [3756888021409], [2545043054035], [706420212037], [], [262717906999], [40639991983],
    [1031961878695], [1593060814321], [948787700899], [1280729776015], [], [2575494720391],
    [2588863981273], [2609126187775], [2857356003025], [], [], [1768577930299], [3675090826669],
    [], [], [1857835617247], [], [140486789335], [], [2925894175117], [79890286789],
    [1274739852991], [3304874813053], [3460827253687], [], [3210320838139], [], [3939115320925],
    [3350186098327], [], [594132126433], [1592623201543], [1697048594707], [], [2276648558539],
    [2733461621365], [], [852586173415], [4120335301945], [134528148319], [], [448200636841],
    [96567544291], [2260410258517], [], [1444821543181], [2908402098193], [], [1140347324215],
    [1655350105225], [388889390317], [615561287455], [425125946845], [], [1009717379215],
    [3967123411291], [], [2035242421579], [], [1817394577909], [2582325134521], [1980449518195],
    [], [566930054443], [], [3034888131427], [4182670379989], [], [3620389562509], [2143828252231],
    [], [3107247815569], [1336366061323], [], [602594446345], [2194731883957], [], [3670575614203],
    [2183028529447], [3658878115237], [2307361882783], [1224747001969], [1447650997993], [],
    [4275438225889], [2022732684307], [], [1972194317629], [2046454908655], [], [],
    [4214209282405], [2074308084907], [3284479225117], [], [1319877740449], [], [2638720422343],
    [542325781273], [], [885843358915], [171398087989], [3836538857647], [], [2587089974257],
    [3922342858345], [], [2392501772053], [1339569694087], [], [1223956884223], [],
    [2874513270775], [2785634988361], [1748580947587], [], [2731943163457], [3007826192443],
    [3997533846445], [1232551779295], [913822055581], [116525768731], [900990520147],
    [3132279629509], [], [2010044146813], [3188994149557], [], [], [1579564682791], [],
    [3535761570673], [1391273534557], [], [4343165914957], [], [3318954569809], [3751961550283],
    [], [975743201767], [], [4291272298597], [315466720561], [], [3081997682263], [],
    [1716860056987], [2941422464581], [1306426645567], [], [], [], [4086250916089], [],
    [2144619889003], [3057368245213], [3848254611991], [1861609758817], [520548928147],
    [3456859155409], [605589905227], [], [3864835885423], [], [3831402388327], [], [],
    [611055093937], [], [], [708017026501], [2146058815423], [2969759461777], [484858929673], [],
    [1908150428923], [53558696557], [4454636366899], [1478818429861], [1643476149481], [],
    [3057909397519], [4793979874273], [2706040743643], [], [1480845557593], [], [2772649400011],
    [3481735514941], [1904773242487], [993777683695], [1989334618681], [1670361402355], [],
    [1404864980707], [2886775820629], [4577500478989], [], [], [], [2106592394947],
    [1634381620021], [3562614631591], [], [1923163777567], [4239952808215], [], [3627467125339],
    [1770768444877], [], [], [], [4647600048829], [4371230645065], [], [], [2969336663611],
    [1705875979705], [4407939321715], [], [], [], [2818126575829], [2934558769999], [],
    [3705265583431], [225914606419], [], [381973024267], [1041653527165], [4336929328687], [],
    [4276215758713], [2112545674609], [770123057131], [3411075679267], [], [858041999323],
    [2524676765005], [4477107665029], [], [3715345455817], [], [4552290267073], [], [],
    [2211041611507], [4340418454045], [11451831721], [], [1796207145121], [], [1175224455193],
    [3868778569939], [], [3241429801783], [1607942658433], [], [], [], [2199169358065],
    [2009621601643], [4472560345507], [], [3015349283983], [3169900824199], [], [636091369471], [],
    [1852164229705], [140532360067], [2992916037109], [], [], [4641309369703], [], [415191189463],
    [2105774018857], [3058502464867], [1318916035525], [], [1902308503735], [595460366593],
    [4106774489851], [], [4685414226553], [], [4796980643563], [4218829488535], [2757614932885],
    [5155441283599], [], [], [1844057587219], [], [2693539574077], [3673490445031],
    [5111987796025], [3396682892383], [], [], [1173233956009], [], [1500487621645],
    [2207257161535], [], [], [2913696670915], [729508311475], [], [1418272078045], [3834351154267],
    [], [233963213899], [2874223014391], [], [], [], [], [], [2806536411235], [228711855829],
    [68288396623], [], [3450151258303], [2362147421707], [1916344705603], [], [1226841235309],
    [1710767194663], [], [4841727404197], [3758145879967], [], [1413870174697], [4181835839011],
    [2980813880545], [], [], [3825694366483], [4256633097343], [], [], [1027165159873],
    [977672596723], [3759734647909], [], [4676714258347], [], [373862604373], [4228866136783],
    [4824877950625], [], [1215285708487], [2887410479641], [], [1987854256657], [49711126525], [],
    [3308876302759], [1402667982073], [], [3328234676059], [2965066560205], [], [4382529387007],
    [], [1413543862147], [], [], [4019406106285], [3198570120307], [813487357663], [],
    [5435119808983], [], [847807222351], [4950360170017], [], [1560963416473], [2879601476179],
    [4864408571773], [], [], [3935556760321], [2027948561971], [1915794113137], [335224205149], [],
    [5151594656149], [2269640528461], [], [284152351615], [], [4177989956299], [5287139234677], [],
    [3241692374203], [], [5043412269925], [1505448539185], [5621922006871], [4070722162345],
    [1050753080035], [], [5346237561157]]

private def free680625_1x127 : List (List ℕ) :=
  free680625_1x127s0 ++
  free680625_1x127s450 ++
  free680625_1x127s900

private def free680625_1x139 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], []]

private def free680625_1x151 : List (List ℕ) :=
  [[1579822687,0,0], [31803420001,0], [5619730999,0], [28714991779,0], [], [8090262865,0],
    [49284548125], [], [], [38354064781], [1567160215,0], [7617547513,0], [], [54810411163],
    [93997024873], [34579996723], [], [57050516077], [], [], [21458773039,0], [], [35056770055],
    [38044280947], [], [110466587563], [44571492685], [52841362117], [], [70003549417],
    [6650620735,0], [11864377825,0], [], [38834142979], [198220876603], [198198166429],
    [109192083943], [], [38406380053], [130836488833], [69354828055], [106551940291],
    [205121180401], [], [11909466997,743516], [186126422815], [], [120108802285], [180954869143],
    [], [139107855889], [8727813193,1800207], [239067646165], [], [86228256535], [], [63229271311],
    [183309898225], [22327479529], [], [66509328523], [], [12966521629], [59008606855], [],
    [189837972703], [], [], [121253520121], [161586767749], [], [9309919741], [48695259367],
    [1715870623,931346], [81801948769], [], [52792977955], [37224477265], [316645662835],
    [175506302527], [], [53563165975], [], [], [275627289961], [], [216096913717], [12799742155],
    [176549577517], [86466465991], [], [56858918413], [], [170678472325], [183391776559], [],
    [14653662589], [391117422697], [], [240078822169], [428724757477], [], [8117963869], [],
    [145938277855], [], [84310790359], [], [468127582843], [463438612285], [], [], [],
    [351340506649], [541076536207], [114218110417], [209835020635], [], [283146602131],
    [363189168661], [], [451044237451], [247013392645], [605109012775], [55298057833],
    [87252047923], [], [123130598191], [245814254557], [358436980609], [174570536683], [],
    [242456474809], [533944602211], [], [310304404903], [226966968289], [], [], [630620762641],
    [597364976827], [296472547741], [26239791379], [], [172426151545], [], [], [534513426025], [],
    [198278883307], [], [357330010903], [560086797157], [146926020775], [219068554057],
    [547324834753], [382242865387], [449779599565], [], [541656236743], [319787021857],
    [385816278571], [635969920549], [731761737979], [], [], [820944944095], [6563295139], [],
    [229080226549], [], [508013740141], [154937247607], [], [], [412146222289], [412730726203], [],
    [505728674569], [], [710017104205]]

private def free680625_1x157 : List (List ℕ) :=
  [[46117450915,0], [7725700429,0], [11644702897,0], [], [36466828483,0], [32331448855,0], [], [],
    [49835291047], [69290015797], [71615716555], [], [], [50032990459], [3745378057,0], [],
    [1502372359,0], [], [], [116201366557], [], [10007150581,0], [49307710129], [], [4642761673,0],
    [154486849063], [164285416591], [], [28757408011], [94441832629], [109547427907], [],
    [177205820713], [144503141257], [53897373463], [195600473917], [], [60403485535],
    [217852436227], [80680085365], [35413412833], [156824678755], [], [64590478399],
    [237897284845], [], [110565411079], [18175468669], [], [163048457731], [209692616587],
    [105864383263], [], [147573432397], [], [32687837725], [116360488483], [99301029067], [],
    [180696780025], [], [289135755799], [183533885533], [], [296072103109], [], [], [268086468763],
    [53940645583], [], [108609939127], [243518926477], [81647266381], [11442922867], [],
    [118113580609], [367352520595], [274465622209], [367032871909], [], [61064495509], [], [],
    [181665708187], [], [254711641087], [26488503289], [430350039751], [164154543781], [],
    [323847005479], [], [220117993903], [309562908349], [], [332270565943], [301397549851], [],
    [324611406619], [335761424815], [], [296507466583], [], [387488828749], [], [402833355325], [],
    [88029055033], [509382061687], [], [], [], [542071274683], [557959103005], [234732036499],
    [549201286513], [], [130839619441], [543900326623], [], [387394687033], [632637085999],
    [201625446637], [150986366779], [168476469793], [], [422577428869], [290761663447],
    [452516437603], [453423355465], [], [144613632811], [642142868137], [], [321109958005],
    [613906902499], [], [286266837457], [41680781875], [545407836817], [121773546007],
    [310170350185], [], [336879318331], [], [], [727078437115], [], [39170945785], [],
    [5893781581], [707172958927], [652287385069], [177716190187]]

private def free680625_1x163 : List (List ℕ) :=
  [[46793636731,0], [60674046919], [], [44269292653], [56089963561], [], [], [52595224921],
    [67131400171], [89569158613], [], [100441875199], [37245677125], [16968619015,0], [],
    [7034397241,0], [], [], [84429204931], [], [106868146747], [144203941639], [], [16926601999,0],
    [132546647833], [98672770801], [], [151710940837], [131038520563], [176356066045], [],
    [27136756567], [30106252255], [68710973353], [167009030443], [], [12926383489,4397070],
    [16407053917], [36249415675], [138215514631], [225855258637], [], [82049443681],
    [264284637667], [], [126843279289], [136847322379], [], [96050784589], [272532851173],
    [96717486337], [], [55661075563], [], [28151946115], [294684724045], [114774020581], [],
    [79974441199], [], [131159075113], [87404827675], [], [149649560755], [], [], [304909199509],
    [54262909297], [], [188033247625], [175796629531], [384850461187], [201212172445], [],
    [116613024823], [381983659021], [7592873767], [176541330307], [], [89830942027], [], [],
    [66738266053], [], [], [11427318463], [61513070713], [425043769723], [], [349646352985], [],
    [114457422577], [487627465363], [], [348974119177], [122443462885], [], [448859796085],
    [43934253073], [], [508910036329], [], [541068975907], [], [297633753595], [], [419009724127],
    [401258863561], [], [], [], [294064453429], [484428861043], [80217462349], [429880293679], [],
    [346276092535], [609153213313], [], [201110756671], [10479265009], [612054097195],
    [656244094885], [192201188455], [], [213483315379], [192047102185], [254433723133],
    [643628810959], [], [401785913941], [63826754311], [], [421001902747]]

private def free680625_1x181 : List (List ℕ) :=
  [[54218594473], [], [19063574107,0], [41619006607], [], [], [23562720991,0], [25729522141,0],
    [46323629827], [], [4486780849,0], [40772384851], [120642845929], [], [110445718207], [], [],
    [92640359341], [], [88440536965], [38636992873], [], [75808248889], [111310226143],
    [123199279687], [], [167431773619], [37798483501], [78965738779], [], [106093215073],
    [201539658001], [230502443407], [188628770989], [], [214296338071], [258906293467],
    [13668558973], [95572731937], [169703932459], [], [258358371799], [110437252693], [],
    [283002867583], [72879437845], [], [249576418699], [148679658739], [120617279287], [],
    [81611328109], [], [192671085805], [14509614907], [170955958531], [], [364759059241], [],
    [97721696143], [239220187429], [], [217612273525], [], [], [84306370243], [50425325191], [],
    [126431694895], [275069067109], [273284893981], [213174100075], [], [337808265121],
    [204952485691], [143453735881], [113959733197], [], [178259287813], [], [], [381488616403], [],
    [334792790455], [155122988305], [36330052543], [265719320197], [], [512847325279], [], [],
    [199963290157], [], [527073683119], [332704673059], [], [560726622307], [308129520103], [],
    [157000942927]]

private def free680625_1x193 : List (List ℕ) :=
  [[], [28659867655,0], [55660044763], [], [], [92825916523], [111778509673], [22204453567,0], [],
    [57952972333], [74491982911], [73074129925], [], [141169167883], [], [], [96531453673], [],
    [143190310465], [30093160525], [], [98802249661], [141363325291], [183478656499], [],
    [33988077295], [116478066841], [139670136199], [], [235143018637], [97602831901],
    [215070846043], [61107307441], [], [55171158307], [98544996103], [232086551881], [69937511797],
    [219222500599], [], [222657635971], [126428439001], [], [204829213963], [207340713817], [],
    [149470013191], [164889443167], [182080279939], [], [130626002305], [], [277756011697],
    [52654044967], [160617652543], [], [162885676885], [], [62093693275], [264589215697], [],
    [105981593593], [], [], [300632850559], [406676460499], [], [433546732027], [71164982209],
    [287473913809], [458349088087], [], [421630045981], [501795382903], [90386705533],
    [78881331385], [], [318609693049], [], [], [366348558991], [], [310065121603],
    [2628127261,5565089], [404356867339], [522295190329]]

private def free680625_1x199 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], []]

private def free680625_1x211 : List (List ℕ) :=
  [[99554351257], [], [], [83608213705], [82358667019], [111354676357], [], [7788247903,936708],
    [22083336469], [85232329591], [], [148657450537], [], [], [133794300355], [], [],
    [49696442359], [], [63456629311], [161267461897], [128741360929], [], [43183074517],
    [216951175411], [174916917325], [], [220954842151], [177587770735], [244833964825],
    [210806203579], [], [75111958897], [197249406925], [209195722219], [286874022151],
    [250017064957], [], [151454969425], [31888883875], [], [64093103401], [104827118875], [],
    [217557542749], [261385986229], [190484769649], [], [336341419579], [], [368572070515],
    [107262374173], [368263316917], [], [360048208111], [], [322057915801], [243689845771], [],
    [105074579299], [], [], [356555522053], [296147411809], [], [14866155001], [440049926011],
    [21974639875], [110003109805], [], [471779820871], [176720566237], [542757989479]]

private def free680625_1x223 : List (List ℕ) :=
  [[], [], [45009533749], [8311399279,0], [43429812481], [], [16056073843,6036786], [38435787889],
    [31479965227], [], [132066939157], [], [], [83971079239], [], [184241181247], [67664202763],
    [], [20486713795], [104957402869], [154424143021], [], [110746471729], [202784728855],
    [187094112937], [], [5769174235,10591798], [64453542163], [259034595013], [114773062783], [],
    [280458344317], [249452272009], [179886466927], [215390631355], [112398697465], [],
    [81239067997], [80880649687], [], [159181675669], [32760071887], [], [93694388185],
    [113017472977], [253130246461], [], [379474184239], [], [88541244199], [9201605305],
    [62551786417], [], [260666767651], [], [348488502853], [355454537983], [], [27196062967], [],
    [], [364971577345], [199156941805], [], [77112139813], [405529884127], [124881378007]]

private def free680625_1x229 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free680625_1x241 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], []]

private def free680625_1x271 : List (List ℕ) :=
  [[101788396735], [64970345905], [], [6371145283,7439519], [164554455073], [113742205243], [],
    [81693845509], [], [], [40124950039], [], [190255974799], [252545508955], [], [44462831827],
    [184431145957], [72957561373], [], [217735263073], [], [124143532249], [], [86562550315],
    [350770307683], [298660379317], [205145613775], [], [221136349933], [383382929977],
    [214957031551], [263675324299], [299588508841], [], [432882343885], [43956166183], [],
    [435899748229], [220581212959], [], [170649149065], [349781976577], [216787776685], [],
    [201628307263], [], [311453105335], [469915411177], [363015602401]]

private def free680625_1x277 : List (List ℕ) :=
  [[170118659251], [], [156266575441], [80828219923], [3724413769,5491525], [], [21118768351], [],
    [], [60743496181], [], [15690163453], [227860722265], [], [148414234489], [197751318463],
    [231154737511], [], [217775827651], [180279019021], [65989401883], [], [291268706017],
    [248491712617], [329420480239], [182236750645], [], [278417824663], [118842116779],
    [330303023101], [163078091665], [314881803835], [], [119282374807], [351362586565], [],
    [53416898335], [130315653733], [], [180580760299], [99716748979], [318563834167], [],
    [329477125741], [], [391471273189], [367823924635]]

private def free680625_1x283 : List (List ℕ) :=
  [[], [29755086679], [126625372381], [24299060143], [], [7292743057,13078370], [], [],
    [76074992395], [], [204857998003], [16056631807], [], [268312741687], [194667321073],
    [168672668425], [], [225048246685], [172978200763], [287703044245], [], [180535752367],
    [218198344951], [305498077825], [184787590003], [], [384571040281], [275952414037],
    [305539821571], [126908363359], [115043927365], [], [426281873401], [181517693899], [],
    [435594873361], [17457610003], [], [221027010853], [300079735549], [463196819353], [],
    [13815487027], [], [136650704971], [66334129765]]

private def free680625_1x307 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free680625_1x313 : List (List ℕ) :=
  [[141601773895], [138108894877], [], [219048198883], [], [], [220587549601], [], [193928154289],
    [121961674525], [], [27082998349], [175452248323], [126047621515], [], [73671709495],
    [137802926353], [242687692879], [], [73967817325], [279605193901], [184946691187],
    [158450448433], [], [84650440891], [88988200831], [179467282081], [110424189661],
    [460328611903], [], [339652640059], [123391172449], [], [125005085731], [328336909609], [],
    [509032904383], [127159355335]]

private def free680625_1x331 : List (List ℕ) :=
  [[168659261839], [], [107213881345], [], [], [90220085131], [], [166868066419], [288678222751],
    [], [249313637383], [159821290081], [43678436665], [], [369541386733], [321569176459],
    [120429162565], [], [10369172335], [58180347367], [165570081265], [23120733667], [],
    [13183549321], [449035963525], [], [260747534815], [148326364789], [], [382601788585],
    [286102633195], [], [81479893249], [238161455635], [], [364021962805]]

private def free680625_1x337 : List (List ℕ) :=
  [[], [15090601051], [], [], [9860363809,25290182], [], [205700884273], [68251667677], [],
    [12295212445], [321057622651], [319160616739], [], [389094671023], [357558629713],
    [230470651351], [], [346876199125], [427315728781], [446051512363], [164638603177], [],
    [209263644691], [88224618199], [377624052121], [], [286860569095], [], [418005787987],
    [220608985585], [], [515060228443], [339843969601], []]

private def free680625_1x349 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], []]

private def free680625_1x367 : List (List ℕ) :=
  [[], [], [226356450295], [], [182401950319], [324830448571], [], [302543835955], [93142445509],
    [29991701245], [], [260778960193], [385901816647], [132688667833], [], [12303129739],
    [390717986371], [348338813077], [348036003247], [], [246335984077], [125580149785],
    [440860830751], [304692998443], [29365474057], [], [458859207085], [], []]

private def free680625_1x373 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], []]

private def free680625_1x379 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], []]

private def free680625_1x397 : List (List ℕ) :=
  [[], [248919526165], [259634345689], [], [71969145529], [275489528407], [57130461343], [],
    [240191949115], [255722671765], [286580977699], [], [394760443465], [163744336705],
    [120515110855], [508199622445], [], [86607194095], [114599339251], [501555940189],
    [562236748033], [26106487987], []]

private def free680625_1x409 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free680625_1x421 : List (List ℕ) :=
  [[359356728721], [], [304348554529], [127374577039], [353148307735], [], [258941459443],
    [174583360453], [441569611339], [], [13036729945], [133852999921], [491138886079],
    [383019855133], [], [195818607463], [167481767611], [521725868749], [562086950785],
    [364809017995]]

private def free680625_1x433 : List (List ℕ) :=
  [[], [105246535837], [311563731931], [177081619555], [], [396099680527], [511915112641],
    [361370996599], [], [520393197925], [318130998853], [519048144907], [462814128505], [],
    [167151059443], [473683528951], [631108026457], [115792143709], [153403303639]]

private def free680625_1x439 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free680625_1x457 : List (List ℕ) :=
  [[252543461203], [283720853083], [], [416788455847], [447435330817], [204022526335], [],
    [280827787909], [358014862501], [463367910979], [222173791465], [], [517852574923],
    [545105813023], [57766968361], [677657262805]]

private def free680625_1x463 : List (List ℕ) :=
  [[440640870109], [], [101235104161], [327905510119], [376375131289], [], [562996542571],
    [88550224291], [121744063093], [78393733711], [], [115969646509], [382056430585],
    [521675753215], [675276674635]]

private def free680625_1x487 : List (List ℕ) :=
  [[], [480989439865], [11938302127], [469955229169], [], [53582259187], [101055792811],
    [146266330669], [622304853175], [], [453445236901], [238516497745], [534125743783]]

private def free680625_1x499 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], []]

private def free680625_1x523 : List (List ℕ) :=
  [[430055853067], [233074095781], [], [634507558975], [354801844759], [626003912113],
    [681252808051], [], [430734812041], [150996395653]]

private def free680625_1x541 : List (List ℕ) :=
  [[263468101027], [], [254788452433], [422298536305], [259870457239], [96753660517], [],
    [627763862143], [537611377795]]

private def free680625_1x547 : List (List ℕ) :=
  [[], [98549420215], [707580623887], [379553674537], [634010088235], [], [325002434305]]

private def free680625_1x571 : List (List ℕ) :=
  [[], [], [], [], [], []]

private def free680625_1x577 : List (List ℕ) :=
  [[51795710581], [96652186459], [381278812609], [], [549378266851]]

private def free680625_1data : List (ℕ × List (List ℕ)) :=
  [(20288,free680625_1x127), (4586,free680625_1x139), (2776,free680625_1x151),
    (2363,free680625_1x157), (2076,free680625_1x163), (1578,free680625_1x181),
    (1390,free680625_1x193), (1319,free680625_1x199), (1205,free680625_1x211),
    (1119,free680625_1x223), (1084,free680625_1x229), (1023,free680625_1x241),
    (916,free680625_1x271), (899,free680625_1x277), (884,free680625_1x283), (833,free680625_1x307),
    (822,free680625_1x313), (794,free680625_1x331), (785,free680625_1x337), (770,free680625_1x349),
    (749,free680625_1x367), (743,free680625_1x373), (738,free680625_1x379), (722,free680625_1x397),
    (712,free680625_1x409), (703,free680625_1x421), (695,free680625_1x433), (691,free680625_1x439),
    (681,free680625_1x457), (677,free680625_1x463), (665,free680625_1x487), (660,free680625_1x499),
    (650,free680625_1x523), (643,free680625_1x541), (641,free680625_1x547), (633,free680625_1x571),
    (632,free680625_1x577)]

private lemma free680625_1 : Outer 680625 1350349 1 600 :=
  ⟨free680625_1data, by decide +kernel⟩

private def free9965030625_1x139 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], []]

private def free9965030625_1x151 : List (List ℕ) :=
  [[588389485307503], [641061469440241], [350990995655239], [152108328301555], [],
    [1029697079848609], [125466302569645], [], [], [123291271719709], [992534710865671],
    [36334033556233], [], [604333793319499], [945477089884153], [1504082308765027], [],
    [490096312959997], [], [], [302476628374783], [], [13810279467511], [473856213441571], [],
    [1346709279258523], [1786552227194845], [1542082721393365], [], [1641852243319993],
    [2397386306104783], [2151500131743985], [], [2552613580860883], [1453020246895051],
    [1157252167418413], [488690684874871], [], [2624426913034789], [742331747326801],
    [2176573525269223], [1603852066425619], [268957257272065], [], [2497137909358213],
    [1969960068594031], [], [2571352810119805], [3325861493947879], [], [989291496442657],
    [941107405097113], [1499219300705125], [], [4147666370168743], []]

private def free9965030625_1x157 : List (List ℕ) :=
  [[508542823731619], [170037176444245], [869843665309921], [], [471501685978243],
    [983269915490119], [], [], [1079416228973527], [1398896811347053], [1040514671892139], [], [],
    [329866056155947], [376270389206809], [], [574270180889143], [], [], [155658810948733], [],
    [1385466620469637], [1017794145159433], [], [962977648537993], [1609004718283543],
    [3030156421759], [], [1674845176354075], [2519469389755405], [2721325394996995], [],
    [1033564392567217], [254140144919113], [2581471935902023], [2150727424764877], [],
    [1122053082668623], [848890635905779], [1762752323082013], [50640833425873], [917104696877587],
    [], [380415038324431], [2016673453100869], [], [2222173559046391], [3291607880517565], [],
    [678486579549091], [886387367255563], [3743012937149647], [], [3952526185116661], []]

private def free9965030625_1x163 : List (List ℕ) :=
  [[268034370039643], [539191184980519], [], [897634014045661], [252553467521401], [], [],
    [815042250302377], [1152042618530203], [898758146262565], [], [408911287659343],
    [1483608761087893], [127982861431255], [], [820363966878985], [], [], [574285632564451], [],
    [1982899623001435], [1395140768592295], [], [1855976122646575], [1618161985471465],
    [1972522542452161], [], [1461029691255637], [366209317942915], [371724549390637], [],
    [1466911024500631], [997853864345503], [3080609313784057], [769311651756811], [],
    [300698249277649], [1297068291437293], [711952262486731], [2911264243327015],
    [2918415599191645], [], [1913048153197297], [3137053510637587], [], [3734713822693897],
    [3953046225286219], [], [3817659853406557], [2935614053674453], [3900162248934481], []]

private def free9965030625_1x181 : List (List ℕ) :=
  [[780808887778033], [], [623160172384219], [751761172748095], [], [], [804730387036495],
    [1262139848217061], [1206938797748227], [], [1029208413245785], [19484743826419],
    [1744867716941161], [], [103567576659055], [], [], [182005286511541], [], [1806085956869125],
    [1733361203023393], [], [794491971444889], [182073917687887], [428254146633847], [],
    [88629025399267], [1044305430401965], [1517494743081115], [], [2233123736117881],
    [2295032826378697], [2542602892371391], [3376780337903989], [], [591171555188551],
    [1592683562832571], [3415349373829741], [1001174768268361], [906654099618907], [],
    [351329251530823], [691050355499773], [], [452457990710191], [1677454947679981], [],
    [2048218336414171], [4470562961891347]]

private def free9965030625_1x193 : List (List ℕ) :=
  [[], [3239711425159], [784380631598923], [], [], [582037735899547], [1601046626475937],
    [1570386907396735], [], [250010222832373], [1798679962282639], [23946485634133], [],
    [2226650620788283], [], [], [2425342372901857], [], [843448818797401], [1912435314791941], [],
    [601882282775821], [1878487454931739], [559130573334691], [], [1713517956248671],
    [2883809094264217], [123837119943943], [], [718605325555453], [1903102467651373],
    [2101381752924619], [1957407946684705], [], [2448121991395411], [3787171328977927],
    [1898809537188049], [954076178492293], [4200693609991783], [], [4512193707343891],
    [1595194768302289], [], [1297276363396987], [3979700708900905], [], [1846842717960727]]

private def free9965030625_1x199 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free9965030625_1x211 : List (List ℕ) :=
  [[34383091428841], [], [], [64359227004697], [1106149765484731], [1180099431136501], [],
    [1613675386156351], [120127284216229], [2234169697645303], [], [936851293311097], [], [],
    [2419847982866323], [], [], [274914471318103], [], [56638319842831], [730030236939097],
    [608475484042417], [], [1201990208673925], [2307133498426435], [1766057297900413], [],
    [3293308492264567], [498173880545167], [3631784971085161], [2541487963820779], [],
    [925078874287681], [2620603431068029], [2675404033853227], [3412243266920311],
    [3637836085042093], [], [3368344698790177], [4597983421448947], [], [3198041290889593],
    [3417121357295563], []]

private def free9965030625_1x223 : List (List ℕ) :=
  [[], [], [1029664378595653], [1083758216349727], [587669723054545], [], [2235638531837539],
    [1073248880033089], [1471885706353819], [], [2589069585044773], [], [], [1450158391833847], [],
    [1691513417068399], [1528633417125499], [], [3050349947466931], [3126135579022597],
    [1625157979628605], [], [2613189414349825], [3596248246886215], [3402582217671673], [],
    [1146408389650123], [4192535926256131], [258216804950485], [1798554937110703], [],
    [2040601983688717], [3236547119278297], [4012709103459103], [4773150305172523],
    [3036994420529737], [], [1252892013598189], [3343306881214471], [], [923613830078629],
    [4082380860671359]]

private def free9965030625_1x229 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free9965030625_1x241 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free9965030625_1x271 : List (List ℕ) :=
  [[788178776964271], [562296076516225], [], [1847461006945843], [1942329041453041],
    [1705438540323307], [], [2200128661214485], [], [], [3156105578812231], [], [2398611046803775],
    [3191652971778379], [], [619060587799363], [844680089001205], [1934305932887725], [],
    [1248874585733425], [], [1421400198249385], [], [1536656482624027], [1019623090088851],
    [429810575523013], [1337978926228927], [], [4425101522714749], [3577920290771977],
    [3404469263838895], [2442254922824443], [1227907997405305], []]

private def free9965030625_1x277 : List (List ℕ) :=
  [[1124574336358051], [], [949384376448409], [2622484960366339], [629971433698225], [],
    [2198667480835663], [], [], [1363671329177869], [], [2294076506940037], [3591636251700625], [],
    [398377710720505], [4119393047362735], [1260656548446103], [], [591239027680099],
    [3376503313219789], [2272205355631723], [], [3593183080580809], [3457542282647329],
    [3936439917803551], [4859777051113669], [], [823591530529063], [5109267724525435],
    [3375449052726469], [1718010827767657], [1979067410412283], []]

private def free9965030625_1x283 : List (List ℕ) :=
  [[], [272162261908903], [2814677313955789], [661006169761039], [], [1637840538112225], [], [],
    [837273627830683], [], [1130121192730819], [2885519102204863], [], [3724442839479415],
    [2403048492318913], [2154876646935385], [], [930952802684845], [993693770974603],
    [3437010109873381], [], [911553082806655], [3781069137255415], [3667682286393937],
    [3063176909723971], [], [1568922142974697], [3100266454593733], [3794796662732035],
    [572626968593935], [2920675684027765]]

private def free9965030625_1x307 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], []]

private def free9965030625_1x313 : List (List ℕ) :=
  [[3000196885388455], [2895558459333637], [], [2380031744933971], [], [], [1290151747722553], [],
    [1615277621789641], [2902993981844533], [], [4013844393062917], [975247376996083],
    [2048082633136123], [], [3952446730194103], [1820915546924041], [2202343426441711], [],
    [3688577094036085], [4874775511587733], [2197080967484515], [3579089273615905], [],
    [3397113159988939], [1434068548817215], [918703824641905], [5249015429677021]]

private def free9965030625_1x331 : List (List ℕ) :=
  [[3097068850238143], [], [849892584681937], [], [], [2336099230641499], [], [3171085286389363],
    [261846993513823], [], [2704284966777751], [4521520782398641], [4556842710713737], [],
    [5315512783008445], [1195883561108491], [5484654775858933], [], [5658169454163439],
    [4675866707279863], [248659223913409], [216451290481315], [], [4775989990683481],
    [5937065226085333], []]

private def free9965030625_1x337 : List (List ℕ) :=
  [[], [1598057938928011], [], [], [157402249116553], [], [1685763359805937], [1969510677836437],
    [], [3958291091740261], [778124964539563], [4514624646593491], [], [3359052192941551],
    [3237419727475561], [4560131337041767], [], [1538675889176773], [802583841723133],
    [4410591213596443], [5359510184488489], [], [1567797544522819], [7034110361614519],
    [1430884003356961]]

private def free9965030625_1x349 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free9965030625_1x367 : List (List ℕ) :=
  [[], [], [1198560007053223], [], [3423507718007647], [4885531619533675], [], [4258964032651171],
    [4843442286131413], [5554964284005517], [], [1496138005914001], [5859606054928759],
    [2165742938760841], [], [6403388885591227], [5064364642641715], [978182339129509],
    [2391101175391135], [], [4802816722358365], [2805626115218281]]

private def free9965030625_1x373 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free9965030625_1x379 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free9965030625_1x397 : List (List ℕ) :=
  [[], [281052776579245], [4982266499984329], [], [97856528220601], [5370461704811143],
    [3337475485517743], [], [409792064634715], [3950403421132381], [2567059244697715], [],
    [2772368443403905], [4929788450633497], [3179347688192887], [3279565311976597], [],
    [5381839651082143]]

private def free9965030625_1x409 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free9965030625_1x421 : List (List ℕ) :=
  [[5578426234058497], [], [693436514569489], [3202807069815295], [6487623539141191], [],
    [4097457670436179], [3562562249739565], [2309630651747371], [], [270758306170969],
    [4784493347136721], [277138983256303], [4535216594072413], []]

private def free9965030625_1x433 : List (List ℕ) :=
  [[], [1693221050977621], [2560053552016843], [2362336499443027], [], [5737293449611951],
    [4767797200121617], [4683698222929783], [], [8007716255501821], [91607664300613],
    [2932743708071803], [2053632558221617]]

private def free9965030625_1x439 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], []]

private def free9965030625_1x457 : List (List ℕ) :=
  [[5769929729513155], [3681593890947979], [], [3387122352123847], [7388334488326777],
    [308219010123151], [], [3331435243850989], [994697002236781]]

private def free9965030625_1x463 : List (List ℕ) :=
  [[941625507066733], [], [7181646012644977], [2346994811796823], [3357388371202537], [],
    [7194213917769691]]

private def free9965030625_1x487 : List (List ℕ) :=
  [[], [2893513523945737], [4248281980802335], [725970545180737], [], [267033417875203]]

private def free9965030625_1x499 : List (List ℕ) :=
  [[], [], [], [], []]

private def free9965030625_1x523 : List (List ℕ) :=
  [[8752743460670251], [641804359131349], []]

private def free9965030625_1x541 : List (List ℕ) :=
  [[8578001040592291]]

private def free9965030625_1x547 : List (List ℕ) :=
  []

private def free9965030625_1data : List (ℕ × List (List ℕ)) :=
  [(0,[]), (897,free9965030625_1x139), (872,free9965030625_1x151), (861,free9965030625_1x157),
    (850,free9965030625_1x163), (821,free9965030625_1x181), (804,free9965030625_1x193),
    (795,free9965030625_1x199), (780,free9965030625_1x211), (766,free9965030625_1x223),
    (759,free9965030625_1x229), (746,free9965030625_1x241), (718,free9965030625_1x271),
    (712,free9965030625_1x277), (707,free9965030625_1x283), (688,free9965030625_1x307),
    (684,free9965030625_1x313), (671,free9965030625_1x331), (667,free9965030625_1x337),
    (660,free9965030625_1x349), (649,free9965030625_1x367), (645,free9965030625_1x373),
    (642,free9965030625_1x379), (632,free9965030625_1x397), (626,free9965030625_1x409),
    (620,free9965030625_1x421), (614,free9965030625_1x433), (611,free9965030625_1x439),
    (603,free9965030625_1x457), (600,free9965030625_1x463), (590,free9965030625_1x487),
    (585,free9965030625_1x499), (576,free9965030625_1x523), (570,free9965030625_1x541),
    (568,free9965030625_1x547), (560,[]), (558,[])]

private lemma free9965030625_1 : Outer 9965030625 19785323701 1 600 :=
  ⟨free9965030625_1data, by decide +kernel⟩

private def free17015625_1x139 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free17015625_1x151 : List (List ℕ) :=
  [[5552511208087], [5140666836745], [6965279848879], [10069919254363], [], [8446339047865],
    [4400544726181], [], [], [16500115474837], [5415871398031], [25128490458145], [230304267097],
    [9599718388051], [30176609112145], [3177869320939], [], [33902986118005], [787006779439], [],
    [30385008872359], [], [13904760596095], [5217762455467], [], [9585595875043], [6107318132053],
    [39040233949069], [], [7626910428817], [30532353145783], [18240165531145], [575591218177],
    [27136622459419], [9553029025843], [39253047744037], [20847679666495], [], [50959124252125],
    [8510613061225], [58628581961359], [55726292774395], [41940635448601], [], [30045052935613],
    [49140736983031], [], [11630998005493], [27279179713231], [], [48042241209337],
    [44123311473649], [37100289848989], [], [63359342981839], [], [57033438949255],
    [62219984325721], [82084381295185], [], [19480591657123], [], [60198845161381],
    [42427899824671], [], [70424548631383], [838708140259], [], [51394115037025], [76303421575117],
    [], [43763266184581], [48737569771903], [94257408212215], [20851957202185], [],
    [27656555942779], [41199312267385], [74587186690411], [30301403592151], [3646848583765],
    [27989942509327], [], [], [42278957226769], [2049530377579], [10626828994045],
    [105705639754723], [106368846400309], [68739386199007], [], [57200691184405], [],
    [130502894880205], [11794113127975], [], [40193661568261], [19494532307665], [],
    [52771200377281], [25250285460397], [], [136027651800805], [], [61429061954839], [],
    [38517553188943], [3546071106337], [33451641977587], [94396175234245], [], [], [],
    [139112237938945], [78765923126983], [72510057877561], [57298443136435], [], [63696023934475],
    [51767295032797], [], [4970059621603], [74682675612877], [122741062793407], [157728041759569],
    [22349417737867], [], [156506995117639], [135670911096421], [14526334029097],
    [138921293543971], [], [78587963099617], [108301278262651], [], [43123522529023],
    [143623483078729], [], [], [25258388548537], [154426379901331], [134293295841829],
    [13872316663339], [], [161384451780385], [7462484260615], [], [196647217706257], [],
    [135463136406691], [10844889458677], [5831762563567], [196792914300589], [55356231544639],
    [145454195723185], [122196307136233], [13225939722691], [65150739805141], [],
    [212082923728639], [32202586484233], [209732258636515], [104276241039085], [185856247151251],
    [], [1175683386973], [125597288820247], [127901710903579], [15686815728691], [239977948259005],
    [], [63682001685109], [17399399604367], [2179301969473], [], [136698940293049],
    [95262689556499], [], [109411282128433], [], [214018168875349], [126363382502029],
    [181930400088391], [114581863495705], [147867762459691], [13084935702985], [143458662068419],
    [249485242551661], [53106106879519], [11501983223971], [222107163489313], [21460225584883], [],
    [126716030862871], [], [39267500716303], [94188443821057], [], [], [267877362841867],
    [292106080943329], [], [177345415682887], [199201216641433], [87887902753003], [],
    [33959486242543], [], [106701763152109], [112988345626495], [36103586764081], [8380372199947],
    [], [119802195288169], [5413341879445], [181515986026555], [191851168253383],
    [221714308471429], [203039831994115], [270612377803483], [295063276892077], [], [],
    [35456238378781], [267970567368151], []]

private def free17015625_1x157 : List (List ℕ) :=
  [[6192510292459], [7491099643165], [4805977611985], [], [8747343862315], [17813382075823], [],
    [], [12242731418623], [24793420753021], [14912246085523], [1289511456427], [],
    [17190185371843], [17686641176017], [], [18054884538463], [1497508367461], [],
    [20132468604037], [], [14928767148829], [26035318991953], [], [42771764056225],
    [6190089124543], [39796575588487], [], [43130295643987], [5468748921973], [28248913910443],
    [3616538277139], [29648695854025], [48968556311785], [33727689083311], [9125468255341], [],
    [21112525904311], [54222045482491], [40189775460397], [40157857689385], [9334585522219], [],
    [25475130710167], [33008446414789], [], [21236845884703], [63119787713677], [],
    [49958757515131], [47423061821539], [71776502395063], [], [49643439537613], [],
    [42514433439325], [34768850049019], [84979872560083], [], [86356059779449], [],
    [65464320075823], [88749390250237], [], [93737201681653], [5581442730217], [],
    [66919215241363], [61844808732103], [], [47415155502415], [12101135191189], [86447944162549],
    [78393915560299], [], [94957651790497], [10040091483115], [115239349341169], [86870536698541],
    [6634753528639], [38088095680501], [], [], [58300705807459], [10184466990601],
    [110112067249879], [31545539679289], [22332800665375], [65331219493429], [], [6708178411327],
    [], [17407478868583], [31304987977309], [], [77616094744015], [128074489048147], [],
    [41252497740019], [94655683026439], [], [11637125291503], [], [60925133729581], [],
    [23895723420181], [4287241293331], [14751689135329], [68536732920079], [], [], [],
    [61722795084883], [126338429324869], [163334680983163], [130595395992169], [],
    [135757550770441], [34621234698007], [], [150968904551137], [90071245639015],
    [155219666823373], [19119903531091], [165108869954137], [], [78554004013669],
    [111139103539183], [150373407372907], [14260950158713], [], [65925383014051],
    [103896736561081], [], [70755859082917], [71005194586267], [], [94113079823929],
    [142841159117275], [25785728136169], [34383154030255], [108915788477593], [],
    [171600334995235], [14635080133717], [], [177797493104851], [], [93797532604753],
    [4870669976479], [3903646936333], [54986605286503], [215019932200741], [188148104793139],
    [146582896969627], [161961160149793], [110693477105599], [], [27166479075661],
    [24092206829659], [123825634347577], [156092862516679], [216150410506753], [],
    [16059086368279], [187052442102541], [201208335679081], [18782312889793], [37801904874967], [],
    [109559253813727], [23411568010813], [13983799354435], [], [75110979454699], [249466749202465],
    [], [209987103956947], [], [154656485051839], [104649686679943], [169799575759069],
    [192643497808891], [122883817472905], [230506828110427], [106020214959913], [107967555881671]]

private def free17015625_1x163 : List (List ℕ) :=
  [[16231161114067], [4420718020207], [], [12691270530613], [5326215560593], [], [],
    [16936689502273], [4117309479331], [20270794959325], [268480409845], [16958413860775],
    [3441387058765], [24830140337551], [], [7869201557281], [1646516455939], [], [30386223633019],
    [], [23298868424275], [18027079634911], [], [16285488648343], [24864071489281],
    [43801996508185], [], [28841352727693], [8242613118283], [12565008607525], [2040310990045],
    [41295873935695], [31325877386647], [57195155583505], [58905841240147], [], [19387946897833],
    [51659377983973], [11586536515], [2149675016191], [54098807172181], [], [44719122044041],
    [58792773308635], [], [66355665311521], [21030906481987], [], [5575702187413],
    [18600769066765], [70922780999209], [], [45153702983491], [], [14500881911899],
    [73568190514549], [15241885750573], [], [64260673626055], [], [63121177364881],
    [89323278912547], [], [47144611265707], [4862806618039], [], [7862497944829], [12518548857049],
    [], [36824976797425], [32241551184307], [38122394664955], [5065703927845], [],
    [60615615769375], [50700852916789], [10574129276479], [75859020142603], [3304860855937],
    [99666138993283], [], [], [118451420752141], [640147039663], [], [24152993295559],
    [5198027076577], [19151538613219], [], [35444555768641], [], [93162249600793],
    [129279776350843], [], [84310337403505], [87123532092685], [], [120252821772253],
    [76270406664313], [], [18798473852113], [], [25037375327947], [], [22399168529443],
    [14318740151773], [65983890706519], [130511041165105], [], [], [], [62086669491997],
    [64262434409371], [92750378113525], [53786564275543], [], [38903539884031], [119087084597161],
    [], [80188965671575], [67599606269593], [48685136923987], [129286391578381], [16874452090831],
    [], [17013769396459], [42874587294289], [59865149473189], [4069426522807], [],
    [151643398896253], [123325585791439], [], [122886689560339], [184341548834533], [],
    [138563635829119], [125578026608245], [133777201706839], [144778434128401], [83541468777727],
    [], [67248207128797], [2269888409563], [], [157580954016205], [], [], [13540035670177],
    [99810578607235], [94881195976633], [164782260548851], [27923519708845], [108069909300901],
    [8173059766087], [162093602832001], [], [239672516851267], [21143809684453]]

private def free17015625_1x181 : List (List ℕ) :=
  [[21235442947273], [], [19939801023955], [5875261241191], [], [], [27322637419255],
    [17730439930933], [4412276780203], [312492074467], [11051867089609], [14491606344667],
    [22406248193113], [], [2205072554263], [2950223558293], [], [5094215470165], [],
    [10627916783821], [24941327511505], [], [45658246191289], [6419550417463], [471402811903], [],
    [37467672600235], [57160955677333], [9276372287827], [1275450520843], [24983652531577],
    [57096192995953], [17135278931431], [15738565368829], [], [29952403518703], [17641086599107],
    [23424791695093], [73941163627129], [34477888482691], [], [28483051686991], [28547827280101],
    [], [74995060441879], [82079399394805], [], [54385354525843], [29741927034091],
    [47653892283727], [], [45584678267701], [], [89909710303501], [25509638481475],
    [32869583759707], [], [66154717903945], [], [51933468893287], [103901055932581], [],
    [105538829067181], [1147955343649], [], [97691951969179], [57367646839327], [],
    [118288572160903], [95709667406725], [63248582601157], [76560108083107], [], [36256788474385],
    [24940346596771], [27856886598865], [29095067752909], [9418458170743], [88798360317229], [],
    [], [46786737119995], [746091214537], [66442695899119], [42812549830753], [94812843852631],
    [119778269788405], [], [13498832600887], [], [], [127019116515349], [], [56538071823367],
    [82147212479275], [], [145017870541771], [5302321957567], [], [31325547188263], [],
    [19027054342045], [], [65044723578781], [16322236858555], [132317995146529], [96710659444807],
    [], [], [], [186827374426267], [111282894617653], [4360713911059], [13625504058409], [],
    [132206305980097], [124774196717551], []]

private def free17015625_1x193 : List (List ℕ) :=
  [[], [9846539755855], [15266703076627], [], [], [1659884976163], [22639534874113],
    [32404148132983], [1711070724799], [3916899094333], [26158893567799], [31375092680629], [],
    [22164985733251], [2108882535577], [], [43783297190641], [], [1104889901953], [42089231888965],
    [], [10271996218525], [42814142644579], [6694329841867], [], [15420153195847],
    [11908268871337], [32209791125503], [4884279413191], [64880360589349], [58839715210117],
    [46768994852371], [26006761997569], [], [28715079895003], [38364097349167], [10826431759609],
    [23471610536533], [7340606688703], [], [21287321495995], [11913250683769], [],
    [67916401271683], [61134008169673], [], [71994661260127], [1470115674631], [43652897372059],
    [], [36322182055777], [], [24021151911385], [38005592994703], [61413233265751], [],
    [38910212279605], [], [114644950910227], [64701828456745], [], [34408954281697],
    [3706672684837], [], [78113152050295], [20062733285611], [], [46150519683379],
    [128183000000137], [112970316993985], [17963856917311], [], [13896620592373],
    [123663567850255], [38647744279189], [14309320221769], [1950223663075], [112285917601873], [],
    [], [46994639327143], [999983250685], [117393049774075], [65381878585381], [58302070705987],
    [71077547669281], [], [129497961149731], [], [20855159727403], [118068315915553], [],
    [23908734840499], [33227569335991], [], [42348802721527], [], []]

private def free17015625_1x199 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free17015625_1x211 : List (List ℕ) :=
  [[9671835460225], [], [], [34610059431217], [17391055469107], [30556130520589], [1278269479621],
    [9561922315159], [22689724678141], [5082367409503], [], [17562332461585], [2369736625651], [],
    [21116413172971], [], [], [28584144253855], [], [33743836882759], [38386476833137],
    [21230178335497], [], [12963487675933], [36720757300699], [16349641890133], [1374233524333],
    [48192779293759], [13218484283383], [61895224098817], [71259138759331], [], [42316307649433],
    [59031088138933], [45549874425715], [58628460055423], [21434376698725], [], [66742344117625],
    [12660438863419], [], [33063250443793], [15547863359251], [], [92457942055621],
    [86425732155421], [102491761633945], [], [105361089989107], [], [51590309110315],
    [97425201290437], [70942684844029], [], [8708235607], [], [79751081605249], [89898897882019],
    [], [124014219615259], [1253365564855], [], [44283382357549], [22924418170249], [],
    [81341916538081], [34954182852595], [142638556901419], [40049312258965], [], [81825730451119],
    [87312615913477], [136399087848175], [99198212974843], [4612822210417], [66465257623027], [],
    [], [68488507573117], [3271082430367], [7755243174265], [86036441440135], [84905521270225]]

private def free17015625_1x223 : List (List ℕ) :=
  [[], [], [14381528530813], [16300630795591], [20043593559337], [390404641633], [33929745379435],
    [25964550909721], [11401741249123], [], [16015427095645], [780535495975], [], [52356404178655],
    [], [35116950619927], [28706885813059], [], [55987125202747], [34621011227965],
    [8036412880309], [], [51166987088857], [65775226558255], [61942294293265], [1521397135561],
    [9338026250131], [65593754838667], [51146642841997], [41336260043479], [], [44593958459653],
    [86988078698737], [62160980976967], [60529430022643], [77154375955681], [], [58761443427301],
    [68743177295215], [], [19403599991773], [39546013998247], [], [23303481951937],
    [68141002308217], [74965478010565], [], [89532931577095], [], [34981368984895],
    [70294064102305], [78688281640537], [], [77928055684891], [], [87010821463309],
    [105507104084695], [], [38549404623631], [8270947007227], [], [137342164504105],
    [49648796377333], [], [138981891146221], [9050425382839], [87131009038831], [92723075234641],
    [], [11328813863251], [44841381884737], [104027838069955], [58638463811407]]

private def free17015625_1x229 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free17015625_1x241 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free17015625_1x271 : List (List ℕ) :=
  [[24028656512407], [29620780985305], [252925764241], [2216232789307], [10380369904585],
    [28195812678835], [], [60247010663629], [4222274703607], [], [31085050924975], [],
    [42208995192487], [56330098534867], [], [16271293978123], [33534365578669], [17155862401189],
    [], [14836910818441], [], [5227091700289], [8171600250745], [72962120361955], [60456947311771],
    [100280260339453], [100031262374695], [], [54794733441781], [39732919481377], [83698687056151],
    [4189508347651], [9971128946833], [], [28863465912277], [91285219328959], [], [54450784956493],
    [79357385972407], [], [71916850692721], [94275092346025], [124822107443125], [],
    [66074024122711], [], [134404198961167], [114566880443089], [2479391230345], [],
    [73416132082219], []]

private def free17015625_1x277 : List (List ℕ) :=
  [[3269499026539], [3687623595763], [36971431648201], [14261546398987], [39117041398489], [],
    [31062768076855], [2116374919861], [], [13519122227269], [], [50332765483621], [6657596220697],
    [], [22891723830793], [15722707626967], [39711332752927], [], [17555753236939],
    [64974619366621], [18938054048275], [6820656436219], [34386401016601], [36082438109713],
    [66511974849223], [36740618486701], [], [100863348694351], [67390290046291], [104466189577621],
    [7293429797113], [50776238115667], [], [94097212235119], [67206221926789], [],
    [13898165844919], [101876665302277], [], [64829189959699], [56639034894283], [1506162925039],
    [], [99334345242421], [], [3777995050717], [26243771522659], [21458034075691], [],
    [93191358509377]]

private def free17015625_1x283 : List (List ℕ) :=
  [[342033431437], [40850575921903], [54051887186725], [22307521872967], [], [36284856554425],
    [576784702411], [], [52406736467203], [], [32620583050267], [65925524791495], [],
    [27696827239663], [5829918679321], [20662950119473], [], [73750047250501], [7792899707251],
    [23899071546877], [3167239503733], [40847907797623], [98028446146447], [31798826498473],
    [44188244668747], [], [16634702575297], [40914164209021], [28046185002475], [31395726328423],
    [12729044680141], [], [69682740249505], [73957227625987], [], [121633814920633],
    [39959824284235], [], [11369354754733], [83057151027205], [137248884240577], [],
    [106186894504843], [], [52827258658147], [16748256873133], [83052405273541], [],
    [133298429288239]]

private def free17015625_1x307 : List (List ℕ) :=
  [[4226809675399], [12920769565], [1386381599695], [], [6084181656817], [], [], [2815881451771],
    [], [756434842675], [6680705690623], [], [2175655084999], [119221372369], [6757360603177], [],
    [6170778909949], [392907498043], [2826044625013], [], [8096778333103], [9132694013239],
    [3074728179169], [], [], [2715892234105], [8562096944533], [194896213363], [11347495044271],
    [4253066208709], [], [4099957292185], [2080325007883], [], [11968293504241], [4016435769571],
    [], [4520587481317], [13033534757053], [2194296833017], [], [13619198117923], [],
    [4479660335035], [9698050463557]]

private def free17015625_1x313 : List (List ℕ) :=
  [[41933774998495], [15934369196533], [], [40270914804763], [253165010737], [], [37294117934785],
    [], [28225391072113], [30236021424997], [], [63186392370565], [54214457746747],
    [21296211697699], [], [51187309755055], [75651847592281], [62348593964311], [8882900562271],
    [14683134781069], [71250870946573], [90234076294507], [99865458481993], [], [36143197869139],
    [66788008051495], [79265802475201], [72533239215301], [48688214207239], [], [95973019373395],
    [130804589669521], [], [105308251564315], [69344708281153], [], [14781754645447],
    [31305937437295], [91846765158835], [], [140923703369305], [], [111090234696457]]

private def free17015625_1x331 : List (List ℕ) :=
  [[34734058386583], [], [58992603487273], [6419674173883], [], [50273962758259], [],
    [46337132484667], [45376408420711], [], [43018131023551], [68372660346889], [55810510874593],
    [], [90741502026709], [54052046325331], [59974438934413], [743478975301], [92657706475111],
    [21325309895215], [119086268134297], [25895999200651], [], [97506787130161], [67337820709933],
    [], [124642886872087], [126463045756861], [], [58422618170641], [87176538775363], [],
    [7189616572969], [64003542810091], [], [48218535543613], [91423408698997], [117442566434353],
    []]

private def free17015625_1x337 : List (List ℕ) :=
  [[], [58359130218643], [2844166906969], [], [35063135412841], [], [16473980572321],
    [37717438625245], [], [41189877374845], [31256817878131], [26891592307291], [],
    [13243011598135], [9273646083313], [73624256237839], [8281241766439], [49767483980629],
    [7939656905629], [81511538140771], [120001474747873], [], [19525232533771], [22491516360895],
    [90877073573113], [], [50839993589935], [], [97644322297579], [112539504377689], [],
    [142197296849107], [28941107333977], [], [95911937140399], [115818649715287], [26599222783915],
    []]

private def free17015625_1x349 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], []]

private def free17015625_1x367 : List (List ℕ) :=
  [[627446344855], [], [29229276776335], [], [60858816691591], [48438345232051], [],
    [64276967443627], [64552291532941], [104601818209669], [], [69693649118953], [119150186445151],
    [82656163207585], [9224140107865], [70725361971715], [56272333583611], [25293997019101],
    [18722624700679], [], [64143179412181], [22171846869121], [134257346381623], [68893542619939],
    [48329971389937], [], [147097196110261], [], [], [129405260551981], [25676455943959], [],
    [10171419194065]]

private def free17015625_1x373 : List (List ℕ) :=
  [[], [378362863909], [], [7775987419021], [5289250947481], [], [3752121917857], [7499205717559],
    [1622026150975], [], [763214125627], [3713289023701], [4313867886499], [], [2634598804321],
    [7801218309721], [6561255555367], [9128075855653], [], [6194314913167], [5210519623747],
    [12467366574181], [8272025462137], [8126292118387], [], [6570535026703], [4791069062341], [],
    [13061298227479], [14566226675941], [], [5271928375939]]

private def free17015625_1x379 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], []]

private def free17015625_1x397 : List (List ℕ) :=
  [[], [43234112326381], [27848033393449], [], [43521242762041], [44938607999023],
    [106543647300343], [], [44356976121379], [35975862636205], [84194707262299], [9579158442883],
    [37465333555873], [17719210897153], [74317973235679], [88803608928637], [], [62798982777031],
    [89614679421403], [17760710041381], [56389485478561], [3341870833579], [], [60317855417095],
    [159312409123285], [], [177932493403471], [43245321523429]]

private def free17015625_1x409 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], []]

private def free17015625_1x421 : List (List ℕ) :=
  [[47337262173601], [], [83199816047953], [115183177601575], [17125248416911], [],
    [102469314545035], [18507285904957], [103634444505619], [3544118857291], [130314821468281],
    [131370430552201], [22407793505815], [156792234627061], [], [66402095471935], [85934197325299],
    [157109637970525], [145987898572585], [173460698499043], [], [78998514944959],
    [153244413029677], []]

private def free17015625_1x433 : List (List ℕ) :=
  [[], [67187880510685], [42661422376147], [48112370316859], [], [97934720685511],
    [13497713641129], [61647529491871], [7197381146503], [149415872832301], [125284002585685],
    [131039246726083], [46074336369385], [], [101465792161483], [148128568734943],
    [112534888137985], [151210615014061], [104688890422063], [], [98337866533675],
    [146666720534617]]

private def free17015625_1x439 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free17015625_1x457 : List (List ℕ) :=
  [[96108064316491], [92638504009267], [], [132105588913951], [68149661773849], [133790844695959],
    [9972995143999], [13826611992733], [166881324757501], [6288470395195], [56822590276801], [],
    [141763624330723], [14858807439991], [138069694775209], [115631411510989], [155279020457143],
    []]

private def free17015625_1x463 : List (List ℕ) :=
  [[101333712310885], [], [26008989723721], [26192541828799], [138485924971393], [12578553606841],
    [33466296790243], [111763565060827], [145808283065533], [14995379595943], [], [410218857397],
    [100078749006433], [97868041249687], [148842172592707], [131686646393425], []]

private def free17015625_1x487 : List (List ℕ) :=
  [[], [67756840840417], [60290359001095], [40418188290457], [3161421530641], [18317739440011],
    [81947070796579], [50788169345845], [60936753077455], [], [131637689075821], [26386329782521],
    [162900989103871], [73938171330763], [8996555461993]]

private def free17015625_1x499 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free17015625_1x523 : List (List ℕ) :=
  [[130844544822931], [112255191906253], [15241509484741], [3984292903639], [14184980460367],
    [71925457915225], [79229414778907], [], [36731025036913], [43515411720301], [136761693250699],
    [202029034353703]]

private def free17015625_1x541 : List (List ℕ) :=
  [[23969922194347], [5983281445987], [126547070110609], [61864563554161], [44554700299951],
    [167954681243173], [], [55641317966167], [170248013053003], [64325313229717],
    [128598674242489]]

private def free17015625_1x547 : List (List ℕ) :=
  [[13800320594653], [24242071377967], [70346735207911], [57754225222033], [204174981556243], [],
    [82344785325865], [211411604167429], [71657286703123], [59731333868863]]

private def free17015625_1x571 : List (List ℕ) :=
  [[9455289033943], [17665582643599], [4876348980553], [16969756773259], [], [14409873998497],
    [5395939711549], [5996208646411]]

private def free17015625_1x577 : List (List ℕ) :=
  [[104293539873493], [182442946366099], [193140157521721], [], [78546786397627],
    [198210713579695], [33311894605489]]

private def free17015625_1data : List (ℕ × List (List ℕ)) :=
  [(0,[]), (7082,free17015625_1x139), (3530,free17015625_1x151), (2888,free17015625_1x157),
    (2471,free17015625_1x163), (1797,free17015625_1x181), (1557,free17015625_1x193),
    (1468,free17015625_1x199), (1329,free17015625_1x211), (1225,free17015625_1x223),
    (1182,free17015625_1x229), (1111,free17015625_1x241), (985,free17015625_1x271),
    (966,free17015625_1x277), (949,free17015625_1x283), (890,free17015625_1x307),
    (878,free17015625_1x313), (846,free17015625_1x331), (836,free17015625_1x337),
    (819,free17015625_1x349), (796,free17015625_1x367), (789,free17015625_1x373),
    (782,free17015625_1x379), (764,free17015625_1x397), (753,free17015625_1x409),
    (744,free17015625_1x421), (735,free17015625_1x433), (730,free17015625_1x439),
    (719,free17015625_1x457), (715,free17015625_1x463), (702,free17015625_1x487),
    (695,free17015625_1x499), (684,free17015625_1x523), (677,free17015625_1x541),
    (675,free17015625_1x547), (666,free17015625_1x571), (664,free17015625_1x577)]

private lemma free17015625_1 : Outer 17015625 33769099 1 600 :=
  ⟨free17015625_1data, by decide +kernel⟩

private def free425390625_1x139 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free425390625_1x151 : List (List ℕ) :=
  [[319244992732303], [344394316322929], [71172972050023], [217066489441171], [],
    [264778828099873], [331115906376301], [], [], [255694067617501], [431656879417735],
    [447497065788361], [62080801549057], [381699496929739], [268856081914873], [266331182738659],
    [], [442073141308093], [61759628749159], [], [492612440058559], [], [886083093250519],
    [403987194766243], [], [347643553145467], [806033329054621], [104303769214357], [],
    [153107841223801], [108989854529743], [514291488378097], [65788445063977], [1221887195676883],
    [341152814523595], [58690182763501], [1086998271488695], [], [217084770175717],
    [415580424259921], [782503368631783], [778174596312403], [1546202568088705], [],
    [425388177905989], [452460249823759], [], [1559932463367997], [5465354767687], [],
    [1202954766181729], [1513426390109785], [698437773310885], [], [1490352922686919], [],
    [707981881942879], [1878628513286017], [909975969444793], [], [1152607926362491], [],
    [2270470032702829], [200580665080279], [], [2157483293175823], [23029378173787], [],
    [1830468562938697], [448023536006869], [], [72416943996493], [1025928334047319],
    [67072381188175], [159963061650673], [], [123595502787955], [2544816859352353],
    [1705941162573955], [2772367559452111], [102644394889117], [2543367368550535], [], [],
    [2684058679732921], [5002841433763], [189550314924421], [2593077420987643], [134097753725053],
    [1561119056103031], [], [2775410365129309], [], [2937661498544341], [1066986523830751], [],
    [2920961374574029], [240414634592185], [], [3311852906665], [3256713048773941], [],
    [2376920427513517], [], [1031044216463215], [], [3512640458094823], [244304642676361],
    [1481591236901995], [18977529626509], [], [], [], [175648194196009], [2636017858350655],
    [464234682007585], [796131595690411], [], [2506441280294851], [872994668696677], [],
    [1349445165303835], [2301376490244565], [112293411762487], [508573348703737],
    [3467476523372707], [], [342578673331807], [3651446397720109], [328509366916945],
    [2093576221712635], [], [1774296701931913], [3045494971454995], [], [4493632364462071],
    [889171227813553], [], [], [3748521624788641], [3865471340231275], [1696105468937197],
    [1554792587899651], [], [2928840226001545], [458111841597247], [], [2106153870597433], [],
    [2943358485542395], [139635576539965], [1331823879681511], [3085586566052917],
    [816729503638231], [5213037375404185], [3519895083009937], [5395205668549339],
    [1330851719171101], [], [4397939738067991], [5223461583929905], [3374106441389563]]

private def free425390625_1x157 : List (List ℕ) :=
  [[341582482354675], [256064145149389], [190331380580545], [], [309529888831027],
    [26501160154759], [], [], [436163500472215], [643448461161157], [316096776203851],
    [8957740521523], [], [283517940817771], [238486518050617], [], [505464548822071],
    [63670995074269], [], [445048286407429], [], [139129609571341], [338223143249617], [],
    [468945371287969], [36079288674391], [341118104684575], [], [169775732756299],
    [869811631557493], [576003153323203], [120199313071531], [245599692314521], [887493145082785],
    [328330980045703], [1227788307339637], [], [220411272311311], [592185115623475],
    [430552606538557], [1262637720208897], [1424017064202451], [], [321614662671151],
    [1323515890239373], [], [1324608707397943], [63217233931261], [], [1683409806491923],
    [1459203798758107], [1198456349280751], [], [303268872997429], [], [1377106192430173],
    [2109729556043491], [1806623840906683], [], [2165542464658009], [], [1837846278992263],
    [1794703485177133], [], [1895984663875669], [20238608355001], [], [199540722063211],
    [1062619354403743], [], [2593069938380455], [2484429196970053], [1780767434303005],
    [750692385428803], [], [284184418140985], [986004897977731], [2788823654681401],
    [2571473164410061], [96987173679511], [1749488615201773], [], [], [871984785339163],
    [117746540865193], [2239883613760111], [2338381389819697], [178846226057143],
    [1332378241443685], [], [145102413292951], [], [2263936304478175], [2552058699562261], [],
    [3055532941210663], [478572716133403], [], [1400324030185099], [465235235373439], [],
    [2886481776541639], [], [3120250770984421], [], [1805613733439293], [2127059633131],
    [584052233736865], [1942289646889831], [], [], [], [4129397708230603], [1125016185092077],
    [3493297681767139], [400016289791257], [], [1431086324515417], [3690170777812783], [],
    [1986826945847305], [3519935855521471], [1812579075108637], [1772141837117419],
    [51485707327153], [], [1775754720231685], [1934275020281287], [2628094038107443],
    [2762416450947025], [], [444543527035099], [986790355248793], [], [2262230135479813],
    [435222247775491], [], [4365448964419273], [4867361899483075], [2912334120919729],
    [4471836221175943], [1816802407230025], [], [137928368014603], [406662278544349], [],
    [5337135318802603], [], [3124641762959545], [66532675389367], [3194466282308365],
    [3803716286346463], [2533265419285453], [1188914825925115], [3766036483118467],
    [5176590261649465], [3886094921652439], [], [794499018406909]]

private def free425390625_1x163 : List (List ℕ) :=
  [[207782605372651], [417688520518183], [], [366323636049853], [397706638932793], [], [],
    [357575052218857], [323162410127275], [511881788048773], [47267209919581], [528890542231951],
    [43418340779509], [640741364308471], [], [732436363965385], [20582970799387], [],
    [869696531867923], [], [199710282045259], [837931894755271], [], [956895230374975],
    [1051922788122793], [809632244380993], [], [768312210262741], [1251432327005395],
    [1070496364039885], [128505366588037], [742873946947351], [617982717533455], [827072927058361],
    [905769235929787], [], [206052395565841], [1534858131361549], [1055454219074299],
    [1534739573889703], [425174859915229], [], [453525821676145], [1260016659803731], [],
    [225772524405193], [1300819882629931], [], [1343308222843645], [469363302861685],
    [409490164106833], [], [1830630818330875], [], [236109021287107], [171158433052669],
    [895129306767253], [], [327938715908287], [], [2225766210700345], [1026543870527275], [],
    [454737076407139], [144408552703903], [], [1303011382929157], [1494682480003777], [],
    [385990505698969], [1481575345104091], [1036890770364979], [1572060669058189], [],
    [2020058657877607], [218952210697405], [1950151440992935], [1354528147416643],
    [50731765061545], [1362614730847339], [], [], [2508140538739957], [208372848582391], [],
    [2612684226951775], [1577728388474761], [2776871155268731], [], [2236005249457129], [],
    [813639973695553], [787272404356723], [], [2907927771178009], [1879058595174517], [],
    [132183099584197], [3086624482096801], [], [2853906960235129], [], [1027245195769603], [],
    [2034627409139659], [92645449271461], [3466674978875791], [3418707298337497], [], [], [],
    [2164081081484965], [1367487488979427], [634740430566877], [3204758330595775], [],
    [2352417957904855], [575877072658129], [], [2977120517461135], [1734339207192961],
    [819919307712331], [2533083143079829], [522357466673383], [], [385873808054419],
    [543701874118393], [2770811973439021], [90877535390191], [], [4535348079418789],
    [2182378404540823], [], [4483753043755723], [5089512401279437], [], [1537796428654375],
    [2291105825758045], [3233277446960767], [1022761572596665], [4441161928916311], [],
    [3724984392355909], [60246371274211], [], [4386532083718741], [], [], [462968290049353],
    [953182408353355], [1557398408873761], [1043939804249995], [445105585071829],
    [1970197284159661], [840733685742319], [4528505665595305], []]

private def free425390625_1x181 : List (List ℕ) :=
  [[313312385228665], [], [407568319542715], [115364464549759], [], [], [155674760299855],
    [564944650451101], [212284656027139], [69925282986571], [522375534163657], [279094273576147],
    [907336330141873], [], [300520512135343], [82095457498069], [], [1035089850162157], [],
    [1142341076225701], [913760616722497], [], [516892639807657], [92456548675087],
    [986743168974007], [], [419320790328355], [814634952507349], [1187824141435339],
    [107072846518243], [198766945981033], [1451226159407953], [1410463358697343],
    [1604714221967749], [], [1695996802411207], [1520527623062971], [1767292207867021],
    [504897875159113], [253797432907339], [], [1506645117590023], [438968287532893], [],
    [727727051651503], [839639312876149], [], [1608919320402859], [915170731398691],
    [183639402275431], [], [2103297879328021], [], [645185591424949], [1946360707951291],
    [1335017408731507], [], [560405254999777], [], [2065550995809151], [1695989802345373], [],
    [2812553106170701], [158853249715969], [], [2678456405420371], [688745278213207], [],
    [1031235197930911], [2905962378384109], [2232856792263157], [1214341688579995], [],
    [696832296233569], [3075516845609083], [3266735506260097], [1945728050781565],
    [126836438347855], [3355781015798077], [], [], [2763978979358803], [233143483476625],
    [2508020250537223], [1071128007943993], [2154466741828783], [1704990896191381], [],
    [3698173893417487], [], [], [742184247523765], [], [1489914122584351], [1420827956216947], [],
    [76077847820995], [2748296853443767], [], [905571948330943], [], [2168250481768765], [],
    [1047353995347181], [141087284603443], [2706546107237209], [2058599162520415], [], [], [],
    [2275697118709219], [432948986853781], [201788281693051], [517503926464633], [],
    [4821568861903393], [985022205340039], [], [4218171408105145]]

private def free425390625_1x193 : List (List ℕ) :=
  [[], [554491698845815], [128262603822091], [], [], [711434481974491], [111389504255665],
    [237368270831455], [15192712294519], [588147349914133], [316950532703215], [472375812854053],
    [], [885854252803003], [33986703013849], [], [592364054923321], [], [516355629164161],
    [12010884466333], [], [839745037159117], [667234245342619], [1396082295793219], [],
    [1419012820474447], [1547507487019513], [431368582926823], [35553014716015], [942149210210293],
    [1650512457343285], [1232957864889739], [1668247459134241], [], [18567300492499],
    [1595144804871223], [1177554914377129], [1891081148297533], [77828005251943], [],
    [431522881965907], [189980547953905], [], [1942002997475707], [2032655786697721], [],
    [554756099025367], [1263486504479791], [2038673713090195], [], [372038883922465], [],
    [2400132962510785], [663101004427879], [1844119363796863], [], [870171176228701], [],
    [2902997963005195], [1976366154595561], [], [577661998858417], [16330307791741], [],
    [3044195754829855], [3088338613780963], [], [1711041212765995], [536156779749769],
    [2456702499427609], [524821258840327], [], [3371937356973901], [680646394583671],
    [3264831575273197], [1617899934822001], [33427768514011], [1704866692658257], [], [],
    [3628128139813423], [48919698792949], [792062741024467], [2128499565295525],
    [3450514028633083], [2852745483738673], [], [405741179020315], [], [3960208955645539],
    [3830607298986985], [], [2272794422526379], [1383664877400607], [], [1861911112227007], [], []]

private def free425390625_1x199 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free425390625_1x211 : List (List ℕ) :=
  [[586455180597673], [], [], [67171617757273], [285926003784907], [499912564985173],
    [59882471216941], [890260316843983], [918621002186341], [239282913460519], [],
    [237384807736633], [67303486668907], [], [938312122046755], [], [], [229221279086935], [],
    [848196311222959], [1322839905955993], [782622974132401], [], [915667250014021],
    [1070423253146659], [442087778789053], [153545256812629], [1053430350926503],
    [581800736705407], [250608666758185], [1498162062183979], [], [1010342517442753],
    [635616636895837], [2018729280077227], [991243635229447], [1530346813216621], [],
    [1178969982570529], [2229823043908867], [], [570857721678649], [227080787505115], [],
    [521051411506861], [287499781666309], [1398071547303553], [], [1338409432963339], [],
    [818276260112947], [1345949335591789], [2007495378134053], [], [92015126128543], [],
    [1768012776520105], [536275338341803], [], [2561198397856723], [295996672473631], [],
    [1416633781891669], [1362479370743857], [], [306958343511049], [1720648434156139],
    [871866848085187], [3451268176987453], [], [1426211200651063], [1058125920062413],
    [1438299203612743], [3882353913458467], [15960024714265], [3844448999960059], [], [],
    [3984673018834981], [68337996843703], [2605600016000161], [3262925412052783],
    [2688272091281017]]

private def free425390625_1x223 : List (List ℕ) :=
  [[], [], [5430067190533], [426716190680287], [506918091913873], [79968874648969],
    [118435256132899], [839415218896129], [1075676845468507], [], [139648942020325],
    [101373458383807], [], [364372837274935], [], [658657944891823], [1047229301201851], [],
    [1028640871228531], [547813011014341], [78342292973053], [], [1555126759629505],
    [710845861484935], [1686627093872569], [142121905275697], [1050783400191115],
    [521448687093955], [1490524272208789], [1959131853713647], [], [691023125533645],
    [855069650792089], [2208738426178399], [2007694660060651], [411314998107145], [],
    [1854905920249261], [408811811782471], [], [2252947082791525], [1220249343808063], [],
    [327837506654185], [2611309864410721], [570411825460621], [], [2105568302838943], [],
    [2401649336089879], [927021278153161], [1209186298164289], [], [495127540877779], [],
    [2559509442771733], [216885290496367], [], [271378198737511], [78625060263859], [],
    [3147520695877777], [1914164019441469], [], [29462333086453], [964261023989839],
    [656122423431367], [3330808402338553], [], [2670600483442891], [215308337103721],
    [1231811776337083], [2722399936787623]]

private def free425390625_1x229 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free425390625_1x241 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free425390625_1x271 : List (List ℕ) :=
  [[1136561821996015], [90218243705665], [29579402944825], [774712648605619], [1212306078440881],
    [1116836141209195], [], [424612267893973], [53157337336975], [], [413744453646919], [],
    [1727824700367487], [1317710481532171], [], [178296082762627], [1655970749018293],
    [1948896560385133], [], [966572409471217], [], [1779253407309673], [49346990567905],
    [145914753352219], [2377275808120723], [2356242252587653], [1452922856547199], [],
    [2001509584146493], [652194432469705], [77858763195631], [1514214104054779], [199389379610809],
    [], [94635589928221], [2720327657298583], [], [1413326929310293], [1088445998499343], [],
    [3109048476118681], [2558220694941841], [2800362965032957], [], [2760875567062255], [],
    [2214162230633959], [3127916976907129], [3630422833522417], [], [2936351066435107], []]

private def free425390625_1x277 : List (List ℕ) :=
  [[445458080616739], [101896643753083], [761756065515265], [1281777388174435], [1294909113759649],
    [], [1197115988213839], [139929952558597], [], [1513531689571477], [], [1369109131159045],
    [1090121967135793], [], [928062757625953], [91214568495151], [986803560064279], [],
    [543756175125571], [436800214927333], [1958011886451883], [136376156998339],
    [1077731848338265], [343636812963553], [2177654938775647], [2284372819956709], [],
    [2451325275217927], [1187378044776907], [2461067679111469], [432116299170265],
    [2060737569031675], [], [555230305979815], [522640782176893], [], [993267222295759],
    [831167202827629], [], [2025284130730267], [2562143909831587], [963698225061319], [],
    [3466050277449757], [], [2885339442375997], [2983054930047307], [2740131175952659], [],
    [594148254936121], []]

private def free425390625_1x283 : List (List ℕ) :=
  [[100163290276885], [63110590090567], [949895299481389], [1427897870245711], [],
    [827506910954401], [81282991224115], [], [647699726193259], [], [1550685787513027],
    [881598885063151], [], [922503055269175], [1107376121197441], [566320467871705], [],
    [955975273744909], [1786455556538683], [1033483419695941], [1852560757405], [2474821858905535],
    [999091875670423], [1787507922727441], [9343306810867], [], [53793630093865],
    [213579690632101], [2656442250173683], [29838946855183], [301072198080085], [],
    [488261449330441], [51760108357291], [], [2850535074562849], [2981518295569699], [],
    [3275101806945877], [3387188999824717], [2658965494015657], [], [780715060331587], [],
    [507314489960539], [3340283642070421], [2548149873750349], [], [1414233369603463]]

private def free425390625_1x307 : List (List ℕ) :=
  [[44250535617679], [122444136154117], [28069140086311], [], [36663644347417], [], [],
    [96982233537139], [], [19305221181787], [53910463370839], [], [185409351488719],
    [192775582702201], [18354195599569], [], [180406377407941], [101684263768963],
    [101054289077821], [], [82340633273335], [127629816019039], [172603585518601], [], [],
    [227779364194657], [48078544720477], [167558626916635], [243962289034039], [26388896025421],
    [], [55863007233409], [14142506707363], [], [97091948277913], [321161835489595], [],
    [180251968152973], [165925153666501], [334394902136929], [], [344641303061515], [],
    [154044663019843], [269055661601869]]

private def free425390625_1x313 : List (List ℕ) :=
  [[1070619017858023], [1126544390775133], [], [1525245331342675], [17001545761393], [],
    [844819500080377], [], [897554423912665], [744760518399757], [], [1565607189971101],
    [2143782234961459], [237964499856379], [], [2031045901905079], [1534234284819289],
    [1859026349365375], [161241195929767], [1049916369585277], [1312865934170629],
    [2133407157925795], [632727912806929], [], [2731634853753835], [134577961713439],
    [689648972990857], [641320261045717], [1349667708084895], [], [3188100279787051],
    [2747438295465265], [], [2738694676286419], [2980959207787009], [], [3212011966749199],
    [3610596016884583], [1195465027254955], [], [2881400334267937], [], [489040712953153]]

private def free425390625_1x331 : List (List ℕ) :=
  [[469466361539503], [], [172206019882129], [59443228903075], [], [679925204378011], [],
    [381596256259987], [638985536776063], [], [2138231247758455], [1113714991532401],
    [1689361369835977], [], [2151254339699581], [2038794851409067], [357190022669269],
    [182887391993101], [2307632124070639], [1601649171815575], [819849902773633],
    [1080856863146611], [], [262562612693401], [668557122121141], [], [2621422704878095],
    [337980569286469], [], [3038860411346425], [2229238789593883], [], [3268237758708625],
    [3769656713912179], [], [1553928674486533], [230987494999549], [1830915447631513], []]

private def free425390625_1x337 : List (List ℕ) :=
  [[], [1285760982220747], [163918150869241], [], [118248408109777], [], [334993231440817],
    [1912946124029341], [], [1516397920746757], [1401497209835371], [925319025716179], [],
    [771980546750575], [2735949535033441], [1637673660647575], [231015770820271],
    [652268361670069], [1404774419262181], [2362122918032347], [2453493642739681], [],
    [1522943602675843], [329666129028343], [157538066260033], [], [1188581725671271], [],
    [308192572040803], [88612055708905], [], [299164262373451], [221681695139833], [],
    [2600997772983607], [2512626177319519], [2887671402544771], []]

private def free425390625_1x349 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], []]

private def free425390625_1x367 : List (List ℕ) :=
  [[86758232010991], [], [903275623360423], [], [1500640730074399], [1850560400483371], [],
    [2556356422783459], [2478853189282453], [2149079016231757], [], [376302065727313],
    [168725640939319], [1920136604440009], [245242812728257], [2017416858085243],
    [2877335665451635], [2529796053203557], [3094563440535967], [], [566851500009757],
    [1105789817023657], [1891635722739727], [669362238057307], [1272283213482265], [],
    [1775796928329469], [], [], [222086393635381], [3813803975274031], [], [633554676750841]]

private def free425390625_1x373 : List (List ℕ) :=
  [[], [87248216174557], [], [85656755730517], [11731363962025], [], [41355941081857],
    [142634832978511], [96461478166135], [], [72229095691267], [257472961492477], [43254653179723],
    [], [122025856711873], [298752095753665], [207753425827903], [7789303740685], [],
    [304732191585415], [248155587498043], [252803847808045], [344845830765337], [316444618898251],
    [], [2201376641479], [316119289525309], [], [259138629321967], [344564281725061], [],
    [156576058052059]]

private def free425390625_1x379 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], []]

private def free425390625_1x397 : List (List ℕ) :=
  [[], [261071579659213], [412149022061209], [], [2259466139879281], [272475994001863],
    [2098570661708047], [], [1470407554442347], [405266261546941], [332754700334995],
    [79978992863611], [802678566048721], [2279092380483673], [3318183704923447], [14886238476013],
    [], [1787202930240799], [134796669032227], [1826484434625037], [3905241188582161],
    [2838806997453955], [], [2745387041428639], [1520304087819541], [], [745769244916903],
    [677363683859773]]

private def free425390625_1x409 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], []]

private def free425390625_1x421 : List (List ℕ) :=
  [[2222929927417033], [], [1762562932965841], [99173034890431], [1156366300152871], [],
    [976714511767219], [3177447308176357], [547590025077835], [221654770665667],
    [1611856600069825], [2802142335086761], [2778543198845359], [2767980624002821], [],
    [495466829905591], [3409114601671963], [2713492725809821], [1799005732575385],
    [3110196853580251], [], [1512547666159063], [2101555437496117], []]

private def free425390625_1x433 : List (List ℕ) :=
  [[], [2928370619429893], [2729715947657995], [1225776730433875], [], [1434515818127839],
    [210040020885913], [3334167790952455], [245806208898079], [1851218253266749],
    [2211258170901421], [579436356930619], [1375214469590833], [], [2939440818082435],
    [3516285344140903], [1027586700772033], [302785519452229], [414814142482039], [],
    [3585762606427363], [286998418373449]]

private def free425390625_1x439 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free425390625_1x457 : List (List ℕ) :=
  [[2386122889020163], [1609985322014347], [], [1782936313122871], [2637844362085537],
    [3731247494000095], [357165554262487], [2660904601267789], [411668963504653],
    [2887226384041843], [1581887797707817], [], [2929447912803355], [4452497969681455],
    [3695087969745937], [4130232138906565], [2612352236670607], []]

private def free425390625_1x463 : List (List ℕ) :=
  [[528488103394093], [], [3007092448662961], [3466435247371543], [1044298236120361],
    [71046002049697], [625692377333083], [3179827478318227], [2517074986385989],
    [2890472918838655], [], [2288317790351101], [3910762190734345], [1922152198776751],
    [944690447647483], [3074037317377657], []]

private def free425390625_1x487 : List (List ℕ) :=
  [[], [497578351411465], [2780382553389439], [2879274617840449], [92623680843385],
    [1020214515826339], [2108079851475259], [3634099219699069], [4169483895193063], [],
    [4201586846255221], [638793554493217], [2046059248530487], [3801309822598627],
    [945655681204369]]

private def free425390625_1x499 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free425390625_1x523 : List (List ℕ) :=
  [[1854054902030587], [3928020622169365], [334514961066253], [2488016966376751],
    [1405057617266743], [283348852792897], [859538401592803], [], [1561569328377241],
    [4888266823876981], [5035381871147059], [4233934370454895]]

private def free425390625_1x541 : List (List ℕ) :=
  [[1938819939794947], [25706495607259], [1382686855679761], [2650144301168113], [225111680393863],
    [2399329227999373], [], [2713936220246383], [5074101400393075], [2787911996701981],
    [1085123976175945]]

private def free425390625_1x547 : List (List ℕ) :=
  [[49665230930437], [1792048364502967], [1251426410431087], [5049293420948281],
    [4665111452201035], [], [3077178327623377], [4919470684364077], [1698261039361051],
    [131155020675607]]

private def free425390625_1x571 : List (List ℕ) :=
  [[309773960495455], [184678869010759], [437844073564081], [4369295201683], [], [369244979048137],
    [140201415692965], [473176523420371]]

private def free425390625_1x577 : List (List ℕ) :=
  [[41651643591757], [5114225275921291], [488863899780145], [], [4952445987719059],
    [2023635675914023], [3391740439696993]]

private def free425390625_1data : List (ℕ × List (List ℕ)) :=
  [(0,[]), (2566,free425390625_1x139), (2496,free425390625_1x151), (2464,free425390625_1x157),
    (2434,free425390625_1x163), (1807,free425390625_1x181), (1564,free425390625_1x193),
    (1474,free425390625_1x199), (1334,free425390625_1x211), (1230,free425390625_1x223),
    (1187,free425390625_1x229), (1115,free425390625_1x241), (988,free425390625_1x271),
    (969,free425390625_1x277), (951,free425390625_1x283), (893,free425390625_1x307),
    (880,free425390625_1x313), (848,free425390625_1x331), (838,free425390625_1x337),
    (821,free425390625_1x349), (798,free425390625_1x367), (791,free425390625_1x373),
    (784,free425390625_1x379), (766,free425390625_1x397), (755,free425390625_1x409),
    (745,free425390625_1x421), (736,free425390625_1x433), (732,free425390625_1x439),
    (720,free425390625_1x457), (717,free425390625_1x463), (703,free425390625_1x487),
    (697,free425390625_1x499), (686,free425390625_1x523), (678,free425390625_1x541),
    (676,free425390625_1x547), (667,free425390625_1x571), (665,free425390625_1x577)]

private lemma free425390625_1 : Outer 425390625 844237849 1 600 :=
  ⟨free425390625_1data, by decide +kernel⟩

private def free10634765625_1x139 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], []]

private def free10634765625_1x151 : List (List ℕ) :=
  [[1617242512400839], [4854542296323289], [9866882478555103], [2217374138720683], [],
    [12043706467829833], [141638430563701], [], [], [8527422237858661], [7337058549105535],
    [6059232449471665], [713824248532585], [4206220689236227], [3990742489191265],
    [13006872958879099], [], [7867756034474821], [421246516481983], [], [13659009687494455], [],
    [16288042558990831], [16271669824897243], [], [13246046012138803], [4905404425806373],
    [9237798730291549], [], [5409230624532193], [30913051582052167], [17978184498763033],
    [2875257388914769], [10722019179579115], [23553885795627139], [9897187454904565],
    [26111222517148879], [], [30145277587418797], [33978563509319353], [11515018661851231],
    [13612670457361387], [14564248324019881], [], [10870126753016077], [34409541093178087], [],
    [13576281253299397], [9100125729506335], [], [931783371609673], [26497247643842305],
    [12792152639414125], [], [47296325041087039]]

private def free10634765625_1x157 : List (List ℕ) :=
  [[5003956205985643], [7004175285803821], [8793041256319441], [], [9209293169652283],
    [8134467829126687], [], [], [3706142185682863], [2619519316694317], [12283420695731491],
    [7105687961371], [], [6720724034372611], [6123714369899953], [], [10493205131868751],
    [608032897072213], [], [5445877205304637], [], [2298691388536453], [3872998842309673], [],
    [136645269439753], [2604858912801391], [13839642452220055], [], [13396134388123987],
    [18596798274439501], [11127660272131915], [3001933728880627], [7495400904395353],
    [395142730830217], [29307035528676895], [15066687741780229], [], [6362528387423335],
    [32561585420325835], [14615157179375653], [2135790994315609], [24952155513647995], [],
    [33450738667790023], [22018600417118917], [], [32360639575996687], [20579282988272989], [],
    [20536167131434939], [22564816477750483], [45290493702138631], []]

private def free10634765625_1x163 : List (List ℕ) :=
  [[5699449785077155], [8160093919869055], [], [12716472143111749], [13293919399999009], [], [],
    [7488833320018513], [6802090518831331], [6952888636451629], [1206586464370597],
    [17020019298742951], [4959785059982941], [13895875268893231], [], [16764455607041713],
    [2022036228590083], [], [21395387874065563], [], [21580441792387987], [17416463834815327], [],
    [4772972173429543], [11768380926723601], [11392093603717417], [], [4244030650339453],
    [17055770208330475], [2068623920370901], [433549931260813], [22703703723922015],
    [6986359059679687], [15171299317650337], [23095592904219139], [], [39279989055700153],
    [8962327340325781], [20782776078362995], [34760266883646799], [42684757016044837], [],
    [19761785302003033], [8110614293946907], [], [45415402398006577], [18408415286438371], [],
    [6013030945934149], [44085153626410717], [18595239203056057], []]

private def free10634765625_1x181 : List (List ℕ) :=
  [[1517583771186505], [], [13524540432295939], [4513231401094615], [], [], [8510483919662695],
    [6073124176550173], [4862996378602459], [1102697468922115], [6099184697215657],
    [13232874356095963], [12990708700966105], [], [23008275394151431], [699967387352725], [],
    [19601820180678349], [], [14766415204537021], [4284964789620049], [], [462676323328249],
    [23305567559810407], [33694710023664271], [], [4037541364658107], [4390657984878517],
    [27181466290204195], [337608474658603], [35870303018811169], [15740475847088233],
    [30053453072612695], [23538667680253405], [], [40281841196016319], [30593306207578579],
    [35373245656526917], [32667198335563369], [42646196779477555], [], [49414410214041631],
    [43949178948506389], [], [2805870804835975], [36770623020119125], [], [19070149584637843]]

private def free10634765625_1x193 : List (List ℕ) :=
  [[], [5248887524164255], [7413474793201219], [], [], [19615865287580755], [16789937331878569],
    [4206206063948359], [330083249319727], [20139939638600149], [19824933282285799],
    [10930845670943701], [], [17447279028555763], [1030432276796233], [], [28180699920112345], [],
    [16451640851849209], [28815428785327549], [], [10269726462113653], [22667573365258387],
    [12852741475593115], [], [36590990883636823], [27565765587268513], [35622580055283199],
    [897194241708007], [25798629883098949], [1897481463887773], [1216014565691587],
    [44125127523282769], [], [27396929998425931], [44957869105700335], [35323990253403889],
    [41496628554325909], [34167323338738111], [], [21559400037539659], [37506267948760825], [],
    [33195826187772979], [23816060171029825], []]

private def free10634765625_1x199 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free10634765625_1x211 : List (List ℕ) :=
  [[13439756909365777], [], [], [5315063782913089], [7631265443400451], [2405391833952157],
    [1329568113995125], [14624885732270599], [19980812043057997], [3697204533020239], [],
    [6990107956245793], [1908781601063251], [], [26852995736211787], [], [], [14676566385833503],
    [], [14176505891755639], [29031394891357057], [11513792233678489], [], [1535038298025325],
    [13043065512071131], [13844689582742245], [1796992689466813], [2956679886947263],
    [5847950006359255], [8865007528977553], [1515417923727763], [], [10963183952097961],
    [8806576306538245], [36127149612949795], [31216616814337615], [14320092629996533], [],
    [53189408910869641], [57315266675321755], [], [24046274160885793], [9618663309269731]]

private def free10634765625_1x223 : List (List ℕ) :=
  [[], [], [13933449658196941], [19881058230076471], [174204756867385], [961128615342577],
    [23381165701315483], [13226969537504809], [25022534160248083], [], [8010763350117037],
    [2389468094537239], [], [11999058866389327], [], [35144829128103559], [5103068519947891], [],
    [20748068616415723], [324098097472909], [13451499231090565], [], [42720022231600873],
    [4688372758678303], [27185594107915681], [415409837732569], [25047682189065283],
    [7506476357316667], [6875697527559901], [45245479946664775], [], [46984926172777429],
    [45398158965779329], [38500292054294839], [8124423910065187], [48841202134251889], [],
    [12500024189946037], [47348522056841311], []]

private def free10634765625_1x229 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free10634765625_1x241 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], []]

private def free10634765625_1x271 : List (List ℕ) :=
  [[14676098198666503], [22018289202024937], [1422070507032481], [9147228633771115],
    [16119245057642329], [25594171053835939], [], [29266225950116893], [3473174798775655], [],
    [39547506884273695], [], [22757914982418583], [11305459634024323], [], [20094231481339],
    [36942706262662909], [50112664008163957], [], [16359862376900377], [], [16826917111234897],
    [3267055613760649], [51907517261630803], [12550250686564939], [48465683850771277],
    [39558986227056727], [], [59217675797780677], [65539128335402545], [32393786113107079],
    [50133922596362803], [29139037545291169]]

private def free10634765625_1x277 : List (List ℕ) :=
  [[2423538764864443], [936432189988051], [32330103590235553], [25197452338501915],
    [22442870594220481], [], [28674696478081831], [2075482432598725], [], [20845644406724029], [],
    [12109766753066317], [14906976155785057], [], [21360421705572169], [32244046225464583],
    [16352207872906351], [], [28342173496637515], [21200153817624421], [54659508367924627],
    [4526803693704619], [50120443936926841], [21400149234034033], [38004763674676663],
    [9597286440681133], [], [32544913493065567], [36283001352707971], [28058551350756733],
    [55799771665441705], [48854293272555523]]

private def free10634765625_1x283 : List (List ℕ) :=
  [[205263317301181], [8757674191820431], [7356343936432789], [14773443734482231], [],
    [11517295870262089], [3349636502106955], [], [17428780175899795], [], [39771510032641339],
    [30579017762559895], [], [8034194443755295], [26090235455174185], [45346361922337345], [],
    [40117469840169109], [11208984582013747], [28660667067306541], [4769249870608645],
    [61323619598279575], [7815746920084543], [61892215689328825], [11627530606674187], [],
    [66409149541063057], [51403698761135629], [62031839023435531], [36401370518393623],
    [17428502423589085]]

private def free10634765625_1x307 : List (List ℕ) :=
  [[1077228118118983], [3395898220628461], [2904133081245631], [], [3243186653568385], [], [],
    [827758009224235], [], [773444613450163], [4488759515067103], [], [2803965072381895],
    [1827080064467809], [2703011378776633], [], [3233788034396365], [119053855192267],
    [3873275976979525], [], [3434035003777279], [2845210806866263], [443947238619505], [], [],
    [252143089356169], [4681993396023205], [2527789114541347], [3729553393775647]]

private def free10634765625_1x313 : List (List ℕ) :=
  [[4887066169775455], [22041657083975797], [], [20177478449302219], [948023803400689], [],
    [17161145412109033], [], [10833733366011817], [308638615423045], [], [44531852534745325],
    [46552884898826539], [32022932925833203], [], [36538197452754367], [56861015021824441],
    [37085347739357143], [3090341943900271], [4746058727358469], [17703933966718837],
    [71962125189705883], [39202188033058033], [], [20055288514294147], [22149937646237287],
    [37674670952834569]]

private def free10634765625_1x331 : List (List ℕ) :=
  [[23688956042130727], [], [17478570836069305], [2893078339831819], [], [24859733482839235], [],
    [1901122793806507], [13765168892738839], [], [44816341405752223], [23853307840499737],
    [40121427478344817], [], [38396731792518373], [3992223988043059], [52941440774202685],
    [2965617177535477], [34423359070596871], [72455170442604847], [46789912774891945],
    [5019583516257019], [], [73363948238873857], [56517974687680669]]

private def free10634765625_1x337 : List (List ℕ) :=
  [[], [46873427620537603], [686871060263113], [], [18623850751549969], [], [12829034379209905],
    [32678431710406549], [], [31701259636039621], [28279635979246627], [7226536476067243], [],
    [26450514070847575], [37291961431166209], [4929580802661679], [1147630400065687],
    [11930034021647533], [48825455038952365], [57770606138957203], [62636858010125377], [],
    [42808147004229883], [14241819326120383]]

private def free10634765625_1x349 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free10634765625_1x367 : List (List ℕ) :=
  [[1230037033888135], [], [49196068381016959], [], [53415706945845175], [8297855669564131], [],
    [50702634658900123], [38783811694717405], [52094395380563797], [], [60013794674190073],
    [26718610183057615], [66003116983332145], [4575084461204329], [23787765617796787],
    [41811888941278315], [76491474094346797], [16641622725154807], [], [87712492995504805]]

private def free10634765625_1x373 : List (List ℕ) :=
  [[], [4406643298641445], [], [1117121186385181], [398675287506841], [], [1790959893697729],
    [3284517762904999], [3083610118561423], [], [762672780483307], [4912852672025269],
    [4141240759241731], [], [1904494602931729], [7533904620785041], [3840674809204759],
    [5692608439406773], [], [5730502993862911]]

private def free10634765625_1x379 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free10634765625_1x397 : List (List ℕ) :=
  [[], [2556684133527253], [22757516901567145], [], [31930206381322033], [8966592052741087],
    [48775150952551783], [], [32956101820378099], [1015286705128837], [16629757627553275],
    [4602469275154195], [37810376339339593], [58880807591426833], [3890095115664463],
    [21869604259481269]]

private def free10634765625_1x409 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free10634765625_1x421 : List (List ℕ) :=
  [[45241238371012681], [], [61327837450970305], [34644911361503383], [65802350494442911], [],
    [74656506388885339], [10899765936482701], [83824377866551843], [191227354235371],
    [37999951870023697], [16039307570655625]]

private def free10634765625_1x433 : List (List ℕ) :=
  [[], [66723943490476141], [1591785679072579], [6280294475084491], [], [31295593600768999],
    [25429850795899657], [19096480739524927], [3603071227469911], [64827712060428925],
    [15201830491547773]]

private def free10634765625_1x439 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], []]

private def free10634765625_1x457 : List (List ℕ) :=
  [[52702565629208059], [5982118809819043], [], [40747786187711359], [48124074805104577],
    [93290431874773831], [7934803289031727], [55446792169711261]]

private def free10634765625_1x463 : List (List ℕ) :=
  [[14013113244257077], [], [7360490152850137], [38690347256427823], [7187072860174609],
    [8687891838322633], [24258397271598547]]

private def free10634765625_1x487 : List (List ℕ) :=
  [[], [79255353403674865], [57420271111546423], [46541866625886505], [3319568055588769],
    [19985996983799611]]

private def free10634765625_1x499 : List (List ℕ) :=
  [[], [], [], []]

private def free10634765625_1x523 : List (List ℕ) :=
  [[26484596500862179], [21761384399249917]]

private def free10634765625_1x541 : List (List ℕ) :=
  [[3555613802073163]]

private def free10634765625_1x547 : List (List ℕ) :=
  []

private def free10634765625_1data : List (ℕ × List (List ℕ)) :=
  [(0,[]), (877,free10634765625_1x139), (853,free10634765625_1x151), (842,free10634765625_1x157),
    (832,free10634765625_1x163), (803,free10634765625_1x181), (786,free10634765625_1x193),
    (778,free10634765625_1x199), (763,free10634765625_1x211), (749,free10634765625_1x223),
    (743,free10634765625_1x229), (730,free10634765625_1x241), (702,free10634765625_1x271),
    (697,free10634765625_1x277), (692,free10634765625_1x283), (674,free10634765625_1x307),
    (669,free10634765625_1x313), (657,free10634765625_1x331), (653,free10634765625_1x337),
    (645,free10634765625_1x349), (635,free10634765625_1x367), (631,free10634765625_1x373),
    (628,free10634765625_1x379), (618,free10634765625_1x397), (612,free10634765625_1x409),
    (606,free10634765625_1x421), (601,free10634765625_1x433), (598,free10634765625_1x439),
    (590,free10634765625_1x457), (587,free10634765625_1x463), (577,free10634765625_1x487),
    (573,free10634765625_1x499), (564,free10634765625_1x523), (558,free10634765625_1x541),
    (556,free10634765625_1x547), (548,[]), (546,[])]

private lemma free10634765625_1 : Outer 10634765625 21105956599 1 600 :=
  ⟨free10634765625_1data, by decide +kernel⟩

private def free17015625_2x131 : List (List ℕ) :=
  [[54003809470705], [], [840670219705609], [1139017092132235], [273199348479013],
    [1560367187639971], [693672306943783], [], [2205932218758733], [2082136602536785], [], [],
    [661424875149985], [1442476449203635], [475744095765877], [], [1292352570015355],
    [1384476953090509], [2966861759934523], [], [1035118681275169], [], [], [327217707724903], [],
    [3796115782285963], [3635902576413979], [], [2285801221536523], [288337674534241],
    [4031828420208217], [], [], [3824037101345767], [2495929111192261], [], [4453763376434443],
    [2444224818212083], [4546977774626065], [2517713022890743], [], [3178628199382345],
    [3669433059976429], [4452056724141895], [4341498744997963], [2378544393687373], [],
    [3535726516697449], [3867959575718023], [], [3856068492841633], [6482331313788067], [],
    [5303115951465613], [3974446120879357], [2673514237885609], [], [7623894767992003], [],
    [255684281824795], [5240441907812653], [2420210130164245], [], [4632197274951523], [],
    [9112566576303889], [5990810347127215], [], [4297506786992479], [], [], [4916879539491853],
    [7846583966251657], [], [5201882541021745], [9073062477308119], [10056321319922107],
    [8438998632161077], [], [1107799175986099], [7312736757116509], [9905861583147991],
    [12549297338739019], [], [401648234057527], [], [], [10908129201410533], [],
    [11993116081935817], [10157701670131087], [10538600207313793], [14503861004123839], [],
    [5053857819062785], [], [5620857522438601], [227015890999771], [], [7994673603849649],
    [3724867361770741], []]

private def free17015625_2x137 : List (List ℕ) :=
  [[806170518995113], [], [1644320968268305], [1050336744545923], [266565053224333],
    [1121232330344071], [1265409950071363], [], [1056043037538061], [2352341809751305], [], [],
    [2890374307359193], [2611525324393795], [3226702170527341], [], [3153084966691195],
    [2776141889584213], [1574873011434967], [], [2224996523719321], [], [], [3251791530744607], [],
    [287305320115435], [1680048177140467], [], [443624041026967], [3438435950781145],
    [129243095939809], [], [1821764555424685], [3365513147334691], [], [], [4404252265707331],
    [3934121348740675], [4930164902852809], [3585562032675943], [], [3910232594246257],
    [4634261949266125], [3646178676377827], [4454151280946275], [3932277523656997], [],
    [2025537497130001], [6277175559384559], [], [5466647253128281], [1444939038007219], [],
    [3772063216072573], [534532225235149], [3875064224600833], [], [4266894449453287], [],
    [6951650034818275], [4693636042132645], [567868171553149], [], [8877789260281243], [],
    [661447841330953], [10350684059574595], [], [780260259615271], [], [], [10641081110204173],
    [7686081101707345], [], [838505817760873], [10312830503318671], [3808542598901479],
    [6998501421676165], [], [12145160249156827], [5407823347165333], [9569252061584395],
    [13038265130689543], [], [3728575955803759], [], [], [10961022976657693], [],
    [12351403634954593], [10552542141635743], [14235085755023929], [14925995531964583], [],
    [16223542704281881], [], [4922164390825777], [5150434427753263], []]

private def free17015625_2x149 : List (List ℕ) :=
  [[536634136607425], [], [38905262928937], [1819856051732839], [1933735206430501],
    [268746737235883], [812508940877899], [], [399233461293733], [2498858855257825], [], [],
    [3249009767648689], [484306559862103], [1930468013992309], [], [3269926526386627],
    [3315637170145333], [4091755925429455], [], [2184127097403889], [], [], [4428406803438403], [],
    [4060233740752759], [4958338963469623], [], [4797832494946447], [1925162808056113],
    [2577708935430649], [], [3658804451090413], [7208582020820143], [232585191466813], [],
    [6471803384220679], [3364072062509575], [1489580700468961], [1972294089278911], [],
    [7157870530421929], [6850775675666605], [3238964895833815], [5703589965472255],
    [2295968956622245], [], [6318224979865705], [7065017748265423], [], [1654341490238449],
    [4503245102944927], [], [3027784781520661], [1326434571052693], [10579787409048745], [],
    [5676594209797123], [], [2629415630817463], [8088657810095509], [7848921073672405], [],
    [2506687271039851], [], [12021087653543905], [9745100285420431], [], [11935226343190819], [],
    [], [101919070887301], [11008815150112441], [], [12079697075318017], [14637468916792543],
    [9982479020646103], [8974113673966309], [], [2834005784041987], [6011360888316397],
    [3484831787034583], [201788498086075], [], [6418949117604655], [], [], [2320744031293549], [],
    [8997446831496553], [17054473950924139], [11992877178887569], [1116528292175791]]

private def free17015625_2x167 : List (List ℕ) :=
  [[1902271148164105], [], [1376749618446961], [1246141556544847], [1808993770812997],
    [539693261402983], [880270840208623], [], [2961935984205805], [2062256188829545], [], [],
    [2827728070928377], [1542510325448011], [4473996254624173], [], [2811386525359231],
    [2869129457483365], [1109583365671975], [], [160870565981017], [], [], [5918041483701271], [],
    [1802967189850783], [2313782738524735], [], [1564509727608211], [3098421036983641],
    [1397885162003809], [], [8634805356277213], [4861188417935023], [7956266049978013], [],
    [9470053344305887], [4191260955107599], [6154762363588777], [5874622807460011], [],
    [10289803976900593], [701847241868173], [6959894205345295], [6033205253408779],
    [1505461864773133], [], [394801951948273], [506134050855259], [], [11595040326990553],
    [1610668161001051], [], [3982115524899397], [7657428705691669], [10521468143263633], [],
    [11957341786802911], [], [2964407169897067], [7533118818362149], [11988493168934845], [],
    [1423419507147535], [], [5673615186799465], [1903678681896163], [], [8197373662504483], [], [],
    [15236262494131789], [18043803616402321], [], [7827422731058377], [8103195971941747],
    [2897178362047735], [18963954588465037], [], [10506199228563067], [4731939745781821],
    [6653493282191647], [6363927231264847], [], [18742933604118991], [], []]

private def free17015625_2x173 : List (List ℕ) :=
  [[2254886692615441], [], [730274269547353], [1403980263352339], [2668852289376397],
    [277849880951815], [590695288399159], [], [3115888413917317], [29083429119217], [], [],
    [4733047353104065], [1124459776466347], [4841930318758261], [], [4449636190576327],
    [5252467799198821], [5729716887155719], [], [2129262045058849], [], [], [5383941893068447], [],
    [3700806530410615], [5770836680725099], [], [4417544431577191], [3458917526207713],
    [7620443443238905], [], [9099645333716989], [8870887914030595], [921601232650381], [],
    [3173958230019319], [8220194879830231], [4731608689514737], [7027728476491351], [],
    [11043083931278185], [11124636624945421], [3020857954465723], [12029060166503719], [], [],
    [10078163988280105], [748004169776047], [], [10779411340879585], [5484552839205751], [],
    [3051136419128701], [4427024024824741], [7794123999610633], [], [14405428901379163], [],
    [15021830750484031], [4293410280180661], [16308964448603581], [], [13979308163032027], [],
    [8921897418906289], [17071253036578147], [], [9601344888239059], [], [], [3981294199309045],
    [3787694595038953], [], [16275932796833617], [5267598989294743], [9552275782935031],
    [16778142048714061], [], [771757204449079], [14510117964783061], [20307317201448955],
    [10991913520790263], [], [16352017234028611], []]

private def free17015625_2x179 : List (List ℕ) :=
  [[521610277486801], [], [2124859958533177], [824124991517515], [1883358508666477],
    [1305222147509827], [2559118494191383], [], [3512954850439285], [1379084422774129], [], [],
    [4483549393588129], [4122843894032659], [1903608179203285], [], [1154242760850295],
    [5770179920592349], [4341106972584955], [], [6324854436545857], [], [], [219452070069607], [],
    [236249958557059], [4803534081234463], [], [4558640994985759], [8820521993944513],
    [1197735802948921], [], [2353024496987077], [9729253937376319], [9353925412619605], [],
    [4540890437919607], [963831542644195], [6595332434486065], [9158407614465583], [],
    [3069042168994969], [7199677169028541], [8589764820166147], [10780849303757035],
    [11368403849253301], [], [7012744604692009], [11864981406936403], [], [10852370826513121],
    [12551181474922159], [], [2425653694612549], [4206436051554157], [13694559739852969], [],
    [9877307867646955], [], [6965106658807195], [10576487696702773], [12956775263385469], [],
    [13023397821514963], [], [15214629997287985], [12827006279141623], [], [16001205865813855], [],
    [], [7061572530917197], [19956006807846313], [], [10204418849425], [13856460245801263],
    [20863349508761527], [3058143640700101], [], [6738448186213195], [8195573580034333],
    [16278598684747495], [11229555124412719]]

private def free17015625_2x191 : List (List ℕ) :=
  [[510749199899641], [], [2802208035927649], [2411717638283899], [291821958857917],
    [1652014319827771], [3665947132308859], [], [2750392200033061], [1458427547036569], [], [],
    [2592542780523145], [427309171222891], [4479862992721117], [], [10958141724007],
    [1126685971982317], [1107420042096007], [], [5333298402002089], [], [], [8676702708307615], [],
    [7530904183837387], [2720168393742055], [], [5025960517194895], [5575553464403401],
    [7490563577095969], [], [9176316502444597], [9432452674388287], [1034040939480013], [],
    [5507645449672927], [9997545699611131], [2779192334571865], [4627162995932287], [],
    [12399767262193825], [4798239716033341], [7755398398944295], [12901150312941775],
    [11805305082550933], [], [6393626728447585], [3530013570086551], [], [11817791608228009],
    [5609138637899107], [], [14094143941751413], [11221091483913469], [12378064853313025], [],
    [2589986562884095], [], [6975519019955323], [4912245656240653], [1624594017463717], [],
    [10548494133544819], [], [15408093629240857], [14726219605689271], [], [4519857034246327], [],
    [], [20047671942127357], [23351166590315617], [], [14546699447248057], [4622833065091615],
    [18553193298798031], [15943489106928853], [], [18264413111749471], [10759098612729997]]

private def free17015625_2x197 : List (List ℕ) :=
  [[457048198108129], [], [2689472220247753], [2124266165445295], [3000006337567189],
    [2646121127977651], [4014525029258971], [], [4889924506097965], [3308802231483457], [], [],
    [5416075782583537], [1036698709147], [304303722426253], [], [5189276705909479],
    [1641238322069149], [5257191094304707], [], [7598629713782545], [], [], [7135989139369651], [],
    [3448173508242055], [7948112509475707], [], [9248214295056211], [6363956686657393],
    [2141028224831065], [], [9312522684648205], [3768123820342783], [2969713510509877], [],
    [13663550684064523], [4256077178224699], [9711561880137601], [12697743913064815], [],
    [6590151769793737], [5795756033715685], [436687081249087], [7187670961410931],
    [1485474666292429], [], [1347340953022297], [289636340741119], [], [12947835908944369],
    [2769362989527559], [], [], [6414084579329149], [6304659276049417], [], [2697513557207695], [],
    [18986192673955219], [4724313269577277], [6372102525533125], [], [21785213812329319], [],
    [21710950974681601], [20173093968015979], [], [13909345266775051], [], [], [4775423236320301],
    [25006171736499529], [], [17488024922176801], [9020623730302315], [15156039124451263],
    [16794398100853069], []]

private def free17015625_2x227 : List (List ℕ) :=
  [[3212370356429233], [], [4613573251134265], [201557160831679], [1645165871221645],
    [334391772841435], [4419397350187279], [], [3683353543702405], [6745717763253841], [], [],
    [989063455079809], [5787065258580415], [8857745363956813], [], [8845017755909143],
    [718913212112245], [4839811953955495], [], [5901127216417057], [], [], [1500567590822059], [],
    [256602775600975], [8048416820814595], [], [11936543474723395], [10836422362576033],
    [1177260147990505], [], [4122416741630149], [10718082275105467], [14679180933953773], [],
    [8725091658046255], [15450234181772755], [18061758621676753], [5899416241341943], [],
    [4737266425838953], [9498909655391605], [4482282256247203], [14202694417392571],
    [18677591808670309], [], [6336686722913401], [2522301295894027], [], [19101302667769633],
    [4888247994521191], [], [14488302342102829], [18471110218729309], [1043723015001385], [],
    [7826459073744235], [], [21960341933246503], [16036914907078309], [], [], [16289044184596303],
    [], [13135426258078801], [16553662038578947], [], [5307058344783175], [], []]

private def free17015625_2x233 : List (List ℕ) :=
  [[1673043283372009], [], [1417664154844321], [1741340843713423], [1698794527084429],
    [177828282247963], [1539824276832463], [], [645739924068613], [6103260811268233], [], [],
    [2619422976421561], [3426516299378563], [1538232218759629], [], [624626409351247],
    [4400625831944893], [4498506404713135], [], [11970227930360281], [], [], [789484644902767], [],
    [1412818182498859], [10412635301812615], [], [1269905416688599], [5401930041915193],
    [9953818150814257], [], [12887227043874661], [2698805661538747], [4336091206499797], [],
    [10078750625311075], [13335287821413919], [4817535179589001], [2510165912602207], [],
    [13602980472247057], [20749506130309429], [4104487790176915], [315223004937571],
    [21644648516742253], [], [10133137770131905], [9826295520667411], [], [14202517223010457],
    [15916449693454411], [], [23529312561904885], [23107129400339653], [20466172290309409], [],
    [23240023991724859], [], [3611822692410847], [12671795404447357], [3062286042153757], [],
    [7540734038453347], [], [31620343367717257], [28908839124651823], [], [13165218664086367]]

private def free17015625_2x239 : List (List ℕ) :=
  [[2883767720277337], [], [2841048009258049], [2268326163014167], [2584831984162693],
    [2016482350810867], [3899633962053091], [], [2508409391306341], [371494921802041], [], [],
    [3099134338298377], [8227998727943851], [5004026031442981], [], [1052681088908107],
    [5028787028772541], [5021195240503615], [], [11311576814878057], [], [], [7853488897761655],
    [], [14569240444922287], [6762496962023035], [], [11420963132640319], [9158978403108553],
    [7793493186065569], [], [9007698251132701], [17322929032262587], [3888224235687853], [],
    [8695724828759287], [6485987084242591], [9446474617435129], [10390112156413195], [],
    [19413417895485073], [18618617840231677], [202764643662739], [4129689618871255],
    [2087350210328797], [], [23144084895547009], [746895919172215], [], [9789370111721353],
    [11240471586504319], [], [3277720007391757], [25935193858274773], [8709260863178641], [],
    [10274058427380715], [], [8564364633921403], [16790424899395957], [29318175358068061], [],
    [27883770730720459], [], [1669934757842809], [33557057024118499], []]

private def free17015625_2x251 : List (List ℕ) :=
  [[3705468485088865], [], [4116675607285993], [3068435675170135], [871750152217237],
    [1672120904450467], [7255262969576695], [], [504339260407813], [5740602600895297], [], [],
    [8033461211456689], [350581883762743], [7118953633070605], [], [11584719356267275],
    [11740652384017381], [7142165549025211], [], [10612028573605393], [], [], [10756686848568655],
    [], [6772297673330971], [6157512045910507], [], [14116686614938627], [12909190206189457],
    [9478861346839657], [], [6993539899514869], [20629402414151971], [18913842221610229], [],
    [9024657282069223], [13362085655793835], [8986290298594561], [6116031763742659], [],
    [15252425841240985], [19716187768146109], [20334004983735139], [18611077090128199],
    [4932230267627629], [], [25403342898629257], [6249746325025855], [], [25748540337272689],
    [5507339368311247], [], [27552752501035717], [26584537670668525], [2694616058130265], [],
    [15067977896361427], [], [13706572498402699], [15229904311987069], [32964332825777965], [],
    [7997245275484579], []]

private def free17015625_2x257 : List (List ℕ) :=
  [[714669205799545], [], [891483874060177], [3713115108763579], [5334000121435165],
    [866195738631367], [5317649462485471], [], [4185523606616005], [3483871535347417], [], [],
    [1677007273645321], [3548806969603951], [10473412580314069], [], [4916601929110195],
    [6084846142420645], [9361593216361543], [], [6797912085959401], [], [], [13898987116658863],
    [], [14004062640174547], [8429829384468391], [], [15146473519378675], [15007121833739017],
    [4308499890432961], [], [18809387121976117], [5885317221477559], [6676214831026597], [],
    [7323503455737799], [18857042527944079], [3532166604241753], [12571386673221655], [],
    [13215973581020689], [6013673448923389], [11361174395353231], [15303652203697399],
    [12107850991081813], [], [19053562510895329], [5579145397665247], [], [4196151978322729],
    [10922195429284975], [], [17738599615644685], [10562208014334085], [8380352785427041], [],
    [2575125360978139], [], [27756376896879139], [27573979527795949], [23066675822448397], [],
    [13850481266292787]]

private def free17015625_2x263 : List (List ℕ) :=
  [[3518098038619849], [], [4228975650243937], [5050157152182739], [5457712867362325],
    [6444109205170183], [611971237568815], [], [1825497638028133], [7999257360821161], [], [],
    [10781053440191353], [9683633343365959], [9073581793349173], [], [8186380425772483],
    [4143751187686645], [8371319169869683], [], [448325089640185], [], [], [9165537865198999], [],
    [17479900044785443], [1254098204120791], [], [6035373237661267], [7805222302954201],
    [20564083519552081], [], [4773257692963309], [12143368001014687], [22433502086624173], [],
    [21138966208399447], [4225535254436539], [206539717675561], [21332751689408815], [],
    [5103225232246945], [8969556661039717], [16072191249449407], [276713786624323],
    [27564342160013509], [], [28367088549015217], [11123226538518931], [], [5852338348354585],
    [2627742517993207], [], [5901460987439509], [22137311431673677], [26197432211685985], [],
    [19225548564509659], [], [30838124457485971], [21051474114215845], [8359663591642333], [],
    [36427886234826787]]

private def free17015625_2x269 : List (List ℕ) :=
  [[128102567745361], [], [], [5712989484219859], [651257475011293], [6397969090919071],
    [4255738116373063], [], [1375190000186365], [4646956902617905], [], [], [4261778687583841],
    [11325634556072443], [10981306383307885], [], [12449046523308847], [656823833195029],
    [11484913255701031], [], [14812718618383009], [], [], [1892317262750779], [],
    [1240190658743623], [16858789481736679], [], [9731996427552703], [4671568141349185],
    [13109281453188121], [], [14749796384379445], [1276180394690407], [11771414921112181], [],
    [25016746773394651], [15607820992241815], [4313915194897585], [11457133094533495], [],
    [23243171905441417], [14038508267620453], [6830530971914827], [6082265513982139],
    [26445056898578245], [], [12899350909821769], [9154569473783983], [], [18858585414371041],
    [8487351125360743], [], [22704709140337933], [32131281443719837], [36256779843319369], [],
    [18635474762168587], [], [26392353571611163], [21747988838694901], [28196527759070893], []]

private def free17015625_2x281 : List (List ℕ) :=
  [[1138276246577545], [], [6303616673170225], [2617366947474535], [1519259165790085],
    [7064695333132831], [4366814526958327], [], [6890723831760109], [9474763583848873], [], [],
    [10921945469154553], [4884766305323215], [2818765195173925], [], [1948735342419979],
    [13331624212935517], [15901694344859587], [], [5515652119713817], [], [], [8443875506147047],
    [], [2862951998375047], [4644449122344355], [], [9643720350465823], [20010286408704793],
    [69751157485537], [], [24767532322979293], [9862221173598163], [21633330599986621], [],
    [23442332248392103], [17739633697494907], [25824152975286121], [12762326342114191], [],
    [1869384181463713], [28516669919052037], [22892048376208351], [11438154873302323],
    [19362111302316469], [], [], [30419512742841307], [], [7721736849421657], [17909811312962455],
    [], [15247647078780589], [22764052498069045], [16807965354164113], [], [23407714410007531], [],
    [1519563630435703], [799983269016013]]

private def free17015625_2x293 : List (List ℕ) :=
  [[2061485966649121], [], [2097242093040265], [4066861494365023], [6280816413005413],
    [7351444136072059], [2717377907353231], [], [6182135759111989], [700663498422337], [], [],
    [2845687315322545], [10980794433091591], [61432144365253], [], [15542164812534571],
    [854239614892957], [6461131617161023], [], [17135763780322513], [], [], [3325814955148939], [],
    [18400899166221115], [9812763279973411], [], [18522907447429783], [876690129046513],
    [1961139228932761], [], [23574485437073845], [7216015344682003], [9250084984571317], [],
    [1614224284931815], [26558689235827555], [24687019858089793], [5003641865546215], [],
    [14870332389823657], [8237123495188933], [16188494324819107], [17905296337846111],
    [2206004182643269], [], [29593821069927865], [14152032985639963], [], [34067458818372433],
    [38397779847022363], [], [21549514615462957], [28900443281217181], [18554927492657209], [],
    [15790580836672735], [], [11779365745958467]]

private def free17015625_2x311 : List (List ℕ) :=
  [[1171984386331177], [], [6235399931496769], [6208233494641663], [3667513320511477],
    [8331480707112403], [10011951521163499], [], [8362307990359021], [10679924588332105], [], [],
    [8377369864349497], [4998166034130127], [2108215735439557], [], [15917978399620483],
    [19292202142835653], [547728326164795], [], [1477827302143033], [], [], [12735056543027515],
    [], [7506344746846315], [7626593813294275], [], [6828306279633919], [6933449128412281],
    [13338109481521921], [], [24632993271623461], [8234384507414215], [7856597667126277], [],
    [4303005922664143], [13850950548416563], [21519534488275849], [25166427252300115], [],
    [25425496564221697], [8750781671456245], [19397272885508191], [329834086375303],
    [31606899663857221], [], [29626714379876545], [17159948377090915], [], [28831968558725881],
    [40109007572187343], [], [9353274670792957], [46139472566907973], [1574608348838929], []]

private def free17015625_2x317 : List (List ℕ) :=
  [[5798008595535985], [], [6421734713907337], [2940066264769747], [9432992578945213],
    [10106333442412939], [7120940078260231], [], [3523483322162989], [11303463750847825], [], [],
    [1002354938595649], [3487384286325211], [13945802397486541], [], [3000925199253991],
    [6867437424729565], [52930323075283], [], [18536929689300961], [], [], [10025177905573147], [],
    [6136093521496543], [17932336268356171], [], [15287768645341099], [22966458430077025],
    [2918183706195337], [], [27005141530265005], [931594528643707], [12180724325717125], [],
    [32425057270884727], [9476822805980611], [18168980001254161], [7984840876195987], [],
    [5303737207701145], [32918930109893797], [38672263722553567], [29878401482846563],
    [1439127358444813], [], [38073809485837129], [29719008097364203], [], [33201789097052833],
    [33641552066189707], [], [27458719436178997], [23812827547866949], [44617745494097593], []]

private def free17015625_2x347 : List (List ℕ) :=
  [[5708479881440545], [], [7468899218213977], [11340693986663155], [8963473004521549],
    [31178494087315], [1539102756550315], [], [6070010815209613], [3029826052911169], [], [],
    [16854932092600753], [11653301075531995], [5997874843230349], [], [274113824403871],
    [11305340618034781], [12345130189345099], [], [14817257481478321], [], [], [19065666244137559],
    [], [24723695329457347], [31506128950842295], [], [17801505106331887], [10601013075679921],
    [10336616501909353], [], [30099466244972149], [4358073011672131], [18771014738322181], [],
    [16999213095527119], [886542598633483], [7923587452639681], [41960556033482455], [],
    [23369895991583161], [38409462246982261], [42998211250397671], [19463571378901495],
    [3932963710039837], [], [51018397771222729], [3503127260607223], [], [18761521071066385],
    [43489973780293039], [], [26502927870250813]]

private def free17015625_2x353 : List (List ℕ) :=
  [[3646984339272889], [], [10431734273694193], [4946303484119167], [9063545974411645],
    [5745811770281647], [6814837611968587], [], [7641039672049741], [4496737753279129], [], [],
    [17503879124066185], [25138512678991], [4829551841926933], [], [13512676092199519],
    [23191664241911917], [17959368788174995], [], [1881289631655625], [], [], [28705932454748707],
    [], [28839437038373359], [16005149292603871], [], [30345242932381891], [10830603292201321],
    [31703594477568193], [], [27083112619237021], [10124689962712447], [17685805858525741], [],
    [42255501237461143], [14870029328081131], [13056473171073049], [30024303805194823], [],
    [21828912630200353], [10844115262697221], [7539453052067995], [48212402126281735],
    [3833918593781413], [], [49749205567043137], [44764191829457251], [], [12349258301698153],
    [25027972015975795], []]

private def free17015625_2x359 : List (List ℕ) :=
  [[6781036092688777], [], [5166353501448145], [3829066778547487], [12792211615868053],
    [2360416151336611], [6713866895631391], [], [3694269725179309], [9363043020460777], [], [],
    [21085651240718521], [6536634150226543], [16840477834376869], [], [6194926467347263],
    [5254258525147861], [12922834178601091], [], [27403042026047353], [], [], [29304525201958687],
    [], [11859966606385411], [760627330157083], [], [30082247600830423], [2036484353196793],
    [12524561759572897], [], [9152188582067365], [15503502069328747], [34084616987382685], [],
    [1330242711615175], [6012320141934187], [15744080602494505], [5054703191756203], [],
    [342923523904993], [22058698363031845], [23502425993423119], [20769802849843603],
    [1234928726408869], [], [2278996469545345], [19519597846974115], [], [5369420214937945],
    [54345189600301603], []]

private def free17015625_2x383 : List (List ℕ) :=
  [[7816761301006969], [], [8743581391757617], [3955504843800175], [9949256759425093],
    [7721105807418091], [7867282111411351], [], [10480541035936765], [15471231620863897], [], [],
    [10091901782479561], [19844504395723531], [14936844263498221], [], [21772030414197079],
    [12363491342829205], [19072332183396775], [], [8722621978335721], [], [], [3396801942713419],
    [], [8412841787707927], [23006860704521971], [], [5338153928232991], [16892570928547849],
    [33067251431757745], [], [6073668415467277], [45959301859345747], [42672254539515877], [],
    [13505464764612871], [45509479212290419], [51917164981047193], [10279778783957899], [],
    [28315980226849633], [27157996978580605], [28065467017473943], [33003008632650367],
    [17290140562887733], [], [7293533640454513], [44539992726278359]]

private def free17015625_2x389 : List (List ℕ) :=
  [[8324056686554209], [], [9673476743897545], [6847421766028783], [11140572302741773],
    [9800345421071227], [6580264685605063], [], [4424573323495933], [2014634309524033], [], [],
    [19651943265851089], [5148092242730659], [9314145533359501], [], [23794186310475403],
    [3484680716241301], [22459754732941483], [], [28851939335175889], [], [], [18318773881949419],
    [], [1475427959801347], [23602298808234511], [], [13349375997133711], [13258440745033777],
    [10525156185293209], [], [27313006851798301], [28577908528293547], [15023014305430837], [],
    [17206916751907759], [45426693590009131], [49583633217319681], [41529932822315719], [],
    [28050185848991977], [19660609411332037], [36989291245263667], [60417051292085179],
    [19300602111052693], [], [37114935194296345]]

private def free17015625_2x401 : List (List ℕ) :=
  [[8702290406196313], [], [497745127154449], [14837139993704575], [15667604118626605],
    [12905514204033931], [4780023461187799], [], [20300818013353237], [7866599745416185], [], [],
    [23834535425072521], [8158342049699995], [22409779348875325], [], [18808675476450211],
    [1528420031632765], [30548167730937895], [], [332950708368937], [], [], [20104466859744451],
    [], [30247035661528759], [29573976835039543], [], [29828350071776107], [25602353337229609],
    [6404525894288689], [], [34939128542944453], [40255689552309691], [38014190669698309], [],
    [39809762020158775], [23101119080905303], [45026379511598137], [42822871281728467], [],
    [58135662619047457], [36543388278744085], [8445945777599947], [23772807641052487],
    [59652639847669213], []]

private def free17015625_2x419 : List (List ℕ) :=
  [[1525878485753137], [], [13626580579414057], [12532138891937599], [13035522529057741],
    [7070361409366243], [4621067245923187], [], [12120249444205621], [8881596496589329], [], [],
    [10080981438741025], [29259915739797655], [11584252297570117], [], [17728691408690599],
    [9727264084578445], [13312910374048507], [], [16836276913846849], [], [], [23112735303504715],
    [], [38503644896714275], [41885292083076367], [], [29218117577272903], [2983952185267009],
    [24334364645067193], [], [27968110553845141], [10937647984358311], [44068788164691757], [],
    [17965151692590211], [2819569099485259], [35265500061491281], [28549301683285519], [],
    [58696225399985353], [15624390703291645], [39326645745171103], [39412833653128087],
    [6260178615399325]]

private def free17015625_2x431 : List (List ℕ) :=
  [[6480970366077913], [], [16651584275575345], [9710507511141607], [5460635465120461],
    [16391535371850703], [7347999986452963], [], [11590417351527517], [2326750927642681], [], [],
    [4888119589867273], [13100081787027583], [491328400562029], [], [16675808714512819],
    [91833022203037], [709476999447943], [], [28373805382092361], [], [], [], [],
    [47329337295617047], [20753488044261463], [], [47885339721615091], [50728526606363689],
    [7009161013590097], [], [19649081561007973], [44816663761892599], [29026208917303261], [],
    [41069168539461967], [38558374764568135], [63884469333222073], [40239158923054579], [],
    [2841168635586049], [53811451914100021], [1440399651764131], [46356957773018143]]

private def free17015625_2x443 : List (List ℕ) :=
  [[13933265739247585], [], [2800109184442681], [17232035687016739], [9635455277146837],
    [16556212121022739], [20573051233639435], [], [7867341496211389], [19292621038951873], [], [],
    [30226041276320017], [236734076592859], [9456739577068813], [], [25241948072016979],
    [9346694836615141], [28355074549656487], [], [6468700589923153], [], [], [13405164679023931],
    [], [43747230245763271], [6653997159054571], [], [10445414792015803], [359574107937649],
    [3012896437527241], [], [20142650247296509], [14397968790176095], [44429572969917061], [],
    [61524922036463047], [16655545537243519], [50155623481490305], [59112760160856079], [],
    [49851676050177529], [55780970585541037], [28129461751451383]]

private def free17015625_2x449 : List (List ℕ) :=
  [[15300484002057721], [], [2561881867104913], [18997906918795795], [4265991148791469],
    [21481032261856099], [16491505492051075], [], [7763449788497989], [9894519193680025], [], [],
    [115020797482921], [18465679151353087], [26600089532464837], [], [6734759725575547],
    [8469368090681245], [15280063647608107], [], [39359103933493033], [], [], [2195767090258267],
    [], [31688076726983311], [17620130543457199], [], [52917546958163467], [17807921232460777],
    [92250443214625], [], [47170007168253061], [62318917387620571], [48242849548769125], [],
    [65903107943946739], [16722886118774551], [30899677907180377], [41250722526506839], [],
    [26376670131397969], [17245695103920901], [57684946321317151]]

private def free17015625_2x461 : List (List ℕ) :=
  [[11762074005692113], [], [2546799722962393], [17602107806582107], [8684597066386429],
    [4613750956347283], [4710571333936135], [], [22553433604522861], [11287167438759025], [], [],
    [25316211876996097], [8112790185751723], [10476930374312245], [], [37122678964700995],
    [5399998695715189], [29096140949972899], [], [27086689565135617], [], [], [13365574380019387],
    [], [42190722391618435], [45071511778075267], [], [27922803793824883], [54191766759735841],
    [47486852356059721], [], [53717531757746221], [69392812885929847], [40658263570449229], [],
    [34035863174580187], [22988059118776831], [26730379489975729], [39532206152824003], [],
    [72065027196740233], [72900201070170637]]

private def free17015625_2x467 : List (List ℕ) :=
  [[11873447979330577], [], [927944362677625], [19777278485490751], [12625280608037053],
    [14042845442766487], [14462406908929783], [], [15356741748468949], [14292076697497393], [], [],
    [16843197384213601], [1333632249100087], [17435889585164989], [], [38419421748179047],
    [13449700760439949], [38259872080627375], [], [44239905967002145], [], [], [52058792203897747],
    [], [52773593009633359], [38274096127029907], [], [48381490280476771], [52650113163879745],
    [43811839052864329], [], [8139253028570869], [64597953630436987], [24122262010428781], [],
    [46221781173726775], [46242054721949083], [73051960108961521], [21307066419512551], [],
    [6085079241949417], [31903215588467605]]

private def free17015625_2x479 : List (List ℕ) :=
  [[5330939779718713], [], [16930256391591457], [17022077941384231], [1869443155142461],
    [16420459715075935], [23395282459847863], [], [551317908137317], [1351412955530905], [], [],
    [36947356108730281], [20768841499395883], [4920778547895877], [], [12814855225637791],
    [4224080275113541], [22750114085424907], [], [31986376669077385], [], [], [28506138453258715],
    [], [4426504081312711], [33307244548070347], [], [26517675426472471], [60668121085729513],
    [1599120650042641], [], [40310766213774949], [61158995227150579], [26890485953250037], [],
    [78812327895362875], [10502484685752991], [1306929795373465], [8276468481654679], [],
    [66070362707251489]]

private def free17015625_2x491 : List (List ℕ) :=
  [[4616692836416449], [], [10339924498853113], [6295313393843863], [1521495398516533],
    [13534267443750223], [14777410866421171], [], [23489280064785253], [8191985969519137], [], [],
    [38965316690357233], [13649608561347307], [18113016142709653], [], [10349522828220367],
    [41784225076279909], [8220765608521051], [], [45250691056822801], [], [], [43179051999225283],
    [], [25786036129719871], [34352427882093883], [], [4313571332202775], [60402680925432529],
    [51755030832576697], [], [52552218947920189], [65427868305913147], [17153801813058013], [],
    [25326728181021103], [8919520340455027], [72656089612073185], [32649669752783947], []]

private def free17015625_2x503 : List (List ℕ) :=
  [[8134254315843241], [], [23242953927560209], [21708857816540983], [24855758505180805],
    [21534257062097887], [19259583750321715], [], [6990514163684245], [31631842866831433], [], [],
    [28258149291777049], [22149772588789387], [29579915681059069], [], [9604151221577767],
    [42368534238201541], [37744872214448467], [], [22451842205825785], [], [], [14887149157335631],
    [], [59604129448388215], [25821958625440987], [], [45798609727116511], [4755327521960377],
    [29644687718146273], [], [55440468497615629], [30812972857614751], [77066159240511061], [],
    [53088693120197347], [65207587177654063], [29436182796802825], [16971690610202359]]

private def free17015625_2x509 : List (List ℕ) :=
  [[1587716210304241], [], [11785084177750057], [20659430084509399], [25534898261098189],
    [10424560430857507], [1515686244722383], [], [22516889050495381], [33464306147612113], [], [],
    [26344593222438913], [33346770140666863], [8308768481317165], [], [18690843865141891],
    [18571590237886957], [8788475367172903], [], [54289440147553633], [], [], [43168652457023095],
    [], [58198895304242311], [29953242280386331], [], [20313195263297515], [15218083421932513],
    [35748810555144217], [], [68175840961576357], [68538332006150011], [69974264816350597], [],
    [6022820418164467], [29052903413517967], [53428916870919697]]

private def free17015625_2x521 : List (List ℕ) :=
  [[16779044943640489], [], [24578225460596113], [2889765059254831], [15190847327834797],
    [27776344606188655], [3498496782754699], [], [29156227115870917], [20728728154413385], [], [],
    [1607043919814617], [6937382521449511], [], [], [28529873086437727], [48244088951983501],
    [54034865310612871], [], [57242873380312825], [], [], [7796051807660995], [],
    [8053702300928563], [34797198956800099], [], [60078611587587127], [72137901676329145],
    [62614003135762993], [], [73962767462365597], [47171539458487867], [57869881837335637], [],
    [28331638952227123]]

private def free17015625_2x557 : List (List ℕ) :=
  [[2305084910655505], [], [24889621385428441], [3315833369999047], [22389654590459509],
    [32613130028179219], [26264634069007171], [], [1630960168213333], [31974056107531441], [], [],
    [19428691946715265], [45117297616613479], [49873804917777325], [], [15918683873613847],
    [39645992744976733], [12618851777307775], [], [41732510525041345], [], [], [23407095454663351],
    [], [69912646990620559], [17432125178712007], [], [27185583850951039], [6462342941813569],
    [48043456289327497], [], [12974417968048429], [20399940665824387], [75902324077721077], []]

private def free17015625_2x563 : List (List ℕ) :=
  [[1938730915547089], [], [6947962505526313], [4287630337424275], [8027904270410629],
    [9300412755127159], [30705340063525447], [], [18027429470005045], [28717598790600049], [], [],
    [13842393996869953], [20376661953793843], [19366298556306781], [], [42317806013871931],
    [15093112437597421], [18635346632704675], [], [16936365999196513], [], [], [75794126287339051],
    [], [17032451486825179], [58972797433741759], [], [39841107611608243], [14225111024177857],
    [86172106152312745], [], [91866954524576893], [89145743157866419], [36328194445033189]]

private def free17015625_2x569 : List (List ℕ) :=
  [[17770713631098697], [], [11844171239243377], [5050317323207311], [19351372164816781],
    [11294811757570303], [17985901213337623], [], [19990782149296885], [2595529040632105], [], [],
    [24250691728856665], [37166686843855351], [25889043325491277], [], [23029756268748007],
    [39218843122190149], [53429711898004963], [], [52707418171039129], [], [], [29290303256755123],
    [], [27372363003924151], [12905764378839595], [], [54263802414221419], [41533624928153977],
    [26043855215554945], [], [13886663603549221], [28709921986987015], [65857862135601301]]

private def free17015625_2x587 : List (List ℕ) :=
  [[12945919681111681], [], [17235133888437769], [6027591655336759], [20033607802132693],
    [31329518693234995], [30981713703916111], [], [39236471954060533], [14417604049526113], [], [],
    [17797212830147185], [12899087089928959], [16671886603667845], [], [19609140904788163],
    [44815512934538149], [51579181723418179], [], [39218941567243057], [], [], [41455412272074907],
    [], [1925890967841979], [72091589690254339], [], [19033913905545559], [16101069433828657],
    [54955339082731657], [], [105185025204569605], [1806622028197615], []]

private def free17015625_2x593 : List (List ℕ) :=
  [[6866773916611801], [], [26284428970070641], [26169093364090699], [], [11489798082866107],
    [39450443408535655], [], [22170980313688573], [21853560521832505], [], [], [55767082260769609],
    [14453553742540639], [47588932540325485], [], [50129535501444499], [69415904114121157],
    [15851079732426319], [], [62975424989399497], [], [], [81477304655892007], [],
    [62403319289946967], [20088180420946663], [], [96669885484801627], [27535894284326473],
    [32137002855305473], [], [54510962747388709], [61193566469400475], [70232776085555989]]

private def free17015625_2x599 : List (List ℕ) :=
  [[3018715437039721], [], [28163804061160801], [3897360943318327], [19185461527435549],
    [4575473671627699], [16637920930571575], [], [27145848618245965], [24039290692605385], [], [],
    [13616170926581689], [41787239714221951], [7632123112329277], [], [61250302894454587],
    [61170625698997573], [6603646111921543], [], [11521163299642201], [], [], [75031764719668999],
    [], [8716026396134791], [69212314351217311], [], [58506513736503367], [99626528369772697],
    [35869959326088529], [], [49898571788506165], [20623605406659223], [15711087455668765]]

private def free17015625_2x617 : List (List ℕ) :=
  [[6558276407112169], [], [2335517346558385], [26838041730002311], [3056551381666789],
    [6133171879154707], [39052991334858259], [], [10832546736725845], [50464166387364361], [], [],
    [42086913515701657], [24855639809491963], [58483959498867109], [], [44134697404048735],
    [74743317166553965], [71352046930374103], [], [52014608481531385], [], [], [53978243352884467],
    [], [23047348596402583], [9915249843465451], [], [8482651142732983], [55126215513805945],
    [89767669748886097], [], [7442317931701381]]

private def free17015625_2x641 : List (List ℕ) :=
  [[13909746425061241], [], [35049901673283313], [11398412943179467], [3035689631656741],
    [7695171829353583], [6270583743637351], [], [46626114052596805], [41375622234812377], [], [],
    [51459176106685225], [1654500802317151], [11991022584167797], [], [76874336175247699],
    [12138408055234597], [71080434104663311], [], [83146655897326345], [], [], [25806903645656179],
    [], [12721070926922035], [66672957582970579], [], [74905751263195975], [19107015938183977],
    [61015132001804545], []]

private def free17015625_2x647 : List (List ℕ) :=
  [[1879667538114505], [], [12544214235849889], [14163666161059], [38699711421141613],
    [24539141346248803], [25947384443130547], [], [], [48683796193847977], [], [],
    [60026966946036409], [40337584640081251], [670628859797269], [], [75621312665011411],
    [81405497606476669], [16541885747472931], [], [56624204404709881], [], [], [94680007738441591],
    [], [84098550287776471], [103333575292749103], [], [103991864998785991], [29973871101154105],
    [61891063500079777], []]

private def free17015625_2x653 : List (List ℕ) :=
  [[5326116075828817], [], [23059863604790137], [21150165120511855], [19107137289552037],
    [15810083240003287], [12543240104641903], [], [48671733096611005], [53656331009887729], [], [],
    [35125492161579073], [32548475191934575], [25123800527198941], [], [3834710851048219],
    [69909632476096285], [86458639932217255], [], [14156178452861761], [], [], [98556800025673663],
    [], [28084624683067711], [111237620003900107], [], [91703000086461055], [114930434921018881],
    [62061015359736889], []]

private def free17015625_2x659 : List (List ℕ) :=
  [[23820360123974545], [], [29684948695769209], [22397431099487623], [14906813331346957],
    [25684995845109799], [11458216820507803], [], [564752317290901], [53096615072880241], [], [],
    [3686371490523457], [62746615304517595], [55067533229152861], [], [76281170888919487],
    [24845555849546893], [34722502342186363], [], [93477317808605665], [], [], [82599065146212427],
    [], [47255347224431491], [64135788469180255], [], [99035625540581995], [59148735822029761],
    [64441955982113209], []]

private def free17015625_2x677 : List (List ℕ) :=
  [[751722470314273], [], [16995583152374665], [16406491788135583], [33148781159479669],
    [33684290841958831], [26035860922539271], [], [2356565435762821], [60322756106531713], [], [],
    [10927688191897969], [6102017207064715], [22322509673362837], [], [42193132929755383],
    [23465189981116525], [81527428300296247], [], [93628587657342865], [], [], [79727958368874811],
    [], [21897666428371051], [79563448329134095], [], [53682536877671119], [100845487648302001],
    [23781371874528169], []]

private def free17015625_2x683 : List (List ℕ) :=
  [[18826281606179137], [], [37272683974193449], [690454438968583], [10689290723609725],
    [46746088811657635], [31397963465901583], [], [19508666191636285], [2286692314789345], [], [],
    [71341758811134193], [14304757401870199], [24571515379833109], [], [64232825168122783],
    [71988717092341381], [43269117881303467], [], [45957768089077105], [], [],
    [100493083700838679], [], [95467099992718075], [27868060782311611], [], [117161265070228543],
    [20845435815532369], [108374241753933097], []]

private def free17015625_2x701 : List (List ℕ) :=
  [[21570552929035633], [], [36303366977769769], [20359988878535947], [46579211485537765],
    [17045552284149307], [961444207168651], [], [44511506692144021], [19581536029878097], [], [],
    [7883508401114305], [65001580455848011], [48238238914731037], [], [82481479650506707],
    [46972367067469381], [69941539460594863], [], [30872579954543233], [], [], [96709259885379331],
    [], [123019570775980807], [104409617411813611], [], [78226126731724831], [87432928682715649],
    [107284803049554889]]

private def free17015625_2x719 : List (List ℕ) :=
  [[16887716771119897], [], [11002703140391857], [15516711386945623], [23119220753285053],
    [9272929888134175], [50897913393154771], [], [2320285115583109], [45515353769107513], [], [],
    [18317992085024809], [1326673352877739], [37737903831896269], [], [97281892948707763],
    [13297726183466653], [73806128604613135], [], [34556897619288745], [], [], [49578115707326551],
    [], [128386411966434247], [50269932017684635], [], [72894358868320267], [126237292691150665]]

private def free17015625_2x743 : List (List ℕ) :=
  [[13220675315232649], [], [48717092261047969], [25483230691821319], [39820334761281661],
    [41767425827706175], [27979379808004579], [], [42195636030197893], [73538251857568297], [], [],
    [31925986660922425], [48978782732135539], [61746529629483157], [], [43714731219804919],
    [75275700788412109], [13541100745889911], [], [120888183337882489], [], [],
    [11692639067269903], [], [7123230564006331], [72236268246767011], [], [70097003661623959],
    [65179700988440953]]

private def free17015625_2x761 : List (List ℕ) :=
  [[32674204129999561], [], [16743204342102097], [5915142929342767], [9948771350940805],
    [16328328872776099], [43452916062573919], [], [67997750715832549], [16837884554134249], [], [],
    [15166591725520825], [7399127642852287], [2192973239663725], [], [85825316356162399],
    [51362482965393997], [87551324090816323], [], [95640426074249785], [], [],
    [122256431454971599], [], [74536771130785351], [141509614826419207], [], [50968750733577451],
    [116871068368944697]]

private def free17015625_2x773 : List (List ℕ) :=
  [[44951805414152545], [], [5052334931727865], [40360394397621223], [24983698621095805],
    [43106028709300411], [30152520280420543], [], [75495709454574709], [76221272579774785], [], [],
    [91685977005457489], [90957762407697631], [79820518971521197], [], [80282377097139571],
    [83833910391929029], [118857717540503731], [], [110955246917826481], [], [],
    [112352379566726695], [], [47567760504580483], [25415037223996099], [], [166340028360166279]]

private def free17015625_2x797 : List (List ℕ) :=
  [[36461538630664369], [], [41296351840844761], [], [23304708495326005], [50773989346645399],
    [39773027328137995], [], [50608885012976029], [461163041556625], [], [], [64608111068282881],
    [51828590580494815], [28088794565064013], [], [73146359060401663], [60978915315085501],
    [67923356887544863], [], [114045974349270625], [], [], [78306012917338291], [],
    [99572019461818867], [149019522963371251], []]

private def free17015625_2x809 : List (List ℕ) :=
  [[46372470523701097], [], [10386671604873793], [54260996687791399], [56774632866765565],
    [46009864592834143], [61632594240564835], [], [20594485890601237], [18464576658024841], [], [],
    [39886661249258233], [107759991999080671], [16554065469343957], [], [102034140820569619],
    [93253211991988765], [116073306619887007], [], [129389890627740409], [], [],
    [39425676614600287], [], [151056359348724367], [121848894366276379], []]

private def free17015625_2x821 : List (List ℕ) :=
  [[34852630439205505], [], [30617122379735065], [29410461920028463], [40473142026306589],
    [47285925319825399], [58492843269081955], [], [84713983943072389], [14609875987972129], [], [],
    [1511052506039953], [107881500258243319], [34698734813549941], [], [35692646406877903],
    [117132365939994949], [112271606562979447], [], [58451479450530097], [], [],
    [151673041525129399], [], [], [152212309532591851], []]

private def free17015625_2x827 : List (List ℕ) :=
  [[13590074209808353], [], [52468221604182793], [3225473507496223], [10312804257089053],
    [16871260124963911], [27709491458572003], [], [61290943071327037], [7082637329397121], [], [],
    [67042446747998737], [63793132232090299], [70976922898541293], [], [1601931748438771],
    [66886079408118277], [9478879017281119], [], [117970547823733777], [], [],
    [108231833696701135], [], [55381341896565991], [50184126106259287], []]

private def free17015625_2x839 : List (List ℕ) :=
  [[7882878753248329], [], [8763382878015937], [21585613474508983], [9400751504930701],
    [60856595668407835], [10634100464052187], [], [22545979626614029], [93501139193615785], [], [],
    [110856730031494777], [26165450242043311], [52315868137337557], [], [62394939167858599],
    [114166407232215085], [116534564540480707], [], [30648733062226969], [], [],
    [161097401563703767], [], [79391548230378655], [170581140226362259]]

private def free17015625_2x857 : List (List ℕ) :=
  [[27795272072773897], [], [43031519366276929], [11910959320458319], [43658531893486765],
    [20673230390412895], [71234255576057299], [], [44394264938648869], [90997665485689705], [], [],
    [96914226156696505], [11443163943200575], [19555234522216045], [], [132903102646206715],
    [111370585764931069], [73414075951348999], [], [55721543413128889], [], [],
    [88032550199520259], [], [120135483709766167]]

private def free17015625_2x863 : List (List ℕ) :=
  [[55413625973019961], [], [25115332969621537], [60073138955516527], [22587899098362421],
    [63916618059934735], [14460002863404139], [], [24082449283521541], [96465614926496281], [], [],
    [92625095644370473], [120109708626286651], [63534546185791717], [], [48632359851253915],
    [63643067673800389], [94402709992494739], [], [81101401964259433], [], [],
    [140329050312146467], [], [68519905639644427]]

private def free17015625_2x881 : List (List ℕ) :=
  [[46122603189454489], [], [56533602202029025], [48699216476976727], [51942763562169829],
    [63060508162589107], [70739649535640599], [], [87233120605318861], [17795011576117561], [], [],
    [113387794566617929], [98126221843934287], [85648074705066493], [], [137376950689290103],
    [104381002671507421], [26107535997843067], [], [157940044674595369], [], [],
    [38927414920323343], [], [168103197179262259]]

private def free17015625_2x887 : List (List ℕ) :=
  [[21971615337831337], [], [23222772668632753], [39747956260602199], [54821581595592901],
    [51104930944252147], [26494294716312079], [], [77838475304902693], [76406556338637193], [], [],
    [18748495780007065], [30441332942141995], [31122285492069157], [], [7305835695834727],
    [23583126625246333], [135343744615689403], [], [101113900496677657], [], [],
    [59741907254934487], [], [194864042666549287]]

private def free17015625_2x911 : List (List ℕ) :=
  [[33050541997073305], [], [52921219077361057], [51361952111996803], [29927492691647221],
    [76498714843296391], [86123518243845379], [], [69025597609211773], [108031549837232569], [],
    [], [110036696499724681], [92688692779828939], [85748344225733725], [], [151729994155291231],
    [163862570758176373], [169313127663500791], [], [179427395817363145], [], [],
    [12206197082294587], []]

private def free17015625_2x929 : List (List ℕ) :=
  [[45937491868897849], [], [74611326508573441], [], [38240384119543261], [92141175481944859],
    [100594215315862351], [], [71852570684914813], [19002586954295641], [], [],
    [108095875247660617], [83125197081543595], [61076455932290317], [], [130459536267202795],
    [64518648637524205], [7350868194095527], [], [111942126450460489], [], [], [29365438829540599]]

private def free17015625_2x941 : List (List ℕ) :=
  [[11182300869653521], [], [43003683312855193], [22272059019442423], [34614979020746701],
    [57416362016098219], [45566118273039691], [], [110140609899849493], [113917114041684913], [],
    [], [111808825832522977], [68632179200098435], [87145294699737661], [], [108941786253849259],
    [134229181061767501], [94148455723617091], [], [91535091020781697], [], [],
    [39534753533112583]]

private def free17015625_2x947 : List (List ℕ) :=
  [[53879109741748945], [], [9003267726774313], [29152338234804331], [68936142400663501],
    [33481319660661079], [57559058781979579], [], [38119327770784165], [113610732424920049], [],
    [], [62654966873140609], [], [139126068894219541], [], [99646709674601623],
    [157495619986312333], [106942333135848703], [], [77645407688877505], [], [],
    [161646019568000515]]

private def free17015625_2x953 : List (List ℕ) :=
  [[39773933353125193], [], [65570611325226577], [4127013091051939], [52077560680344037], [],
    [94967646242589739], [], [117074784320961661], [48503659464508201], [], [],
    [33680743923191737], [98305071794439415], [8842983164692093], [], [106162111444179463],
    [120043173320569141], [13437692669426275], [], [105051429596655385], [], [],
    [164931897387749395]]

private def free17015625_2x971 : List (List ℕ) :=
  [[55799507478599041], [], [84437176513058809], [17059215638579059], [87512622901243573],
    [69624317186239351], [3098931525871579], [], [99665972485120261], [32272134957663073], [], [],
    [133453062490235665], [47963324620602439], [102186985682412541], [], [72531638185608079],
    [164170110235721245], [98430604236787735], [], [110474628350084881], [], []]

private def free17015625_2x977 : List (List ℕ) :=
  [[47778421029946585], [], [19598829693880897], [16393457040386323], [23400977883473725],
    [86084789525931715], [36850445866940179], [], [9489414931520845], [9124624636380793], [], [],
    [94401127262045545], [37673169188200075], [8109502617699877], [], [25375969987310359],
    [15222609253748557], [99782704689103435], [], [143948631175935049], [], []]

private def free17015625_2x983 : List (List ℕ) :=
  [[8894145518339689], [], [34144662894804481], [7756363774593079], [31486662956893357],
    [43798036124771335], [91754380072968667], [], [74647957007218741], [69692414420451145], [], [],
    [43879739342228857], [121502436764540935], [60193652463846925], [], [153857493457662523],
    [174063967627030645], [79771456566535075], [], [111606814160987161], [], []]

private def free17015625_2x1013 : List (List ℕ) :=
  [[71513616044424193], [], [74867384397051721], [37558661315029807], [8420539859469421],
    [34158396799130587], [96916944828695431], [], [8564489523998509], [5695748170274593], [], [],
    [49844063146431409], [171523486456583743], [56873205406074541], [], [133882402200412987],
    [128310780087915157], [148888885801934911], [], [12389179307586481], [], []]

private def free17015625_2x1019 : List (List ℕ) :=
  [[79808289740917345], [], [4464214424396473], [64574394408970819], [84414418451433829],
    [106519640964440383], [67489224676539811], [], [40622570392514893], [37473348512591041], [],
    [], [91971914952131281], [133980914681578795], [177575137628124805], [], [24986601260644279],
    [23757605200858693], [104101389731077171], [], [141730708860394033], [], []]

private def free17015625_2x1031 : List (List ℕ) :=
  [[69606710950213321], [], [24518791941568273], [21406739208854035], [30569851600472581],
    [78447251940020863], [86926758219180823], [], [105013051463314669], [123723689253579433], [],
    [], [102955050323011609], [48878253579131479], [127804813943750581], [], [152028893988778375],
    [87481271338655941], [218070115806297667], [], [27499029676008409], [], []]

private def free17015625_2x1049 : List (List ℕ) :=
  [[50458076112579721], [], [9237640573101601], [48586134676185103], [20731974147401173],
    [119688584260482799], [], [], [75211815101264581], [108284826799170793], [], [],
    [109857570350729209], [21945042154028899], [41229142537593973], [], [176621137373221759],
    [138868618937520205], [17950499200115095], [], [47787771823034905], []]

private def free17015625_2x1061 : List (List ℕ) :=
  [[54119243099157025], [], [64821937038018361], [55137862486040707], [64453350422603173],
    [53056283546315911], [126871704848281447], [], [63372281322923173], [102272845386167233], [],
    [], [79750423981488145], [48930458114922487], [174240445389432445], [], [12448988916376723],
    [29968624883570173], [195316940886266359], [], [89196924991954705], []]

private def free17015625_2x1091 : List (List ℕ) :=
  [[31640019989133169], [], [92409779419149433], [14468711505454483], [33804110423379421],
    [89600154447520999], [29750279655132151], [], [116624863349266165], [25397281421840785], [],
    [], [154808613109797697], [1758975101978251], [194273781591457285], [], [111102793274110135],
    [160264042835574397], [77455579530464287], []]

private def free17015625_2x1097 : List (List ℕ) :=
  [[91365807098385193], [], [7488437095889665], [32748300333008191], [26574987364308661],
    [131603023650087175], [111637735171579567], [], [122669914081530637], [55290369395057353], [],
    [], [178981265143538041], [80966043338869051], [33509346459054229], [], [201204809506238911],
    [25588660286712661], [125361872670555811], []]

private def free17015625_2data : List (ℕ × List (List ℕ)) :=
  [(1507,free17015625_2x131), (1462,free17015625_2x137), (1383,free17015625_2x149),
    (1282,free17015625_2x167), (1252,free17015625_2x173), (1224,free17015625_2x179),
    (1172,free17015625_2x191), (1148,free17015625_2x197), (1044,free17015625_2x227),
    (1026,free17015625_2x233), (1009,free17015625_2x239), (977,free17015625_2x251),
    (961,free17015625_2x257), (947,free17015625_2x263), (933,free17015625_2x269),
    (906,free17015625_2x281), (881,free17015625_2x293), (846,free17015625_2x311),
    (836,free17015625_2x317), (787,free17015625_2x347), (778,free17015625_2x353),
    (769,free17015625_2x359), (737,free17015625_2x383), (729,free17015625_2x389),
    (714,free17015625_2x401), (694,free17015625_2x419), (681,free17015625_2x431),
    (669,free17015625_2x443), (663,free17015625_2x449), (651,free17015625_2x461),
    (645,free17015625_2x467), (635,free17015625_2x479), (624,free17015625_2x491),
    (614,free17015625_2x503), (609,free17015625_2x509), (600,free17015625_2x521),
    (574,free17015625_2x557), (570,free17015625_2x563), (566,free17015625_2x569),
    (554,free17015625_2x587), (550,free17015625_2x593), (547,free17015625_2x599),
    (536,free17015625_2x617), (522,free17015625_2x641), (519,free17015625_2x647),
    (516,free17015625_2x653), (513,free17015625_2x659), (504,free17015625_2x677),
    (501,free17015625_2x683), (492,free17015625_2x701), (484,free17015625_2x719),
    (473,free17015625_2x743), (466,free17015625_2x761), (461,free17015625_2x773),
    (452,free17015625_2x797), (447,free17015625_2x809), (443,free17015625_2x821),
    (441,free17015625_2x827), (437,free17015625_2x839), (430,free17015625_2x857),
    (428,free17015625_2x863), (423,free17015625_2x881), (421,free17015625_2x887),
    (413,free17015625_2x911), (408,free17015625_2x929), (404,free17015625_2x941),
    (403,free17015625_2x947), (401,free17015625_2x953), (396,free17015625_2x971),
    (394,free17015625_2x977), (393,free17015625_2x983), (385,free17015625_2x1013),
    (383,free17015625_2x1019), (380,free17015625_2x1031), (376,free17015625_2x1049),
    (373,free17015625_2x1061), (366,free17015625_2x1091), (365,free17015625_2x1097)]

private lemma free17015625_2 : Outer 17015625 33769099 2 1100 :=
  ⟨free17015625_2data, by decide +kernel⟩

private lemma fixed311699025 : Base 311699025 619443643 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert311699025_1,
    .inr ⟨7600,by decide,cert311699025_2⟩, .inl (by decide)⟩

private lemma fixed3568642137225 : Base 3568642137225 7092016057399 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert3568642137225_1,
    .inl (by decide), .inl (by decide)⟩

private lemma fixed4563585425025 : Base 4563585425025 9076092914707 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert4563585425025_1,
    .inl (by decide), .inl (by decide)⟩

private lemma fixed3457575 : Base 3457575 6860672 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert3457575_1,
    .inr ⟨70000,by decide,cert3457575_2⟩, .inr ⟨rfl,rfl,cert3457575_3⟩⟩

private lemma fixed7082437851225 : Base 7082437851225 14054155252319 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert7082437851225_1,
    .inl (by decide), .inl (by decide)⟩

private lemma fixed50622355575 : Base 50622355575 100522617728 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert50622355575_1,
    .inr ⟨600,by decide,cert50622355575_2⟩, .inl (by decide)⟩

private lemma fixed6125305024575 : Base 6125305024575 12163237364096 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert6125305024575_1,
    .inl (by decide), .inl (by decide)⟩

private lemma large680625 : Large 680625 1350349 :=
  ⟨by decide,by decide,by decide,by decide,by decide,free680625_1,
    .inl (by decide)⟩

private lemma large9965030625 : Large 9965030625 19785323701 :=
  ⟨by decide,by decide,by decide,by decide,by decide,free9965030625_1,
    .inl (by decide)⟩

private lemma large17015625 : Large 17015625 33769099 :=
  ⟨by decide,by decide,by decide,by decide,by decide,free17015625_1,
    .inr (.inr ⟨by decide,free17015625_2⟩)⟩

private lemma large425390625 : Large 425390625 844237849 :=
  ⟨by decide,by decide,by decide,by decide,by decide,free425390625_1,
    .inr (.inl (by decide))⟩

private lemma large10634765625 : Large 10634765625 21105956599 :=
  ⟨by decide,by decide,by decide,by decide,by decide,free10634765625_1,
    .inr (.inl (by decide))⟩

private lemma fixed_cases {x c e : ℕ} (hx : x.Prime) (xl : 97 ≤ x)
    (xo : x = 107 ∨ x = 127) (hc : 2 ≤ c) (he : 1 ≤ e)
    (hn : core x 2 c e * 129 * 129 * 129 < 10^21)
    (h₃ : ¬3 ∣ sigma 1 (core x 2 c e)) (h₅ : ¬5 ∣ sigma 1 (core x 2 c e)) :
    Base (core x 2 c e) (sigma 1 (core x 2 c e)) := by
  have ll {d f : ℕ} (cd : d ≤ c) (fe : f ≤ e) : core 107 2 d f * 129 * 129 * 129 < 10^21 := by
    have cmp : core 107 2 d f ≤ core x 2 c e := by
      apply le_trans _ (Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd le_rfl cd fe))
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cmp))) hn
  have eu : e ≤ 5 := by
    by_contra! ge
    exact (by decide : ¬core 107 2 2 6 * 129 * 129 * 129 < 10^21) (ll hc ge)
  have cu : c ≤ 9 := by
    by_contra! ge
    exact (by decide : ¬core 107 2 10 1 * 129 * 129 * 129 < 10^21) (ll ge he)
  rw [sigma_prefix hx xl,sig5_2,sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow hx] at h₃ h₅ ⊢
  have table : ∀ x ∈ [107,127], ∀ c ∈ [2,3,4,5,6,7,8,9], ∀ e ∈ [1,2,3,4,5],
      let B := 13*31*(∑ i ∈ range (c+1), 11^i)*(∑ i ∈ range (e+1), x^i)
      core x 2 c e * 129 * 129 * 129 < 10^21 → ¬3 ∣ B → ¬5 ∣ B →
      (x=107 ∧ c=2 ∧ e=2) ∨ (x=107 ∧ c=2 ∧ e=4) ∨ (x=107 ∧ c=6 ∧ e=2) ∨
      (x=127 ∧ c=2 ∧ e=1) ∨ (x=127 ∧ c=2 ∧ e=4) ∨ (x=127 ∧ c=6 ∧ e=1) ∨
      (x=127 ∧ c=8 ∧ e=1) := by decide +kernel
  have ok := table x (by simpa using xo) c (by simp;omega) e (by simp;omega) hn h₃ h₅
  rcases ok with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact fixed311699025
  · exact fixed3568642137225
  · exact fixed4563585425025
  · exact fixed3457575
  · exact fixed7082437851225
  · exact fixed50622355575
  · exact fixed6125305024575

private def bulk (b c : ℕ) := 9*5^b*11^c

private lemma free_cases {b c : ℕ} (hb : 3 ≤ b) (hc : 2 ≤ c)
    (hn : bulk b c * 127 * 127 * 127 * 127 < 10^21)
    (h₃ : ¬3 ∣ 13*sigma 1 (5^b)*sigma 1 (11^c)) (h₅ : ¬5 ∣ 13*sigma 1 (5^b)*sigma 1 (11^c)) :
    let A := bulk b c
    let B := 13*sigma 1 (5^b)*sigma 1 (11^c)
    Large A B ∨ 22 ≤ B ∧ 2*A*123 ≤ 124*B ∧ 10^21 ≤ A*(256*123^4) := by
  have ll {d f : ℕ} (db : d ≤ b) (fc : f ≤ c) : bulk d f * 127 * 127 * 127 * 127 < 10^21 := by
    have cmp : bulk d f ≤ bulk b c := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 5) db))
      (Nat.pow_le_pow_right (by decide : 0 < 11) fc)
    linarith only [cmp,hn]
  have bu : b ≤ 13 := by
    by_contra! gt
    exact (by decide : ¬bulk 14 2 * 127 * 127 * 127 * 127 < 10^21) (ll gt hc)
  have cu : c ≤ 9 := by
    by_contra! gt
    exact (by decide : ¬bulk 3 10 * 127 * 127 * 127 * 127 < 10^21) (ll hb gt)
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11)] at h₃ h₅ ⊢
  have table : ∀ b ∈ [3,4,5,6,7,8,9,10,11,12,13], ∀ c ∈ [2,3,4,5,6,7,8,9],
      let A := bulk b c
      let B := 13*(∑ i ∈ range (b+1), 5^i)*(∑ i ∈ range (c+1), 11^i)
      A * 127 * 127 * 127 * 127 < 10^21 → ¬3 ∣ B → ¬5 ∣ B →
      (b=4 ∧ c=2) ∨ (b=4 ∧ c=6) ∨ (b=6 ∧ c=2) ∨ (b=8 ∧ c=2) ∨ (b=10 ∧ c=2) ∨
      (22 ≤ B ∧ 2*A*123 ≤ 124*B ∧ 10^21 ≤ A*(256*123^4)) := by decide +kernel
  have ok := table b (by simp;omega) c (by simp;omega) hn h₃ h₅
  rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
  · exact .inl large680625
  · exact .inl large9965030625
  · exact .inl large17015625
  · exact .inl large425390625
  · exact .inl large10634765625
  · exact .inr h

private def Cases (x b c : ℕ) := x = 107 ∨ 127 ≤ x ∧ 3 ≤ b ∨ x = 127 ∧ b = 2 ∧ 2 ≤ c

private lemma bounds {x b c e p q r i j k : ℕ}
    (hb : 2 ≤ b) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (xp : x+2 ≤ p) (pq : p < q) (qr : q < r)
    (case' : Cases x b c) (hd : ∀ u ∈ (core x b c e*p^i*q^j*r^k).properDivisors, u.Deficient)
    (hc : 2 ≤ c) : 107 ≤ x ∧ 129 ≤ p := by
  unfold Cases at case'
  refine ⟨by omega,?_⟩
  by_cases h₁ : x = 107
  · subst x
    have h₀ := prefix_bound hx (by decide) hp (by omega) (q := q^j) (r := r^k)
      (lt_of_lt_of_le (by omega) (Nat.le_self_pow hj.ne' _))
      (lt_of_lt_of_le (by omega) (Nat.le_self_pow hk.ne' _)) hi hd hb hc he
    rw [sig5_2,sig11_2,pow_one,sigma_prime hx,core,pow_one] at h₀
    omega
  omega

private lemma gaps {x b c e p q r i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 0 < e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 97 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (case' : Cases x b c)
    (bound : 2 ≤ c → 107 ≤ x ∧ 129 ≤ p)
    (hd : ∀ u ∈ (core x b c e * p^i * q^j * r^k).properDivisors, u.Deficient)
    (hn : core x b c e * p^i * q^j * r^k < 10^21) (hg : t = 2 ∨ t = 7 ∨ t = 22)
    (h : sigma 1 (core x b c e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (core x b c e * p^i * q^j * r^k) + t) : False := by
  have cut {v : ℕ} (hv : v = 3 ∨ v = 5) (hd : v ∣ core x b c e)
      (hs : v ∣ sigma 1 (core x b c e)) : False := by
    have h₁ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs
      (sigma 1 (p^i))) (sigma 1 (q^j))) (sigma 1 (r^k))
    have h₂ := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hd (p^i)) (q^j)) (r^k)) 2
    rw [h] at h₁
    have := (Nat.dvd_add_iff_right h₂).mpr h₁
    rcases hv with rfl | rfl <;> omega
  have h₃ : 3 ∣ core x b c e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _
  have h₅ : 5 ∣ core x b c e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : b ≠ 0)) _) _) _
  have bad₃ := cut (Or.inl rfl) h₃
  have bad₅ := cut (Or.inr rfl) h₅
  have hc' : 2 ≤ c := by
    by_contra! h₁
    rw [sigma_prefix hx xl,show c = 1 by omega,sig11_1] at bad₃
    exact bad₃ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  have pl := (bound hc').2
  have smalln := lower_size xl hi hj hk pq qr hn le_rfl le_rfl le_rfl pl
  by_cases low : b = 2 ∨ x = 107
  · have xx : x = 107 ∨ x = 127 := by unfold Cases at case';omega
    have bb : b = 2 := by
      by_contra ne
      have ex : x = 107 := by omega
      subst x
      by_cases high : 4 ≤ b
      · have h₀ := prefix_bound hx xl hp xp (q := q^j) (r := r^k)
          (lt_of_lt_of_le (by omega) (Nat.le_self_pow hj.ne' _))
          (lt_of_lt_of_le (by omega) (Nat.le_self_pow hk.ne' _)) hi hd high hc' he
        rw [sig5_4,sig11_2,pow_one,sigma_prime hx,core,pow_one] at h₀
        omega
      rw [sigma_prefix hx xl,show b = 3 by omega,sig5_3] at bad₃
      exact bad₃ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _) _)
    subst b
    have check := fixed_cases hx xl xx hc' he smalln bad₃ bad₅
    exact fixed check hi hj hk hp hq hr op oq or' (by omega) pq qr hn hg h
  have xm : 127 ≤ x := by unfold Cases at case';omega
  rw [sigma_prefix hx xl] at bad₃ bad₅ h
  have bn : bulk b c * 127 * 127 * 127 * 127 < 10^21 := by
    have lm : bulk b c * 127 ≤ core x b c e :=
      Nat.mul_le_mul_left _ (xm.trans (Nat.le_self_pow he.ne' _))
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lm (by decide))
      (by decide)) (by decide)) smalln
  have ae : 11 ∣ bulk b c := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : c ≠ 0)) _
  rcases free_cases (by omega : 3 ≤ b) hc' bn
      (fun d => bad₃ (dvd_mul_of_dvd_left d _)) (fun d => bad₅ (dvd_mul_of_dvd_left d _))
      with check|⟨hb',hs,hu⟩
  · exact free check ae he hi hj hk hx hp hq hr ox op oq or' xm xp pq qr hn hg h
  · have inv := inverse_four (t := t) hb' hs hx hp hq hr he hi hj hk (by omega) h
    have lower := (four_lower hx.pos hp.pos hq.pos hr.pos inv).1
    apply hn.not_ge
    apply hu.trans
    apply le_trans (Nat.mul_le_mul_left _ lower)
    change bulk b c * (x*p*q*r) ≤ (bulk b c * x^e)*p^i*q^j*r^k
    simp only [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_self_pow he.ne' _)
      (Nat.mul_le_mul (Nat.le_self_pow hi.ne' _) (Nat.mul_le_mul (Nat.le_self_pow hj.ne' _)
        (Nat.le_self_pow hk.ne' _))))

private lemma exclude {x b c e p q r i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 97 ≤ x) (xp : x+2 ≤ p) (pq : p < q) (qr : q < r)
    (case' : Cases x b c)
    (hn : core x b c e * p^i * q^j * r^k < 10^21)
    (hw : (core x b c e * p^i * q^j * r^k).Weird)
    (hd : ∀ u ∈ (core x b c e * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have bound := bounds hb he hi hj hk hx hp xp pq qr case' hd
  have cp := prefix_coprime xl hp (by omega) b c e
  have cq := (prefix_coprime xl hq (by omega) b c e).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := ((prefix_coprime xl hr (by omega) b c e).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core x b c e * p^i * q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hw.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have mp : 0 < m := by
    unfold m core
    have := hp.pos
    have := hq.pos
    positivity
  have ms := deficient_bound hd (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right mp (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have hu : 9*t ≤ 8*(m*r^k) := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 90 (by omega) k)
    change sigma 1 m * (90 * sigma 1 (r^k)) ≤ 2 * m * (91 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq, upper, Nat.zero_le (m*r^k)]
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i)] at eq
  have hrep : Represents (m*r^k) t := by
    by_cases hl : 23 ≤ t
    · exact cover_large hb hc he hi hj hk hx hp hq hr xl (by omega) pq qr bound hn hd hl hs eq hu
    have hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22 := by
      by_contra! bad
      exact gaps hb hc he hi hj hk hx hp hq hr ox op oq or' xl (by omega) pq qr case' bound hd hn (by omega) eq
    have hm := prefix_dvd (x := x) hb hc (Nat.zero_le e)
    rw [show core x 2 1 0 = 2475 by unfold core; rw [pow_zero]; rfl] at hm
    exact small (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm _) _) _)
      (by omega) hg
  obtain ⟨s,ds,st⟩ := hrep
  apply represented_excess hw hs _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨ds u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩

private lemma close_fixed {x b₀ c₀ y : ℕ} {f : Bool}
    (low : 97 ≤ x) (yx : y = x+2) (hb₀ : 2 ≤ b₀) (hc₀ : 1 ≤ c₀)
    (cases : ∀ b c, b₀ ≤ b → (f = true → b₀ = b) → c₀ ≤ c → Cases x b c)
    (xs ys : List (ℕ × ℕ))
    (h : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
       x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,2,true),(5,b₀,f),(11,c₀,false),(x,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) y) ∧ ys.length = 3)
    (_ : ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1))) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  obtain ⟨slot,hy,hl⟩ := h
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hl
  simp only [List.foldr_cons,List.foldr_nil] at hy
  obtain ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨d,e⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 11 = w := hc.2.1
  have xd : x = d := hd.2.1
  subst d
  obtain rfl : 2 = u := ha.2.2.2 rfl
  have hxp : x.Prime := hd.1
  have ox := hxp.odd_of_ne_two (by omega)
  intro n hn hw hdef
  have hn' : n = core x b c e * p ^ i * q ^ j * r ^ k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude (hb₀.trans hb.2.2.1) (hc₀.trans hc.2.2.1) hd.2.2.1 hi hj hk hxp hp hq hr ox op oq or'
    low (by omega) (by omega) (by omega) (cases b c hb.2.2.1 hb.2.2.2 hc.2.2.1) hn hw hdef

end ThreeFamilies

open ThreeFamilies

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1.H3 := by
  refine ⟨close_fixed (x := 107) (b₀ := 2) (c₀ := 1) (f := false) (y := 109)
    (by decide) rfl le_rfl le_rfl (fun _ _ _ _ _ => Or.inl rfl), ?_,
    close_fixed (x := 127) (b₀ := 2) (c₀ := 2) (f := true) (y := 129)
    (by decide) rfl le_rfl (by decide) (fun _ _ _ h c => Or.inr (Or.inr ⟨rfl,(h rfl).symm,c⟩))⟩
  intro xs ys h _
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨x,e⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl,xl',hx,ox,he,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨f,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨g,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain rfl := List.forall₂_nil_left_iff.mp s₃
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = f := hb.2.1
  obtain rfl : 11 = g := hc.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  have hb' : 3 ≤ b := hb.2.2.1
  have hc' : 2 ≤ c := hc.2.2.1
  intro n hn hw hdef
  have hn' : n = core x b c e * p ^ i * q ^ j * r ^ k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude (by omega) (by omega) he hi hj hk hx hp hq hr ox op oq or' (by omega) xp
    (by omega) (by omega) (.inr (.inl ⟨xl,hb'⟩)) hn hw hdef
