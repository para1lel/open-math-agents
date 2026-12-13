import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1

-- Credit: @para1lel

/-
For the 97 prefix and the unrestricted tail starting at 139, lift the seed interval of divisor sums for 2475,
reserving digits prime to each new radix. When the last prime is too
large, deficiency before adjoining it bounds the excess. For an excess
in the three gaps, use congruences and weighted arithmetic-geometric
mean inequalities to bound exponent patterns, then certify the remaining
products by congruence and discriminant tests.
-/

namespace FourPrimes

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
    (hbig : 1700000000 ≤ m) (hr : r.Prime) (hrm : r.Coprime m) (hk : 0 < k)
    (hn : m*r^k < 10^21) (hd : ∀ u ∈ (m*r^k).properDivisors, u.Deficient)
    (hm3 : m < 47800000000 → 3 ∣ sigma 1 m)
    (he : sigma 1 (m*r^k) = 2*(m*r^k)+t) (ht : 23 ≤ t)
    (hbound : 9*t ≤ 8*(m*r^k)) : Represents (m*r^k) t := by
  by_cases hl : 9*(2*r+23) ≤ 8*m
  · obtain ⟨hi,h,hh⟩ := hgood.mul hm hr.pos (hr.coprime_iff_not_dvd.mp hrm) hl k
    exact h t ht (by omega)
  have rl : 700000000 ≤ r := by omega
  have mm : m < 47800000000 := by
    by_contra! ml
    exact (by decide : ¬47800000000*21000000000 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul ml ((by omega : 21000000000 ≤ r).trans (Nat.le_self_pow hk.ne' r))) hn)
  have k1 : k = 1 := by
    by_contra h
    have h' : 2 ≤ k := by omega
    exact (by decide : ¬1700000000*700000000^2 < 10^21) (lt_of_le_of_lt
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
    (bound : 2 ≤ c → b = 2 ∧ 141 ≤ p)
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
  have hm : 220275 ≤ core x b c e := by
    have h₁ := Nat.le_of_dvd mp (prefix_dvd hb hc he)
    simp only [core,pow_one] at h₁ ⊢
    omega
  have pl : 90 ≤ p := by omega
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
    exact (by decide : ¬220275*90*7200000*7200000 < 10^21)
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
    have p₁ := (bound cl).2
    have cm : 2640825 ≤ core x b c e := by
      have h₁ := Nat.le_of_dvd mp (prefix_dvd hb cl he)
      simp only [core,pow_one] at h₁ ⊢
      omega
    exact (by decide : ¬2640825*141*141 < 47800000000) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul cm (p₁.trans (Nat.le_self_pow hi.ne' _)))
        ((p₁.trans pq.le).trans (Nat.le_self_pow hj.ne' _))) smallm)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i), sigma_prefix hx xl, c1, sig11_1]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (by decide) _) _) _) _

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

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 139 ≤ p) (op : Odd p)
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
    (hq : q.Prime) (hr : r.Prime) (oq : Odd q) (or' : Odd r) (ql : 139 ≤ q) (qr : q < r)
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

private def start (e : ℕ) := if e = 2 then 143 else 139

private def sieve (e n : ℕ) : List ℕ :=
  ((List.range (n/6+1)).map fun i => start e + 6*i).filter fun p =>
    decide (p ≤ n ∧ p.gcd 36023908815105000242838968099460216033691851270505155 = 1)

private lemma residue {p e : ℕ} (hp : p.Prime) (op : Odd p) (lo : 139 ≤ p)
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

private lemma sieve_by {p e n : ℕ} (hp : p.Prime) (lo : 139 ≤ p)
    (hm : if e=2 then p%6 = 5 else p%6 = 1) (hi : p ≤ n) : p ∈ sieve e n := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(p - start e) / 6, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · unfold start
    split <;> split at hm <;> omega
  apply decide_eq_true
  refine ⟨hi,?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59*61*67*71*73*79*83*89*97*101*103*107*109*113*127*131*137
  simp only [hp.dvd_mul]
  intro h
  rcases h with ((((((((((((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma sieve_mem {p e n : ℕ} (hp : p.Prime) (op : Odd p) (lo : 139 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) (hi : p ≤ n) : p ∈ sieve e n := by
  exact sieve_by hp lo (residue hp op lo he bad) hi

private def wide (e n : ℕ) := if e = 4 then sieve 1 n ++ sieve 2 n else sieve e n

private lemma wide_mem {p e n : ℕ} (hp : p.Prime) (op : Odd p) (lo : 139 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 4) (bad : ¬3 ∣ sigma 1 (p^e)) (hi : p ≤ n) : p ∈ wide e n := by
  unfold wide
  split
  · have np : ¬3 ∣ p := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
      omega
    rw [Nat.odd_iff] at op
    have hm : (p%6)%2 = 1 := by rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]; exact op
    have hn : ¬3 ∣ p%6 := by
      simpa [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] using np
    have h : p%6 = 1 ∨ p%6 = 5 := by omega
    apply List.mem_append.mpr
    rcases h with h | h
    · exact Or.inl (sieve_by hp lo (by simpa using h) hi)
    · exact Or.inr (sieve_by hp lo (by simpa using h) hi)
  · exact sieve_mem hp op lo (by omega) bad hi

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
    (pl : 139 ≤ p) (ql : 139 ≤ q) (qr : q < r) (el : 1 ≤ e ∧ e ≤ 3) (low : lo < p) (pu : p ≤ hi)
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
    (pl : 139 ≤ p) (pq : p < q) (qr : q < r) (low : lo < p) (ht : t = 2 ∨ t = 7 ∨ t = 22)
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
    (xl : 139 ≤ x) (pl : 139 ≤ p) (pq : p < q) (qr : q < r)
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

/- If z = q*r solves a linear congruence modulo m=18*b, it still
solves it after multiplying both coefficients by any s. Certificates
supply a signed multiplier so that the new left side is strictly
between 0 and m for the entire possible range of z. A zero word
indicates a direct gcd obstruction. -/
private def dual (a b word : ℕ) : Bool :=
  let m := 18*b
  if word = 0 then decide (¬m.gcd (a+17*b) ∣ gap b+17*b) else
  let s := if word%2 = 0 then word/2 else m-word/2
  let u := ((a+17*b)*s)%m
  let v := ((gap b+17*b)*s)%m
  decide (0 < v ∧ u*(10^21/a) + v < m)

/- For each first prime x, the words are packed into a variable-length
sequence. Each digit modulo 13 specifies the number of decimal digits
of the next word. The packing has no correctness assumptions. -/
private def sweep (a b j : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | p :: ps, code =>
    let base := 10^(code%13)
    dual (coeff a p j) (rsigma b p j) ((code/13)%base) &&
      sweep a b j ps (code/13/base)

private def limit (a b e j x : ℕ) :=
  if j = 1 then 3*b/(2*a-b)+2 else if e=2 then 1546000/x else 950

private def block (A B e j : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | x :: xs, code :: codes =>
    let a := coeff A x e
    let b := rsigma B x e
    let n := limit a b e j x
    (decide (j=1 → fits a b n) &&
      sweep a b j ((sieve j n).filter ((if e=j then x else 0) < ·)) code) &&
      block A B e j xs codes

private def Block (A B e j hi : ℕ) : Prop := ∃ codes, block A B e j (wide e hi) codes = true

private lemma bounded_linear {m R C z w a : ℕ} (ha : 0 < a) (hn : a*z < 10^21)
    (hd : m ∣ R*z+C) (h : 0 < (C*w)%m ∧ (R*w)%m*(10^21/a)+(C*w)%m < m) : False := by
  have h₁ : m ∣ R*w*z+C*w := by
    rw [mul_right_comm, ← add_mul]
    exact dvd_mul_of_dvd_left hd _
  have h₂ : m ∣ (R*w)%m*z+(C*w)%m := by
    rw [Nat.dvd_iff_mod_eq_zero] at h₁ ⊢
    rw [Nat.add_mod,Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
    rw [Nat.add_mod, Nat.mul_mod] at h₁
    exact h₁
  have hz : z ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hl := Nat.le_of_dvd (Nat.add_pos_right _ h.1) h₂
  exact h.2.not_ge (hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz) _))

private lemma dual_sound {a b z w : ℕ} (ha : 0 < a) (hn : a*z < 10^21)
    (hd : 18*b ∣ (a+17*b)*z+(gap b+17*b)) (h : dual a b w = true) : False := by
  simp only [dual] at h
  split at h
  · exact of_decide_eq_true h ((Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) z)).mpr ((Nat.gcd_dvd_left _ _).trans hd))
  exact bounded_linear ha hn hd (of_decide_eq_true h)

private lemma sweep_sound {a b j p code : ℕ} {ps : List ℕ}
    (h : sweep a b j ps code = true) (hp : p ∈ ps) :
    ∃ w, dual (coeff a p j) (rsigma b p j) w = true := by
  induction ps generalizing code with
  | nil => simp at hp
  | cons u us ih =>
    simp only [sweep,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨_,h.1⟩
    · exact ih h.2 hp

private lemma block_sound {A B x e j : ℕ} {xs data : List ℕ}
    (h : block A B e j xs data = true) (hx : x ∈ xs) :
    let a := coeff A x e
    let b := rsigma B x e
    let n := limit a b e j x
    (j=1 → fits a b n) ∧ ∃ code, sweep a b j ((sieve j n).filter ((if e=j then x else 0) < ·)) code = true := by
  induction xs generalizing data with
  | nil => simp at hx
  | cons u us ih =>
    cases data with
    | nil => simp [block] at h
    | cons w ws =>
      simp only [block,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨h.1.1,w,h.1.2⟩
      · exact ih h.2 hx

private lemma double_gap {a b t q r : ℕ} (ha : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (oq : Odd q) (or' : Odd r) (ql : 139 ≤ q) (qr : q < r)
    (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (h : b*(q+1)*(r+1) = 2*(a*(q*r))+t) : 18*b ∣ (a+17*b)*(q*r)+(gap b+17*b) := by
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
  have hm : 18*b ∣ (a+17*b)*(q*r)+(gap b+17*b) := by
    refine ⟨35*u*v+6*u+6*v+2,?_⟩
    rw [hu,hv] at h ⊢
    linarith only [h]
  exact hm

private lemma block_exclude {A B e j hi x p q r t : ℕ} (cert : Block A B e j hi)
    (ha : 0 < A) (ad : 3 ∣ A) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 139 ≤ x) (pl : 139 ≤ p) (ql : 139 ≤ q) (qr : q < r)
    (el : 2 ≤ e ∧ e ≤ 4) (jl : j = 1 ∨ j = 2) (xp : e=j → x < p) (pq : j=1 → p < q)
    (xu : x ≤ hi) (pu : j=2 → p ≤ if e=2 then 1546000/x else 950)
    (ht : t = 2 ∨ t = 7 ∨ t = 22) (hn : A*x^e*p^j*q*r < 10^21)
    (h : B*sigma 1 (x^e)*sigma 1 (p^j)*(q+1)*(r+1) = 2*(A*x^e*p^j*q*r)+t) : False := by
  have ap := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ad (x^e)) (p^j)
  have bad : ¬3 ∣ B*sigma 1 (x^e)*sigma 1 (p^j)*(q+1)*(r+1) := by
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ap q) r
    omega
  have xm := wide_mem hx ox xl (by omega : 1 ≤ e ∧ e ≤ 4) (fun d => bad
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _) _) _)) xu
  have pb : ¬3 ∣ sigma 1 (p^j) := fun d => bad
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _) _)
  obtain ⟨codes,hc⟩ := cert
  obtain ⟨fit,code,sw⟩ := block_sound hc xm
  have bound : p ≤ limit (coeff A x e) (rsigma B x e) e j x := by
    rcases jl with rfl | rfl
    · rw [pow_one] at hn h
      rw [sigma_prime hp,sigma_one_apply_prime_pow hx] at h
      exact fit_bound (fit rfl) (pq rfl) qr (by omega) hn h
    exact pu rfl
  have pm := sieve_mem hp op pl (by omega : 1 ≤ j ∧ j ≤ 3) pb bound
  obtain ⟨w,hw⟩ := sweep_sound sw (List.mem_filter.mpr ⟨pm,by split <;> simp <;> omega⟩)
  rw [mul_assoc _ q r] at hn h
  rw [sigma_one_apply_prime_pow hx,sigma_one_apply_prime_pow hp] at h
  have := hx.pos
  have := hp.pos
  exact dual_sound (by positivity : 0 < A*x^e*p^j) hn (double_gap ap hq hr oq or' ql qr ht h) hw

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
    (h : 160*(p*q+p*r+q*r) ≤ p*q*r) : 729*160^6 ≤ 4*(p^4*q*r) := by
  have lp : 160 < p := by
    apply Nat.lt_of_mul_lt_mul_right (show 160*(q*r) < p*(q*r) from ?_)
    linarith only [h, Nat.mul_pos hp hq, Nat.zero_le (p*r)]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lp.le
  have he : 160*p*(q+r) ≤ d*(q*r) := by
    linarith only [h,congrArg (fun z => z*(q*r)) hd]
  have hl' : 4*160^2*p^2 ≤ d^2*(q*r) := by
    have am : 4*q*r ≤ (q+r)^2 := by zify; nlinarith [sq_nonneg ((q:ℤ) - r)]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hr)
    linarith only [Nat.mul_le_mul_left (160^2*p^2) am,Nat.mul_le_mul he he]
  have hp' : 27*160^2*d ≤ 4*p^3 := by
    rw [hd]
    zify
    have hh := mul_nonneg (sq_nonneg (2*(d:ℤ)-160)) (show (0:ℤ) ≤ d+640 by positivity)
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
    (hb : 22 ≤ B) (hs : 2*A*62 ≤ 63*B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (he : 0 < e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ht : t ≤ 22)
    (h : B * sigma 1 (x^e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (A * x^e * p^i * q^j * r^k) + t) :
    62*(p*q*r+x*q*r+x*p*r+x*p*q) ≤ x*p*q*r := by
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

private lemma triple_lower {L p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : L*(p*q+p*r+q*r) ≤ p*q*r) : 27*L^3 ≤ p*q*r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (p*q*r)^2 by positivity)
  linarith only [Nat.pow_le_pow_left h 3, Nat.mul_le_mul_left (L^3) (cubic_am (p*q) (p*r) (q*r))]

private def Family (A B : ℕ) : Prop :=
  27225 ≤ A ∧ 22 ≤ B ∧ 3 ∣ A ∧ 2*A*62 ≤ 63*B ∧ B*271^4 ≤ 2*A*270^4 ∧ Outer A B 1 270 ∧
  ((A=27225 ∧ B=53599 ∧ Block A B 2 1 75600 ∧ Block A B 3 1 1790 ∧
      Block A B 4 1 275 ∧ Block A B 2 2 1250 ∧ Block A B 3 2 500) ∨
    (A=398601225 ∧ B=785332951 ∧ Block A B 2 1 625) ∨ A=48230748225)

/- With three repeated primes, fix the remaining prime r. AM-GM
on x,p,q uses the denominator floor(62*r/(r-62)); the possible
minimum product already exceeds the size bound for each r. -/
private lemma three_repeated {A x p q r : ℕ} (ha : 27225 ≤ A)
    (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) (rl : 139 ≤ r)
    (inv : 62*(p*q*r+x*q*r+x*p*r+x*p*q) ≤ x*p*q*r)
    (hn : A*x^2*p^2*q^2*r < 10^21) : False := by
  have low : 62*(x*p+x*q+p*q) ≤ x*p*q := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r)
    linarith only [inv, Nat.zero_le (x*p*q)]
  have hi : r < 888 := by
    by_contra! ge
    have l := triple_lower hx hp hq low
    linarith only [hn,Nat.mul_le_mul (Nat.mul_le_mul ha (Nat.mul_le_mul l l)) ge]
  let L := 62*r/(r-62)
  have hL : L*(x*p+x*q+p*q) ≤ x*p*q := by
    have hr := Nat.div_mul_le_self (62*r) (r-62)
    have er : r-62+62 = r := by omega
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r-62)
    unfold L
    linarith only [inv,Nat.mul_le_mul_right (x*p+x*q+p*q) hr,congrArg (fun a => x*p*q*a) er]
  have t := triple_lower hx hp hq hL
  have table : ∀ u : Fin 888, 139 ≤ u.val →
      10^21 ≤ 27225*(27*(62*u.val/(u.val-62))^3)^2*u.val := by decide +kernel
  have tt : 10^21 ≤ 27225*(27*L^3)^2*r := table ⟨r,hi⟩ rl
  linarith only [hn,tt,Nat.mul_le_mul_right r (Nat.mul_le_mul ha (Nat.pow_le_pow_left t 2))]

private lemma two_singles {A B x p q r e j t : ℕ} (cert : Family A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 139 ≤ x) (pl : 139 ≤ p) (ql : 139 ≤ q) (qr : q < r)
    (el : 2 ≤ e) (jl : 1 ≤ j) (ej : j ≤ e) (total : e+j ≤ 5)
    (xp : e=j → x < p) (pq : j=1 → p < q)
    (ht : t = 2 ∨ t = 7 ∨ t = 22) (hn : A*x^e*p^j*q*r < 10^21)
    (h : B*sigma 1 (x^e)*sigma 1 (p^j)*sigma 1 q*sigma 1 r = 2*(A*x^e*p^j*q*r)+t) : False := by
  obtain ⟨ha,hb,ad,hs,_,_,table⟩ := cert
  have inv := inverse_four (t := t) hb hs hx hp hq hr (by omega : 0 < e) (show 0 < j from jl)
    (by decide : 0 < 1) (by decide : 0 < 1) (by omega) (by simpa only [pow_one] using h)
  have inv' : 62*(p*q+p*r+q*r) ≤ p*q*r := by
    apply Nat.le_of_mul_le_mul_left _ hx.pos
    linarith only [inv,Nat.zero_le (p*q*r)]
  have bounds : ∃ hi, Block A B e j hi ∧ x ≤ hi ∧ (j=2 → p ≤ if e=2 then 1546000/x else 950) := by
    rcases jl.eq_or_lt with rfl | high
    · have low := triple_lower hp.pos hq.pos hr.pos inv'
      rw [pow_one] at hn
      have cut : A*x^e*(27*62^3) < 10^21 := by
        rw [mul_assoc (A*x^e),mul_assoc (A*x^e)] at hn
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ low) hn
      have cases : e = 2 ∨ e = 3 ∨ e = 4 := by omega
      rcases table with ⟨rfl,rfl,t₂,t₃,t₄,_⟩|⟨rfl,rfl,t₂⟩|rfl
      · rcases cases with rfl|rfl|rfl
        · refine ⟨75600,t₂,?_,by omega⟩
          by_contra! gt
          linarith only [cut,Nat.pow_le_pow_left gt 2]
        · refine ⟨1790,t₃,?_,by omega⟩
          by_contra! gt
          linarith only [cut,Nat.pow_le_pow_left gt 3]
        · refine ⟨275,t₄,?_,by omega⟩
          by_contra! gt
          linarith only [cut,Nat.pow_le_pow_left gt 4]
      · have e₂ : e = 2 := by
          by_contra! ge
          have l := (Nat.pow_le_pow_left xl 3).trans (Nat.pow_le_pow_right hx.pos (by omega : 3 ≤ e))
          linarith only [cut,l]
        subst e
        refine ⟨625,t₂,?_,by omega⟩
        by_contra! gt
        linarith only [cut,Nat.pow_le_pow_left gt 2]
      · have l := (Nat.pow_le_pow_left xl 2).trans (Nat.pow_le_pow_right hx.pos el)
        linarith only [cut,l]
    · obtain rfl : j = 2 := by omega
      have low := pair_lower hp.pos hq.pos hr.pos inv'
      have cut : A*x^e*p^2*(4*62^2) < 10^21 := by
        rw [mul_assoc (A*x^e*p^2)] at hn
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ low) hn
      have ua : A < 398601225 := by
        by_contra! gt
        have l := (Nat.pow_le_pow_left xl 2).trans (Nat.pow_le_pow_right hx.pos el)
        linarith only [cut,Nat.mul_le_mul (Nat.mul_le_mul gt l) (Nat.pow_le_pow_left pl 2)]
      obtain ⟨rfl,rfl,_,_,_,t₂,t₃⟩ := table.resolve_right (by rintro (⟨h,_⟩|h) <;> omega)
      rcases (by omega : e = 2 ∨ e = 3) with rfl|rfl
      · have prod : p*x ≤ 1546000 := by
          by_contra! gt
          linarith only [cut,Nat.mul_le_mul gt gt]
        refine ⟨1250,t₂,?_,fun _ => (Nat.le_div_iff_mul_le hx.pos).mpr prod⟩
        by_contra! gt
        have := Nat.mul_le_mul (gt.trans_le (xp rfl).le) gt
        omega
      · refine ⟨500,t₃,?_,fun _ => ?_⟩
        · by_contra! gt
          linarith only [cut,Nat.mul_le_mul (Nat.pow_le_pow_left gt 3) (Nat.pow_le_pow_left pl 2)]
        · change p ≤ 950
          by_contra! gt
          linarith only [cut,Nat.mul_le_mul (Nat.pow_le_pow_left xl 3) (Nat.pow_le_pow_left gt 2)]
  obtain ⟨hi,block,xu,pu⟩ := bounds
  rw [sigma_prime hq,sigma_prime hr] at h
  exact block_exclude block (by omega) ad hx hp hq hr ox op oq or' xl pl ql qr
    (by omega) (by omega) xp pq xu pu ht hn h

private lemma free {A B x p q r e i j k t : ℕ} (cert : Family A B)
    (he : 0 < e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 139 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : A*x^e*p^i*q^j*r^k < 10^21) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (h : B*sigma 1 (x^e)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(A*x^e*p^i*q^j*r^k)+t) : False := by
  obtain ⟨ha,hb,ad,hs,hx',check,_⟩ := id cert
  have inv := inverse_four (t := t) hb hs hx hp hq hr he hi hj hk (by omega) h
  have pl := xl.trans xp.le
  have ql := pl.trans pq.le
  have rl := ql.trans qr.le
  have su : e+i+j+k ≤ 7 := by
    by_contra! high
    have m := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha
      (Nat.pow_le_pow_left xl e)) (Nat.pow_le_pow_left pl i)) (Nat.pow_le_pow_left ql j))
      (Nat.pow_le_pow_left rl k)
    have ll : 27225*139^8 ≤ 27225*139^e*139^i*139^j*139^k := by
      simpa only [pow_add,mul_assoc] using
        Nat.mul_le_mul_left 27225 (Nat.pow_le_pow_right (by decide : 0 < 139) high)
    exact (by decide : ¬27225*139^8 < 10^21) (lt_of_le_of_lt (ll.trans m) hn)
  rcases (show 1 ≤ e from he).eq_or_lt with rfl|gee <;>
  rcases (show 1 ≤ i from hi).eq_or_lt with rfl|gei <;>
  rcases (show 1 ≤ j from hj).eq_or_lt with rfl|gej <;>
  rcases (show 1 ≤ k from hk).eq_or_lt with rfl|gek
  · simp only [pow_one,sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at h hn
    have xu : x ≤ 270 := by
      by_contra! gt
      have uu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx'
        (by omega : 270*(x+1) ≤ 271*x)) (by omega : 270*(p+1) ≤ 271*p))
        (by omega : 270*(q+1) ≤ 271*q)) (by omega : 270*(r+1) ≤ 271*r)
      linarith only [uu,h,show 0 < t by omega]
    apply outer_sound check ad hx hp hq hr ox op oq or' xl pl pq qr (by decide)
      (fun _ => xp) xu ht
    · rwa [pow_one]
    · rwa [pow_one,sigma_prime hx]
  · simp only [pow_one] at h hn
    rw [← pow_one x] at h hn
    apply two_singles (e := k) (j := 1) cert hr hx hp hq or' ox op oq
      rl xl pl (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) ht
    · convert hn using 1; ac_rfl
    · convert h using 1 <;> ac_rfl
  · simp only [pow_one] at h hn
    rw [← pow_one x] at h hn
    apply two_singles (e := j) (j := 1) cert hq hx hp hr oq ox op or'
      ql xl pl (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) ht
    · convert hn using 1; ac_rfl
    · convert h using 1 <;> ac_rfl
  · simp only [pow_one] at h hn
    by_cases split₁ : k ≤ j
    · apply two_singles (e := j) (j := k) cert hq hr hx hp oq or' ox op
        ql rl xl (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · convert hn using 1; ac_rfl
      · convert h using 1 <;> ac_rfl
    · apply two_singles (e := k) (j := j) cert hr hq hx hp or' oq ox op
        rl ql xl (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · convert hn using 1; ac_rfl
      · convert h using 1 <;> ac_rfl
  · simp only [pow_one] at h hn
    rw [← pow_one x] at h hn
    apply two_singles (e := i) (j := 1) cert hp hx hq hr op ox oq or'
      pl xl ql (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) ht
    · convert hn using 1; ac_rfl
    · convert h using 1 <;> ac_rfl
  · simp only [pow_one] at h hn
    by_cases split₁ : k ≤ i
    · apply two_singles (e := i) (j := k) cert hp hr hx hq op or' ox oq
        pl rl xl (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · convert hn using 1; ac_rfl
      · convert h using 1 <;> ac_rfl
    · apply two_singles (e := k) (j := i) cert hr hp hx hq or' op ox oq
        rl pl xl (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · convert hn using 1; ac_rfl
      · convert h using 1 <;> ac_rfl
  · simp only [pow_one] at h hn
    by_cases split₁ : j ≤ i
    · apply two_singles (e := i) (j := j) cert hp hq hx hr op oq ox or'
        pl ql xl (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · convert hn using 1; ac_rfl
      · convert h using 1 <;> ac_rfl
    · apply two_singles (e := j) (j := i) cert hq hp hx hr oq op ox or'
        ql pl xl (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · convert hn using 1; ac_rfl
      · convert h using 1 <;> ac_rfl
  · have powers : i = 2 ∧ j = 2 ∧ k = 2 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := powers
    rw [pow_one] at hn
    apply three_repeated ha hp.pos hq.pos hr.pos xl
    · linarith only [inv]
    · convert hn using 1; ac_rfl
  · simp only [pow_one] at h hn
    rw [← pow_one p] at h hn
    apply two_singles (e := e) (j := 1) cert hx hp hq hr ox op oq or'
      xl pl ql (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) ht
    · exact hn
    · exact h
  · simp only [pow_one] at h hn
    by_cases split₁ : k ≤ e
    · apply two_singles (e := e) (j := k) cert hx hr hp hq ox or' op oq
        xl rl pl (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · convert hn using 1; ac_rfl
      · convert h using 1 <;> ac_rfl
    · apply two_singles (e := k) (j := e) cert hr hx hp hq or' ox op oq
        rl xl pl (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · convert hn using 1; ac_rfl
      · convert h using 1 <;> ac_rfl
  · simp only [pow_one] at h hn
    by_cases split₁ : j ≤ e
    · apply two_singles (e := e) (j := j) cert hx hq hp hr ox oq op or'
        xl ql pl (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · convert hn using 1; ac_rfl
      · convert h using 1 <;> ac_rfl
    · apply two_singles (e := j) (j := e) cert hq hx hp hr oq ox op or'
        ql xl pl (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · convert hn using 1; ac_rfl
      · convert h using 1 <;> ac_rfl
  · have powers : e = 2 ∧ j = 2 ∧ k = 2 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := powers
    rw [pow_one] at hn
    apply three_repeated ha hx.pos hq.pos hr.pos pl
    · linarith only [inv]
    · convert hn using 1; ac_rfl
  · simp only [pow_one] at h hn
    by_cases split₁ : i ≤ e
    · apply two_singles (e := e) (j := i) cert hx hp hq hr ox op oq or'
        xl pl ql (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · exact hn
      · exact h
    · apply two_singles (e := i) (j := e) cert hp hx hq hr op ox oq or'
        pl xl ql (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) ht
      · convert hn using 1; ac_rfl
      · convert h using 1 <;> ac_rfl
  · have powers : e = 2 ∧ i = 2 ∧ k = 2 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := powers
    rw [pow_one] at hn
    apply three_repeated ha hx.pos hp.pos hr.pos ql
    · linarith only [inv]
    · convert hn using 1; ac_rfl
  · have powers : e = 2 ∧ i = 2 ∧ j = 2 := by omega
    obtain ⟨rfl,rfl,rfl⟩ := powers
    rw [pow_one] at hn
    apply three_repeated ha hx.pos hp.pos hq.pos rl
    · linarith only [inv]
    · exact hn
  · omega

private def Base (A B : ℕ) : Prop :=
  2640825 ≤ A ∧ 22 ≤ B ∧ 3 ∣ A ∧ 2*A*160 ≤ 161*B ∧ fits A B 700 ∧ Check A B 1 0 700 ∧
  (10^21 ≤ A*139^2*(4*160^2) ∨ ∃ n, 10^21 ≤ A*(n+1)^2*(4*160^2) ∧ Check A B 2 0 n) ∧
  (38664318825 ≤ A ∨ A = 2640825 ∧ B = 5252702 ∧ Check A B 3 0 1546)

/- If two primes occur twice, the remaining prime occurs once.
The excess equation is linear in this last prime. -/
private def pairOK (p q : ℕ) : Bool :=
  let a := 2640825 * p^2 * q^2
  let b := 5252702 * (1+p+p^2) * (1+q+q^2)
  decide (2*a ≤ b ∨ (¬(2*a-b) ∣ b-2 ∧ ¬(2*a-b) ∣ b-7 ∧ ¬(2*a-b) ∣ b-22))

private def testPair (p : ℕ) :=
  (sieve 2 (1680000/p)).all (fun q => decide (q ≤ p) || pairOK p q)

private lemma pairsOK : (sieve 2 1300).all testPair = true := by decide +kernel

private lemma pair_exclude {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (pl : 139 ≤ p) (rl : 139 ≤ r) (pq : p < q)
    (ht : t = 2 ∨ t = 7 ∨ t = 22) (hn : 2640825*p^2*q^2*r < 10^21)
    (h : 5252702*sigma 1 (p^2)*sigma 1 (q^2)*(r+1) = 2*(2640825*p^2*q^2*r)+t) : False := by
  have bad : ¬3 ∣ 5252702*sigma 1 (p^2)*sigma 1 (q^2)*(r+1) := by
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 3 ∣ 2640825) (p^2)) (q^2)) r
    omega
  have pu : p*q ≤ 1680000 := by
    by_contra! hu
    linarith only [hn, Nat.mul_le_mul (Nat.mul_le_mul hu hu) rl]
  have pl' : p ≤ 1300 := by
    by_contra! hu
    have := Nat.mul_le_mul hu (hu.trans_le pq.le)
    omega
  have in₁ := sieve_mem hp op pl (by decide : 1 ≤ 2 ∧ 2 ≤ 3) (fun h => bad
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)) pl'
  have in₂ := sieve_mem hq oq (pl.trans pq.le) (by decide : 1 ≤ 2 ∧ 2 ≤ 3) (fun h => bad
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
    (show q ≤ 1680000/p from (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm]))
  have ok := List.all_eq_true.mp pairsOK p in₁
  unfold testPair at ok
  have pr := List.all_eq_true.mp ok q in₂
  simp only [pairOK, Bool.or_eq_true,decide_eq_true_eq] at pr
  let a := 2640825*p^2*q^2
  let b := 5252702*(1+p+p^2)*(1+q+q^2)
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
    (pl : 139 ≤ p) (ql : 139 ≤ q) (qr : q < r) (el : e = 2 ∨ e = 3) (small : e = 3 → A = 2640825 ∧ B = 5252702)
    (prod : 4*160^2 ≤ q*r) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (hn : A*p^e*q*r < 10^21)
    (h : B*sigma 1 (p^e)*(q+1)*(r+1) = 2*(A*p^e*q*r)+t) : False := by
  obtain ⟨ha,_,ad,_,_,_,ck,cm⟩ := cert
  have hn' : A*p^e*(4*160^2) < 10^21 :=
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
  · have upper : p ≤ 1546 := by
      by_contra! hgt
      exact hn'.not_ge (le_trans (by decide : 10^21 ≤ 2640825*1547^3*(4*160^2))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha (Nat.pow_le_pow_left hgt 3))))
    obtain ⟨rfl,rfl⟩ := small rfl
    have cc := (cm.resolve_left (by decide)).2.2
    exact check_sound cc ad hp hq hr op oq or' pl ql qr (by decide) low upper ht hn h

private lemma gap_upper {t : ℕ} (ht : t = 2 ∨ t = 7 ∨ t = 22) : t ≤ 22 := by omega

private lemma fixed {A B p q r i j k t : ℕ} (cert : Base A B)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 139 ≤ p) (pq : p < q) (qr : q < r)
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
  have st : 5 ≤ i+j+k → A = 2640825 ∧ B = 5252702 := by
    intro large
    rcases cm with hl | ⟨a,b,_⟩
    · have hh := weighted (by decide) hp.pos hq.pos hr.pos inv
      linarith only [Nat.mul_le_mul hl hh,Nat.mul_le_mul_left A (sm 3 large),hn]
    · exact ⟨a,b⟩
  have prod₁ := pair_lower hp.pos hq.pos hr.pos inv
  have prod₂ := pair_lower hq.pos hp.pos hr.pos (L := 160) (by linarith only [inv])
  have prod₃ := pair_lower hr.pos hp.pos hq.pos (L := 160) (by linarith only [inv])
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


private def block27225_2_1d0 : List ℕ :=
  [
    6243973876151733330774389835312745880291013835006297308693926229115556577379947689887942146383428853673805914816745961613631059487666134937447215,
    44777016024989084863982565535441011404509623570683402343410034273597764903871723509381461613834239022012546029259198726206,
    74988204657689878633094630746596355501757377290640408638771031849868980839696562894412138754561520385455160357997980508,
    22653274853200401201851949216340248874045526381850372497406441267236465998269873788938979449163151921855520995653359206306,
    24908490993155221196032127127367461793581191466290372428850452855637005685374858990579142606433299105589940974056832908,
    21094408264146462915119903385579186537324876993292975206229520482523954944082136354989857781024193540963242,
    609694593606463484776116368542291114567096298147417133273022714427132245857797889887,
    751237844961910167225277711175647179325373097294322093605162969054354445903410805,
    3565194858482813240651186508407568393279488268130655137064205695702717845676139588,
    434730360043206678894327854315430330665883355426393151014237619003727775825676449,
    3683119294516398093292391818877128280272160573789418318595770317553046128807461597,
    545585988645611567067302087573629133206738919413066981896711650308022541775731,
    392909949843129085007437138303980105202057784817135309265551410449731218,
    5879804740349363198496849975972803931944892578133292590642410370471980566351164,
    4988655032092034105250661091992977863273268340971581808825661688592901497778148,
    176389035521963288460671995441325999133025929388716272209114592435986015431468,
    2370744074734919922007876358554313253795600439593213600648777193631221910111781,
    195340737949042159599383720059146393630913043419901834768070276461689537538208,
    19834773123087221736802277626585215483435259780506294840476430847917113325017885,
    48909534601605325328919596532764132669887044262854613145705724568820168576905,
    34775484028642812758720872845824249871539801995651087546277550126548575697787884761,
    16248229748477194087014282491912247140383442810871554937777725698627665385273024,
    5101021245955697680225993013720441931622757383723803768080998287986122658159443,
    41876145366776998301985247533800378554674208146172443797584166173279156471933,
    129729058432469618802229854395674187987670534198750949975631469429048416147207,
    174451723092613061156945327254863026596315190439949378636737772,
    4252177179270240545212602753080635688771441005299077381483875924,
    60057498801965379705535826662085454557730044797544687280201122928544,
    11073999020071219590652452043557488135289638643175161881217908688585,
    16304244408704631846328205328766041342350129386652472542241840939884,
    40448722370862298234453416640370537091890736818043108085828895561651,
    88675073936562008637149973020068503988449836972565201240494785966,
    1322267570853185005558483458002093096734423313899985900569912215291,
    27220202832219597617350525203359433512625242002085461248815874710532,
    22189508597827183496294719181829806834016161150358101583321993749,
    6098308414239872112530473083559724394031419777712345939236965567929,
    17385666481020365890866397678794620495633024862332588025879775982902,
    12481279534401909976322308035461064020043313480973331303221896612,
    814801517806782340670499145639834864678527911768889688056,
    518121691081540440825961707885609131149205416138927677370997179905,
    1787469939902689530173236675543093999189723994484458558471610605187,
    17680490229176782599789887841042286055863834200140281297683392037,
    476104180513287564515088296495231660733156220065987188,
    1031387276461678756480215602058194702567668320428614139036757202,
    1850725256614077995475340524481571334724507344720238396538717869,
    221816415318050320938692144301185963830143685385134990,
    144530973526900470640365342613178853327692641951095657,
    26484923362694834300183227025574996008621684191462982,
    24361108557953661488982997949365185608277713401824408,
    2972824300786423295479293321888416204706120912778389,
    8579539312926961938955077224678612980301973698133142,
    1767544541210333866386963582413592558592601825473336,
    1376348753261749288199660421642057228041896,
    211806523795647002938908294890464296398328433599547,
    10252661216255982035928643359063799868323922684866963,
    1626741588831036686170973740782075012881813204422199,
    5377821428048395850906327647787251041662526134966688,
    25768432294431813637146299444173549344091356583860675,
    12328623034135133490615335237435475286944759382563152,
    6564286074272262296017015589620075716464582318861888,
    1328690752371419997796352460507628298862877893266365,
    1267993610696251213791739271427356249892782239196580,
    1446636610578562217953604195110562946936899,
    8090413755612138873444247553975897792208351799507400,
    2698746096073923421583942140000918816442309240601221,
    95614979976410915042329177065043459093951,
    1884481450713126593989470426175989557275172398133175,
    9048609287635503813929848538646971218476136195387224,
    161325850883987851086817899976048891463982952682598990,
    501204676151115008824312239077966646592235792209439,
    2278558891317662677134536080264962673865679725674095,
    289367820485944161195924048593218837036784861892111,
    537863313242351801281104724122094504541010,
    1336572424734264174959814792209184306474578757034038,
    28262132210676534432248401681281946923772714249003,
    62211232136946168728051032137374754392921980813191304,
    12305899286631084636219223357125808167830070377719359,
    78823834502696280502497906483121423703209778589147244,
    2208741613841223605449494438016158710805914390047397,
    4000923231498286959726430656578092954860015955249453,
    530806650864774755752807069052778708672832676837825,
    176291879221243422470047408963364952641636134629495,
    10581528894047258362848779666271845142499374405949,
    518812395505890152321691665047565346129152285439,
    320489863692347239422756630361714297586385112945976,
    755861418378936121160995518681023215173668153645063,
    4574276370456670512477940297522586454977630721267,
    217955478804956215535553487992178442647700070118301,
    4059354315079289942671302048291581478866650418500574,
    1329217782106887694476406929653514039824596680369,
    33222939682673664642094676700908662220089008432980,
    100388362483894349033581885501340661860887654643482,
    3648044109061175528207203637186568048966064441950,
    12544200667549191620238745152217609587327399340584,
    1720468763952949847356881803831679407342235080902,
    308196290123028806614906269614569362935151710188,
    29678507229963644782913079844471968275511033969485,
    28212020767657180848055353891006732799638968376952,
    12191513929828097612654367065181862182198685901738,
    4654821718858272613098156342748070174591617775556,
    26546300030940455967072393514905532232899227725069,
    1773520260220749422102702152080461142047063365164211,
    117869231463115541584329450538721732918123625628189,
    5921091427091235709657360386001205194777503420345,
    441746888637217966685906786163376934342562700718274,
    206539809072384517709381106799222563851162419119213,
    245157050207990954544413222769753689173142898051599,
    863763599222342314673434118555832753152771435583966,
    116749576843817488842250181195064676500718117756630, 21881815681051711779358262731066761868247,
    7072292021711249698957628835831232183894639911,
    26078521515907060789568906654354339047474515578085,
    38998974941179486846524739213901132168758063755899,
    18837917941438219626829796218763348015072335251002,
    3866952594536867869983010937300805092290179967651,
    12187214471092018985398587195284817888171151890896,
    2320571768479563768198967251638230413818353708848,
    2857151512674848733882139128146979929793784779296,
    144073455257378513101983240492780670377762479059218,
    498861670419888603683096731654587146432093785750428,
    49942401792865212527924317505226059221706787302373,
    1134800492139204101915049636619406750671190310950,
    13994772617700985684117035089190374174697529119557,
    1490820662765455376130505911189111836152122416675,
    439485089611029538123207917042243987968808299040, 8574934147135250598517339533985836961440,
    2347792020504649156459095193184438554883577218629,
    17089767060581265495638328226155458775728849210527,
    46788657905206625148803110814960181705275623247,
    550511220113084763991083032144927999617388010118,
    110234119333528006408829627039236450257192880392363,
    284984209223552351021482148856754661370035280986699,
    1293045419500842680022157989717082064161684755558051,
    702818764738375567489476712467638051963454771049,
    330229051395366561023405083632235791477059594218,
    368863651261213908078292339552209412134981633917,
    2458044060638145720999868192778613530547331585013,
    44263558634488869020053475898357490356942783543480, 55144984362541929110163034787429755442729,
    8072447646245007078294136225443380659465416902,
    44726823709475903549034076425264352692762780299, 1044460393507699102716595744174531130194,
    52805525393143306701691940219821940467148123635482,
    472951692352383128885139227461377369658015370440,
    6346322586124548683931836727833753249994013427010,
    641957390136316842065185772301451223469893023630,
    3683124683197417633290782503886430613043698803943,
    91269868976384498312187005189024967942549123193, 5076757235889877642494461821287472499799,
    571744729481164300319407461722133144408616644418,
    33294942159539524509331960953577689087766675395114,
    5391475482413915592146084071234603069766797699,
    4370779501255694230751330721268285136524680488404,
    16032572469329064449723337965847066858393244987944, 6543285358740403133470171216517860338497,
    16238784590419950237315283722333627131969282154,
    7798061318186419487685427476158690667785090260775,
    523129562948409700996271351233068868644567131904,
    12782037396800532268678932143015953236994023383172,
    536919349768170458008466228820970191556619703215,
    463217177036602445437743736533771572338571205794,
    113964158950241562645206182912857907431086442705,
    134081434985283706772367342599779729320515903297,
    1264241605788209947300855227915276033636872184805663,
    656716164822903145467420952571447425101993108421,
    280840842675183316962059202617821950100254929842,
    339051966146095259845495170279800418192635704008,
    14265220650309590375755419300747679828802788816,
    25149157518251689474961608324448666266752222251,
    1267586346302281247341558936317572759425984248689,
    39550476484600546428286449508229020902625690021566,
    511281904546962518353196221478999550835357801424, 179666562504471542665160127592747497548,
    8790618160316456222710952158706368299062587562,
    181496758019798290953680478441977267841905073635,
    2765229962678402000214958699406148839656308276,
    31435506669804489428800348275104360833021041163949,
    8484431950488480858540852469305448256814579307,
    230873455170341884878900704812039281201865643071,
    4641139355656995586086330095324635337987979587220,
    240513789824923171990498653549820399982473773,
    412702762598561780989049543798920784312535502131,
    2806801822323889134102730942844858863806870967,
    1826197006855223674053161934126140300845718004532,
    70004691024960712940411768032645824478333408787,
    35793584260421391993667046728302149007740648010,
    4248274698355017610828367837841510459009986606,
    70666265701759708019743459630736643793032678879027,
    22740617823804779143768825104688383173850153460,
    28383695878763544417223227767163423736453326308,
    501592959138623019659305780198359814913148320976,
    24503395151200896258287899950594731851689865776,
    8593244266122766179931107871890354277014318196,
    139031762006682701130769385533989407846769654591,
    5236148405906802386164260545916406019644468842,
    490587098577243667785667428692541098592755214141,
    232025349036110738244321158022576686774724981196,
    6211714459578732677340990471136595594476073055, 2710568863444805033658376348780444866453657277,
    2566877508375169677882234724196393399346350497,
    38248336152281674450992033417199352800860827463908,
    5266116039433513047778272679096847232176012996,
    1112694093400136085519111650342149302821033880599,
    183117909440424728664167386114580378925050432,
    948962208159884779759301216045587848994681298391,
    104926229324049433663798917781626116106763133090,
    4279300371302855956486160702663867411215491500,
    173859037541469096166112039148198459279019662452,
    56334555094720947820582466643495897054928854778,
    3513391096320323194449956444504217982875692189,
    296255334196051885250849746827032190472815266367,
    135295705540799234838810654581760840050749884126,
    25450709549024453267372594092532319008805353629, 134669031200016876597260545344578455409,
    2214591163192647449760660812734271997589, 381018627793572958835246488814378465343923286395,
    2344012640640719468479684820255380121194471, 17371849545569147795997285602723137181872855395,
    2273581290061422988466889946671026061723187437,
    238998466040687416704626487002915341685885905583,
    6435749337344428185647830457425185789779459506, 1581175294950176991165403070217164278033640599,
    217509267240558008138239872415194015569237057,
    137609339851245457438500123516186009143990217587, 7624771549787423379006090757896664470,
    164436503210652733687775787093245160892096939, 14772474350719486178456256778418478995039992154,
    312233235273675088731256181957159076903367211, 4586662969400088957026305803975161812512601375,
    19769474221597098527857968444481526723416589566, 210042481473089695464495182805291710396589123,
    1320469543372188810830295808227787717, 3413495896663863610143737548463627516005812206,
    18110295307035163183423088753659516739754816652,
    1409841240456179916782494349054528217231932569, 51723580999970294103063276308905174278148040,
    33657570180514157794208767228370330859356351426,
    70154404139133803433277005506720595667790457639, 106010890641818490626597392342876582111,
    5508662700357923249787107979961168287651217794, 404478619310876804918109614373954570574980043,
    530092511103331209299267755185670121375734671, 11053846663051784772848897402700316836833137130,
    404208982976126266273404037857068240566374085659, 40483535915608514600168716604000321922427726,
    85129550059359730017326799853383840839373706532,
    14543839426634605630905110943752114854289329363,
    1061808466503966376841335876580115394730548972,
    15321390654591748360741989124918543362271624951,
    19818405033206275228951642542912619427322145022, 153974877120559034697726071263020388969682257,
    1071360680475327165329868968951002842978938609677,
    10843445062049111498250544108865888043105582188,
    1646995786648295346799624182505708977277698529, 4833098633425624226601378837787143217255329930,
    38060814150830058827199453591161813333983773049,
    8382689566091200404735957939280078370786194919, 1377683687906159247392985239224087911325142,
    145672128553004505534768665876223127009033383, 2079686968884441095757182577268050362353062733,
    108960172216941694382684875057023797609251159, 10101929433574230473275293909547485783727224023,
    117757562553369054733352870928453916176851, 268918691391673723170142503800902147701818486,
    1057597807696906440691533268376535235119822707, 405398926966584134580555034438679328837396652,
    14876057183248944886704067580816009032549444370, 589463171594030196061194797084583956774472890,
    2930501296609065688017906247957610510251324144, 4408693701199381516936869687073021,
    9137527680619198576792411364875446957481727420,
    143456666550104063446968834541823645590198616632, 14814084330896220096576197822754099521,
    24150884114713535006171991502336374358062217282, 100399777663047739435264510640867448641455127,
    2676224669258596884462547377362336791827251546,
    23270551859491741882652634210930530817390139412,
    1868016859172647213822991581434622728606429722, 664327801465580898000992089155205686810198689,
    831523490965323484373443477753919144419312975, 12898123530326153995195698812827269252077241267,
    721225693673369995326394384742965101382416421, 23508040997573756458653101960685781912111193923,
    56358674471530773933046447324948116369958792, 10069213804440183980499166531865825795369172491,
    16757563673487265643429840555858400410392185973,
    8464229818434089274319277195750498642171276453, 587121251525171215874925408741254493651214233,
    2493957472580199854059320025662296622850178, 8875105181087843960914614518555796372236411764,
    7652273177210636362827829739477036147770323, 33583752536044027076019320331475470625601359,
    354577128936569991318973541035256766294074891, 16916409160086031654399732073886699412456306,
    122254775519359196900054151459934420, 606543228906416711205140699768339920,
    1110427468713552790829855195493368278697286, 822232125155113630366526726315246530253377478,
    3258312595365077139722467651340401753599170, 5812383848907692096790528123079793372126410,
    554959451181507621744184428884619598813930475, 481602762081008097688775348433054630559605453,
    26938671857684130710249959596732798651502209, 67077617684798265947095811583447216883167,
    7755127648870277711666915576100270313951287747, 380803656339378903871063652309836388413588,
    160098185721388421059912617294670925044112138, 23161146439429992815483919454184030061081804,
    1413450534972623645383466592790307224349034017, 276725167147245602396391130076757625790,
    1770823298400942273405177451349158541368390927, 25075980322711062857410760228187640572618213,
    1314697055997905631374486699553320469035094784, 393566303254448692952810231741014597187084345,
    3793544837262683698929720174189948303671912, 426431804852190922397682539645975107827681643,
    84675656239178794712459289739859751453658019781,
    2456366763906142988178654384383478985836266923, 45041911559326479466464866252611458143648703,
    543195353078364985095475925591958976997882376, 2350103633645493621407595121039486268999091526,
    5597368332680248573161126361905538409116886, 41347428585496605964045594908140005474527626,
    12130690759453951575180750893886542151896236, 133226216017663585152819637022330707443870451,
    74442256472867812357159412492583965124876830, 26254822126482869112769376115612694424185327,
    1692773298757208050813171213195943125354669, 828434674235636617388476514014162638942277406,
    79542991028550246477775023422512360186453840, 277836800416746087245005919760946887513596298,
    1122614150976158721972988192276146007170835909,
    57232515220164678022867680918995030998920970991, 7160982194184957576941738952678891651640009,
    652072676670592504525227857722648045187993929, 878073968027143495532031642773667196589814928,
    1383201548333778767691139050001037008430289889, 2769741038538079780970884567812533070,
    3830647599494307048770807592680968826934442, 146573515323406281265899571973722042608757004,
    104355430324601321588367263187502965971299854, 3452902975133745386934780846581744883234025791,
    8225029568400511402976091962022531598, 5851050448834315819059916525605419267095113,
    28047658164606761052728499608245762475021879, 32768866282137019270250167933590427059851174,
    5070264863975096050799182469205261463052622, 662978177228190349280585997414140694720217,
    291733328966361042820378734290674366266343978034,
    174733795676785123483613551974179644026245375855, 464532175065825353471985896351146782,
    4634436792017929112931936464503453115836568577, 311963018341524721525392818466950835,
    54581510970213215335157838813282761296502392, 350293574970240315111824781869527824913021516,
    6469627745326672389538540964505527467409939645, 70502412230430231131408313176803773727774,
    87140828256255925041827946523121676627, 1307530893180821843871745214129858228634135169,
    196366901506947986936629689080343159250813434, 284900835356731145284405865559705082890076178,
    7349669151105728795362891106929635824305977, 45631738017921720386717943189300403647089853,
    380695955387782240877204861297774699313547142, 261353103224357983743399896251665448954638942,
    14241085150828982665621289448274388743118334466, 67932054493139184425554560161303897462496238,
    4916992457345571645453132385156541375656303, 391629754537674210180140225684848195748612825,
    53721619874808971504950368683547042060682469, 838014454930527690395883740369824145743957,
    199188325833988394768875161254133805461131926, 1230021221954890835165202594197954337290761939,
    299583073318878317888640427394639287571950, 238822951825550785431718446530616902443315,
    4652687921951795465240339905272484641388562433, 21489333019573627237303563221790278975764951,
    479384363576958100307436098536418280173718, 763573211460811226817295436003340742,
    2943529059796777459559933449088452952, 212026182963456571283729688804161306,
    95936414334395832592117811168599493, 449854834808401221437054951620505526,
    399141854610149468849517299614804094, 1256528085571626664778447414,
    29348422952153695506168327882205079, 51977327950358990862871304135508138,
    298775569384344046576273597673802463, 2505276700700709654711954514387666455,
    57405219491619112750887969914758589, 38083555055592904374210201635541817,
    40181174996262532468504405812409618, 11721744567135504451181797833131334,
    128374092890665510949057732781736482, 58810518943904114256831641958119777,
    837164598205824791201634304149873979, 15320257104101428490009291691942518,
    3987313171185850702387604619670009, 19387931154437709024704840335994813,
    6326808078489075175767452901923524, 7031233407143704300929992756834670,
    697170577738617395314974743098099308, 1907089148421568708335626352967281,
    41472264612204324049501890855836963, 108216560472814414756303994476014195,
    3912384028759398961139131462, 19780146508769756515194967126160823,
    78368760127673252968531174528770200, 105370413519020945730394077098864000,
    70288423090836023858634818896213, 11535500042837902240958542867169906,
    1101201967823407729900271527454582914, 168939599570650667347675411,
    3002099409175680215126930702629107911, 519994197651965164850672915711578,
    72260058457918648423591547408545342, 1266147990450670021104985534035778325,
    137531366533987093766952961592141020, 18365089496239201750463943785609338,
    4654408662256770468697937756151960, 2604837494694273996374628633806454,
    31136781553860146764340769531957064, 119811780125110344458166958610655621,
    1151395779746722183348693771826060, 2212588298396062717003610074,
    784344455750950289914424497593053161, 12646108098361194236795591385718363,
    1249087203021985948431759355215133, 1347123296366354442423376603796302,
    2418440187294209145173616684256810, 2104860592056408521065300934481427466,
    54670954754978032506148211762173315, 7665324544789529595184729816912156942,
    1942603322988727595610013183746943326, 2440320109978203895838894367018773,
    76712169802095831595428389036605667, 90801060292369467374920599386234914,
    6665497856113940034385238873138125413, 18818932198977789229094580791709716,
    724526481629494944898608345446545854, 36272120231303896690531506315127785,
    1895103614179702813948550332395578, 2400031861447342296418118215547310,
    56542524312795407378493860274260, 43905525881746999508283534477059456,
    40922572752221883483946539496968865, 3719314993805695510080300173440739,
    209631083315472860003845325798542044, 422438299817419892899384606585545789,
    2507823400133815805120945838859237]

private def block27225_2_1d450 : List ℕ :=
  [355408995143693992891761293654759391, 2734390119111239693228272961886262436,
    105091200268691922686423346348313562, 2512526204456352825126411552911982,
    3983890965083028011707976831760145, 721808616088456413248812205819283434,
    41928780439041837070700459094417357, 48417392947977516220634375335220800,
    72035723162055363786946336639784312, 11127898326422176515323030224251223,
    6292765463774607577548383462810813, 13798431513939059109120643815908474269,
    36973338004262172660535138984538305, 229572043417351560967864914, 91585233451485080484051251,
    19627184970174194014539497235474565, 2715609194289765696070307127041866,
    5894692087925741570113510266919462151, 9091737956802390079133160459725054,
    2527642148127982650722678762859766, 25737928844806358658386665777507799,
    58187834135550808567997076540465, 1190683032476371559458471428984356,
    8479305669515050604230854601465293, 55954043083246106477920078031614654,
    3583043747604608780605425291480580, 2870746357780535442360101407680079,
    1444368649302231621241228082903165, 42188874932185164315338751922194571,
    23402926614031221007240583144633868, 24781411282078335890598286511085905,
    97693732890888814418858188775979, 369384011152623202153064835784830,
    2008911426483602476654240446749556, 1537898048739744994551495101778117,
    1392853471830910898843804819867747254, 24576461400578216349206784655574639,
    32142124182837759180248242804468372, 5185642514694291162422479591424,
    25601415738084453893726656231944138, 13295629395788049589423689407891691,
    1900479019254721155611008798663825, 4942116130880119622114600693093731986,
    21778237547299780426108158052808269, 687285386223866468880641114890342235,
    93606290098636779535555141296860, 2110122986804737493951307859090671,
    49670551382612622552357102116913957, 9312828781858001571853156772346114,
    1081149366990561802813433157074458, 181241204039093055858739527166013285,
    14328180401965651970133832339203584, 160520900374448296585714334152613594,
    76277359485666878607083147632863233, 271674551527261778484669120004473327,
    255756143854869933189602154970984, 756465328279430639783505710920263449,
    383160841591962338636227222640628, 9468441055972860724701720121266225,
    1278012244594708746391838196581162, 1374349803076225477199211004722075,
    912084080457564836667378927988373, 402067084140081825784876594150009,
    22686368205727665676136290853244835, 125835277020342054937761353,
    7632713271935901494572359905461, 6841971568095568765091763401402,
    50604844251859618616071446545970539, 12247836888966336632123628761850828,
    26683918600589009931771021199895, 175570668051349421604335100001145,
    850967377640110304724341166901679, 2012473242054333290789964836910234,
    77504872437335982026113459044610, 3219628269471378414319870939204310,
    338018744191178647416181823429338825, 3669713199274812711303072647683879,
    971289339794340408575498700156897, 30347022870852262464114957924975744,
    627172156090700554492941644733183, 3853782179190613640351056173228666,
    2358423276165058070116635081578932, 1747339594889784459210512971382095,
    192802413481732314378418862773903107, 25049676422673497857516881388026707,
    235499512706536132657966411642795539, 2420165959582204056298034577533162,
    235605694655324340969362600492719801, 265490863843607390858796691087466,
    6704890168952651597534945219980586, 748313033882674743977416720174247,
    55717889904960005028440625402561, 4357407650464048193451927430203197,
    35018449445798618101026342486708385, 1040649827358651678147824974201852,
    1659217653593584236418706473190768, 729342371670989182490593223625,
    132882742263741992533362150240441, 655326042883042276241913891802809,
    9136591005325544549697188204506959, 685873056482332102324933277539839,
    78515494545611956507909369967078, 68679163711006306714237959894532720,
    5233134468995859859858670481609797307, 145568821301107661139436380308682,
    343055483740544145927673161789893, 12541529662008299144745711934113,
    157322960327094980898383871281535, 5707023910040261926314452215401714,
    583919453006880558657943801617514, 14314899408197433705752081014090845,
    29977786715213176147145410499922645, 22480842692132855988071683088167063,
    2596761443440891791766899951142116, 309568684367588445044179637829659,
    808362530699975023502969807083893, 3142843604099609297293328110071949,
    12937983682119071162380527210875749, 1073686759362726371304510769020840,
    216149913481950912879325316902067, 290879290019795454337229497534127,
    207615333512814908382940391838685, 1214373366474710692043894919556712,
    1578120950008494590420990232417973, 1665412324779700630706243033152439,
    266569087262875627688395555701174, 19304182329372426004937398852407627,
    271295684104091729628903377280, 2017255197526614614492943160559418,
    682635399749165367447296537183091, 30948019940901653744407558954767833,
    190462748608738110438983170531527, 3861623806554760711583360209058962,
    1305048429499173861442480061859922, 398940432471775369326823261235932,
    426543457762328424004359986137869, 105656717591001918052586815433090,
    205876681519294728768925536440926, 699382190573717176365826967048068,
    25139664455910409631315161003460451, 30588340927702966897922092785162050,
    5770179724814837770539154177281534, 107598765130960030163226786868540,
    805687455597998811530014371857769, 186962902851421017302508339224776,
    42195243318947649926263766910152, 342852867949931147934363153581198,
    6039135869998543152234194724092, 7421644140843194203534858440555614,
    904918106224758183557701497291496, 9791802355181487639792982112003053,
    1793496138106987991627863980549365, 35872639268937047309338441060186,
    18832729292752968235604504102952106, 15878326215194061506965706342129,
    8310521025208060413835361661185, 2058774965852721819867378296177290,
    33103204970082029857152823739028463, 495038477768907966912360276900342,
    357673422793321272654187454670426, 527861786260089835313189826586333,
    1290762469302518766134213652821321, 26472863965419998482104839784101751720,
    426588279051818386772548102632731, 2600653159488705756499719273561722,
    138877866683314116231497187354986, 1232560414436736177198856248150183,
    1323146631619412857690452018168117, 1715796394324471273905864538080550,
    244319509757765674034829229936356, 372023357242467866900158661972869,
    3290258813623821360227440869932610, 5565375624841899693456400899257259,
    588597258270551452205318980100143, 1031185568808632838009908790256745,
    34733131382938661867628392715939, 14623777929357271092461528772354327,
    183822878185648263776572619445938, 10095261933306577812854560516987,
    255420071141085563512994023275966, 1347187103238583956338508210296098,
    74686797648735054124791713406000313, 1173711585847840315836032026951813,
    32623678697351675542897252577899, 36656067669405168255456280686359639,
    141635751766148099191396785900247, 404994363376008710150416788846797,
    285488954883061332882217319679592, 5329309015492452817603708760663120,
    1329282980453281438154131327599964, 1008879775363886112996697147051331,
    11606413302515166153187804661442, 114249179511032058595298202330792,
    3319411502127250600664017286512, 12835853665925863924993440712654,
    960454639122043975288095884738103, 1563449695410694336154332452781245,
    35475875943248454045217183594907, 86025266750566266605729676996982649,
    94284532540203691809295121383824, 152736669216085102018851702536269,
    1352486567145230720764060196725093, 130443828181140469366490696598073,
    237622512394456429707424486358427, 3039367941416823778936564,
    2246258263774192170394242251268355, 13412568959700770814902443070873376,
    4461028154495342867790290394515890, 5005252278569888889146547089678442,
    1776367717708463725635976505098, 83694586520564982927707107801085,
    111717473301736418146934443888991682, 37839393118902157633614127,
    1071057983471387974487603663034537, 130419731815355718186606198725305,
    397476680564376763573918265093991, 2922890922058955050052030680460,
    3556673030513068805553945708171597, 1090181427503127653340590949585177,
    4165564279398644079043096816942318, 11672648288602145387641431379761,
    29561103471812970335895552, 14398389110517309181678934818668,
    314117389822961890343949713820514, 937582616526516713159020022776185,
    1152858624871480258507954662016312, 455905427528001322795033898191846,
    297772345761221437697507590329175, 77777215662768581059250471222148,
    105901472669397143004828964287496, 15793124442164653274446336662544606,
    991331351507107675050479595038131, 803188278815046534159092949294,
    2815641274556847318888241843888032, 1145416831389588353329046566861426,
    482134942565978167671738675758343, 1000704284452857473967971650837121,
    1549874464695520128351619146654733, 470547992507604581577277918453819,
    961595621766571941388924927739497, 1888107172889372244491166390506198,
    1005837031548245355814728868656486, 1423177785194734822217200913804998,
    3782346821706634430826808517480623, 1376106574193924949572039672533302,
    115957127055637064648435400930293, 9499784312929288891477510, 46315871074322661560549227293984,
    312735821776461853765574851441741, 3809196749664256532399389,
    415804297797476654783015197598258, 319272057831162331159489194066006,
    894750614342228297279575178476, 641515425163266623332514911108986,
    240765302791078822756968348340467, 6179368341536584465187746169484079,
    942205202830578242040127557820776, 4371390551708918432878655083131442,
    299490857737286576233337394390310746, 828795624112684321210250032318042,
    258116009461775814670806970578860, 113337506417836228849618934,
    83741147903434264222923595248233, 499638056384830651849317653762385,
    491346735573187011895331663866534, 2237526935745496323006255470352566,
    1287787019606841172409515703128080, 111355136399430671831962840026702,
    115627975861387308244752937521749, 19770590860681315040090502376241,
    151385249682957621558447159213690, 5422049487675528012153129843980964,
    564595417840614819267987505278008, 44862400596064693475717702,
    3419521115372207981094550894828330, 37750457676713980259830469399569,
    94220745368174181837706113371234, 777669304449698992999174,
    116459931442657702067947234798708730, 2329225897362439188318584458260025,
    13713263510430157868592348485782234, 76097820537795110856529503591660,
    59317124178553652344995500148190, 27117531435302326577555873121037,
    809000143167353462335351117660, 1041412838592150619673044615559495,
    1270778077439240082092173382710199, 284439716205073810401934175815033780,
    840817356987233538074529406611, 511712895026088749916804930012757,
    221285241868783529525645901318, 1001062199343970290104490648726809,
    1717206197167680753146737889388325, 290171329598686482987218240840856,
    2960729256646902959981007938336267, 31678922024082534509844788485961,
    75482105442624869087390910624057, 44813378519473123991804705490691,
    861291174551746753528984754081, 1304887174719156316933901412020904,
    3960847782454625933641374699077528, 745962741349501223561196352479869,
    88239075339399509199667341068681, 7491231906733107313711153664454559, 235934284419781842675781,
    19049502171777924832369607002585, 50985010028812376347846551126279,
    542990602607781028955668383118188, 3997879211203799833557892047893, 20902328165648247629812462,
    231117074819865931060805873662906, 3231297185382526597579021,
    497615623963258451508862645752553, 263959809141734260974589847768,
    4324207326422291928445222229794, 664064051283099560127461154,
    4126230582481977729200141575305028, 2060258402711865477619465390293,
    1212384359880773931085880891611561, 156417741315403252931515837719450,
    274115413096932444040968523052026, 21649142664339353081630873786391,
    66812450821830505645022612402570, 4163184212111946390072772138118802,
    30521477208526537895354361548282, 54674548465809782053427107273517,
    69389149824207748342279216376749, 213099182398405355297403172248820885,
    79944343348453733957843462188918, 24799790915901040006986583033092,
    14643588973498135258895999010114413, 393388124657112576938683693503586,
    1112425591129440429045901944804869, 4168886957371892384656981527681250,
    542100987953369751609985303413769, 5526341915351183240727392480592,
    2790098205615463522384747126491, 4041923628470101316942434285370,
    751340555853049095399665767698, 1297708970782110132487039971076567,
    74369711994661234444772565991476, 53829264086544633396513809951790,
    15933513952081858676429789515872, 66369346448423203401824876465780726,
    420505868006212427819789500123071, 21221159969919513953589228997632,
    121592613198321451841975464785511, 5795904365178055950392725673987,
    4634236282501027911592395863770458, 22034103750802940266374958104558,
    20023796489679632862902193723050, 72479199446744723040796323545558,
    5545801385057147184318812067721, 7296396676525207193296497511674826,
    6586732462465115762152486743142158, 74802007895419237406260116934286,
    1425842942692744982366233897156, 8620527033435553698620715194459510,
    31025522317851125862721313, 493344719160076167088317522207142,
    810168219249892466827226012391352, 1240992493046831860534959917807,
    4131060077914833754940917279872, 113565664851270353457377330, 8944105323375302936321688384669,
    39754920488028638888525707586214, 1027161137454302123725167039767040,
    79282883115902453445642906747506, 15943561964253458052210497864969,
    2927557141496650169131882016435897, 8454700080375285889410345932173693,
    134460105610605146108201012927756, 191295596792023638018985446555145,
    1210257589318468738315952993308857, 598335927051834940525728220962874,
    7662539761210429566152145465510587, 37840502166632011577803758560017,
    1050935457070882364687472087581, 165715326969276458779719862356042,
    169502033749048182593266969542, 399440555624785538589846779117212,
    169739734966865303037361337599670, 9135347163248503899100338652037,
    1128636990257500722502613298908940, 64989773444989993959721614774899,
    214045831842807070042453911933669, 2827574991613188884021350385937961,
    21859970226885865357017954614681, 45248719441164366186446924176601,
    71855539419152317964243605404414, 12127689050419717896312925471894,
    118004145356452802091137288451123, 129120688735071110006891414055369,
    5682218335053187854369522103622, 44296727815890850348612315441664,
    473014122750264368741756048233785, 71031826016797723926189831618037,
    421237683462419243588058014885046, 606980352708762545985813559764,
    376428931401527210431551466330268, 244706007420589194246873009397,
    5466961024667618318892822767195253, 106703020159417081910308341116626,
    772656112262558008628517358646545, 622348920500141432470149971485454,
    89144313679058840500831993004285, 9848246684923387436016391927698465,
    24905313203155146790090752508, 7219594057704396069517198647022902,
    490327511158926004521654619709241, 11037904346707309535326009594330,
    2601544355257207403321198639589, 207728959217266019505279770374743,
    79664052727511423430611752262850, 189567782570154263279704596,
    74907752133226673814217850443476, 7373012273891945778355997552619,
    102546396181574562470275759581325, 718854273374733502312868663583781,
    7057817917653896357381909362507, 12001877504202944616611028150885137,
    14033793262091487422315090836718, 744081406413956497582494141492474,
    6965989724441069628288369138973, 4431696300566187401151286816476518,
    199583005161262959871348226379581, 249180360281872216526230362966154,
    488951130847957013667233691642, 35355412788920330403004949816614,
    648225431467467151752939505601672, 108032137317238088985557223438209,
    77082081484575338608322836628756, 647334332696174721632062021734, 9513516311907285834620256,
    97806396139235743633382195895174, 86640759266899174458423068552851,
    6439092194815765101419247582995, 84534007573533143004776116211661,
    9839797524109878346898782344166, 481497051057575707083996971430422,
    39272209761576695413726679150181, 2855705345633085506887218861124,
    5553188979207421775587950872, 4727728001775955719636200717246,
    163542489671147923211225450531509, 215805694934764583576336567427412,
    95170364117202386771513651832, 10854003071785826109793851967362,
    4935161824209866421827751652517, 312337436307698262042344461071971]

private def block27225_2_1d900 : List ℕ :=
  [48995629655676862509945422303709, 47158465077448930807730673723880,
    20011336554461165895424444212796, 2904055101515896918554348770325966,
    165278797478122033046487460628678, 2216669426275359078518872,
    210422382599277569443971903809258, 60673730338268614149642476484233192,
    2954027516664260723245844796797, 25083681902231557003411851039864,
    10652528157793218198145452228278001, 1909572827476113973823227980415,
    7192669412529674197843014182055, 447303935621525367435143446011802,
    70481197203212369824236657110817, 2480008836445872703312485134965,
    75604891815627964678856322797026, 34742275095606912419935789071112, 6950618142710170392997936,
    324411122301851600804381100833, 733361056943250498633532933765559,
    396688170721287122583671267039486, 90317005401869681683224262,
    249432585171738404915317434554712, 51939233169321885035367222970206,
    144851974803593347760803291689289, 6238923709903024255065313943482006,
    480634171090597120466597090565215, 33810477934210174098764868555134,
    11141680930938781750342503394122, 527144559179361481925028647809,
    5178529463148621582394500986373730, 113096835328253350000548917146585,
    2879482928759951401867652561460, 8890174800175723690637650935696514,
    1948707773295315750118972853328696, 28605768024865964929314060781233,
    7770362547659725247993377118968, 1419727359975853305424050046658225,
    1659984862664206342959133262432570, 4019289609788181149612989320757,
    20570172604904290509362408933122, 18401595777318559276141570409874,
    1065417298513528859563384555991792, 4999515405719746498779272093994721,
    37956487913696214708614335783281, 655143364455131390221000357517635,
    30199393853497777102024166057059, 270284399182370108838892525230074,
    630969973159800101163495123367, 690390952218409011378492813789621,
    138977554137447443963547806083293, 225070961170473214252339101868,
    34580354641867701649491328808313, 3386190364235259423593162195004,
    43874303689720753545311096985956, 30828735316121622611958555304300,
    10228782643948537181250384999261, 19919804677004334670460944525591,
    3954253118589631692587415788398, 209067385865488010244117294356926,
    9801818461993747369866867732577, 11167103124178128212829536, 126898982978807188184808469578128,
    456272518724654018541878454882385, 18188287866574310124160703683839,
    557180301209541941365539408159493, 5423794499777014940375113257642,
    176780266304780782085798807790586, 6384251624314338225990320258672,
    7460856473799956942412082219315, 1108824054247001013613497, 36940997861874007881645894027878,
    79300112860866403105322868584322, 1418278036135019191888629294993,
    9893066908770971963426904824192, 132074177116535442740800588862733,
    555398094875171496023823239648, 3491529739522138656232169744725,
    5535074729288842640655829534718, 14776997801231949269231379848637703,
    244031757350950408294272908233, 70068320566785441566412676568743,
    568362921483401961296636751109732, 94158180246923870938088595479957,
    1982505912608553660980443264317, 3906943894878217647080669635955999, 552731763887592895055645,
    2163388252367244145174694428644550, 8627681943658936206507645250896,
    15573790989736728439390843157963, 7048431642838905193820597910440,
    7797690297313619069130230392822, 5971826708529853868704754136, 6806693831817491808396036799183,
    28208891733148770673095807, 496355826687924672602881145268, 7449307034683137170207595426765,
    29999600748334624888936800688460, 5280435141871761075780293443622,
    124255117981739855283407769937103, 35852626603563752873527433949087,
    662141515519778723015658481202, 9758313759461618408754305458681,
    23536208722921162808018945972662, 112052164812324463788421561726941,
    170001348075937212325199666177389, 1583310234211117130129267143071395,
    336675318978469827656498638167, 95308965678335518774586307321286,
    3838886005036418679240003663865945, 5108069417177345968708832542706,
    241655853509354271234315310281923, 5084027982561042354595189148520,
    2052468768263462846590384051573561, 55720964576479704371872667448654,
    126062162287905809312647273520742, 1218410997562523645791460981366,
    17180858498061589219695067700777, 63494316604228897077164625671195,
    66408669444540912214872865603677, 10522980886562834183333301797686,
    5093217717333345153074461065918, 50446003832141208599486267648130,
    17658972984437783589409005355298, 18658823121490535133241122518370,
    42380888634278290840432652023268, 108584324120626048007945768231277,
    18412944681814356958342403795251893, 23960298078823461057657566104246,
    182752922704236426312792916260132, 3026166026928996628034440456361,
    17259704192096335212008116429104, 35598775209214314694368551437073,
    2685304159556772421876217549943, 37527309870371533225877148039625, 25844530596406235463736636,
    71022022103402609095073880446160, 37062709539685541200152078397476,
    66719103369874269108989211420, 6466121820262116020124878691891, 86086989608819111514745,
    392153950745262782453607597133, 1354185234775706354442771933352315,
    72461675434370635089543680645, 335732194131361641652513318288913,
    7795054064855800109412121196926, 2667884111057825915557216097784523,
    181856910603352302522281962553526, 903480159646280118130080555950,
    3378931908506622761601088404910, 181343390024805139350797228700166,
    151295996353607892437552199697152, 7079165401567179991614806931799,
    37805519837718327484284236848366, 363334900136639684301183286010795,
    3146097515817561083677401661379, 13167255484468783584688685219258,
    298944155699921712611946504046, 705413088516301672519441, 488687511640557823167655617302,
    16219395283179304273749189170894, 18423392328769241576611133447734,
    705899506346739579075082091171, 501220133877113721197688800868083,
    58800749003924274231076312939, 53630546581186508926190076966386,
    42486494658821092914366275331037, 235849211070717861268708427826,
    734151911411598066144885852590853, 60393952178515170595708478866300,
    10447422806162951657293213850648, 11824883017037726804484676989096,
    13779908061193336421495522529, 3239284571064379006351752139869,
    15311881166194004495977202668664, 19565323934519433547596841349940,
    3603912710802648801176451312598, 5944901532893958451277672083496,
    3089107653979378847017490874313, 41192604073500322514528675250162,
    3843760849262789548124332389348, 456870683283938282100605175884,
    232419590540718425612849363724, 1238939651890645010442187319463,
    11838435395045817567412547397513, 302374511255831526342094677368878,
    711169093831091000010974529045, 3486975681398488697679958347976,
    6836227347317738701577545294411, 127081541066418415570536195506,
    265398184469974677358007283564662, 1536871608902485843289279000517,
    12751333041576210080100418204238, 16122190728791311515133656587506,
    4893907412636216922839790667028, 77442496674017281777697142754, 246977595494913033877544302365,
    127729424390041824669131978368853, 3787584280044203797773000647105,
    6458042382131433524434761812392, 18340164377183819594947182985,
    25834881960871030599708070916625, 1398302561481759603639570957733,
    609043995679277276124364964827, 39585572382592726592788961223,
    104744534472316136963961676971145, 263778234668474364800853406931,
    163166762241497069267771375141, 45325168162149026197309388902686,
    4124453204403726898350978108622, 206125334322176537558716088455923,
    86837079532433529088783922579755, 526966760714489567490022882033,
    54573372241586646891268143943079, 128298253107833397939959793496,
    2068978838138114665913756244665, 3580692036609174810309909461433726,
    2121809748514858820358658155347, 589867824236820193600330725822021,
    19447119690696532846108797408969, 1007142119495761582302194785179984,
    20314355502263039736230694242338, 17838365804370371011923299902033,
    643995676175216580443861779289, 123435052399420203417745788720,
    156630508725695035986609833946430, 38950921193163174394141923624176, 3322480060243571486938757,
    10074813069855437988129022218865, 6623891589595439496287976156950,
    12262736955717084609487801175869, 922661333614371175011931150862,
    707389178098562328038557685486, 8657463188607670808284904696433,
    5912728007280659895927202964449, 368981505564387340329367441564396,
    1114701514852846757013410815231, 19271537337997491849890480536449,
    5014651901323221798681341027922, 22909763060382461677402803807798,
    148068133979259228341588122140662, 15263279575614784945549977005217,
    2588088552984590575276437175914, 36382412220598641525332792571277,
    607694721522518203194249636787273, 148970125157333098841242654611536,
    12718993934939876638994781005008, 6201467890704654829386079996522,
    7320200801159881064966380026, 6372440697604106956481642710160, 42062507063852225211986306959,
    16719156619562500261568384, 4254108243514025866117763680, 20559921783315830342500442371418,
    3819249397454574913164503423606, 359960567783230760446503, 61882312811349579462921100002,
    4118469392491558918990990116680, 360609240311979776414534739957, 56018636369173332201943116014,
    3969105687447891941138306988688, 2626985353386235684392048609266,
    237768417107730814651417674147155, 285089338795748681757280308006,
    625251674920248854333453094889574, 29878373586983727695048038617205,
    3449436417325435192981247374049, 31109991615158878095423025965,
    1942822083484677942301038933519, 5236406681480357714717633291616,
    6187154559404170785983421914601, 304717365580461931492428862101039,
    178481841567944535762511589167, 130944083956289499437492217722, 5774718384473687027957136,
    2712334476584064314401290204125, 475509587101402317776554766205552,
    31188369909901027689464486034615, 131376273625747618152897980364935,
    35869289794808307366094571902, 121085523756761999992612281109, 570422094506397930912435667152,
    85337817860612431728021196252672, 26701999139551754575494925, 8240991337660817923189316123706,
    316799248564584351469966104393, 269045771806651056578404570579,
    1548482948122959879186619345753, 37157538705257563160968443238780,
    55221797955253063126346775228444, 10687835193286146508165021347866,
    996746662153839521882601250503, 344106360430033725008122500356,
    2144051828217233204347755416687, 19339149464423558725728123, 296663352465783821623907450779,
    3495354257997081205024206319542, 134698592754228143139469466652, 8785264210383859774784,
    3711977562971157103774044798657, 24403512008007797306253800149, 536687544446215351904975446602,
    423434632392085234144995221542, 357873304358556632401016740336,
    22961185381347836207046217970487, 3544513370985508900768600206903, 1111459902687414852056017,
    33684126885530589282265806636762, 2622128809177848554763595024232,
    244171371552195100459242663880, 198528143037928608553485697029,
    32241802371881668730188476152649, 46319342369134929477253275548,
    565863450602090783761222984861, 214243314395501246027446515254,
    1209450769873465354857882718615014, 6817041770649354367204585924524,
    1364277152919701467006942621941, 4852066392406414045212096458372, 650318413104639606391285,
    13845349323672320588009659039841, 18771924963131469951687226582585,
    57452897597758233260656837976703, 238795410835417635089851049232,
    183370661013096399147736767882, 832448169045602674952843434225, 1959036417981874726006629,
    254730953598427359631156960277, 24103690793056534887297246712159,
    1005585745595624450392012257484, 142505028339449547733416, 145691856405456099143364995204,
    77520108585767305335908116372, 245088476900882769909680681587, 175322155347233613100056766793,
    59435454338855642652821151468, 439533537389658460850404295863, 7059863669864751904394197144989,
    20219706909802428118033952216, 6225256430413003219178900465391, 934559290779513042830186671437,
    3302782935408802111067157422950, 57666440325992412866034334420, 49914594270491195640035936841,
    68872718369772997153044513807046, 14061403467302677782876613007,
    16524426706939521090442900512529, 19393171125744348804723701946070,
    374169243642471214787401429904, 29462525423371621542928456278958,
    37822118184243991963061333442, 3264966748003347541650588834833,
    4586294852225751577463506687589, 43515783283156761085408943300634,
    12960467061905578682496876175901, 6766017262260449748665746987,
    20475452297038699639271592410476, 3022958004538431110680682064873,
    349671686425421324391164857717, 168569818232958793956468120178, 368794374395046462684977405757,
    1813185287839690477568717843358, 2776627360218601915137904216659,
    1136585484687444583523899880193, 4470967559482005891215509580146,
    25440756070521987798784821713489, 8005220326236745632758850930272,
    33546452346302682803075820201246, 9665846406248808670086448789663,
    332494475724894277502573657597, 380302412207158311493516561265,
    31539576882022707645656544682075, 241145340461027493892178597560,
    3030796054653688238008902843058, 5874727479302242026085888164,
    13183629410154541073294697832031, 189205520821690984980718276057,
    383407387601825063683836768996, 144801102823057591639063477805,
    19738957119618600541317187922439, 15940862578510941688102359224, 1594102294323586999920694934,
    3760358832606385055911006550564, 444828151166171856020405, 24562943548360576703594972613853,
    146826877300046343510553667744, 15182376146328795070120632215219,
    3447367723378004956418663284406, 512115142452835958771196383194,
    7508511871381766612513737653569, 320880293309905794981366690593,
    242360949943215503248289418159, 23598658742350505931577967854815,
    13334894269945108320805575171097, 3647703198290062280382839874256,
    152688118085153535461369240786, 821455890621943931942873329283135,
    466468318096955305958304492599, 2912494832330408309732056276357,
    539471485859585639716034404206, 6120485843328471836542490503906,
    193393133273725174160984095171, 516215545681570633261618360755,
    22431869789519649832589672301820, 145589294448460467406270034241, 30253975800296588165020,
    2670482103545748710426822075293, 233150661603319416911145244794,
    2574866797440626115157665494365, 632310178235783934319760031471,
    875670299096388878694230245172, 181723987515353138893436760751,
    2158372606225541363823512210617, 7407230624669807604378453329582,
    823725238735695290630422941960, 383650950159327203041495998360494,
    9493756166533372117063861452440, 34040791154495890794956003744849,
    31766511331109652362330822978, 1794011571161632127575932096682, 213730548382661903138629489159,
    45701516459584678679114339965, 3085357699681469890718215327282, 15187796754195992050860775546,
    2179791242592771977221058688201, 2273440141138690200830889537685,
    2357437665457378539700830503078, 4082572832400955904726694087654,
    5480342630902903888120290977293, 2150270911563710913433082773016,
    575049259420397436974168157379, 16432962945106331316552485404792,
    18250702191144786685782478614895, 4113685313321858552694701124268,
    477269207697971792420794529923, 115225402758126073144993923467, 6590987854642754519839742457,
    6590977260824003783543807623, 509490689158032401657546793396,
    224369818979949185568482703039794, 104069892924466178858268360357,
    21313648497300805983375141074673, 484641543455822369148266533175,
    3160451483406027414808207397095, 52005176171216612370742036108385,
    6427317869524539105377786751783, 3001092663547390139283841983971,
    704935985665315093308167062956, 2208077516169180687412968454946]

private def block27225_2_1d1350 : List ℕ :=
  [7473738335242343987025968466065, 161277229915918439467945996429,
    45066339394558402528366538290303, 40750132708681630147962774037884,
    106528238167362613722622451833, 8996513108536935330213426205709,
    698831932655173062158630338264, 383814996220835567764698456667, 243684989913308946381849176252,
    165328779937567700486458080057, 183943743188327943982935770113, 600623450310031026210469604363,
    45188026018859050421988112115, 685273049063097209520072790965, 92185912677945192618525,
    17937405028197436488236618480535, 2179764926789351709120306955, 8400280921513062282186570604,
    790046444820402564647552507327, 1666253454548410767655580645317,
    456281824201581411771690048187, 210652157529991327731619428377, 97831059209872229324790919966,
    111443787892857516204275625029, 157064185009884038998581090673,
    1132534562664052111325384325625, 12346363749474701702876042754689,
    417819189402526237487334832169108, 964531860467532353607875310696,
    220133798011826671823711644589, 174512339743311632915409443211, 442290374264442492284214568759,
    45633602666937141046403699850, 4583666953247378323990882063, 195364161672738262919093792894,
    11724005580468596435347927829736, 263645697190134781412111550979, 4644387523931283685142935856,
    27428768687717733236397512378129, 49252929084319617006356301846889,
    3137498138042675844374839308654, 530397475428991552923236854977,
    17761894900042611906388375692390, 62177304435417984893441665018,
    133035601716103382363241664021688, 855145263500059448220440263491,
    1163596878039876952602401468101, 18826200184625638045334986408607,
    25856790243728043675126579460595, 111363197673141654208403143124,
    18347981986573880007145340328, 26421301892912896869616589969993,
    28845447105133466613754301434705, 266023088701829472024979926647,
    22518344015081172990383882254882, 184541181697273829645794399173,
    4648458574357501747588956790020, 17391864723901313860607088845864,
    225616019961631221229510753550, 1929607788902179224731685376493, 879721146696097437776860621,
    46433143179514829509476635031738, 21062504026720629328902454234866,
    1709475706835652326312304590872, 1036756820435823938239129036397,
    60530232190637126022826698315, 351375176310897139437140616720, 97360732540530113789213417741,
    1507436658198901466940566727415, 1301079300792631218036606739493,
    8241600206014272822490828890893, 2484122807032609781579023007044,
    17905066219072323889895586237, 126920757595268832108954946698, 38974762055727247867286,
    17224411413646377413943549264562, 13730873867461213411644297151329,
    731980051409149988128160947522, 3539682707220240939186933, 1275690267514110290359306778105,
    288441741844129713345841573836, 68201133539915084690389143841950,
    314943320357996425837763941179, 1207624995549904194005162415931,
    1033143159614702665529369456191, 11033657593347019731057645506,
    2609994796256849253702542140958, 262813848191388506848932182905,
    12800120840888472881579716826926, 212272843813017581433087970111,
    256218709109673906637197511524, 7023154395488128545823811233, 7022801898594194927408000072435,
    579913215515897116885536409762, 4394568652006092023218125228, 17056921541514992387314406953,
    8532779321932166877543235415329, 166868711447807215610079615517036,
    1585510488056112043096218569346, 39116147208786543104948119355, 27315414327664187209914743795,
    11460423632585908171840379263, 246874356376343611919074379802,
    42894869554327786281023904885524, 8832476010934350682785663929,
    1890985901279013384635571937935, 548041417107426565997787794486,
    5822039646728374208045801222432, 184101740441808384931624541939,
    885394539197569741090106389397, 19134008119521642186384367501302,
    111633129874343511887220671904, 10642516253144632740234, 124692426479959134549124236982104,
    213056275518977160864702345042, 79923605463195479879402672761, 333953730431290433533220091304,
    1510139614117170878674936364534, 195818241956493532622643165093,
    29862482655599822299474332422402, 4942324093964868938373383416040,
    2311530880000792790985007207949, 393024986631935409820338583677, 51616957060935048071211,
    1727301358399966254791005077854, 17453983195984731388294858985, 124733474859463684169967016382,
    254895062457244522312007968245, 303329329741259328906646617331,
    44977377989373220797467208116710, 16071195827774838113298781586,
    214353199355818071099588696217, 33952293531386331057714897672, 1054748762847793395835209070743,
    2050855283871242863490155337931, 20754665315417037118966131900438,
    196905612074023977350640701989, 608811050017838594521019603945, 41190682129889428979000040324,
    209572052903958259391426558814, 154120568005425611622960155566, 11613430895131617089668,
    30121793800662194792297760104, 152526979568616594333643779866, 269292868182031729097483789160,
    898360065757842815844888774785, 38127615998209933039673584760394,
    300488346337538936701479735913, 205223470519030766406005812215, 306133871651740812282683326896,
    450261504623535578603482969740, 52264862860083838746787332496, 2957075756227700718018301473593,
    256326754622017971137341512693757, 211301186209425151951199687196,
    173513565277644239533251485899, 1809799562311311016113356847717,
    260810863313262861308058799905, 295410929876216416694281679076,
    1341327496793344031030454598112, 223023264862901437003524, 15787508312248645231684059583,
    30691728087002501861270896283277, 5450672977893042089323723093322,
    2508167737477013828296645254612, 32725559882609225813845296425, 400292878875712498752487027448,
    2094101749470720198551927162448, 1019910318245063058898201361660,
    91132574669946920153660636695, 326310310171095333250447322406, 1313781311823750171552233889,
    2026036423003059154599992912546, 19402508243583947903144627137754,
    1571458573457107359198521231365, 221132635861200888613290737404,
    2742620636712418607545611189875, 166409986590471998052693533324,
    1024228358227030971423971604822, 1591712574630213164443675181977,
    1354292973913970742052764621713, 133619615149483575786226395648,
    183134365175544111545926832928, 34816661864175899134232899457, 368716410689047901015718685685,
    45890879197348239910845203760, 146940800554328568830125074940,
    28069002991111034262593028657132, 863521656940100914370340964953,
    15077112894170329743503893081822, 5334533902013075171603002305,
    3625585181964339496115769999326, 139913041559751672575596090026,
    2895225780574081019294056554766, 26349920048954429055596, 512815992773052096257986465895,
    140345215988801979005901706773, 350970843456246564957032751293, 280906350502554321736970620543,
    20339212829036276537937316469, 70281116840803641807603218091, 186883822715120827152972714053,
    926502928491353824021209617, 92650366271741190663381631429, 294654977633377657533843397662,
    723065352368407545447113668271, 1428031800362582878038448372968, 25983980502836406533000028446,
    1323284753876667341857143052344, 408936457039001931653236913394, 37571272459878891653919613835,
    87432629507550041282331125232, 8562259320285967148740112692779,
    3259865192993572984452423863266, 15836146614474695653180087688, 74549688274287553033657011997,
    3786028586526761808803379328870, 188396490332898849805968305141,
    932934925794295612950202281074, 184777124931350103575917, 2279128260489610749174956673790,
    205549409470787703997509232880, 345812102432358354190368041981, 18137420879523093216419931684,
    1739190146267047252189063275181, 729548102027082757343251978118,
    18723507071253159324894574059685, 4307056566164942826679780250524,
    118115918779863391618601760442, 618810023633266120940006405111, 13888715518647771619394239533,
    3568066106557657542099675153, 2574350684806225266609724265976, 751966688476524973754853534100,
    10906749836357459541470696423, 5645290294041541102637729623, 169570434819920600753445969720,
    92348171305282748023907989172, 1074739255747091510545682816688,
    52267567473915252052290641147957, 47187441741307512661525118077,
    2926024571801756938016389154750, 151041429344548521818743191592, 67074584680715674643415406949,
    1040706499458529722762643960, 11355160586623268152923296286526, 5869381343930312384666068267,
    19504113172932075215230991719171, 115577013443937435065088083502, 948112110504207342153320328,
    9481122975800589204660415249, 969479281976312725906304444220, 2467121314475243994769974920771,
    5890990343984289712017703325992, 370608138893359420624879074853177,
    8937708690379378517197979038, 4945038174314215557930470853928, 13316581850204200196066399676,
    57099849955247021858589291586, 1085547493253082731191673456766, 436243129239186606727010021544,
    1715203690608612306163819264, 1469601312442236037981731547044, 72441688052535321612484677818,
    1812123307241002805660890948110, 116441749896999420198574657739,
    103125696034024281629074564631, 1547959433548988875114690153553,
    1914219427849884567266953366463, 124328768608323222422729701685,
    440002611778940534384440451669, 10536719506583243308881698633, 1820763281376676478851218300,
    35467187375943176838843616680, 6768502708216041348812989148, 10941873847468713350138479225203,
    94077288045111671468978262024, 13829308873543492089413784948427,
    6339327062629714881368086124393, 17483797034477374577973012211,
    4342711811692695421670792353693, 403805216594064646442359813457,
    22129563213351733810579651280005, 1405349709840492494459888507, 712802620718107856832157322515,
    4624175319409073181552485895, 2235371251518252279165320537899, 559384359114861935795067520320,
    906736544082321151951608211186, 10239647431598488376874675153516,
    135326794368539051653514485099, 773579574498212387160993652473,
    3676149439779953626160801061217, 143208627349381982319004415056, 23228983297099570937178281621,
    154931465210617640175472762830, 523194454260950471144479302267, 62015770363278512316936041772,
    327662171956335857380043934045, 292926589029766896961888663636, 114550752368060561346753776349,
    34951447201222548487879944608, 258407484935215983784500209152, 15558087901403182452557596187,
    89512617964596774401152554895, 2141931641700304444525695212, 47143760827861362929667280631,
    130541231053488525722048681617, 16187315861780951973492785261, 177646805050104739624263697813,
    179672575609040439371410505736, 58613914474239022210034462181,
    61969750417087327903330122491156, 2991394468212625366945553727773,
    7236073671005008945693891326, 59690085241136934519260, 6852527168526500047992102906,
    319397181470551884312833691731, 351377021233110680788835772944, 162953637111720041400301852,
    2808265305329939145982020624492, 10412485257555418499114640312, 13950869886692441256725618694,
    51158044978206927872240089142, 374094302540928265153448485570, 29341335470309290493103162826,
    92618841786193268773959681295125, 163601903021903639037508746385,
    688195863734350673356908995612, 1518794467299441747453596310363,
    258462067449813184220083555293, 106582799036878882281850, 750347867407230551672975716162,
    9776922830802462159737848, 112660502308909173154815463210, 191746648780691210051259014224,
    385518188086462350644748582403, 54998428123990691084487786459, 108825053704557418928040650439,
    67363864398823087625147136480, 116927769703482559413635155944, 27169717538352671909661000460,
    2955739097767327354888190159101, 2976000607344516059128153285082,
    21829744403730110119183144151243, 129082787058090109853474569873, 9157305362964791471170303481,
    337900422404165272844798858850, 15115022076626601043672377165, 1463958752519339842174491460963,
    16511419303057357691111958352, 6108926654492047657563107114, 1811046470683864499832422881582,
    125463072080954773227365839497, 2151106303600567603183366070494, 63744503283025372792101425568,
    1175760573791948366888953765621, 277261370493692660401876880798,
    1975269445377785351482803356878, 213517042577963730946093378612, 75899151404451442875817758762,
    15990640969443245816499380397, 243903304743539181980773054482, 120034389474236221704682872689,
    4501810817230132081636675, 18016047527830219141901440112, 128137481371777081182065601280,
    8329982853010184027429046239493, 9818267509912571434642928166, 12227588511418403878299210562,
    144343306782823406953263606297, 1564979699085134715154191545372,
    1585237244457580154788100746122, 3312276912701780934608729934474,
    542639052738595922469296078610, 1105534130534228113954233448801,
    148827429081911268061095533642, 251493265746164164795132681179, 342226066876867075331187783128,
    13891426939703001596974089504, 74522029697808883124629487273, 2096006443457707581650258597799,
    443515019750515252792801052244, 98830953540952309900028, 56506142797027555656472818682,
    450667853809082825260667854077, 3234762052250273282832869818433,
    123356333053044458646860898369, 1334852280866422074478157973251,
    530105247306431252318069779975, 30567606086505447437076815450, 202627074522972564851150622,
    20262658801199383711034188257, 2026264258425962186138000858, 2025896445526642117937926145,
    2025894823861923173296814365, 2025896563912587224131258921, 172407499604053643052039702890,
    131891996252054752036973479804, 10150499919134413125672038847557,
    284257270738699400098743887269, 77196088003089870704450958501, 1361592581866314038913690326503,
    457312515230762819915763071310, 569379616931231028411834685964, 376497625016957542698639065208,
    915922173320239186621827329373, 44783312423430038472730290497, 4275754410079210247705480796,
    2189160824047623325285352134818, 11168235674495470698261083585233,
    10598873508211875997662917638, 609596492989954683345066106705, 9991141580350244564510839059,
    9585986449228074530679697624, 30603230289326404629645397373, 2081418532524102684985109858444,
    87756767522090962058919253904, 28577093952405501638180145412, 4538279374150686230411583754256,
    916749589887930292949, 2454705165701087726079083542956, 1698682135605661248781383034156,
    1862908694189319036647585031236, 20473998124225397226052366633, 29292733539070223743686701679,
    135213959137585446368772948387, 94266650531652357157967582001, 184485825998277554837010403947,
    235989554787585669106146615024, 11698197498270319898414175532, 36961011718234044162234587685,
    133620357372159176875045399749, 143970439671614588836386791871, 143970482327644239587549047,
    156336436577108449996961583866, 150259110173928826739802385889, 175000224453485685024073274699,
    123712592076969419384328801268, 845695884391644890325010915613, 31151056930389356685741610269,
    187803540040447359761473, 150690923470133407383996004070, 22716243959977536922340417498,
    654704509940600756359012062981, 78492628563817816195781129365, 185993462383559909263826136496,
    434061839760271053236744103473, 847860466069303843197074470099, 281340391496344175946072601011]

private def block27225_2_1d1800 : List ℕ :=
  [10345116620688746573296958312, 70389531552099558739552464593, 60044566104455960129815608311,
    49699600656813377768752250672, 290096527642182510804086122825, 7668257791102454717672324525,
    103666297396193244297423949565, 18664306353591723646635059922, 184615969614376635627287170448,
    1909093958295450900908720431906, 126597726973013839747656217467,
    269838644803654342578470341501, 6026029451944311055681235385, 135133013141461685741191320,
    1933673498474676580639365777, 831971689547864588865529361, 1560394080897041288755602876,
    103830549195758706476928162, 366260674230141107264758988441, 562087369513767824624886599312,
    87460119149510080091988787086, 4770842455367222114422368242026, 60476384751385254689733840144,
    5215756378446061514899877855590, 14613128347564681065918913828,
    4426464510145162025459298993873, 5876325147582697938273, 564252023308569307145961742592,
    7733122587047129923466512203, 2090654102908934260914957634621, 2571662474794005861477087061196,
    690116630277154645554884257285, 12184536453445437232840, 271995867956164339775398818662,
    11509172290528988996006134880, 1276785551004691982415172478168,
    3349300279057459104705385657365, 901341500779678742583775224093, 6293935927756079689718356101,
    629356439804174196582, 629356952265809028020785961, 923756693650530133997954,
    79789207602983276759991162975, 18901877591429788879354933424, 573565840683725509069165739712,
    35735259662627235608670266, 136645655487440574034557427144, 355321635974159898899476463986,
    7573763544444553978648998595204, 2314805330248857417278650837, 63150437008018353557787181985,
    56857395418637048348039411953, 1476392683858013322485837578228, 14134586322607888488541871720,
    69660310673620011488705607266, 380414773810309333178372102866, 6763416453587787641838428160,
    1332427631277512663007612602000, 55047338019535071365456500589, 69876040374328853911251443360,
    44710306826467109730074729180, 78411335633800112111309218389, 82678967292596676568556015000,
    33925579532497872364075528, 125139658438037487706988112522, 3161027016446404326690387318413,
    19096864928691770836772933140, 8065319083251375006481134442, 8918884639638472759355749043,
    1826447707688069263349639033804, 133890658763128451464202885885,
    206224477248816515019322471017, 91430707583500019782590830521, 359427788841178362842091263709,
    36167066585936941649554406080, 404350962639783761278313959738, 13837476741411194694445986805,
    10220786272810326594468853181, 575056880612212869446896411, 9164643763305192198802733422,
    12239490154178533412631348649961, 426816591699221695874270264, 426816413765468034693709267359,
    4268172922890755569579460923, 4267795292575589663752990724, 228427436249169213544677064577,
    130271668153586676577127138261, 91862891534740586980914967188, 9208655144931775620871100792501,
    1538513713779413052769656124348, 5863901271155582939700, 4918612245506716438737248349,
    126219744810278636060381124079, 258948825438217540595627925956, 36383149502187697085295543085,
    32115514842887935688354999640, 23580594218839933627989, 231533294910057170543623676709,
    10509801907893035067945184885, 6220514378025703579651164831, 1008299918012544690571278347042,
    197392167465001057843224891181, 272616505474977265470089, 463714725456947393068096070991,
    11384938194679538688099038515, 94536587841359036505763266181, 225888537655438366206207685625,
    8824315760452924082155299924, 15717407434724232457191935041, 247658555639332730744703892495,
    329608490015948329501181994543, 1443707766831840485784689031385, 10777677064590405807456076536,
    10777296647751142626722173049, 15738979723094158932191082240, 10976763702610670984532859736,
    7117259983687084622349759567, 49618664113038080716635586789, 43802793744995076516250600802,
    1510963756503937115706342629743, 142561472542090133913141478562,
    144802970033474890371697057257, 134025808564037277447272376976, 41083375280133905542584411326,
    4846753187185493082207043946, 13850955321004749919800011768, 6712105427122295299121680788,
    8014005767087126573987892895106, 2296426805388996571543259502404,
    145235520360985916321051114705, 13445836742396649487232745565, 6509657065248149663433320855,
    410531462283969732831078964829, 60827999776812131640791907503, 56270848245119476164152828885,
    1173874351738954765500087967987, 978592802707944829358210194093, 6306949121579057627548138513,
    119629307337001737262533, 78330767866401222751187264565, 935912685314931608565551100792,
    21770540613993271965212636028, 152614088059627433046286050, 15261037512955279479390324342,
    5496081565949592808161983539684, 12432912391287714761407576526, 54534207376692238024173222892,
    181105397800297080673354204894, 1528254842801090102705604, 17257011733995449491555222457,
    7427920662195893586582685167, 7652070345529874873789465443509, 81142022765666016546833647167,
    87518982810773085607527958401, 15976682945865570965230159836, 8100443570688152969061343775,
    63501684982579512360925924509, 374500069702726962580884829154, 3724756170347405498174978576,
    10299128417646589096030011479, 151231547110367291356639517628, 284961640428645445522920158847,
    702272762914011221387401232, 504826599325096003090356219245, 3073802053303690755438727985,
    944556330498469870050848429386, 5272452674404888388049564827, 485728677503552040526774971425,
    21111403286585341272179917020, 406966299968899854469013752258, 16511530275681054208115211756,
    836788604510475059398021909869, 1321351873115639633705806527522, 61692368259117963821443479724,
    6323957359448271775948083836, 1168746713277106775173779654029, 13235649336928254624598573025,
    81652711941824416803845047249, 315617071254340012427726415414, 9062017980884490353589570258,
    137051108199277690437411887209, 276344295623670608336923882, 15477123630711357840506931,
    951039139584891418323464553, 81868799089479757840543773, 509152304673203247211393727086,
    1195483544049216926004005080615, 8635290570954975552523759120, 1771899480554231085960419764,
    1771901140034727800600517457, 73117793508651367026539471704, 1529606386827291294145668427253,
    199612326821783930700218497353, 8208526988944367189394727983, 6212419158438209168468348761,
    14645077257238906045924906030, 222031025612331995968663766609, 710916450843518318340672717012,
    38886947855096021097271038509, 2444459934295967365314766151, 353432121837163132075520,
    454952549937538938233, 2668646180905218910524412362, 96989142754923708011583073473,
    28928704353605238472047159285, 1513670678469228236495309201001,
    24265640921974931869676338792688, 2294002155826960475303007331367,
    334120753270843141966225334381, 3632635970648508123604059730, 1849946940330320484232170822218,
    780333393329546231747993944926, 46863292966810201306846043324, 1004523945155871341853371117177,
    513474173466855794793577133, 58072635144377413000663596803, 625567472129443238525043940,
    230264583450339953101162178733, 418364989016053455324829142860, 16344038851956521559812548122,
    21724520381161942163115627981, 320371102636069858464539222268, 380901523485035148295455864823,
    224235580654167736931768036, 2242355806551169552401665, 2241984513549989169481359710,
    2242003911586043953124088624, 2241995250719972622246450182, 1481798723145979721561564173467,
    574998669903701873343400879915, 9885842143219742077919286044, 986557264162654568278679394350,
    85407599285949578720663039654, 7868198789211232866228122717, 470279180387409534033850518769,
    51779222195593117468313836454, 4729586211927667293386970085, 139644588147253602994537780824,
    137402353246052361035182976960, 4505362420139299093668990853, 8338181840706877050493050813,
    15555339557471961758612292451, 11049995186776464726912780611, 69930248853323219856843550176,
    33844247824896942591047389253, 316027494572733177804357654009, 155769843841197211779846345549,
    56479049153800334565559527979, 1198999829722676215865052409, 25795005108265403275181575516,
    2263530576796580429667787484, 110932500877722471530909112189, 10420690034472659599701935021,
    51654859739074250653346671420660, 12011606414011983648784008705, 54634077817182651673196650170,
    385441056051827005813922012765, 15193401581666895807444859726, 5221178585211022818987303441,
    3406071395085494818329470252, 118089913500313488911533377125, 49969925567907044855995083816,
    65878694502284065948572571220, 129515722815401033334067591045, 15909316425768733351896524493,
    10688057751674221674338232949, 138914997005655721154260820825, 202768108840956880728671931182,
    25519543026751347139710934543, 9342974670968497757778201830, 66094785265413015661392123541,
    4012676951273979310428345267717, 63853306330783300234952189076, 8894601651148404340531675514,
    25093247094670115596198413489, 11179651280251205895969012356, 9812957471669547613892261333,
    4794375637139916703501892266, 340305436705128528928424, 105070898442665556761697322882,
    84750804442317033238232922713, 1142557577475671382423459724, 54885819721207223583588295932,
    5264395332251381431421706923, 73252948253328136548729850805, 93861935281256666163937032463,
    50402107939257314487305998004, 185697177423885899391809145541, 52057304787554328292638810293,
    48159856640386122243825066113, 66527343994143564294099432459, 9184078289214444807790696097,
    9184083334971123366424, 2916326486747028454648738670, 135512095992043209699683513961,
    80410379994843556817954638844, 965359878285211910996655607564, 43676484863314759779620510291,
    425334534952386842405863281730, 34492526763000557215655506452, 9429412048688680143921785869,
    280660474832351726806177922893, 4143462022373422792977542451726, 89810012500629380563473062752,
    55317652434232975767044357657, 9450985724169371610106250632, 3919276963641092300726825424,
    8532664831295766423534504856, 315996142302030465114895759080, 373771229544319111732166217460,
    530757663046766763731577725908, 12697683299254946194141291313, 256410665950329406161529057655,
    122493086095232342634621454614, 16414324626211751891383438681, 899111640428837790656,
    869521632195231625364213475523, 6942211817629693056374573443, 6941839625500435590892781720,
    22683421163440354045595134840, 1713010286109152241266233892246, 67175251680745067623469659733,
    46350173374818128785577555571, 39408848746403256905386733417, 15069167411726303943185236599,
    32467137590665639422652, 32466757543348215782327576944, 9045830176067746045017694799398,
    27607472046198928740894108032, 44108307802305308257731797996, 18583733710744362020150954469,
    185837524672674999949195487766, 1231413515676251340991142, 48808504481447782757353028153,
    7903286211311789757963092732, 30224897205579897675326425577, 4186643069905033673646619581712,
    535083239212923367138510, 1000740459167023480204, 321262930921831525363588982975,
    74549503668890889717985608689, 629079825600367718466437931162, 512660978465569840299004846,
    67607442978721339396573, 27983393391005541909954092403, 184239118353697700815301161265,
    1166318464206382391952629903256, 12603114540255708438266050793, 1634188231627001001680681706,
    7006541087813085792771617625, 327043225929420732829979271845, 21041689596723072146948,
    2104171496584857105138727982, 208170056080105203981133038113, 72523722223188124183325441853,
    25741147150373155027453552379, 189586839359861077933492875519, 3044097406912962344133439671174,
    222485624066901847144524949203, 100722312670087668449555855384, 74981683249489833029222070841,
    26948427290553878952069022887, 3984065745964676552107105009, 44540484644017102804042215535,
    112580317279960856215935133413, 24865881295553353952668473429, 82139473021620064426967206928,
    100938410270921194084249243770, 124437545412036203982914280781,
    1385370265747808000757489245112, 47003562348973245007420671841, 4700362285630670827635745525,
    4699994506005028179943391307, 7295592374849363454421575348, 58856072073670923935261313,
    541562452795211811268649032, 1530687004795007090434334997, 8481353383110030769391722885,
    66013850677638436769171295892, 223998644757075597393172833242, 30657439868890091794940703417,
    56614190181332569148679031729, 8257128837740820014867906926, 16044256450611813414907794475,
    259572449816644164392673924469, 132243602766216880707737054463, 21257791509352329400417,
    666133632985002150091305, 590725417762807696625822127978, 104044646645150186022301238504,
    631425165373690725708282513941, 44973043053006667342054626952, 163332709294946484385872,
    73387724854820530336885808677, 30316612745469642598520459556, 376770156975672209938741533240,
    87703666051232113301972570082, 99560913701895592283279607093, 291741054203864201290166680608,
    102018867275831529637509623949, 3087353484925151486714864818, 80761971342460482513381901829,
    256600398340748793611469938671, 572704069861241765483072889034, 1901592823141782893358987452,
    19015552413767803909728073413, 15458170406921915841926563780, 373582596504032314940185159554,
    801969693654977431414938355872, 59504339062810053834918055352, 92835316664588061325998129036,
    333314991878453257277067233238, 1107512273607577819257010264465,
    281179994822364563563622498527, 300411484554503458182114945344, 133540158738263033158456585895,
    7158306010991998111677620777, 7158312327542612156158166565, 21249190904201486430386,
    81194157328890444369912461132, 747516239375799547954516749026, 52563010717363012285536431301,
    150530175943717678412195822710, 38247078383476096144330896394, 31804904025915276355887970247,
    126814929563663372217031167972, 23931844658858077513334080773, 23931468882808795085892359193,
    11249935989112382872072117446, 6463635055412394531551154457, 981837814747471436188833191130,
    742524677383400560846115227972, 16773689366218392158482301656, 16773678608146866287796713929,
    688363711563666270102196934812, 263894262107110803416828576386, 141562317827452774879467522708,
    36005563875777683703148596392, 36005178903144969738720229717, 45621318791306856334518936557,
    100857834295348123950017386910, 254709773444121168851031378661, 1370785856234419130200892873,
    1082317144049072060246822172, 890002228393224790177964812, 1106896787016141900178038496,
    464446164735274240201113925, 40921122106274240316747950, 72226320107988630247559012,
    2721315922779494260178185864]

private def block27225_2_1d2250 : List ℕ :=
  [1156052387284040958004408492, 843000276738842907981222706, 746846508657241547981259717,
    963741020913374428004556029, 216896066928042538028036551, 55453153695067216407085,
    892159441491510399510674850596, 3255580502375118513557088443758, 3376332501101621376933924280,
    127895392891323478287602145501, 12074226377552725742959957432, 12074236934212377113832068127,
    12073859135674045250291701652, 99048152562163050855528775336, 74900370850750577540964812347,
    20546964463927521252357885862, 3867925964398948597272922873, 26605901392255325518032022160,
    3894650257890055863086636372143, 67742960947345699609358070241, 176622030290352951651480387059,
    55669249058207647365384143756, 145321885869753524752422197583, 14532195499996583649669926887,
    220433489086608018707716619012, 89648133015586971494069364808, 4605351926129022393152840064,
    4605314796800700127936438492, 485110950487846544988479267434, 14799125218343479921113622702,
    169901428367936236606710282168, 1699014912158960166053355852, 874066321890354518215535770070,
    33692131373058102061250625880596, 3643735985624199151514715316, 9232218395364366749267917438,
    75332562597248916240602936368, 2309132334264207194258074780, 467241553883866286876,
    1944773223142205733666064806, 1944773223141204642180572656, 8024884600712148925989101648,
    226213406632135631305027241551, 85164398978045208613622249016, 2604087524212423046983708752242,
    21906086230521845653664322869, 68174769212066239156173396553, 241177255988463533052690507079,
    104828092722305654492452654278, 109744364144669846451716727962, 56101451195584844704561845783,
    5610107990258728792237764804, 2927994344726851362858838488, 292795690831913657477699713740,
    148855251810450052146564875330, 92754371376919475496415949183, 16114543432529038839160008645,
    3419586136566588307774096551, 36653823438499151393015170235, 149071721194331878867288206908,
    15890356251956924562136280592, 4156940512428142554921354445, 905125036573900787816016822132,
    5140160809069569448428488589, 3622870121421988732428302612339, 5385958210972470580931873365,
    56317546399818956618471334957, 61233446263523085963466650179, 6369105684860060343643796549,
    661489936405538660268538629693, 75981207180385997418890907075, 78439163416322038611256850745,
    8827063224172550593292032821, 208494941001667886625463091116, 11776614788907543852966580116303,
    29698148385927036916463990713, 15709350447227036914185275495, 23083230792692988023874386021,
    375851946546079540259100459536, 442216849429920153256903496547, 2458455894878853324820570062,
    2458079894598846848383717599, 24580914085830833732791114, 245808716839924033732828125,
    2458078416166086543116901809, 2458102260031251008059938482, 2458080438599121416470,
    2458080710614073759216159703, 8624523339742372512569270229, 8378727373742233104159577053,
    788709786086580466693581338069, 5674973031016500787399240209, 111040935355877614939672638480,
    15058399664273256378706283873, 4691787486925606776480608460, 1852119000958591476451859701,
    42001961226268712472806970058, 42001587366748285007069, 121088477689011373721651043742,
    7504303296068829301805, 34627681185823372066566338647, 10142518185000536064486729089,
    32169718959332492533739449173, 9159295974655069494807641761, 1146247041877550166690906559530,
    8667705531715488407087670056, 5696544687087832843575083696, 11147273375116102215241743740,
    27253795517580187468019817424, 5204953027130388533706928119, 121521037842249447970299075318,
    69471695731639851843543631229, 91809427840960454059582222686, 10923086195137777921398776872,
    6455540620672825719171443738, 62097450550095211183807591275, 19879920345789311874123843305,
    770616664984523786535295537452, 5472393812048534419005955816, 54723572144222031316777996368,
    72145748810542400432652033210, 174223309675584988267701106894, 102073453318708359773173291273,
    321183106780738142775598619141, 2765072937733066895004475314, 47350080982324082383585840,
    6231356017527067295445659524, 44624168952346275780372095159, 149643917864163681496806892,
    149640204934070899958, 1172534140893978120679954260, 873257131173978120679991271,
    99831586066380235141652101797, 42434143238350973845469138639, 27470261743216060068553285838,
    67445550061156499652933396364, 524820688865613710366933543901, 52482079182235282016820580743,
    117469483842082727751825198081, 64987589313095423506441, 177540617314124500286636764784,
    12506408537037099585426838637, 12506040041045143998242912152, 122601141720984380707454986005,
    97589341383007293268601076236, 47565788450877726878609170046, 82625864442956622561651243899,
    3505988087276790709029317414, 3505986545085368764089354425, 5761409432771505764089391267,
    326022870657372872106543798378, 3260228706545732589873352082, 752516218985061756177459571142,
    62746106404586447626756309974, 123033309872756218596612587376, 10048093738852770735610459685,
    10048085738289985190124570211, 100480883404496187653607053, 100480883401640087722968033,
    321750082213542164615779717410, 67878116422926524615779754421, 125707733972644092704209791263,
    57830179509339555641539828105, 1232494235620494128836975304, 27686354032473275543075233367,
    128381790274140003517315307051, 254304695236492468193654178553, 453239195250172593583417408,
    133513426788471757958498601787, 17638421157583130376370988908, 17638048699693935421047712144,
    78142130133457071817482822670, 605038714660316867859829641, 12960214571707460767931916929,
    6809382740244227565627080564, 9332170953945046265627117406, 25228391226679584948677191259,
    580458959644285676030881839359, 302951132736020546061736485826, 4040836877813933132244670205,
    39403044958986043465104, 55587940224738472035976891088, 70767890728575574117192001614,
    616813670713397151941906075298, 14666759293949512971557259677, 89272706992213067271557296519,
    75905096704751169360407045, 7590129448458768399525895909, 6585233322880547275289959506,
    6585196042207247273092996348, 4308243338131974721414180558, 4308243338131847451401217400,
    78574327602637344627343291084, 354924211272692344425531327926, 16227973637131297776825475294,
    21049399777363357119784585820, 27902446593803174258865622662, 2790207254532508682754696346,
    13192020634932508682754733188, 6852602902245133286486991251, 20312476678337061758735138450,
    203121162119837730388841387517, 429225691217503867794120322829,
    3403874879497558869488722396513, 3303445851670332599387543712, 11182397555670361503119617396,
    45756470429715815301628058157, 839220482997296014412447985985, 122088011198612063636708059669,
    1272250090318117606814206868, 1272213527474142806814354236, 432981553823238204617796509,
    30821829383244633804617833351, 7387412543541273404617870024, 188588064676245479840805091076,
    31356603680373612516878275455, 8413815141573554707176, 17854513446841248894719496338,
    1785416360605072094486570022, 40840552930681560383286050, 104666559656388582812204050,
    10979820443743086052128050, 2298615954614467244664050, 367992383732808034772687050,
    79222229493842121537797050, 2811816592267114168189050, 61368595542996278220396050,
    33250181375467142627539050, 18164675475961743350295050, 38382593424340289073051050,
    38382591136062327241319050, 43514236963249577683650050, 92160298311905127681453050,
    5377863396486908820075050, 5377863396487486417966050, 8457032354798108858528050,
    948343509898078758718330050, 110230387431281464887746050, 1461544732652890070866315050,
    18721057415631008970257050, 643959645688060307114962050, 5132158334639850068722050,
    5132160350875667253584050, 5132170432051329120439050, 513217481346698228267050,
    5132159032356894336095050, 5132178302192646978050050, 51321783019102354796050,
    59126733641656590788838050, 624728148455369086050, 53994345074809410315172050,
    4373070360833355961089050, 38598310583341618463157050, 72064447219744135873546050,
    95266536287658138304978050, 61800782841689729378006050, 28334276316574217559425050,
    7987086854984679182830050, 515363858408527355160050, 4127273344155298655693050,
    10061463716655344808072050, 5934282116555344805875050, 18070241420037043556785050,
    18070240024632405007331050, 18070238978128896307695050, 18070238629284980758241050,
    8008658675551064050, 3100831101884399651064050, 250739536631000236652610050,
    56884861931127390901700050, 69822566167311759451154050, 827606420452833870571825050,
    3216468045746681050, 12938601795212427145953050, 12938221550594951998374,
    12938224069361182845589050, 7249663997549416088956050, 46620469890567221180387050,
    4662048473133940335406050, 1139849163070595597878050, 54426532876005581244861050,
    7517068518489280793872050, 1788913847349000149893050, 2074428782934686449893050,
    168627346125269790939971050, 49294518511268349587136050, 49294532807648156040322050,
    106394929339678742493508050, 28550364762321991814106050, 36356437006722696284575050,
    25203611347977842737761050, 98804958685054306100713050, 106611019958863116799711050,
    27053837153372274050, 3876293605747287097514050, 78062101798867187216018050,
    7806212105004473420557050, 7806212104975849023925050, 7806210981614470230661050,
    780621555191886939425050, 39341002903690345389517050, 4170491957528872042793050,
    33898841893300428765472050, 195584331957955182406357050, 266055009214786340683847050,
    26092762601443756009725050, 26092762601443531329126050, 96563463074512565258372050,
    44378974936569888199609050, 59547312800795755046161050, 182867020935755043927,
    182867020932898943964050, 1125937691633404485465108050, 83625385724307570173418050,
    47053023675301136176747050, 7581931936878546435693050, 28766462041328738958008050,
    18307846517737462179206050, 96779575773365148353922050, 24595878344747656093990050,
    497270913101950392611050, 1048064816521111090414050, 10480633490911570695161050,
    10480634691130375807826050, 104806423183201828593050, 40091905169230429190258050,
    1179558785740921665298529050, 76035413597477504250403050, 6555531588480620936864050,
    5507520129266969536864050, 4459508797793736657644050, 34114926667901885521662050,
    228321240024686408904094050, 2363481497876439491081050, 2363480727503364083314050,
    178594712397677314396994050, 131325766557442273394797050, 3678898763976607643444050,
    499431710370245872050, 4994317066929771229764050, 63096985972496180921578050,
    1315470727421075505265050, 13154697790974014380597050, 13154687882136253383253050,
    1315468540492632976214050, 1315468540492632976214050, 3841455162563353072859236050,
    8159923773027279022664050, 6844508101463355222664050, 55291272640944130050,
    44811161531022056862183050, 44810791940686324971962050, 158287421295986776603730050,
    1582836765184721450662050, 47238923351684451096630050, 6598748146184468343080050,
    6598711016884468340883050, 3433064042784537328880050, 5283331305785440210197050,
    71335586761920460066033050, 185027912075754369360050, 185024194889022929360050,
    951859622072291489360050, 766833211947702469360050, 396791434535560049360050,
    396787747914239589360050, 60855120374806639360050, 21176865368806639360050,
    211768438961062319360050, 21176489819360809360050, 150908520338075199360050,
    240962295851075199360050, 662035759209547539360050, 450272487537313829360050,
    9404289399347736355764885050, 688772617268167795901835050, 23850909041615661114835050,
    2385053774834501962566050, 50375352274413092104566050, 103424212296261407147166050,
    26524959601395767668466050, 82247896811173649589005050, 2919900915660081723069050,
    29199003315431692985916050, 31873053721910797008052050, 66419672313313106012119050,
    1009662510305010208070591050, 34547103200242440320173050, 108988037552388154028516050,
    5066592391805137050, 37220814510563514782066050, 39894873193791407821534050,
    12503235581215188289166050, 5059107973259817749647050, 5059107458921905349647050,
    63650556628421905347450050, 55939177804830567303197050, 194558085525131688357034050,
    267454387139855456747050, 267454151257412556747050, 267454151254556456747050,
    2674545804605519864134050, 26745520299020510297050, 2674560188183903248435050,
    2674538348983473050, 2674545881434575369037050, 267454108687207563847050,
    267455697798398763847050, 267454302005192163847050, 267455705491387999833,
    2674561423702542439102050, 2674544025083784878334050, 2674542091905144692996050,
    26745620799432817397050, 2674543096880948214296050, 2674172808914287171450050,
    692796183360728526385434050, 125486356620338917888217674050, 2408813368732356083954207050,
    36677751185321199068750050, 15263761724771869268713, 128570779798233968983227050,
    112526844005289119847491050, 104504675464420319740520050, 938084667204378890168050,
    8845999105513511711755050, 7776415360413695354591050, 15285333604513787176009050,
    69741997046135621888783050, 670679448601413722300050, 6171984106739632522300050,
    59045416583391380861691050, 56371373093558886040273050, 4834920633188590099465050,
    4300149605480213368791050, 373638663210731804983773999050, 1131826767724029809547373050,
    7797989068078036697309050, 41685532741149624847245050, 37653003925199979872021050,
    3497891900452353775850050, 842422368275850050, 323048774064752275850050,
    3230487740647132629441050, 619355625308558929763438050, 2963120733209383532927050,
    2963082645589346579336050, 56587456072044989385188050, 83544070458016428382991050,
    110500689673881587288674050]

private def block27225_2_1d2700 : List ℕ :=
  [512397300637442304368050, 9980448317044864136541050, 24283089859376273368545050,
    2428271207537630732886050, 701738106866790619780906050, 45891247404845426561573050,
    113391200925846223571657050, 8910829103838289890091050, 2160905154209786220806050,
    216090285162055575143546050, 216086623574102236875645050, 21608658884341919204163050,
    83760539916671740532681050, 4054352711276801503789050, 5947797389186828631597050,
    59477600431630309629400050, 9734651659367484329400050, 18934616946056584629400050,
    18934607933862183711263050, 73063961192020923054227050, 35195383786999835399388050,
    368209586400172517467010050, 51455449014354213943021050, 316970422405803660288182050,
    1626092661516152739986050, 1626055648085273639986050, 162605561408952262995951050,
    1626055424071276892042050, 1626055424071122152938050, 7862815318371723860707050,
    2550346555854328313665050, 2984691066981310611468050, 43433662821178669548832050,
    70605995543522227121357050, 13586871106859149396945050, 13586871106859286891796050,
    13586500837099361295733050, 1358649923450026693536050, 6525828169494247070624050,
    51671537213019228050, 3808556898963180809482050, 10066923189764406586086050,
    62584223715629362101717050, 11158115948009159257672050, 30757039670876026857672050,
    35411479901147272891304050, 187967629430313010023367050, 2282993981121804828187503050,
    81734393855815651068181050, 4632344098731822316582050, 1235503381560589050,
    1091282532877657685147050, 1091281973064921085147050, 1091281849518603385147050,
    501883818582950050, 737126182796353782950050, 6280030442413045282950050,
    385036986054478363741614050, 30063368925986728741368050, 30063375990121360331274050,
    30063001493148380331274050, 6836413026000366410899050, 8751468061400549576986050,
    191506997210179164772050, 1915069972100286246763050, 191506997210139084901050,
    656904493670139084901050, 465398990127282984901050, 27389322142956461084824050,
    145182795571475219084824050, 90405196039314805082627050, 3562720001075777402833050,
    12335781845767393302833050, 4386584362267393300636050, 4386547232964537200636050,
    43865475031116077916523050, 5210411636410972919458050, 60342338907919950050,
    60341977289736123917999050, 68580220970794528920442050, 545966882644794528918245050,
    823878363550478753125050, 823877275240608718322050, 823876661650365218322050,
    8238766616474450343506050, 8238396712652139838374050, 823840578089984591186050,
    823840578089755756060050, 16209148604489755753863050, 365589745882631462424607050,
    6323248804545306920765050, 54994239042425574320765050, 10174967989030315120765050,
    8527283377283679318568050, 385177571145103618568050, 30279463225282056180354050,
    30279468935540708863822050, 3027948679968872344982050, 52320185463160210050,
    52320185463131886507413050, 21484330074212323191755050, 206604681098112249794970050,
    220408412853206215931707050, 5788402352895466671872050, 57884018216532850371871881,
    3584329118329581767324881, 3584329118300872096334881, 4964613701902044217804881,
    17654183175000723425344881, 6344821170800809178648881, 7725065769001215111747881,
    9105310367200894934149881, 1380296528779821856382881, 88379418457800996865297881,
    4697210026137513849884881, 801408033612206105096580881, 33169609054445519440967,
    52536279762427671618847881, 7190293270947946934395881, 19367181006811851465730881,
    1936678958044905789803881, 1936678958044905789803881, 442980488436732389803881,
    3793112756366636570605631881, 69228891050736712632555881, 24931359391085400014512881,
    24930985745459342303791881, 8035726764538941127618881, 5542605260209697025421881,
    3049555717573415825421881, 3049555798558131325421881, 6655444971458579948103881,
    3605938447731121632533902356, 41623608393421355988667739330, 47188182329952042988663097238,
    99939999232784167988654107790, 527520046956773356050835413078, 1693840420919357961262027049944,
    583161958481455860282285076294, 694449667595067625479857450000, 556471544170114447680669376396,
    55647202881634116036830623649, 55647253775915662493877639616, 5564727960791192331699018588,
    5564727960775314392996218596, 5564727960775314392990765980, 5564727960775542749165497574,
    55643439826222742749162881792, 55643439825937361127310339694, 5564365534538449483480502880,
    55643535052602935075905787104, 1030462379809508524411780, 75224884618877953023274102984,
    640964908228749950830836624058, 181160718206879323160344818800, 58532293924880008228881245126,
    52968468319594854941239476710, 52968097026595996722136050404, 474039010919965388640111039892,
    41840071940376288386884629384, 203633966147757165386883082020, 78115397153728604386881534656,
    36275472528461797386874092572, 12840925659336463, 3071129937483355364892966288,
    86569373097959629364889024194, 5585825137364232364885192626, 2514746490364232364883976671,
    2514746490335671364880292640, 25147458466236932364879076854, 25147081622863558364876718966,
    69877147336739100364873255818, 4472986721212445364868797936, 195832532811202113047625555840,
    195832532810916274691443455846, 19583259139166909622898371650, 523170239919166909622897376916,
    165116405859166452910532513772, 125950935047166224554350634830,
    5318418377681306825242207871680, 1203867488238833666198166987472,
    2211905647850227226198166103264, 336014245036855613985853450640,
    476199886822266327273489176968, 756574360277496019463825898030,
    1653324956480090139463825124348, 159768294819274705127921955936,
    140186902916209073848758161210, 1401870135124066771736687530, 1150386271861307641521330313695,
    36491936808437763393577587556, 3873876427227419915598088, 224734055825493318510301140206,
    224734097438016340567820550734, 2247340461945840889055399298106, 26411091758018275037386903376,
    9834641514418275037386350577, 53400654908171113733624582330, 1152547219463716092334968,
    30927740064095486703171192866, 30927367730789622703170677078, 30927367730789622703169055861,
    8721766122680820236790371817, 478360903758218621965533824453, 4783608606094202666702213345507,
    6474476280861968199903877093, 6474476280859112099903398147, 81653446028589267633908440255,
    8454871117415678563350003417, 8454861216859369494989082367, 84548668797546934836798163,
    84548668797546934836356059, 84544955864690832637182381, 845449558646400825793,
    8454491194680921894303487480, 87434106899275962960463982393, 87433735606276133988125577131,
    7052505066830850361345, 9877824161110228127038635037, 4516241853210228127038266448,
    45162033449238509124840492935, 36708028755076543223058756095, 36707657462076936536588613993,
    2825369558004501989033777159, 119397576999200708741, 4805217488669179397001350853,
    1979934568876370597000356119, 1979934568876370597000024541, 6123520490647835066649,
    22913216088096997551812108757, 90540354303621040549614150865, 70741521442106884002061856129,
    5094268858059404955618898237, 8208600784093749553421308765, 549235376454150086810015092979,
    31143472231702275522865950708, 31143482398047598235717656141, 424879846500537257395477197,
    538328422650537257394961240, 538328422650537257394629831, 651769572940537257393819307,
    14169821683605150277330524571, 765214347972516970074019266677, 13324387164405415619992903523,
    1134502660427453964715129841, 1134502660427100731054835105, 11344633093079552880564061423,
    113446321804352218878366287741, 11344638483539939140966293007, 11344641178784387140966035113,
    1134464260362379539007556167, 482686461353372163561082487, 4826827484233323824593,
    1334603398133372163446, 3692412189573801763559866701, 3380932929058503563558503547,
    2557963565056710763557582497, 25579635650538546634794120527, 255792657819895866406860698289,
    39814305293924034023238780393, 3981430529362993811161150925, 3981393400062891292549929873,
    82517817208196549990528050931, 139456339919774651168748424617, 409914362553785867727925798303,
    142347782660550835935861481473, 1423478885220547881713214097, 14234777149504374006946477088,
    1423478592611588706946071995, 4559458955755507906945887785, 313599254587128022498226415512,
    31359931617463985989489561473, 484847314206233774648806131958, 114093692848841528523085756215,
    1712531186071911433925424468, 171253056255114633925203585, 17125305625207186627292503587,
    1712530562522534048548356219, 17124923362199605319282840431, 885142029290769326895940499768,
    371398841197892688327335175, 371398841195036586130003597, 7716971352768738186129229915,
    20015456531189820537033750969, 20015080581081021295061355790, 8295038652107487481462350973,
    1731807487481462203605, 6293546606279114276628092910, 4292016399791484596102319397,
    22905584616974788016222177126, 22905218749765296236173735191, 2290522606109342225957293087,
    2635168564630883010910035193, 487004645040883010909593089, 487004645040883010909482563,
    57883967864003688110909077132, 25795729559461898648036635197, 25795362037342167648036377303,
    25795365808165314648036229935, 2868588754637220180600566779, 286858875463820437890308885,
    37580033531165964835692682571, 117632111556949771634457424677, 3157603302667874501720798194,
    3157603302666230495408650995, 3157603302666230495408540469, 315756460892947246376249171880,
    9761718929038237062674024681, 3446617850725229604180673397, 344661785072522960476287841,
    3446580721423938347176177315, 344658072139695287376, 7182161642537697087458698369,
    37355964251039702965497475272, 373559665400915042578884108897, 373559636392763833196746998371,
    158093770924749933812412629951, 842274674347489305812494075276, 4024612596752891810215408899,
    89162847987697331235000598375, 46026780720579339661983266797, 4602641615982624404153045745,
    4891656087153506084571714167, 4891656087153506084651022656, 51806688118327035509357161537,
    385767316850940700866632, 11228402407111242358928719433, 6047751178082738210697314171,
    604771212270930309208578443716, 2890634865013918633286093119, 28906537134022427905761541,
    289065371340224278512768185, 289064690430349427904877164, 289063501864334427904766638,
    289063501864334427904656281, 289063744187282827904545755, 28906544814075327904177166,
    289063517230152427903661547, 28906552499840425706366811, 289063532595970425705777339,
    28906560179893325705298393, 289063805653410925705114183, 2890643363968106059477819447,
    2890643440768521362530635237, 289065678628972445221451027, 289065755485850389027824713,
    2890264493963299650841345767, 289028703014855114741580761, 289028702986265687685903663,
    2890261840246085262971180596, 2890279375928881415524056297, 188076062115416645815221798403,
    176515465578046790402979687877, 162064742018047489363150540509, 147614018458046528988540356299,
    130273150262875823551210135078, 12160271612687743165781951037, 11582242677973508263584766827,
    11004213735573508263584693143, 104261847931705061266504545775, 898111241216870654115289140513,
    89811124448535355804709029987, 7825054567736441738797551041, 69580111618220926280457182621,
    6668997032822943816207924727, 6379982227105087416207851043, 6090968105788761814010556307,
    55129388211850193002491077361, 52239243576679283002490966666, 10158779628353785991420635257,
    4934872772536694991420340521, 9580713564336694991486570100, 43568809671166973306165898417,
    4067866503599747754945566670, 4067866511285512854945308945, 4067830577611807054945235261,
    37788532510775921081506124735, 377885204776547884872884922533, 110473952113482947016442608947,
    72685978408340598016442535263, 72685978408312127879968461579, 34897980486098406197598130001,
    34897976218999595788176056317, 3200783166062900464434614044, 3200783623510156964434540360,
    3200783173745809464434393161, 6112540002128718464434172109, 29118058395287371952557061583,
    29118058548973261169065877204, 291176858451879462169065730005, 198042664345774431802915582637,
    55345482197603033471331472111, 2622791399060416905370398427, 26227914663159853705370140533,
    2622791933336763405370066849, 2622791422109143903172956323, 206929562684919671651076808955,
    757925935113131655558398661418, 12246708868940842341912330009, 16914158928709516441912182641,
    9623934536992983941912145799, 259600074246893814183017961589, 23337398984381146621757703695,
    233373990612103456071666519485, 23337411744265070496980, 4378453359321362141842040539,
    6423201696821396541841966855, 6423163918001415041841930013, 146020061450529981418237924416,
    204472512503483887039644156331, 20447255732134111963687045805, 38004616691450284649663824753,
    131569710412766582208726603701, 149126300071425329746554493175, 55561215380668124769986345638,
    17557483772886447331246051071, 175574856942244838331245977387, 17557483926545007555050940545,
    17557113478695085028453571956, 1755711363232416492336424757, 4978091984561506492336130021,
    114228474228246451345198908969, 178676028149904983142020871958, 32223931562221087797892761601,
    32223931792708357797892687917, 4689077759214532055792393181, 61557959401740355792245644,
    14667337870740353595135287, 14667337870740353595061603, 14667337870740353594877393,
    146673378706955280690803709, 146669665776665922608472131, 1437785664936665922608324763,
    851113021497023308598177395, 70444478734389256103711, 557776699778033027827956174,
    41110853891774369744698449, 264440092446994881614403713, 264440092446733950569549116,
    264436379516733948318182492, 264436379517488323420108977, 911076840996898428919998451,
    240202758628727062909521961609, 64664196639808383697924767, 38220337886808381500666704,
    11777193158842397651335295, 11777193155986295454187927, 117771931558309004133040390,
    117771931558774023455936804, 117771931558110509576893022]

private def block27225_2_1d3150 : List ℕ :=
  [117771931558110509576819507, 117771931558110509576745823, 117771931559176601629635297,
    2797505186069046132784414245, 1737604762408178537536717548, 103100447996821817048229866,
    91323776622821817048156351, 91323776622821817048119509, 55993762500821817047935299,
    244636597010821817047751089, 1957304673480821817047677236, 442167198337929566879,
    76656589243821817047493195, 32440019898821817047308985, 32440019898821817047235301,
    32440019898821817047161617, 53103246495821817097917556, 7683821814849719513,
    321724820963821814849682671, 502131017838631897220130041, 797628264818529857555056357,
    295502464798427815692945831, 295502464798393801738908989, 295498751868359787784798463,
    2954987518683257738009008914, 384368017028257745922650926, 473233283648189718014319517,
    473233283648155704060282675, 473229570718155704060245833, 562098550268155704060135307,
    562094837338121690106098465, 1390783684038121690105950928, 180621228294997473785508993,
    88870484438614650768324614, 88866698744170759250930, 8886677150963459831214088,
    8886677150963459831177246, 8886677150963459830993205, 8886677150963459830956363,
    88866771508336949967845837, 88866771508620239935772153, 888667715096117547950829821,
    8886677150929448169021060, 8886677150929445876587943, 8886677150929445876514259,
    50429194309929445876330049, 919716829078127279272256365, 1335141715058127277075219523,
    326564837178234910302108997, 326564837178557803391924787, 2197053859399095956344814261,
    89081909488895434118740577, 56425947552895431875, 2376995440123506531921593209,
    2376995432440597531921445841, 2376995919991148031921408830, 109961197165747007880196261631,
    86191761814918099130499224789, 6242195233851194077421, 3865289575827949648997003737,
    535354282786013010440484, 684183412283034724854872724581, 14883427047772507485560307060,
    14883426970944148067106598306, 148834256849524674100393487949, 14883426894114401100393451107,
    14883426894114474717469414265, 148830721837167073026329303739, 1488305552425708420163193213,
    1488305955467116020163156371, 1488305544745655520163119529, 8041147162262746517966045845,
    5064528302876981417965824793, 35762364394428902074681566899, 20879808383111158457605530057,
    2087980822948314740360272163, 2087980822948314740360271994, 27742771246967547838163124795,
    152151590742624114898001051111, 110393380834823585895804014269, 68634428417823399058529903743,
    116389391491794838058529866901, 4775513777899514123371342315, 4775513777899514123283756206,
    2687619321111831723283682522, 26876189576647001623283645680, 2687581857913749021086535323,
    2687581857913749021086498312, 18234996234726405056208, 3886861080965061624207908840,
    38868613764456554899655835325, 44864992682821571428743687957, 44864992606020006679457651115,
    1077193281110199076206269540589, 5685812779902139327329540589, 5685777369705865927329466905,
    628541635899010627371822868, 628541635899010627329393052, 47595626912288414032817356210,
    6885054553988414030662601816, 92836050853481635635939135327, 661576501988559363633742098485,
    9883245452159363633742061643, 599692329130842239061024801, 599692329130842239060987959,
    5996901419823534839985877433, 5996914657304375839985803749, 5996922523018314431829503413,
    599692252301871046313226374, 599655046201540064036545855, 5996550461739352686862472171,
    599652515106205361645, 599652981950722006205324803, 59965496934365706205177435,
    599652966587760104008103582, 599652966584904004131303568, 59965489254312804007956214,
    59965489251456704007845857, 630706235671456704007809015, 5107784493453905204007698489,
    510774876058547704007551121, 3395520987838547704007551121, 3908509423084914020517440426,
    3908509423085598451927403584, 3908509423084874417395366742, 3908472293784874415198329900,
    11125777015656596226220256385, 72173229824937965814273219543, 33088667799247953812076182701,
    33088665535902947812076145690, 872722415882893707859887965, 2016356836902893707859851123,
    1143636353332893705662851123, 27091912139217434032108777270, 27091914248903117607527443936,
    270919289402801204737593229, 210959182829945102540482703, 2109591751497570403440409019,
    2109591751497570401243298493, 2109554622197694801974261651, 2109554622198231999232261651,
    5729031599478710501615114114, 361945465916943599417929904, 3619454659168525593532856389,
    3619454659140173787478819378, 51293576290398944727107745863, 663929487214172294829709021,
    8149156284127203694829635337, 9659056397927203694829598495, 150991627353994998492450958,
    150991627353994998569279034, 150991627351138898492340432, 150991627351138898492303590,
    1509914762461261296295193064, 39301167804584351535895119549, 39301173211695155965814009023,
    6350280247281835374989898497, 8770405150581750579577824813, 2420215244781750579615612537,
    2420176665895573283996714118, 2420177191240895083996677276, 5750641975481396761766566750,
    333047708678222190781456393, 333047708675366090781419551, 4240742858553104788584272183,
    424074064608084505765902235341, 51509652630267324350971286056, 6061228493153188248771189572,
    606122849315358383071050962, 10612538087123491375529866752, 11522800005923491375529830079,
    160741095768677553373332756395, 178946322757350437684665756395, 315485608928637710937904682711,
    406511829369637490567819682711, 9102766785520686565622572185, 9102787527318639760109572185,
    91027731498541425034912535343, 9102769929258607952399498501, 9102773073024999950238959913,
    910277771223143142492424648, 91027777119463295368387806, 91027777119463295404665008,
    91027777119463295368314122, 91027777119463295368277449, 91027777119463295368240438,
    91027777119463295368203765, 910276663183413195368203596, 910276505995093595368093239,
    395169003069410393170945871, 395169003069410393170909029, 304146238509410393170835345,
    3041424799559184693206486064, 21311994120346822323024577451, 21311992625322056770290540440,
    21311622750517918681352393241, 2131163260166267650787356399, 7614384010964838743957319557,
    7614384010964838743957282715, 5483236449564793553864245873, 5483199320264793553864209031,
    8835232524264793551667172189, 3352048327756461261405098505, 3352048044111458059208061494,
    45729364009888214885939987810, 57938594488480409527611914295, 1220939812032536857490840611,
    1220939812032960355604803769, 1220937462503146166917693243, 1220938275023610766917656401,
    1220937730782331366917619559, 1220937193566917619559, 122093839383688366917582717,
    1220901264535709143031582717, 1220901264507244114582435349, 7635993186707340088330398338,
    641510754410787076824361665, 641510754410787076824361496, 16803402056540139076824287981,
    397333752350326776824214297, 27524468058571871651246030087, 27524468058571775679695030087,
    27524468058543118705946993245, 27524468058543118705946993245, 125411444347272673161657919561,
    70363545431810366730001882719, 70363546696377202730001882719, 70363177932510874730001845877,
    37023648413406771485275463284, 4283922776606771485207808866, 581543214297928856084698340,
    15004488341378165295114587814, 1531562040778165295114551141, 1531562040779395707388551141,
    153152609924610339739477457, 153152609924610339739477288, 153152609924610337542440615,
    1531526463213186637542366931, 15315242561388901321366330089, 153152483467779984533219563,
    490517014737779984533219563, 1165245506057779984566328353, 337365792487779984566107132,
    184218568777779984533035184, 184218568774923884532998511, 1842185204963963684532887985,
    1842185086190189084532851143, 1842185086190189084532851143, 1842184967413558384532814132,
    1842147838113558384532777459, 3562183077594263232016510740617, 1320560996973976200135686703775,
    3486399062161983703775, 2620231986190044854782290630091, 5837079558985980630091,
    5837042429686664532823593249, 9831932333858052751365556407, 39949073817597212844205449300,
    21528086758505818060517672088, 21528086758477206278962372028, 21527722054485184740169298344,
    2152772205448461497504224829, 2152772205448670212504224660, 6768912413348878927504187987,
    461615559932172815877114303, 707953613712172815877077461, 14469677750520165583130003777,
    2463395580574573434418893251, 2463395143894020034418893251, 2463395143891163934418856409,
    2463395143891163934418856240, 2463396963328033088964314369, 2463396963328033086671819398,
    2774057816428140238755745883, 2774057816428140238755745714, 27740197180063112695007672199,
    86326915214086775847091672030, 86326913069099890455786307140, 5858650766319406155157598515,
    8943315984427362752960598346, 3084679713108204152960524831, 3084642687216160752960451147,
    3084642687216160752960451147, 3084642790624117352960414305, 33953039539479504875540340621,
    33952670314639071073044340621, 27472692697419546198549303779, 370592787689218623586193253,
    370589074759218623710928435, 37058907475909344192819286245, 7722392760490770896578156242,
    15755391074090770896578119569, 4016517327490770896578082727, 4016517327490770894443173834,
    4016517327491047160540045716, 43271419435380810950198, 46378011728451627265006935190,
    46377640435423122635632898348, 46377642426781725635632861675, 494842502492513542379081824833,
    102074193469083375749707787991, 5259013179941697859388714307, 5259013179941754230014714307,
    556963690374159073698640623, 310672771492430573698603781, 310673066350482373698603781,
    310672572359426371501530097, 310672668084473971501493086, 310672955259616771501382729,
    310673433884854771501345718, 310673625334949971501309045, 310673912510092771501308876,
    31067268988615224445539272034, 310673234761979517211198519, 310673234761692074913161677,
    310673234761692074913161508, 310673234761692072716124666, 31067323476320804118014309,
    31067323476320804118014309, 31067323476320801920940625, 31067507246306733491903783,
    31067507246306733491866941, 31067507243450633491866772, 31067411521259133551415950,
    31067411521259133491793088, 31063698591259131294756246, 310636985912534936814719404,
    3106359713151112282517645889, 3106368824652534623874609047, 3106366986980672623874608878,
    31063786633459693285535363, 31063786630603591088498352, 31063786630603591088461679,
    310635779862286691088461510, 310636028661174251051351153, 310636028661174251051314311,
    310636028661174251051277469, 310636028661236210845277469, 310636028661298172836240627,
    871912866536155162865203785, 809788121776155162923537177, 809784408846155162865166774,
    685538632253299062894149260, 685538632253299062865056417, 6544762591042713262894075576,
    6234101473816297460667982733, 16527939729589881660667872207, 109150660311230553872207,
    5302269387575115270759835365, 4991645663775053310965835196, 49916456637749220744433,
    4991608534474991348974761681, 4991608534474929391377761681, 46809831839360657687997,
    43703967578346003431583687997, 43703984572141003429386651155, 40597725211476058897936614313,
    40597726895489932366486614313, 40597728579503997303586577471, 405973648265514269423540629,
    1530701829722658169423503618, 37491127588251174892900837121, 374911275882596211826466776,
    168402596211826429934, 343852411184681911854822948, 312790038804681909629356419,
    312790038801825809629319577, 31278984782846451078469282735, 9070016490642746282566,
    312789825439604423567516245893, 31278982295211782567516245724, 30967895645160788209051,
    18456509814821342660788209051, 5945123932780572258591172209, 5945086803480572258591135367,
    28172747467988608609919098525, 28172747467988608609919098525, 281723785093251752031987999,
    250665125643251752031914315, 250665125640395652031877473, 250665125640395652031877473,
    250661412710395652059717857, 250661412710395652087558241, 720922847470395652031840462,
    470262943170395649834803789, 4702629431704975316540103720, 4702592302404434924760766778,
    297902287048174814082026729936, 21959899134553619335019582737, 21959899134554722475083582568,
    21959901468501349788254545895, 21959910804292750022111509053, 2195991933688036258165508884,
    408134638516086536926435369, 1601470340516086536926435369, 596669798056086536926398527,
    18854035446700893924187361685, 1885404535595537611279361685, 188540453559645490161324843,
    188540453559645490161324843, 188540453559645487964288001, 188536740629645487937,
    188536740626789387964251159, 5345487076685995828318391376, 53454858600845032282884668996,
    5345448730784503228291177306, 3460133133958540966671451096, 3460096004658540966590103622,
    3460096004658540966590103622, 1574781538531060271036066780, 15747795797924889170914993096,
    15747795797923683956423, 1574779579792438841198956254, 1574780846021525041198919581,
    15747796015915342941198919581, 1574780918694989541198919412, 1574781435112142741198882739,
    1574742523165903339001845897, 13861981830242223939001809055, 9137798288118544539001772213,
    9137798288118544539001772213, 5988342690271185739001735371, 5988307175216056939001698529,
    16390190489223826939001698529, 28056105379352788739001661687, 4413577754403050142728624845,
    12930073812602977006795588003, 2838884156002977004598588003, 2838884155974416004598588003,
    283884702667570968496551161, 283884702667570968496551161, 2838847026675709684885709290,
    283884702667570968496514150, 5367095307674725326819440466, 5367058178374573461417844012,
    7895266473974421593766366782, 10423474769574421593766330109, 12641559133000971233814293267,
    12641559133000431323261293267, 12641559133000431321064293098, 126415838786406730366256256,
    126412125853550630366219583, 126412125853550630366182741, 1264118921669823130366182572,
    1264119552707981530366145730, 126412053180086130366109057, 126412053177230028169072215,
    474581210747230028169035373, 47458103520171588683490998531, 47458103520172066634249998531]

private def block27225_2_1d3600 : List ℕ :=
  [82274990716171509953995998531, 34817406150868674501596961689, 22176366049565996501596924847,
    22176370179659570580367888005, 22176371556355768041523888005, 2217637358337109772205402195,
    22176373583085487720940993345, 221763735830993746831850994, 2534692922710993746857591384,
    982387435380993744634777310, 5388705210209701256785740468, 5388705210208717405033740468,
    3171117782308554363466703795, 3171118432271231363466703626, 317111843227182719533666784,
    317108130297182719533630111, 3171081165265964419533593269, 7295665962476533019533593269,
    4124600156023957819533556427, 412456523300594319533519585, 412456523300594319533519416,
    95353451037738219533482743, 95353451037738217336482743, 953532483775792269361372217,
    953532483774173489003372217, 953532483774089172537372217, 953532483774774882601335375,
    953532483774004858268335375, 9535318939394637298533, 953532483774521933203298533,
    953532483773920539605298533, 953532483773920539605261691, 953495354474268983805224849,
    95349535447540425167224849, 95349535447540425167224680, 95349535447540423045861813,
    95349535447540422970187838, 95349535447540422970187838, 19401859242973926130970150996,
    7317274584073926128773114154, 13680976698945455034457268622, 54103153531907156940041077312,
    4456833759309352408726044020, 4456833694315940808701003797, 7960094147255471206503966786,
    35986477859862059606503930113, 3503312764968648006503929944, 3503312764968648006503929944,
    3503312699975236406503893271, 25498693467770645406503856260, 2549869340278968706503819587,
    25498693402789703824882819587, 2549869657563213203502782745, 2549832145988508703502782745,
    2549832145985652603502745903, 2549832398276390003502745903, 254983435164877401305709061,
    14988301224947942498020709061, 4146211461218825298909672219, 4146174331918825298909672219,
    1596391056918639898473672219, 1596391056918639898473635377, 1596391056918639896276635377,
    1596389160886802697868598535, 1596390407012828598535, 159639040698519797868561693,
    159639040698519797868561524, 159639040698519797893086297, 159635327768519795671524682,
    159635327768519795671524682, 159635327768519795671524682, 8624596896705509795695938760,
    124600908383093672571635865076, 54319227706065111569414414325, 38355856464065695716562414156,
    383558643758065381838377314, 223924645728065381838340641, 223924645728065379641303799,
    223924645725209279641303630, 223924645725113787036266957, 223924645725113787036266957,
    223924645725113787036266788, 11838880634630434787036193273, 288210223631968867867402119589,
    288210223631967149439912119589, 28821022363198013851953119589, 28821022363197407348133082747,
    288210241593409761552314082747, 28820654662485339010056045905, 28820656458658068010056045905,
    64070139337494722767164009063, 3524960430755669599223972221, 3524960430755877356331972221,
    352496043075723060150, 769272721185723057976935379, 416781998705723057976935379,
    416781998705723057976898537, 13146205110389054431283898537, 8978441185389054431403353145,
    4810639592207368476227686132, 6096351456436846874006787842, 7382064914147349474006751000,
    9310635072060820438509714158, 9953491772257964338533391396, 9953491772257964338509677485,
    11239205172657964338509677316, 1188206203714676138509677316, 15096382667445341071872640643,
    17024915638744903200984640474, 2345348264074569465371603801, 4788204010444569465371566959,
    64287155384569465371530117, 64287155384569465371529948, 64287155384569463174493275,
    642871092963174456433, 64287155384569463174456433, 642871553845026641626456433,
    642871553845026639429419591, 642871553816353379320419591, 642871553816034382749,
    642871553816241117014382749, 64287155381718954539382749, 64287155381718954539309065,
    64287155381718954539309065, 642871546126409154539272223, 642871546123553054539235381,
    642871488815906552342235381, 64287148881581350473525235381, 6428714315054516513038235381,
    64287143150530983800456903941, 6428713741919633146824198370, 64287131688434094367385328533,
    6428713168843650728859161528, 642873769435827293176286136, 642873769435827293153124686,
    6428710171733841300218, 2903711908989248441533065084, 290367627333179441510014160,
    290367627333179441510014160, 226085670240323341509977318, 226085670240323341509940645,
    226085670240323341509940645, 22608548726090436473685940476, 22608550368605871914851903803,
    2260856129326167973947903803, 226085612932682432874903634, 226085612932682432874866961,
    226081900002682432874866792, 226081899999826332874830119, 613960843919826332874830119,
    613957130989826330655, 1001835789299826330677793277, 1035120633630677756435,
    38787670258367427068837756435, 38787670258366512681831756435, 3878769302306759652021719593,
    161800049847928122042719593, 161799885602185422042682751, 161799885602185422042682751,
    161799885602185422042645909, 161799885602185422042645909, 1617998856022667496049609067,
    1617961726721455925247609067, 16179617267208608040473609067, 1617961726721730750174572225,
    1617961726721192274262572056, 1617961726720782828183107192, 5828984142320782828273247736,
    42110388844937334036306535214, 42110384567413626244475033508, 4211000471936677711210498372,
    4211000364998581511232959824, 19769216364581436809080735360, 2593050704346196709013424688,
    2593050704343340609035812456, 25930507043432290006496388015, 259305296897886400400738772,
    259305296897886400378351173, 259305296895030300378351004, 259305296895030300378351004,
    259305296895030298181314331, 8111358693270939798181277489, 262842206328050594187029277320,
    45432704057022033187029277320, 4543234108896741187029240647, 454323410889795789546240647,
    551832378549795789546240478, 97514265206939689546166963, 975142652070008003149166963,
    975142652068342749650130121, 9751414491603373749650130121, 975143148372688365365093279,
    975143148372688363168093279, 975143148373002314468056437, 97510601907394978714056437,
    97510601904538876517019595, 97510601904538876517019595, 975104419118491676517019595,
    975104419118491676516982753, 97510651534988576516982753, 97510651534994167881982753,
    97510651534994167881945911, 97510651534994167860, 9751043713766182167881945911,
    975104774194561467881945911, 975104518370828365684909069, 5207735930752807465684909069,
    5207735930752807465684909069, 3257553721449956957049872058, 3257553771077550557049872058,
    3257553820708000257049835216, 32575538703354935208344798543, 315999479763326206052161798374,
    4543326547949301798374, 55399691056601973898175761701, 55399691056601973898175761532,
    55399691552878083641329761532, 2282464342615524146217724859, 2282464392243117744020724690,
    228246423571721944020688017, 228242710641721944020687848, 228242710641721944020687848,
    228242710641727535385651175, 228242710641727535385651175, 228242710641727535385651006,
    130737455911727533188614164, 130737455911733124553577491, 130737455908877024553577322,
    1307374559088590885810540480, 1307374559088036119143540480, 1307374559087481356870503807,
    1307374559087296433183503638, 130737455908882613721466965, 130737455908882611524430123,
    130737455908882611524430123, 130737455908882611524430123, 130737455908882611524393281,
    130733742978888202889393281, 4478126079668888202889393281, 2124945018658888200671,
    1602015957458888200692356439, 2975781492808893792057319597, 817622365658893792057319597,
    817618652728893792057319597, 55615785833495257724167282755, 55615421334699778348376282755,
    55615410647116254657185282755, 42542554913868677968191245913, 42542554913868677968191245913,
    4254218362087034181225245913, 29469299822841780790303481534, 29469302227420931790409378117,
    2946930222739237079007, 294689496749226470393208902, 294689496749226468302068812,
    294689496746375959582307200, 458645345296375959561135387, 458645345296375959561135218,
    458645345296375959561135218, 2326445723258387105527043135218, 62260072999113959418434331814,
    1639608947485863046701061703, 1639608947485863046701061703, 1639608947485863046701061534,
    1639608947485863046722086148, 1639571818185868638066024692, 1639571818185868635869024692,
    1639571818185868635868988019, 1639571321938499227233988019, 1639571321938499227233987850,
    1639571321938499227233951177, 1639571321939680934214951177, 1639571321938975262208951008,
    3611397057038504814204914166, 1971841427638504814204914166, 1971841427609943814204877493,
    19718406719759643403372840651, 19718403895762212994737803809, 19718403895733909575411803809,
    19718037258205218583905766967, 19718037258176657581708766967, 141348092535062657581708766967,
    6247655387432742581708730125, 10523428446132753762241693283, 4275866781632753762241693283,
    42758276489458544628439693283, 65798492311457738351409656441, 65798493227209081351389,
    65798493227180520349212656441, 23040739154098927349212656441, 23040734994931863349212619599,
    23040734994903302349212619599, 2304036778462607938380619599, 2304036778462613529745582757,
    2304036778462619118913582588, 23040358918116737128425, 2304036778462619116757674093,
    2304036778462619116778219761, 2636306884134069297290563398, 2636306884134069297331581050,
    2636269754834377180435508904, 2636269754834074886437980888, 2636269754834074884281924856,
    8573247680934086064753435389, 8573247680934086064753435220, 115417347084351475062556435220,
    29685021321657259651724398547, 2968504066432280651724398378, 2968504066432280651724398378,
    2968504066432286240892361705, 2968504066432291832257361536, 2968504066432297421425361536,
    3300774172132297421425324863, 3300737042803736419228324863, 33007356006888942419228324694,
    33007367680769283008396324694, 69336917194967982599761288021, 214655054456075578188929287852,
    468961827163075578188929287852, 36329681269075240287852, 36329682604245211775900251179,
    3632969103509537775900251010, 3965204936009548956433214337, 3965204936009548956433214337,
    3965204936009554543404177495, 3965204935980993543404177495, 17521966339881004723937177326,
    4629708018081004721740140653, 4629708018081004721740140653, 4629670888781010310908140484,
    46296695938900076103811, 46296698625828253489244103811, 49619028389828253489244103811,
    52941729446828259078412066969, 52941362998230846258945066969, 52941359908444744256748030127,
    5626370237456450845916030127, 5626370237456450845916030127, 5958640343157771328599030127,
    5958603213856462026449030127, 332283284727906613419993285, 332283284727917791755956443,
    332283284727934561456956443, 3322819229722012559259919601, 332283704203347148427919601,
    332283704203358326763919601, 332283704203358326763919601, 332283704203363916011560175,
    332283704203375096484802113, 332283704174814094287801944, 3322837041748196834537804661,
    332283704176391678678882590, 332283704174830861771882590, 332284123650254629275845748,
    332284123650254629275845748, 332284123622264205554845748, 332284123621710398996654576,
    332284123621715985947809075, 3322820907509497164283808906, 33228183139993142060808906,
    33228183139707532060772233, 33228183139707532060772064, 33228183139707532060772064,
    33228187334175992060735222, 33228187334175992060735222, 33228191528930062080433524,
    33228191528930062060698549, 33224482793398522060698380, 33224529700842482060661707,
    33224491182335442060661538, 33224491182049832060624865, 3322454647842531624865,
    33224499570986752060624696, 33224499570986752060588023, 33224503765455212060588023,
    33224516348860592060587854, 33224520543329052060551181, 33224554099076732060514339,
    33224596043761332060514339, 33224608627166712060514170, 33224621210572092060514170,
    33224671544193612060477497, 33224692516535912060477497, 33224445672060477497,
    3322448202869512060477328, 3322448202869512060440655, 3322448202869512060440655,
    3322448202583902060440655, 3322448202583902060440486, 3322448202583902060403813,
    3322448202583902060403813, 3322448202583902060403813, 3322448202583902060366971,
    3322448202583902060366971, 3322448202583902060366971, 3322448202583902060366971,
    3322448202583902060330129, 3322448202583902060293287, 3322448202583902060293287,
    3322448202583902060293287, 3322448202583902060256445, 3322448202583902060256445,
    50051214546583902060256445, 96779923768583902060256445, 434069226762137244395,
    43406926311583902079475801, 43406926311583902098694988, 83490604712583902060219434,
    83490604712583902079401948, 40084596547583902060182761, 36762238222583902079328264,
    36762238222583902117619608, 36761866929583902060145750, 177164115682583902098363410,
    70201285656583902060108908, 33439908458583902060108908, 33439908458583902060108908,
    30117578694583902060072235, 30117598898920912060072235, 30117598898635299863035393,
    301175789602708669863035393, 1171464791673222669862998551, 20417493974495912839862998551,
    870290356622369678579862998382, 56912353903166839862998382, 26795260745983989862961709,
    26795260745983989862961540, 26795260745983989862961540, 26795260745983989862924867,
    23472930981983989862924867, 23472930981983989862924867, 23472930981983989862924698,
    23472930981983989862924698, 23472930981983989862888025, 23472930981983989862888025,
    23472930981983989844, 23472930981698379862887856, 2347291877235967089862851183,
    234729257593035139862851183, 234729225573869259862851183, 137512645964098469862814341,
    67095443342098469862777499, 43623026458515529862777499, 43623026458515529862777499,
    43623026458515529862777499, 43622655165515529862740657, 43622655165515529862740657,
    20150597023515529862740657, 20150597023515529862703815, 20150597023515529862703815]

private def block27225_2_1d4050 : List ℕ :=
  [20150597023515529862703815, 20150597023515529862703815, 20150225730515529862666973,
    20150225730515529862666973, 20150225730515529862666973, 20150225730515529862666973,
    20150225730229919862666973, 201502347627729589862666973, 201502253107099359862630131,
    369779595676412479862593289, 369779595676412479862593289, 369779595676412479862593289,
    369779583861297999862593289, 538057282931297999992707741, 538057282931297999918335573,
    121116709988161549862556278, 137944451334161549862556278, 2557168626377161549862556278,
    238910899410161549862556278, 306221864794161549862556278, 16827903586875939862519436,
    16827903586875939862519436, 16827903586875939862519436, 168279058729680469881001952,
    16827911207807569862482763, 16827891772047069917819616, 16827891772047069862445921,
    1682789177204166445752, 16827891772047069862445752, 16827891772047069862445752,
    16827891772047069880854584, 16827891772047069862409079, 16827891772047069862409079,
    30333303354047069862408910, 30333303354047069862408910, 30333303354047069862408910,
    43839114790047069862372068, 13505933301047069862372068, 13505933301047069862335395,
    135059262389862335395, 13505933301047069862335395, 13505933301047069862335395,
    13505933301047069862335226]

private lemma block27225_2_1 : Block 27225 53599 2 1 75600 :=
  ⟨block27225_2_1d0 ++ block27225_2_1d450 ++ block27225_2_1d900 ++ block27225_2_1d1350 ++ block27225_2_1d1800 ++ block27225_2_1d2250 ++ block27225_2_1d2700 ++ block27225_2_1d3150 ++ block27225_2_1d3600 ++ block27225_2_1d4050, by decide +kernel⟩

private def block27225_3_1d0 : List ℕ :=
  [0,
    747590953705668193781885063667705630536368852714286143324005614937309823251109180020962941991875697881932755508,
    0, 0,
    4406346116667775617281062099213576279045972395239566704157277279710159661584791877669358993672,
    0, 0, 53417797417146137621099021243735628671437879589020010593537617004276706366361415, 0, 0,
    0, 123186049500633982373332989177348279565458764996847488891475039592, 0, 0, 0, 0,
    370097406554056056524544228089968133458322243881877889028550074, 0, 0, 0, 0, 0, 0, 0,
    1500090913391589682612930067577712289503741831686414650, 0, 0, 0, 0, 0, 0, 0,
    18064671196448618287494636532338856052060543634058, 0, 0, 0,
    412423225452227698971900071528774629187016715074099, 0, 0, 0,
    1342614897550986828432999143281988708748261587491, 0,
    30929911157829425330938121836866453032058789321456, 0, 3323140950717925231891182732988, 0, 0,
    0, 0, 235208789141343659626523445143770331526, 0, 0, 0, 3040616875908494857794417472327343605,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 240616668317556601456836208973744166, 0, 0,
    7380135818756739729134981888565370546, 0, 0, 8893547935384860508312305165442364113, 0, 0, 0, 0,
    0, 0, 0, 0, 10041089849925243479407575983287843, 301553676559259080656283782692996164, 0, 0, 0,
    0, 0, 1772568046666445830528195044789250973, 0, 0, 28642000443307293571303071590631572, 0,
    53389108002121943839767580326482601, 0, 0, 0, 0, 0, 0, 5809473844414569246719810099229892, 0,
    0, 446867886863198894317797735721598, 0, 0, 0, 0, 0, 0, 151307897306913878747732756021015, 0,
    0, 0, 0, 0, 0, 0, 13280698312839268568069009552962711, 0, 0, 0, 0, 0, 0]

private lemma block27225_3_1 : Block 27225 53599 3 1 1790 :=
  ⟨block27225_3_1d0, by decide +kernel⟩

private def block27225_4_1d0 : List ℕ :=
  [
    42567913583519771881810866794930824355554030598593462473678269926568469127929853534998746867272791,
    0, 123388910317928338509650669418043716600135476945333666281591153725521385,
    84869830703834662353368206349271141042886713589618914646284191434879589730345014461, 0,
    4810786149368063485022179349784244719843428042572983713694871901714150936021,
    307274280014994734510534431551362581883675857369120120494573352591141, 0,
    3932206730156950392564492364976529304042581,
    180694309794760156788823411011072130262300917502205, 0, 0,
    34688816104746925161781796848075287333873475914151294695358423386591369157281935877464225149,
    59327820225799407184054315536994316376179383976750426839584956369235631296,
    72902687151944941896473089261222204837876680754315671767451194291769069937, 0, 0,
    391594884261289053146130237186987433388852488625570452930584471116,
    1073887477709132364634250216074650639066255073129181,
    18569276650379692992173033949864125042958924891738,
    1649492479999515457289018980593382427489150299867, 0, 0,
    5177476574429249509929816567780790823872089107, 0]

private lemma block27225_4_1 : Block 27225 53599 4 1 275 :=
  ⟨block27225_4_1d0, by decide +kernel⟩

private def block27225_2_2d0 : List ℕ :=
  [
    5880752737075485878743327936296149738914963982061074429390482138194792833617068263333092681748092961919312011384894416204006294259306635116868319251426594676587199388560876897914619004853535409882926945184790065752201049793537881563194607718442783707952659329285219875288181542949583602739474176766722417844738272561742136217449225238434464595072545093442805641073744203122427264486797712116705670578019814770476540009916833143895638772045952231918925510205598799119206971581092930454248264511782529411530908545337830134998610354330022552107189899410415577962350150510163360226463800660883054638025155334365952831103582874843207045242164259146543906005427007136147794791697991316145120700077964978339892959162599421758740974228085034802353056176647563771992011328038477703895072417803783108189211679887950794210797542371468317617452361509639024183575688557423405592366570234552401735682042965238152836272978751002038715894956701268867674960017028237022099781767525933186719934759054112699148992811024044356870699754379508640811286181831605262957244311975213616851314156874270199120405697211977522363099103853970089484867771107491775692598139081560243273994397071878907873751130142968466295124611057133389637400872508586094869088635505094538757423203194882056019627508545340184942415032460406885119513466016772034620230080505218623108479614671447367698946242294432010222788256259687583101759864449262416254963779222710975639428846952616258415354864625776667270066061067946983863136767210528862853780524029257436123262208056102429760181832661485875993605681418627915652412733816757792598120994274822532113089765858787322862271766919318015386937574944471613089114534616650482699012819005590733748461433469363098850150514823314890148717498522077337330953395207050925564038416597391469243366671507108230438989992599679412971456304624853687153503354795547334680919845289152710140208158983790637594891529309500736650997216168922278368428279350552138896270850045688267191668024130094398537692956591815094373221297675846387026282431129936706283971180593817004587788850826317592437112936890464533834565341321083376470252333287896765407429528422191775651397053946540190799251748742324456559491888222515631548042629622240220633224934220255873710182230001318699790822926726003436410501769920491624937283540858930815586993663292952700743069905294893349404822304413411752444492810547179170757694562150433307637521702128017047074195283050843750058455762979123715215559369075799452372252907116583136075618060914548932825884021562487331770813557109010133129527288959744635990052744966003087479267517744241986870164474376406233199139142605550004928984888994719570783736594023871974216325716278486548591495264962446863042550713928961149544693979024090883434415281819526101058774150946670990431965037454689915621294133456745761676757550488781458077642605751403383412020358672890246302974947360224140988160172843445645781576110601308412439387146915105070854444881762967590549343956634904658211386071028184028595016963651388231763062781698220991097320187242708724203167727397684313167887774268635703802837916088781522163199709391029813671707661356932839559438031904083179699007520091299738229643384971430773705251216273954480790174571008382626201251095014917729341510660165336023045651311728578268356712735587816642956623169039250098130823828154901097731668296985820171016442222554200809444188663709693802001596655022434712866978304990048301548465735689810976465297055172156454438452734898059192501204445709830160719129871725497147656008576684417613815729994197423397390161435428199752669946287578750949483760760507855915788903658348774219913306773156968476307694877495438129799682052894561208837982161341311137460905784285758832740618558098163421379770732669815332603604861996300622827163322185966367606653087057095019701554952655740346541737315664017251559844439911438016998915876443220731248269422400602548774502348586631161076043963016836652524263943174183899556106742852211108981706573656782083553978599607430119564726018522813529469396319956902005813021634683461811508878487562767012334923677031239440366872564137395686401441484057614381769127983388587974721565397897953692056434409103580203666695579921159318785227197982390697103484333798622635765518568523339777572120077315361921428300942245473894116860601846047,
    420102303024968470299892893223572752612483255455173064543217381408314782126865665446402517600708669367566981743816490376360380239676886202093270857771246658117847479314564314202571326046781388552960181326801211799443944846083382866300002630139198991033259101255227576378229119740434091775777596723486275481027639060116892882016121765483397523460003950732843658364182915232458992206421490240426227038636485788393333735359351741404272202758303246204784420774244157154706710899031639045870554679050955913925721757521891826088345514560046677850212212051980330823361716763730534956627370767413559371033516946504735457740127286790195761804517829938258610634009367785250153324685165048242845132539611753916855179012072939493837430471567170141981527581933977967328288097643567252118373610046577502118338725047596760188585455755912769822548613225481035743416041083806528963543544323185350768834983470043916677680793910512704022376167660928353559271345236339438134535048064785588882249246341575238123435898032056122296862675128147424204266777776409904606452911331613764365107108341080104333057793193448280138980947150870205131992849828881359990864230628349112957468319046331965492402409148655734578461210161025321514071892134308251823524341233858197037834859363643087686550261405587148399339656491675579373744066788220564029580146461262389049733044742872301478773455832853372869412403674821192871228734360282013677622985494306940358723368050026673905163882315250774268299920410228543212837902475767670232257229362251526342163631071574613373336241529365162517736358920821961289367000316035574387718106394401403052077971573137214412095329858229717898435852970040284368011873333376757908885228103131789671841877391768368472563825320139136389735449082765090566557329899921510691900063059949107946220089893960791241580774386952861675136981954382000235686497646568126588551223297156644080975296641015247930557482431919813853025115112302984387562353362571456427839183960455483750445628419382605684457301668503571892067808244208155435985808282226175921935409716525855449090668171507394711325645126939501573375083402421736569306206955995040954501675291267116789019726105064085715928135955489379883451488192655150872417736561129055962618542082192732527040419810169840062715418269461674941965390408128301238089636803512074646386933044102409487122174034506177453189115685860216179798915327369621780588706284155521573231929984978812270926518051844841721581285747200274901695141185848227853777129555665035160009107634654340720531669293436663874923301936884626473138310953157770749207307687518662698384829846176143399422701764189870342929796067830855467531691348732923215435198084726409726287726847871832305776165157463042002767529422207245360032944893982089667848426725392296995214130208595403324009973096379020162668377730896461049902192958186507486849634302246034772687640150651381253376920027050927285384696253326426641158305334193582588534956149214483374986527384832858568374715295649705843771220163113557692310414973429398801228891726636674379616994015383910145812523787498484703193538716521629533530284962217683624665310575899989080941973867381857097914659325591826825733251792817112605740907698372269629975798707541916934824096548039851615371526593851026959004932270208445668997732430862798780080038376710383771866609115436286634533254459939213156969979730468077917569858333045452645037989710366619550970182609340237512242442004397443263891610297879189974840041765588154403120504017154097042000439302373793645221714603399238877987704636735642786703316976454805003270527863603903263003965048532781013124882793327724138109328727644888651101160675252505724381602104203138056714593083768133279496064593821262918157262045651498008923235101937231131989038362052016194258675111355927378531351063704517032326246236148469194757485993896961032507217447,
    478929619266216616315037366505851684191965390804784413045846953239053323697508360732470331847297954295301571479950038598818938646968692186629564277767138813031855833785620061331545437935176208748506473413311029327311815542226129881975634689407204999516643967756118305626055651359715572184268343298105367123246828475331120258019006361010558263848952054040104401500554143469154324913535718044453857492084159623987499006256290490904464122058418420319405861346919219823414690284438446668286363111257545267682040961005984495796910690823978009718186558247489862831696220676735315047582062429248348701838659473389893941438356219597033683364135172871358165187823326480947688261017544622647274371173034489502141330310750010025458929449231340242124513406512340834970325519793752410734114483125728877114577626064547777222850192044813109412126536292764521019775496966582314418482198708536473996008369279613796474716631060591399325048792414691995934403952999861742941629871516978096619370765224572177806387662725773431414970075857424506001193357759537821157055549849163137675687313138895731225088615500837536989170220600189143396378998920802979480772127398077124432064600510362697460332765700982237330697492924087750251548534021900042260454946843479864324495917822004755029130151303247405683642073156654245019448035576716153286884132086082270757178546113185989430160685493283265868540072824640778533751697613451546942119138598510802245274960878400737933290201827853167156691321037812832104227203728836562072850805982611994513189860160885791496413578568153759805728075296783821857064304520699789085088404388445340497367768021032263045160055329481267914668047064261807570326660368673536565465032113610665496712027920121046476281320152413092924765244900894132699689017192440554901393473384950605726532776519971480333279733476128719384158926408451379058793771294909950003861856229611875123639494041242465862153306745122965534833441451414578413957454101793976354951221975183645363430850518455061434750582579834050545042792505862170928983953494925338255986930036152058999535685982758407545329776701230636576174339781975474566866879519358821530804894447671881297759331414976394311040627635687368724328119393830406065123758246275513242752684646268659116431964857251113223892218763626355101118201000751285837618623923585755543743892759303169882253129376730611290218200619207678025811290018227819487253272209275311021487461597406870227742414963188973601027772313816144697397668578647314445038110243620708321663722616853942800954906975802832843479252267961235321915736631700684608939385186143741914571522215869699000338655947986236979386823749402627616143348875210041821896209128239848577831645278913309053624632076558202131816416058361125295617947114741042689039670757551877441811547284221729608529246862104112452380575590021992610197686495226128143772799544134002050280884379636270631020254150056886535080033740281498238684882841181350463372183873898038255040889809142115578941515944277855723151593032862197765238220854302875494866790754021748065210895767541251937192706955965231735030896555513904693176290585183649871788036214936777067831899589172599165780981057654739677132180566632033193461913512742005638941713977869248466372613855679928786244074230531325622157724995456341494948185807723604509891976901596240601207964994686402138320499415220870089363758027915389495364038431244684063064877385946986987593845105187961662027754682095724446588065310303612848763350521001312199935177311859655270670890716171924283929088281515792454647208263382852427446464759195207905431343859429536712740913284223528583452762507106012215663504287460214759173038577406335178978689041068359869621717570335354350731306051407009,
    587584987392509714344962392499390711499378495638027769439783326165640152439965233125267496693566472534650150098132157896451918978186225032300935238883933813520667327349617452180654411833690572969024049998802884313690519281436735687488241999914246678436400996665739180579140114430794940924959261403962906376836350779907816285380599324062041223926002247547255248393880651136252431195669227068677827601519194942889547209670208970647048854312407892168513481202907875961584887146247118706917727851335985980700069043437472423441216949731828022487541583696223986621211695672245188306163785738383155163855846540920249463182599138901680684897964598362113809816554059398068514991082579292894093125112126120469067738131549835713953540182008668355484246508264192895963528055991541102475698016549561445420531981723441273636024433301758056375340106728701105329039194013733248605289784846996551111409371474357498722946082894761886973480836675410358043542792898031758219359803685999524532540760283225834668066703661128336700326622680144561837498371954836751496664774446260775634040929354587167927323754828477023455290452949271079053748764140712747566435136342729594850827560295038162055473024220753856223749469112645956697962657081679212496969066275461557487032077390511768302340590701026332282586580100614412441928619020101830165962501064866663040848489000805444318042210866240351240121777138271248635001812933316541344788786469472658880581932586006337560178037445361542013039186025459486548100216135568179255369365289598880422972517643658275896077619420160443916421496807657210633277649445393741513512161481937081307619156927663301058191937701600454852046534172916045286431923887769017024349280966296932189240224530887373007518380887590155747634013385798412341703726265016094586239717353228214157857673141071067984632251508567111921782520501067887522851490112430846800766006868559032218442208895067970994986593460727519416149438903393310100188112930140259882771236466516749301187313861778984055172916123793766878778922566358734125937607428807313270903308500983524362008753397255347530029765799259400813052259423431755067141810477395433221422391132891376451731478423237408656801842571015007089309980101906441040560064444815169278850086478935207326431529942940640041270896907654671990717355663074831300619928668517277049269349550568551740504134134449754462064050450395254029161615618906971405294739747075446239044695207296065353076039095915826823755110598848602608308443443161455685087737139090641872039115580283730643704371797216891774181176666730675805097486476188453190485071521518201342017027852288885200199681330813042010149759450821121823617361933837777604649333704122130510717055299488114055122637158212402886423373138936664074372349384160086848289699957310351288490763903833211894104924409237519726373704602569041906480524312227237739805820660098275328944342298987399475933046707683643025382315378931633022332002960115127980096522357509055854231744143983603825538110103769969399541541939251533998712554852393726961085780633100800737532212394860590410566068257497483250680728680124035244019865345737268464259588488722609709463624705624901807435745201408200701312821581032550961273809294689845849175256317339330448706562218198316247792335813029459311357623303350142697241536963015945890618677977303330091646132428668772160779063537403997572636712830091774019102771074531011674427131506383335539928323291374399579203858134183453837535369041213531578245694159843530101468544371413589423565294472780841647761221978932525941764927060465454277185813555452198413318289218674507524099510,
    193482110148432416265256426637520316665283223930384671858887173918135169939360507354784088670063695823794096354733966942206978957086438529718626716851224854117901927457363514246556646664544988326554191033772750523775339053389125323868098125792875108024792686176153378285732709497411184813708830105411926593922658499718623025578746390412152129841823112941501759636575929886343253135220414711563606873451549868134630394132797214958445390241254718193767577639816398515384031664891103800536352497942559598162022845276389705548343642090295816781646819630727887003548499151160243697537519979712634615550605417968571022007059078308513218159915836722481573567458694758176360149244915440460054975883993962928411111448992511332984997155959742093495483071257595546098406084439338767746480336530061471575208126122488891117490817673593386063867830742374847465878086229512474692740952564846760048819414278204878941081186949566544338777976870879006728001589319122740903539524753197614595177353513643474320866437973401263819808210285822286302835314068256575840099700354065511060992822517682509866042681113095781893907244671007353003457272845255572341923845632209087215122320008534302075742505089903807908194935512520423392744133016615992220240209769988477777268232291219895525959080037943527979790821598496572153428447037173327231046215718791906575756815893318189613511421386809830492313798029923283430771414852599606764719139326382420390978834974191609043007927702182777674660616584803523950448260644879474715239217033781894476145189942071039240180302905983510947764164298877670668440455455959182721408446269385434886237040396559513438843809576863124488691764046006051118736475944694733179046000730025300987657786624666204482248384632512121177245969997233057664969258124489595522118171367690823785028404645328209364967409729130690242455570988771046244398049878781855805888036065862411983902416746370186049188318873675137410105601569390640598805527666361569606491080483104327246023541322042960201560638065386183142524670879199064498577376832611454165527456163611073579253299876307647996384772474443178888976890384170141304982600346758121937911920850065308064285817248332180439141923354758975016826797814697344403360899494666701189463284455023429836182372516716897772151405569342002522708330144513600019984868083609438316645617515762396024276944256741736612393176924738792231358968286729332163407299689966108257048362627043587151214558545705156062716872881656092397658573097856359089773424170557284996333613271683804960014616745088582431934693378504112594839255349537252134643050016386910616428716371508169232705721454513714868140887993574115915346487124007805928229567538662338553869848943702695530030820025613003089372796508177258917330749966715928074847419517285215533039140367750623716356995082482550103668198368083279245597294944231186312876493962465410581155607354493877665073754192491722636971803759328452644460021355282540057923306978473251479955952421992273483460337049937423392047859413770672895826006053746342851543363365891860461659890455991094498206872802683422666167616523362492453831920173633408975015098992592173994968493366206159166702022411360395645472997654541153306598274214675246956859155598408794802531364724933580388603274010638179444802434429402554707563627596825208305080042783142008164980454016895416455787410408887310193135730864631991537371169767708840293469413487726200,
    83064788613105669728704000991980166994450609548586237473167380449147151179094966869229751257133378011812222876183631591861163587580235816700609033780640545766864345716085814721885466152794940093948326960300008595353493012548042878782575436364401773396100214952070576722483001454292128231240295083542711575958304738034907581413614627064821496428321072897464926203560681294714836257125055071463157299962171624286593802000332336896978055364913831407735673159147194120134903122947157792370936990767696291940778962577954357902805798820736163328370767033029549207215579077579538969162570989225459827035391368464282605174469897472081442481193063660519499988058803957003043830062606113726619526177837390288527638553492428437150295459205039898162765815030540059152685682778466054294283815739842457288618722987645249642212551685126165410872085837317559338332367846757718533840765793202314837838721759762320127233043529560419299085386942059519247193663212900704774330071488070976277030061232056717617345134819199280348989999384758321164071475407832789387923183972854014086890892512176815711457954575944287768560111230400649099533310512970750688426228432174835667417870060758077930556162571438469891358913630182201304581324519786291707558192573666882400104030659816065488583720596387828914049507123450072729497843368095783130517149779715087217598622022262958551535061003886781079624089540123567349432282242612943723682711650897822311620042997271851163809072366819384785122459477254995758466616203022865080102612358971375985887465118604401221480433723658661869407721683701461058437190850976465994432737625458662833889837338098588972522211553813088642188318994251655828014688296043738845700051066835766728274742505212336034408987633583432289397779489612651336509684401114550154046341200186592925388467075261107697537037007376887157185308515633722313469088086149710752411390265944959245915844702064116572387227054336567617213141435785346286838835220706991081675928863354693531992936458131860237423210997908637741213662227516827823585228778829007101355839742145987258381777703776964317214652959424467763365875837941251645696153611989225958106367515085782778830902708348833969003548662779106810016675244930649855421926097161779345628480360822963436566358899029588239781215182512479669533273137730895314327734075277943004259308938525949203465908002290090285799328293878529909781793844979729489387205087733281357955374583837500805252489763312382861294765534844988857621881435987065742683224615194939515170008909623810687642399526161382977304534984907389343660371877377152794802064272967249174336326408725647125061890970217238203139781759656895210203518970211178817405271366023224523908656980214126484771875916422703622906886890459500894666388710113478895114999713540137623352180142683894273662489019574318523640286800614503709513759341004105429685531507683839234340836240673784621308808823555338270948333353044931450985507614485582265910462644474385029133297773551085279195538900031527366196177079686104703378749227458762477584201351617015674611420550632786855570643598011826433824518067937582734848022962679076425972524217840735387569793609876623030062065466714147241535605406149457944271937287706261442217808382524133735699064654696742092780287346396714940968236837601891658,
    1516274651158488287023516937872264220953799926110338424255196980314253555094420665466968845929943853261704382185125587218955353619959539153418893454948594872359765278093189562302553862509671417931609070081611727388065254120150473315128372207713673339290972396927871727746251611461201556260439176013576028426226029498001431248436260941450355493987567907989505635058418352148090179934450819051018754196518681397995858627168457432298131282974181038038527208387999388333025615001978040818377344822225742414853154821209179483577825594930118458279280831145824934716402189781579212901995511546951393985155316224166473644384314649102314004200914407929996414901959611282993833478131275576757172103605309872423886075935996566041057647132865305946243713682289044887471762082384887982155312572490980754745062767449386734271092906467808649538630301286974056507747402842770725649211731348810853370716160036896345519502284787913897262877972824831423481213645939013243674586341008513142758400957188349748105564707411029675859938762546485187982566393792977767976211127209479072442006556747751480298229593576850493198956445213728356217787748489760752042889430556148826467431542749408381742820045200963867375999851164040050578464835274333996791457623450416071460069853161404485386228932857139128176714863757851057304066843375684973485520010807442336906745353760431295029312454468429943706787242798314633383784619240055962804555980573749711869458331108406831127647985729829136204761437429138713497646278402282113356220859263847268198429703640537572123712438967206541445359002777775017524430847539169071382155489841937187170630227862869446783813136530689447553557496199647663572182562262776800992350958768803823647772053968616702855318851176704143537403430822520841660004430624780412741589856644110236543020152512369182841038139616598870276574452568125245196115903534096979993055022092800944664333249572902641208570250277236021706377810810652759060723282259356382483363642574429595736982296217300626444479925918534608940577169113084226082587727353925258624044709321246844139814680754399833904157876068052539617007904589940799378803131454707148828328805685325690716592976042807559537748622337931754351669675609536110196611894677168962300985990402046808719520968337840540017160184060638385331023497827039325533399200772681584097355284780920055864313061869196498985285369046967534223904515895298796018601597936515187495247238400777523305017688842945288017856116785408273958309872138196657268796295118946622209206100585860129692092628414823937022311824732645674851256816407117838020731741692448297731237665054351872048110945837548647491463664460486727257110791889602986583410190370360816803670930898779993622468612817035419165550727645588905252307927422151122513172992678006379354867003076280186819230381581161930146737078692153829895459162526198176888392219671018980477,
    38526677673930164162982304058036701986312326941723775876676895502730917922251970586765833231412280824311728498315678282916700664331213007719649143218699127782841877686581759711059623891146513536107424828319536614188486424072783171374437836591376792838423540483561329791435972411979802858218973647228027576555995518918269682763017620149122683991814644601527262527369524719836488688949355768578797925138479804792203339145192202115548584452612646495751727753239395068416464928751593695242626024677502563551388317752628988275303390598569169385211601424153565632831785502397444755243968666967032145186153650109097156527198135777819500535036382322318402444490377898978485217767671731083486925472600285436205416904062110229505828154784875414166631497836269116631416649158273512480168049622993181536251730758090761608167564472456489479320830382394550951349601427268757041217460009787837670043875665083570396642174817446223340323434293251525221181397141065158903108138952807963390701415487755808957538058122372620220866972097869434945132178989210675181301284749557225819404318101924121191430993166596733150590545998857282158309862601355966842702750119437897795001552379730386812640765814697657091937864812017964444739327515333656335244938222419497349133531171442453124003587559603442109416796417351914944266056634837707405621459934890837913388915020431262903998396283048117721525073785690527742548324228183293595397827518410661864854138763071367294346424321941791512851742165683973764869268107493320241931728855516624705310305312835196131153948653873162755178567621336003198138239024595302509225199484787491354874666422323413374843959266996492725398677737737949251235071579581055769307836441738212814654229615623383430372748495756741933425447100476631404667851797522988685202296130510126506346849386915053349783230116389868544743280682264471271157404833303157409458207477723348035187828007316877638720078256357061966432910444626884278502077414847178286934903087399980432794314872179672382410221416907710268865239004470346732918604013287322907860845102393760853921723577275516403079838185524211452885496717398270946339558427392315350579225662607937688635077739097329499472149589658925725366904587902141908276656144218178834754004068627035489751306153428454662543783086141278643671247946982980257373609872146781373567433321101339975147066800237927299424368149864445196434078831428966954071810914179669928009169303759808343738111821927024096101846589608408455563767355680216094534603499145206830205507472031442184272407561008957753660543795582798640637941743911147864449124956603987753446601046947432765939001500405077682342865009722728054144132200884336063184982380849816905113070945379295100233639195390788775402966830845916413186854664912195474356102,
    905722113061633599336079114098377131599703326261584950766618312168786824427284490979037865300321466586909795066299449224202291940700722115591070578616250407866496576089964332751104418568297067501130035756943543367478097931529071605233249589618965105876109623102622224158269401307540676432680226047587122156643816151692699832088719465501987019656399799458001908124401864614821624501830335931335897639809117654127595432103504636696378818513078256405132899462838135798902765065163171263149290781758087998622810409532939453479218979733633748462529519341548213376296344765573791096880392281804899200968302017826561197450368898984037171083308227881139662633937995395819862520902653587134806276878781986725022054775733222295038461448180653253639825161082503714946070378932521819758377794922847555335945816502360696908978379645406156595563825334648421809430639213735491265711164611224399614357044172437725035790068779928197592790486943764760538081311485160503906492381669818376759575619437631627679041236380630210420377485764751059560387101605409765048390191560606322436436180048839966172947255741729139368247016258714265298486330668900096214979305666403745837412074904560506282522769815809245558060092111959518833528695086113358484478325973789492461487332881821007425495317927947526678517247582893038717705101703252890783671347591241896354387912444261521279384852809723523375229635669141017102313257800027687693836196100005458829225970551374580250860300304800628458204915792322349085730939410227648173482296886501703846062785145950197137460552543746959802389765081525269316751198082960963285258116229228540756384574966345893988005805210321449425298472491450670977315096298724959751154157493832310665445889633604074303617981190212088609355534831972356287464250636732653472991085049816034641303836349226290023691711941498419754942292475043160886962293256167282362385161882980340972365507565084424698381039636573144198654324703904294047149185304839005205046843870200977367708156002716901710616763099437140237283732151906354376301137925089898897009490414272261311929187337703857003625068397852356589577056089934408253618213366517767559965081839737733078974154632895439650921047381708487401812817409319020271888569955107084177189042821259449815057437130184534497049490492991501233646277685566339674876061580573831474410839892748515917704254602257239835757273768742338181685114234879577628224105238846919876691077309846041335987516274739772322988518987656835793502571808138312371429957336075696729046156123120209917815976082049269218479671756762493143047604341756162457219817880218909981580999100320737765156621510342620874513598689209768808356830800638830826138974693527503292425277689858632040241,
    563785762530804030342845799078030825857952690005091387963874849702034045157134962431821618874541679434296086390959548743846023931017580460847001464402888893674330774832608289917930730045234006141856333314514907113594534915958749665731576356873246044638168550309960178940365959989373105271440116550568071625093847978032144871016015481041273923333193756575079135984805441765268371850381198281362788461476249915027517780743123677419143792170706890806160479126789426111059024088597896295078714510692764133136802111203824574017270034004409502307861303870012647439308568777783421642872760258649027295776504852724236082003514353858000472974232568749215758731107121400033079064187941183799945030930216457572743997358992965589818206544821402025861417791897094636773284825410140500351948442299102513595308752056450660009911178948964372488758688540717447242208363308952288129879510306139592815485330355844988216490315746208419406901171984945779781307851294763616838334876663398030732539041679195336782581170348002710197755901997524898223446556452762638148322605449717288535101385468278627894618081240898986982349798749809092240885857521602341174083628850726495694534153537839696485333735925346746988303187923978087095032240808348266566214576892544856864258572342262204199457801858292213809672215058716632699560568087511739489001132073176809132402657190474158169621427339427136159466962875461115068224503919028957778153874692171444767438160349294856610450676653295129960568152699004380661748902833722125779859470339779574458896470092346384349728216917409424042887298540919621454799321520573131311522503485136124976277917617566295616592090466587199630551396648645955354950558359455556646906960036383800874597150726531643911895004601585579092889834552239455777741361091957283849136514428497054042386564679563185142016268779922421427120909883999127357353586754060698547679239252634098611290931781505228279575958724194215896360210303451880696833008911986890088272746937394989346193142622107511711887983461815493740286416144502907917410494663340782531789014077365443787019766569411070209620956195404055283247478722959153336187616633315672428812577855146511649045144046414070089330241231478704068132860729836568428871740860300753854398989190186170153658896336592817138545508066474769706647776375724905907283662897828694141782276991444055080672368539269889768726543246703865948406721249480753287213254167152581178895378827319040702743896322076038904476999148284889081798461406512174448345048287467764476759797926791866298082832517452237158540368824334100832973114622191848590860877172851670683304,
    46865038487013695379814702290571980546512130985949511404890033003800181535146436433222272871879056672937770191921852850476696621405442947543445560204024170915183007545950065390281501830908799130675200191336873587637177907881873996102829354227130265629658581726586534898577038120633821122834533870808711866056735792221561116362679314725884945086775257008251164123949978696671725909306286269290289319114108667246860111658847148545078519309758558312511576004718928572377905250031706898957275164535177206806691747061609941746179413797284100897441176480497854700898903301321644153227357744513319348408449714127604409975270733033434273709278072759059104055129672759449087408824644379527945104270669459438708476846595526337354109764461475136486785205861962366917357741712198252723530833159412345998241933851908875420118826356063123478337373848990436180438770727989639120650056717569978468196655501230095308814268470320055294780945500791461395335580750307894515462239760051011803792251148033876634773208971755394810837649192669877975027975888730033031528252520134434413344210664328808530178573372207575770990081554903865603772557167481227216947433633477748138172347090551191059165254217067155765933919936258521797494800279674083673331693348596649029607302526547494839314341917570031957846532701414271579447367644756833650017846915625452692581969053733192194780994592185616858732161658275243120312424375303185663194128929314438981305197024513239540189910062270567630143129270265134583236590860227711181437490597614825899779732995518045146213663716117208736937875350933207644642665853319314967771068381333149433276336723962518445514445324701298019565931728506214630313743901883450176995945114349001095909616360735877807630643610652068092639739226779463110369088643699332667372586809754499465087130558595128895531144736847137364859505147279826614082153594566288321627889065838073562033979073303251753594858903061456283645816594322121508038253031377152470393166752070016991304784336528515911424466815811950308622359774346100762057322237690632421634822025894222239699014166124386395748090077304293367918545936331471191509185549048703406050693391331880088755342986001720036764078095882713183935079161278959009278090378930229086463868721996171999919919979695961752215166083632884080649485744256899308172670586109509722061658352849580899406152311090047653450014849587490924206874234255617492889572303621573740337772602634216964146765594940762283901739312669248217967686285802497157484203087410076686127069325261381743022166157969943947,
    3973806912862517091876865529467481654549411680078895305526035872630499252731855612952566553731141913754604404599626527205889231870639367265262559834488995370137692749322589717923485893093097573892662516031344486604292785269965874068689919758048017058285374537658826699842001343785815992017195893462232549071073543690391432930514610952104650645885138971709789646373292171955679854679660613854627804943621145649669867376154169233219361029649057842070686095166039024120733427858538238150045901850415200776003576872383979815337789235755091944460995038503827062889861421926743587297412511998962522553798841554230026280123431901354927241875069404225082058009020316782443898518299128638516988611255495052730336049813925408575180684660873248649771593886512422867426122060829071034161140495633868864531320214252676640064122357912901049211623370672201254269374267225210977418401490698646444881146818228184029208227296951827806891976614835017310906604885769174467271109013299316604940444274947809480771368101777670112802184190026389168839479249351823358816577529130903415889246978952242986048051110512426285591513772060124718402311227489796341824093277647510691915065004004164995761259908239639948549346537422494227017307185143746126529447792209511282149996968711969054424107486669829342425804044967264146250457054711299546589759084444487390816783854103376934573660389677476915974471893617528589162084000496438256495752677316042521944643323487756715167776369642389172053607906039170493385455844583811629257942975147550519611852847429585909036428544858754883757270428618066313393384262575416419188425042690632210542488372588347810125115154749621371035307374785155226962963334061380085034136954995024235944959964155512196446662779140366325710116560744744282293056370018935584762798467993465187641676791881036207400358256976383825022541521059546670263646482076495020959161298653952070023314715080248722611260067259058157869412248483407845767618086766255737934354874356713870522041471987019257339229963376388209288788594890714166723464717879743105702281403097333314683055087642889470659613312606634245742854731542321503120293564908118894788875793328406688257055265808158680400036234033476832726536688090561284094011755262889288746666946594511476908445229572170042069173438373414672448416944387787007628119668373592376193127354350040934732844164250896183800423339528220530337349294740609445753681475618930666877774223833179168507111604237622375309682515523,
    2495305255886258485128632986857905293891246066739054051108699804816284326911142243350524943342445826256214690372907533252198813055760072298287403712019532207056771496436693813916188770093770362223374169714820387109453934410870778701445354146864610743694759923136021764920250617449764115056925257990455377956977888037058955571373834167689139470639718336254120103135773734906301215030847312732211215701226508023780394667603476725868575402166586858653535466591797563893708253871384092063335093326255849221442336736718695590306268421854355268727493104596872628640500379431909109620698924616101829417249254250626521192428283593465003628649482390417438635453658390072194994371241731100056693460142286257927528922406826431149691182058528324845671373506390708346895841445091340508338481346808111177757606106712381799709031268478849416371390322201007848227141950794605735438215762307483277126053391042641020971433539108374682255053611875211303404595795664647890740082983618083188779073215683706119954024381039155297929291416197680754151597120514256467000978188547123969654904069590846761937505666764362715203547402491064394703679222291853403731531128678571885206200781820736135374718125236653504008642286817617961952521107889383791929830334945585716219424860167086337831820650655650681381367379051637377372303051428721922613890142669836771347972807955251229409553349926524277704277369559586118904551648981676754225341238058646736907300373930306480394590150722409829065384022969320963311270721536171365019491221203806025672813165028751349403829806735827259860175004255047381372733742409615642250416002137772712355511761421331988395655295441190550774543944656947157136180150467381049513806466658025630440213392752854322968251272202959303798547189919153888029577102486827554425220181239799597512789112083707925826179660142620424254898305162347355182449914669004343347623805699346601987990667588363604143989441869841974773959509276877643519362757874781401088447734991184086013620303086932405982470103279121265488755127884953843917880308056466787181277506985790560884694772778942628645744472625632031890479065793799731136196198256739979627956204416729104666387461174701917360971523313630509486547649752805510775709042631124426640779732893358256578160067997746329851503646566783223812741382651442666228312270141355058415806051810891865220308237983499019850484051821545984677292305,
    23193487029452465384839310155586042706315831598131797706790350716240087414220848881756243444958317363386988835947730516407173414733584507195877162645980833755316594921359185299048296505428807256404767683684107070637668357975269389116762150081266030874951951719916644491059018487170949279314623146225406379242631031501688479422915600062761724959463813771603274625126075876097138336422094440652928126810968077777256190252677844147953840688964854845854578958829216703042259125319579838013707475796110441365960396696304390909489228447241798839442645442829995665232181418983916771688570229950563292747489269878690492340075315946543716471895984119715794244755024455037653204015097930973021707345358664103668730148688316642613067505870314750434581037301589188874367243660896171291615092890557593715347268727438554716563509774195951215119546452611395203551697348787101546696689213585432417136561170300553912043899366636890529551808830561211291798969765349150834067142300346319972376749897687189798026022844355447887930472993017008238628776668522301533905711754533087405065166529181566254987651372313765714779386337040858764543391409275577296034820497532412797000707055512861559049365495236512626686802953593842431684509604176710285413175012607617156160829234844107851682451507575670970627337102461959983807835511838316264259355457487034693097617647026958247227849743219601051288572192965444264758857258691735534808652798130269820710145576496249318913746133612665928507012836382344206775508290622664080351241731465207609273986725220752131466646521640169706129947437024817053196269620684104374403853388065935494648383311533760145472539181257720174727307257797386442839150381780100764435219240784113633140611832175254907624487070669326815562445108137352895719304994545808498650204415424488287036034710892202531074835577715219991210551536569433623807651157866231592076236868942913866095561406993099535683943217202501918325158645547107321120940465867130267167876088023359699143030871220279566802836142995800159570256993772137814965278605193367587725467694884855077313975241756210495041803790104262934336752161831414787778618274395696700072432590055553406692373648685546955950442830536864416873576388802008132176322308550499157588003055558412346118479734807269988010829986370402608730651310915531828,
    288464598907869668150622762662009243291526536043151574873211531769134233603040720397359733818137628559672133218636960206058472502239112499598643000688853448185286844510947465505497539458033261720124727329500960520403703634641839591230444641949094951904909673111039184019676224482640042895906449854415037694992745988430019675004793962380782839409965288732603882082440514025718693176101008728703870026463882789470493701911390931357585161171566570678508373779743428911834439320129353365420622270501013055452129734254022009824342464122940217661041647412260397997233449178868222937592402290802679573915370958026182006842584232533749426803265095972541897404801209429700956849954215997794809216795026926216329338402606256307532648040534889984003679954765680857265886707185657691033171486697823675486346024083670999527244603505336139257634411118423945854308144996728523386020867282724608454065519247025224111665879583696053076667901088541475889550289426538449551863959239973891785414502760584849311783681387974194102766541249096160910039738246018742725600558535809030202655155304935329982732146607347009137304906979335074877635159204171108405849831473090034139555303138904196437689257982825574118121114681054660002122595166010557726197169602612365584192126778935064781289508777362813833396911541348159443708065520045500191762765385409318044094417905639783347770596544927766533344425077351666647516161610609957575794261880181573824621468562092915494932536691036687280363596169146874385657996925323942376829834714928319392851403257959601290724650507430124517975147658440016901368948279178695589951297248567093054026740940135641034179368728726971825030142005441600179217990688100275516783446126549033049527697867824712525343933691535564452748750107964545177389740419950458034313382125619254261779392067566274714725156528829930108935568191932670854882990865802497139404413742501601110500484864522758959897650557340970929273147835003273794194750910614875658799182154645196267982973444400863802774653829014173630460418767281463333325627953145422188671655788283956918699773323659102369356778404012546007005725552512591912939381675776662222448179727233287810986965291,
    28121912389168062385073680975504538082825340993524587094090594653441033861996663432419655048300887928961291448956435595301190155283004811407498902336551312838096478846408126998825990289571988968747554987195269216810982311304795178507952581326769086706601248516684490946119822837219455327776342153928150776696405209111875333355796839639000862825651711385732498721217498719558249312385523945230744705040995804482314096516738027339346703348311787686026505739237480551225068935861152524786205749057990766633260375117431272420431635939443450688351241485352157500725044533977054827302678930645128349050830054794935541340331102326346236973932884202973412225829944198859169802402374359214083574313386318269094446112265978300350717976179142244961003075309092610412419670249021760347128822192448795740746466830543096708102101512849953053879652725159108037077119019396366255821800166686588853537273792490003575210580866814372663521142066487623425069049252157128624964321802137867171888583585237862171564010584393508313896319273662752426016768353985191679945312665805626937523544458361428645641196357364081982428974457006802714900173109294359430686886788468275495568193482902976350954472616317964478233280644517169861462850375530807719899545358214011479040652200081384729666663747432977136317210279916070497452639875816339793365661732107063065559263358170227911932742355244863104970403195079921409908557865101462333919069497496839012798918068638107517915735763048485478749186385759999259386014566991473902543371663179319101068187680019501085914188947110194153572663300414851754050026008305019806231673009417967197295413917526042817554858534338849849319042729307692126732473674722145063474229977933457390264249198268267569627182785158146030548521774868026206009179184134088147908137854488900772405026959644730019482952151079231599936056328386215654200559169324720826401507386210175655170769478246768236143252535618356467142158998467132268676585951336033904416481732910465465428513510544562748239496878497913750254752643941237699209917532490700416086905504377119,
    3297252155944558197086855966679218257943803416895093624861854340198929167967275832846242063417682801597704987833754179080220454576246713942735431836521443294114594002948559648073697098781394264937184101953650680895845009155581339448117109722956702487568652169958211442768897180309665937357819647631212835966174919564576146913220387311704787513848174507317960043110512905712892330636532399912859739950308029802344421186449767672055480580990121912981072943696776533717920996652401236920008670661027067124533370511716525301477154871677184219942404969079144287941912040885546010973343423099734406461692835675006792712859780678836434765813892837978771959067645631537435901949903682263688030964045790155979865348494179929977663334528962902068374104636229672303589132784517262456982468097460264810460748037409031984853055037385364656499764657990064531402639021315820253657009275986984754857787227528443416215440077160556730525427935107674326733287998015384867571708174407673755079953467829190705811872640684808429909458568572037025412461062519371937754140509624170702744433871878026060794641281942611480731453045372494650268651472922423239508284316176626600554687269073054465737068867057309907448142712049322381553729423866773014179094472823078968402282710239169873401708655459179099941099512120578142819552094704803867655691974253631706321506105050537685006466245508206617324384305854472582619668526905038229713693066734385943620258636827820814211227809342684275820165824323425116412842047187904587624175745141721889715581407250064018472758227541193130368004715905879622926135099941525918837596779293771451691669706256253988600362471287152874572934716601177223074787760222075568420881301481296607850205317255320135780874106993610086208300928689504816284591628566693404186857601444348933874115588163219601342520827643627533247449680498533163481420813100086477836240923577263085956215215458060871303246442546132474922218462944775299665415679304390225011410069641471537679164590658215690754097085910,
    25204382587845290878111026910833325847953681862188898435662532363052307005738739373185358719816686727905563683142360803514821162679311960687104342155337966315935388789367815765184605408442008212780915323178465786884451449194311467759026068127116363626830487110398230269102845329639489387753963802720688310081659730288525163260323973490255495393706555867363405874719058645545345905825942036876638705308061897987249110309467024918600398568881126143454969797084101424596862304954374804768594732770375652417022404953212834807425923665566944463584688777387153436245569491868518331536682155401391566956552040692084553457287779866373986893516078416703160313613427097687905599526333737868891615942314386150611042440038475601223705372408314153207248221301395353238703758574999280149665543922387995379415773848283955702801356181442892239330927009819074243435171649868355790712828957804775426992280659789183387628633489120662180870449109538952402166835472980247590082735590800359741318157760805579632479730282667420293996051913194522746513824271645704187875862517588548487089166222922968740493032187873198146772961002746471793541952254310932312217416352018167111057464235223226326564374250886385392808006799370206697750801433332959656434190181485579000011172223743556988215151901231107368082542904263814589100940348131376483253120208755900245386218969279622868221182977199800804333139198843005863922144429499364002719643894363614753124806136828990460439872397522697809986021612261365009290654095828951118724988535424723859468647718406537348160025408707073399081456655354140074619439647972052694796107271147090288553020099613233853006981618825723853179160958294704989262851515843967191720679611320633831002799097956917845493875655066518252931890030532878972577758754239165879734501790868568584373448137367030898,
    28224917696650840193979228264128381759537786653806999215524961479440068889587699320941242720665311351259289506730441284308726179935427385254155971837959886828008242299698694751814505700799106022629901173898042233954079766820062621398073558961923153168320659523405257077011306144592133736195663542406275988574634865069757931201654285507008888184389206741240805079660779129759973683213412345294654314750523749784088052844400881771880270097410209573082628957214750288522067452842759253683647914724671239860843090927263770653240151616038139517748605700789305601463495578715916744188954646491592687360715128610930132369441157602447922245586015022681481188081889016425136881079398241077149889611214320832725221425504560155363652375341111011801960502031303682969139861082070274208267779965313443834431517718159659604356692201816996388399372005646487019516279160565346016651432497039213590269409157262973056814416277384895626528594726252546392075533441414460297799868530995088792860547462065343275444260372315776078179390188542100723596425813408072449737696515056935421935341626174841520843540104031338484451398670027593670575354648620584690888672327805228897821308343054816628980377174520523269848611885335806315624824742165235727245544975203159394836878810416309493463531209161993861341911820379483667545228892843486275018120075467871251343194031906073378130492008535814625728850502238938785166208683769055920945234013099393807140016044965191056949128435345768343821589503869990735502117861826443622364316925735350181343245310858258615844054784833168265875727858203207035895877131807067327104033207054501596405918024435282106359305077301378374026873423218801904115761028314116635910157771552327617069704489586568811298556474170960664908264791271962208524322235646101728489,
    7133461224496894729781916596325845996267715604587431124511027029335855260350082898064819224946928238540304446855317179807867159102443396746135454440236731856855588614243039328102945571426936251300795127540336948135873598204768462585389717027351528264574502790250422626368414298779968471457499794667700503812410708559779262487660419244394246542246792404258165946497555243241183037898652124799095780982849325889044625921134197430110002173778945524140682141998024430477598032055515985716872983128511218426536135167517973147382414574214140984492945884572114646718611339395985027042436706135551944626112183190274573949554345147946949750815259742573775411903236480250094289821829282850414465235961722940553128407899327548889795782127367683552397373741051861838359775761168924227090139906687515468123292346137435668119734352657947432702667788275903783164365972366873840579379766790566694313454026284703470702123520758903254360775094229773412800219861733712796688640313320353198265400913559159471609735302588461487865398283571560902318382692293019288998248288259565550811556286511208294847578496393215015589870525125246267239466279851575969614974662913428492081053516619121836710871372699893578749956754982510063547136647461972190801228420715261467725416245654477188286593544856433258453413094257302976010685023616875430117317202758347220327163294500648347857765095781172556366502154885711130678791111497049455994474268932904947947858076357168043938476321087491483055240118523357842580703036328190765132597883361600982481532606183457202340832062602493787521996345190132039190705011070937789028730315379015615203481679305523861792119048043271898171262899083943489062335272185189485037353214006247394190629170749529266697485762424646982201,
    10604309613721231513236521082724681180988618934409011003076241812136006980030983720118593194940223307903156252910059212874157409561362509953378396774934724089050433450942372201879293332927054778752189608269748674807254878267059982490200487674589322047620595818927941730103061853451797664668773837404545430613598182968219971227573969215489708916925283422577442363636094128519723932264236550060010122319782972631993547216222857072429633132468372246164875005499676160876716982540520079349236549385424210177045548488879584554945035173460488901685825627321120443678905016261231128681622017608355072922443578104552219888732997702905134283384925445206833776200303570506340394839323546012373532412658298934391835679719262567441176865764624897282415715603096641517557624910159275758663803055157530883485774369694000898842904225128040106591991770066387330235265640789322833634637714866112567645764125248093093565872820763366982756249437955225184647917696152586046898112356403360046168812034639968019772777458433234022777739434380731245124830858450917015366088588937424057019445427469564405666341394154515823823671218178109481072391917981986295612590971656527499533927989270916801832437617389400681097907912274370949898049188460022996624891546844143426054237302916335896936658326631065068632104166308506468540112847575755536986629818099942631386365276409167753031888243564414695054711591893223040142521713933226803969254218163794522459515704502303545526012505554621394457963521780013713307886038537517034525617519353611716254421077219892223081344216006108464669405501067944674628044687180781311024036690614252056915317099279046222,
    621486481016569639276202296194408680306255201787339022054964707809617643425776895672270313647717574784709468942791856782799652032155538327484947904622792557918305255807710767230950147775747099718618212007051183139316154571747158843070356396145603542077583732036800225254654970682898504002220032355202597038548179747316518457079679269932941626801541131155548715984433346188190832760553178516217033856941480143845295322217894470453772272775215056627194045771495423036152210373521062194065950537427606083211999665494665596353525108497068109220794600500213520963035766752524364340204498280353441269176479533395259510878946749019230556311563152755259651886722372728602388272405992243460872070064629347839215395873528444686575975036949932774927032048128338058933263263039264643401055275304047093705133974569767503364327101782913536358444400137345605125398764499713894792880786170608634121137910754367891801417214447232026836968089040814553812308443379318896924470773054491536764422968254371937385003015034916743294734938932373996427590745628038247733950797469304183430052420143255349299320632742663046160678617343519483819188453194643690363667748576051609888945511678229838082737916527543696080681698244321335278409043499155127876991422686255862576686510686430067824547121642545183941156587423165965247571767157774279802311583219724662584512914694461990560962551970389776757638542052057303622653113841559498920257076864185974393988965381629256635140485290548921157286365195886692553401426995571075325823484187272158936259311459465162021988314116426441636324078869492904701662,
    8107374888589901550149380297934742387271598158422283690932615327195184573968096716452570911708664355827779631770378527125387144928199791495136889648145762737568769141476358464917608480652503547654506591345592907771021421602910501217097550895151047654422211424848857646761595640637073858198591892525984708271623472040098509390361673101504489139761585288965760480238647397918229982839058581588547785067454410071253547269844026674316886106456792352184959281269215115850072425886617496438729143799890750166681201491131707316064477895548444974806286855489179770647374968057040582534724283828607276558478144597251608761325674304690785260354312570938520412704606437969032126696492870374846246383799551994879496993393797310150627362018067014300243897010850954815103710688638805114678335463367170174337764328738605985882787943770930926177706453541868753745681796229492398441695164575275565242214475273533026144045807958669607578418109304435586624549792044827411701295856131465901336674268275022227587044677591003304460624528257076112814501906155302399086430353998527086253086475885722588653082073699158769012838873617534769803958969907456978636188321892791119665054077717163866516161632534258381723749564300727470383985751276117671525789106301194746380606471705483602923108331054256087532989809047596024494779027415066593183561137584658038897774806017384083835948069403253029120733391214493201051008053466597341107898273864061356359754429089853325226708100373670719997554356525406865819583574963469800366940151738383704082014462,
    313724339104480817186171323480758280870475813786814563560926607797547027099274923033744787901037769429443107997571794479606938273205874497516698504611555215511977560229986663310944380643867688870696652535523325588232307125698088394836839084205086862743611666264069654672086501138398098838747880243505935134021133998107787009550417651087736644368856165909574436235645053403678334174634057043622702146566058483602316010357653995606482415291213263673511255122230648957547667358034210701496086822209788477158071066211760158987229029561159065066509287047283075572193300176589914814860813135732239904627689176803224088283575906359642003153824867604131953038452535472550901894425897700587806173469854211191427224564060223427028276219879995523823638789477218549109714393626340684227377744998714846277302403784117305208157500749696244424700567927545699540174241936693258659263936014699457944243371755998690790060013731167910070864339157575216538873756544900219945638952244135696528689883222632935698606123641527654584762419825790423094998499390379926168362533967301386373898871483225211067054940901816780666726080031270188745223223501999952204602396650670710713754780977436123849396357849275255845724757880067818019909071118208227405244389830057653447130257131195077530814722005618542578133308586708995652988013252340181264667970371248046191556788572639990947563029905629630040608320622256301511661169565772276928394993255102408241106282482145162012497184011796044,
    164790663696395079952532701676458001212560810824126396606030858011947400175586584854586829113926409453881612041605981717127924138265772318888044120024828319781473577334740658626017225505553635568799149235086917522025703461622597246633352313815001884685545575607549251026711373274542780135406710258522486889177078485497622463006996156675771480764097825976670406936419517809992124602982072439322347854575540648467738856051197398895356504009659496368262944903932279561852540142913129419093735887319020598940459106908414136712012106453830134470920300554110528788957709751073511423632113586719859224157759270325491436808988681783056959970091155459661312148404976594860497420750547184600777171454872482274860185611337181766389998859408572307905147958419529368723390474576242454908378381124725119651777939687679447888053081570951635073406293126195333351983167043304425575079484210404332468926939345196177142166556721662954599040308412494375959631220350849658962208426253652905581244311585163941445357807187026407192116285662061151643259503382837370826930511303316834217598861636447110179179681884192271548324308733149162930145589179160113647556220297389915554848645871736699982790458573618729030323524097293102340279122390503483287216608298071356453199111944338457991657372300302498503052295274343506272809721108207109587292554046062032298891456313942580893256593384150879288562837856326843619870801415874283631046,
    383077648642603972267495556342822947183972265388370288872397742648163794207979474088191678596110014880910049505774657760684385604834200061658553142854451117079373031988780538352843398095738196150578498963481305633520819936522707794781212303960430889322540717707191087361779375317305874684979255188468053873727386138655045571886457754857549313363758429048026037110422548972598596244779760333710118938508080046347528207823123367639766563320529690118088528701607580345691531977698912567290375392355605191242244603977312974050298590820638283930170800449369099542884711662499956355809266032756148012798561298182679694044067808885074807827440149850972461610133792764051493676658287103245905260763873418450915897218057583063642062188038750614226319465882389478212909213058560320287120507389876177889167773891456045070287458249998529555982988698423266946176053357112097765821012517212104279931464578094439721714106866366840180656948309603992056897050753301857468470474902083189046208015543787868845132292634519168655225250563246213352807272699936531421456586137404926198450879291365813619921238290989045996915690244900438076826489999764145946875286550998975759944556745568979704930380472515318300677826393063246089490606050233271656483986687453264083974390410331640840583917981025470809037582947192541497710811665694261870033262964734841991809796089585453586194653,
    73206760311063509249567092301375381419278546940639440144700897017717868875460172629205118023100951270220987893824449241877631481393898486468227706135615100070069026452470378101729235486379667754558410450506931688831748067397781323838217185601317212282705239261481014988280716633348839322865220798723092299470235738908481116257107758516388179269489690946612443945790150766568496414996954933619198345556749365798247710180909102444598796928848900607143972660665705275370228275473998410988440236555999959083267472497234393855429317145031863706756803671859143295530493396854407999906089083432983551089912477022571267005129471790941198574859175396110184520466078799907433824675574323144157247169499786552213349145091041182357792749677562544263127364250792249451093581680499095997413110642508729135235797164890896530175420138276645633594035988188575693746192118474057370625649433216810267974782898974713322911136888578267502346486434061959915649639097760920578032858033465714427536528953332930580475090727330005924339608970270052368772411363710130879659681183142730268172514096639133777331611052552067540751530907484240661775427847684642461427380862708417720463197684802430717438969744042248425357340933064638855823088488055279378983915100568792790214433675447411535823826417059017693475154904414266706663118494562319939861764616905789569,
    344814365877923015049804583998291104486535090832172272435735103802259513088726239517197783076597919730512608151547540340669473861852899318927088690334657194583547601060022430097912616775578169252587705796497607215852707352289548832087144016363843767699300713230120183763820124744792751178618272943694516222374959150355474593364124226853411241829094388582387661986262823289561225275354617005363735790478477145684838893844688789293719536545193886086555286479283780045909120991433627304137704518451439457417667880528753559705627245802514253511213895652219096413036233696616211571595490929951676419646251501018206217135033805234120084225975047233796180532390947648101888060459974340528362969172753835931974736779366764296830508917560520721464660159873753243503035394488519697356057527537460174673721188496678863443236303874957998739688698867795319305323858637298144951818111243982702516032871025409223676142566949949204648173701871794486014994793396717075459982892684769032136826756119943058376562498064089007391458942189861168648977506320179398498194200326757663032300650957974076295647980911047847718234613330836542692701403385332513426857396755714848943808910132583765425849945137891210819344250597477577976976549933850199952168650593923979503967819818879379373049293865615069358269320519,
    15912989734992960097145170951257481173931902239910495427274038313943203753133798253978123069268982299354665184929038584069384291000886314736779161103955218461963208061227681903900128666708565874878741671297378990341356458008132188355865890963495178831028375005672903269015069278148985867885186830756355041690591321927992471198751652115379842462190816375530644352005030255203721054523533237258969443813065296229634850012014611898791358514065344495136267443973330710217612781320406657266080340137296624397712272293768524438959216434018781952547173047345546368365555378064324463634174866359102697080614094118374418852592424861185382147997618224181154584649654228367414737140330822733463459875556710838981681311244060333453461367159236949879340496483826161131436209843898494968268072179457167966592079442564891177073659152872999251926148037657320795463733975884694835346911006749190772516538245431743299183220683419555043071619621973126225902700777547705075662544851056922089080341896054406574464163757800788704044583561216845813367215935385837830090198942526279268503725255301388891224746390361666615838433325132979058700060343884878209452301888354305431072507803148172684606139116681821831868322442989468184183426921798288982643657321508628027590,
    299681923076784931307196733802619882604247556504502764034447981209833439761546292837599871655429391844550925863329361718683313433062091428406355368447393129039930599563429085977217673963945657856565451427061373930284377839952639550040434053102968236334374534825049356020975216102907411815439098311621014917249197932349234590342179181841007037975757387626152205077300194909308411782470603551489726477792209041581715661014840679049299597312283767934624460887385015199020397684147973765822267383030039966950372420748680891524859460356641592085709049395357834492999305137660648178376563663936003922703436590586774420911708349986447664300214617458287118260451383901813027559181215686989381645096066273996856520172179878574563238195686995280450763743447789146048432940764250173572581655222569388553704010626742765603609321994546436100519650992923487411600533039523794041448632475347520306398940456748737659268798959492202815180519026723635142413748743574735489559329280825561257266287989550056472984741055070774652856479912988604447460533367693777334575416914270366858089248722293135885535737739870012323312466505134143930599923752963584082938802352393980578134382671135815131090308099127270459174658432530076431448698611028727,
    1045815024564547044516341550286698268331597443092988249327572376739564561338351631960134580212693080740962208550597189532614737464061433873918243349476018470181663292999514306552846697030663144279080231187600002408279782058490194634432327179922503984023709248766664226908499447813129593546192344533745895442397782399024982125229477966383381950171611610542071269512605258239431479847531830307076766979762012243710612866005830215949097794528416155386929066389521705181319148197170747605924417746878732351952436352246625111937907679520811623585098778361399994170819650132579868036464085320033406826484852970166197807565844949156741506828034980834885049436652912440878780794600292335703250621550254650443295936217877741801851095905092855797560907788567302999622745895932788643536239580810888342236299556766985718098385510824432447904866075208860733778111252734850951352763163446887556334095552718962686517319564392829899121517932675733942300866903313139319720396256025660681502757564363637560325553749423675237150980065258731969112965691438266520812234444109155960665701961295297059358624157105615369675403656070191992130522514600160642925940528482416938467237450430798171016285854364973504969,
    246065004612096710022756416505797107881913732435055386558555961238832294733421988590598943092800635428794677730782411101555593599793666203010059398495983071090113226755556041181642014212879271594221475910748950804681510726225685813012426608656293757696675655610282442814739659694758349190412014760199423553518697526517278278809767480616257446544904429232377839942484187797561937319594017118008968765284108416631956465285899950624795556576426470155379460228851346929085802325891183359980910441149598432642571414993543194836429505635882058253552893089822107279083200433811861949346854811128666292123670159242855506869999246716758741904359484031229500269606356585863067601027170283960958429297361145371278896204710070691688155981546087287538244910574485031118407842790139972068149613620091854594810107261585284639529743364447336573796932034211404726616413298882074338361902397816100871034233270686310718742539350671638987822697241735837144261420314690619535457549554065862771847433680219456477811867566084129977008905766594459789930095473650581759369620298320529702756340852623885537950166885183824927006031571703166186411697418170234538907590815413123078,
    133188267647884721326209222574003551307225356855346364040001578685911897586946743627947716806687709710925475916890985631062460505937537661365424803356538633696130435334173465161518173163004672315864427492233548411666047750919941820641360461985829882380892926840247477620332728206220813968094906220518983766829573680283906233393614517388483580002548077460619048045442916365432445691934395849846776475384638586552284458833934369415215184100127211134662995252900911829562517753789939646514067281824901867262541087515228411504098159565143453975281664425081676390540548533301174848615351163757290594705622413197742413332704236764764888007621688162259271716284282110778253746252596373670384497653139049217551116914208635267724934087478003258578413211382717232002787200085360642266789873328081310883567094984075535428665005840684885082216682712841442646883673193560445579593327812396668762913533626879147649686588696818726588231106033590942402783997850467428643013809414562368630816143704675996265914057977346834162968407785868231995153076870917780877185448856912194737273537926750250500485812485076674181367786675515787489774200106673547,
    12059224863294590685848106786751944723570126276272377710658779003796873495835955233953146180154490844335153980481824924397969424549826187229033513875453911104514888327451812805863794142084657044014714598443985554000204794093755654004368072640520519140573566024130402653219531326336174400015131580929471514908675723131091941468478558041745533079310394310563531854938424361908968359739652095950324020518150041847289704318340036675206390427811107341930401917199105872043415925936051438174767213317261615807008407716980835144775312455815590137469745255906258747616052347948199737971601199470574837726821136361878962227113806544020130775010199496313472033214035467426172134844265418545684931207848918007009434012289612755342101364745114509482264827733842108095099259787824322096181348798088514093876667712918676102705533535631427888443340792390278615227763273433542095152228516490768005869500069216219764184559875488586992795589798098091405379946735592245292698031042172417895812564730117136557224853357509109985146629344703227930213126148161361962796568678225694738958406773843249436687735352274116,
    307200232695905460616332557716716487846323420300592008560392279463844940823152368612635315276702298073949279676782898953506533052980440490990714845924457166277123519224956562915970846253975685667588344530199662582394542317576658994396996671040856126523436814754505541676782557649363700138098723284752688695097854005626840030161096522653440795097792553712839346096879005251553794016149050855897096944750556379433947377470295852204243018002945230961142266470197647703099372167647384584656010996616285970201390138637592586397053217495569420727746839130473059215933498629639306910672431297037776662146905081685211783132458821064142432098514767865995759608615278438848596477487263857567681583897887462931215230820152506144150296219199130361157372822410171794930056338302296088916144306047331834772925879683605206268581302211273948927171368807692589310138067262254199941778181302105459495282713703171770937771155058315342162957971450829104279268843772504651109431101936252757,
    2917245538356915897355788370281098069542142732106673934862910296143234196376520076286538751257939927087830317282651998119572435283631183833457478799012817917125533715145900762614126481029311945673562177977075150192749393207005763688602634101714012311016497273208546363939902556960902325461222939355367873611852450871961588885728995923885640341482380357719991206871841763963652014605547675642485870297925882769442996842171338364098108240730004811522696889405226216479583525604954824132574077475943652736777211655659992503801347846839022112398831077451976484286862715041040206886945798648638970275454572547528441753473905642474725299253348368514365621634655625064337455765870669892243055619424456040889841478164768422636511236169062457239943837056416418358484619683358266027784640844743642248359450004302550183002278678677511431538797022159888671342045730888146059745313940397727731594496946716633250125708029214160240145986634651666757209827155335435232378381,
    290025039581304886203915537287267146467586754531860915061212917214997618131380440194275327859461631612240095349688047180269807520889589408394556567047236667386812452948063057448303312133153034904816370259934139501122398633772555514691722447132115987349408249747140597693593075428841365578454832565069639444363734304733034467691994253763597380153337910409731138775603015082397133545511957165720627513309000667226463465129244381946679324374670692733820814653182769204932200820310119149092104854302527646957047584245055665423000177728866670389166971860328907174448591250459592778353369316884818737658802412702261749617300871536125926917302340195311868631512270933380205699007056638730758424101261504584178660815038968153089905306526367982925301475827864683664458863774569456885434529743938336942347222163259938885819433052344765856878424660952338588427835241438703135288200875774763249046479686152341297957424844325017339926081957201799844418247571965587,
    351921516683905213589749891022160693139769044333642596335418056074094246787742820749937196600384744656305198390742457986646600028095455852027953671473105407931463068557490643302912885659983135441987938135330688336590224132841244568697881200593281823466334702365057056888690719126758225095680124048534733226631433289350297275365383204055166806046731591537597864229585763642535792002572242231569952809386295499237063678760849926163167764699535329434126949162314874059565496320275596775453781121671282668032655514111558391107551158393102761192839625256979488155818683893603115402839859671510307800793742879396320193813995821101217978380894535620484625583549636062639962897675120880053625205302952439643471834524318813411283708634295026581181745514228433168866030985683578283712643432427987449009036868825825854331130620590113297793682472142732002792219425119016787119992082920128642359484366369116702787683813,
    1671035206622480169875310855624241818888521802918671275552690325317793645351997763373905060787008577630509793914749069249025714946666817284328753057636212265538344309850575972681640891430950479452609077016095671951388943267079272321624777131312855698387292472221173307226846671419817207644396824988241501539186329736586318728561453674442108536478077739269091519945109552045202125877672847131600103288483053037107034487840126607482977729516805236589830684258024649068274328510346704991559903872483833240525966562671295069033344009695351768519454758666819377831301241169820502020293964057152613421916136126926264287178017448505951410067849426233454997332751611867344685114378264079603031089018331045965993186772907239420607526200820533553173869387870037782404210786656924662220067514366380618232908291536745327229518282159091022101931039173564473923204822056529728318514322535376105,
    2045523009040495077245414146903893511795629615015176337018744028210063752873850573279522799814459121678935926455557678169811669456525476559959881633333717420703068444405522774901059213257687788691486157658612123018151904515082256610401995288767713998873426033912083818577579588478852095462145192658607907037569474492633135926542222905619408354654413601744895990657731803946247329072605072357458201156418786444095271424621358838334725589873245972960760722444269105474899037946974373426598869972298206708632874487303152457910249021835076441866906173382588554229475950460058434654822403306602997548876751080460284801710877558896304663750187376499578232508926422526923754193392187066988086924982049521351996698292410940006283228483122316800412247668336465835235209401731266226157004081466054936161717882171061593686194095810797979651762018809103010336903842317618,
    8026592620681023113650011767961331767976256146077826046259959877410172600282956406355927681022421962171258774974218988629788930363443489963623194695971194526270204666088720159125640302212567665973692841228147383379017104567625994096157084641655648226952254325468027098221188221484792230763485569835984209000172695691124391397088609370310219856465333628352205295763330186341712389684181479539567344036884874872102728835172467046268970172347589467194094389538890541747512172555559036950114727964156778453141401877012507194022480414478053823245494776661023841444515590652211112074338990370701207978687149123599980355218394415961475764273151651850894999206510868797570682551491009113762345353453459626489505985051963237705936417753772666181190740212550047553431378248786605997369660194647894894294911743697192496380908202901,
    9071251102999805527393492628694151828292329915412982056605560012248992507748022027309293283350519311711566659302020539803628197049751867361683832881773868811618237671123455719440981822741191107664261522931078722875727080228018984635776345535571027202766866773394451661224067115279507462689297496548122724923443648531642319401155758204685737621942067983806789756073113199657776287840184820274167393144953958110722134565283178774027860503977495337922133443654333824382116996742379077238582378804035747760089625322286149913003381018212292837110288942106228145343854007670272655633003466394140103332649532597949822731745022293073365964190128571780407209035261927342466103756094715974897927321680010348448238302549418280562737672552389152132346998478128150827685662505547271049833338391268432721536,
    3013261434297695620062299095074277702772802668995825709674328941187449524472040974830047309478591718273927881418808471710135271827279149506676835826071863984170211165427834257575287632260885809368513752450257936744664252409300450786387794363824766360180877080250188040521803641441775030275562074291014378169551331909380377909097435234752937511713035163843225275116911655603689553841569581220113475187471404966705921721960663609413734362134046238881368238830283026837781269507580080057396815235385585904417198273512195649599945148569927678611196121210038792738779983384740026868058423435988788988890553176428503921978998507115222333080793139965108803123484049469322873671264033142273430319180385653288171522536841175915665744848432692758403454445103960334231,
    4228150490751477881909779099141300052208857667401242893337003468501246860105609798685102594914678057644974076387902420987076261550615173782229142490769207250006450594933209703451399283335375378583498808717689445005461531531929090592266708557714880612845483455289312200129119623006225078713574425361282383493116352459111666246032299929115048586525494255028608408189755865382207967625714685085131358811697319171176829912782895952832237693901179629868912563070132058604613011326862069426186480224098101373718954621838655369484709521781938979035337315130001092762697471669378895675994049122979817960092293330339017569953901133084839769717519147309665437516638419782334724441435576079129551903642161177125327801860777061467585747030210470350985931856,
    2549660554543420359836342896026140367866426238452180970657061185166573668008563437083181231137901949193933220229188303693415256279570664778877115263776454288589867997846107761786859188226621267878021260257303853054197419773924204628757187783180614780611851513701410590099513979132190743976587328748222856280149323165360147916729915391286179368396369883387189595802507218955190727191358843395803241814594219901341591743173643980797706811221764662307706220417819051526247896243679739285175921240047335421203215743404761904651825590857897214721047291665208849621751527988984026743967986528093144155817842817879566710312036238355144779538932428614845832749589482630048852668198333713927080521872294413304234928426559971359178416286,
    25843930487445035617647705360912251265810601436665776242403088063539335876299648358255707673606285005669892067627604953868181277300145710244019726418359379991143956419580742453506684531923680589217802716974498708766050930349893389095450714590911683134944045151594121528956416793903729687095229093953817279198905152070183868284076948649447066537020773916295929085604096177957006526259859260748698447123140386172767867929636909064680949666434518886975890277172151103612982445528926221780495207215792156364027890751035310494693882402024895379241930386518525777150104326238468410846321063312745127379083981103427876094001974391003795192116956727842741325779171185920007546113205260203280820651176180,
    151923892839849437212885872548911392811023332057139496987076874739937987166626492561581239613491533334091679892909623241918507293813128687842424920465215290117480006205238225095805392878048394424622195348113693043142763095619915162515781598438001185701351419962726649151149278790859246372894882358048402269065439338919500558971585498975249198839602968294058712701956124564713558981135061018312426681967682886423331771717477608862760789197666372222011065728040309283522527398272131364447767440584028797548374996941541193694863448426699031257093969028117246887685153361019521323586145378890664718973946943122917632024519566569968554630104934973190542922357492636473324652,
    2842414478806034576171619147723023475409900871424252430525335134898157511701660744242575482455239644860348535443864260961407587005085904491119790745527370147192958297156620518183881883602265544494800864977401995756668265732444981457719917414394656827408868530542154083764967415195156068165710400860624768490143486002419230773954203469440631336045596024813047057028299348839804508363800970238153125848278446908257524932414775490391802000999282838620668188750344164969138925898526036899919741775915821752906340723966230984665572337852368624517892126410034591149585484873461895115509000077780640348109736184892986055559026110555017564002975408,
    14891272490569504866175043592004709372092171654805958973172248399445136848014836788297221832706508225963525388316258150672683308380964019475902271123770719548978483943931670688434860778133967633550354132350907798014189283521172614378799008567753497128245858960121847399429783467617405224405095688858580740157857167194510361009597827052389263758327148929709106473840905407611431285917162247290933779951632974917600720305527862624299258252191648412648837693931973390127984767513374843757607278507209816906186848383216974157827533530111614686409205456709992318015750354065795521960672283836051894870562185194729277481886774506,
    1724403699133893043973334314803588128086238713527710784687597853622334894577765759224728446173577152731491020108847492819103559152673620415310320773712876129399344969236444135457421725074714760004512373960586298922110674629874228316613143653137985921727232349494679998217174070288477270186446389821133305364913254924626559380718683364602127459243034369672690601388464842111257939091833467382413124842582901390179032507250670633380196063958603945635833328640675510940649445288875869426517171457368988451853465882791887388136309338478083867163635446377781965113653291416646557470793629,
    258852968998272238613785949468269873319488597619742294746838602824908504848696219463263269310791212860519857022089749663248042542217667145491108788252839173911447630662915341755048187993320696514789761636781890292210375249080924767084812087701997114488881534711477542781039807336392049263050184843222640787934552147212664200360037220626060082908927769545505417305683115297189790303908224975234857781634734282424459385388058444491357952482055495733726017696389668986867559810718255870354439114065162007616822149922112455412863121146058847898772,
    11346547377293019201566585004935028340752894122360450552157495276529123689816854207002982331437902075577734838372166046398729161039326617904826872486663627976326663609529447956124083071914347875316972908356020451383955680471030127968335619453389360877437616477396351159234868084678034280281098037044600062200412792480932251104433549493775572568059316686621999917769911354884023743236422678878503600846294984624355954262018890490507097218132895884769645719357601229308634300328520558873258718886427562830901408948901511860147925165494924515820,
    78428101666155427099811845676151179473212639002478477335556067844516571141936116040617141834666993432314632546300450502166054932262065520362502316136561239405414146131500955232026626262461062480361126738470149682725815177897782541956857627181924679160311068553605889909013665852729616307593251224947181291963902026988031396219329478230071606290785585852518583962060957473624601009303921528644649372406091586116682125947422455066922533179978085201137457647995841022591725369542854733605711822594902649404,
    368932572093885231503178483864342189344070599558515640037197474611879399268799128814938726514601067179088729983206577574481570294386247987031379974067529494520451909890233416998546964054193995302806924282559516664945834371974549765998340681040261610418902459110396707150299647376830863712446344558357697455415511823531954053131034159425036310374032936191717061224388333586209346127290688512226990763619966850954888205507341128076121926320156730926886698699630715368928674392696,
    55127419415047063487335696816046991094116066810424471083537497586372808530426575391999454822547840438715936383628191459925460701245945595813155688194324339205173579028883635281915433339823465500843285492661399169400187232408611586872072802026129971126137888710700042907053275546578156681084339776492333532410962758729448270149243266288081986778356826274113920175590653839795720772818955260612850150760213474387430613228267651021884093938797095657169968015196496497499,
    412005925810084644112940071000268056791043967064646651329751514682844231184425888584262307225089288545500704410330844744862522649425695338357355737122350755953995549819663792170888272903860201363963601533328542256377001030631087574019131855248831902242366259974359637576901642411954757031414402617754009329204989199777929158201708228763562909896444486052658291971644436089146975179066667626278803631151937492031346779264615869041,
    13432475967613358648839430543455606369752086603202889408360868596257136562803166601210695506070358404652881545061085616161717269736381705891828254011359695358207011107910083308990587629152537769930945899582988114840036079808277158657949040070864632451327449917990853245577558601119450931268726107434293750986878233289924333373101628633933569699003798385840963611420707699944724073052329233135664921277224810395151665678786608,
    3637065672343224438869793815623531107283863783478193028540173247787802618334920807978935384937938368587878775105804883603219543227734400318586046796852125763478329470492775447208411070411810361447837461662034863836077470152030223830795342707934763543964429505970692642190553178927235040453449891547184185730144129057977335652469103523600652767774905629195356705440032893749658613332803560950040444,
    44607380380617759173006105789098961455161737147000054847121267711335964378453880406364717541317763246927902904738653907440196506787227588155675978837371057691903564766882540047725333472311155273822844057722714353035770633583707432058738756487088541011785828207285193589543340475893178123013080086396172809798757193543303845456479669529911175291201698283132363338014349247592324415722177154963,
    40015970915433384474783082299854961275501755904092494673933893232458920845099260777355488079653845177155279600640691382713768232264036682885503427303717160074225904492325836091396450289574501016576166048016159579222862647390888946519633783868302540240849912585306487335012534872463735086734885773775828450258861135039728709307503962777580879410733410525734955328211106117373671816364,
    1814831259856587995484161775030703309657089245750613748863274757083507492894039066009747802960887926644675662697662768917512856736086918475265317233285558182324156460079104295424323816292532968584369784470207826084708150472665707558925006002447554859227431959780726873206728329986124695822319445197461780055786142154532377474441508654494115408880820276151013153072025240703499,
    509363190885826386255225774447983138085353695991553634039011547180444531792317312100666963902023590671079114552529200575800279990593530871512581051528480950569169425961239576140507894962283863675097430319549145430091449903496598970237923757935866861703831273329560372983932454827117743898702928728330291863709905912529963815771553743175,
    129911533711536787094809630075428664803851296237748526787826121847185956067040699279293036421665372937541035291549155184611268478982265632702041339973455232331775681882700971222350305328646606513120699903759241151296533162450339074302826259107602296483962354150079987512135346414247923684197193806591420240380075359700214816731940724,
    20963917901638401326864657721992404565296769886993530396399398189900328549903480006829595687218755273391801443926610566687366870732772725960853030524488934716014769701198475828732272244906347702502411187591544612888335924212539848062048723551829949208425148218537747983514384669958684223296033083365047685877071477405514,
    5844170856463062345198347165133757223472191299658442370784597718567389794100758550447371717773775653794185404567633711438936997962993528727876630223101830741593125831444389292586865002476174345770239416550996186738700165268931102698850054415738991102872263433473254622503612168640208502857422544123216626371,
    21154273502169658303243001615431635583675131354528054567857156513035292263522578289825406481723975965507764621879379081354816491978001317641072858356419329459908529302559501123562298955320406926741687218420025706939975835584684435377343182496530622071627733618444852338934297455889772006445506895470406,
    1097762108393280644627050454833247426702860160265031890294006971334681996901755186494100660448666273682118400834772456215888977595969476023303013777210542475844469259790995608946865806298216936593722432295214773036640428256144074294420285218654614670746921097308138310974,
    904128430963104462030357470758486023650907913762172744506714105328687794771766235250684538401466653320495428379157904925122434299947380989375392484696166624042530297464832091471497247383362427735417961567437049427365580190085874655877103683959143120882045950553,
    32476751164229176906825748219522480325533428757076152735408879350631879365732500462692837894270848337000528331501896719444529508385090691791991671496991370996126366775325354679543716718965120337862833684271285877692265216296877500994186165170193868611,
    127300877359757199538636654637289921606991455229903260873439268108672842030976598736171009026350193032179275503644870702748799632271279878561175774612500250609924461937438304192448028642327397942662136264563833115185604927360,
    5080220451458432576295951411828206449609846387004116882731821956903210482251511833440224578440622323459578771948418958950638380554916985365187853323476467667150593732911548828184033637396084492582300490495460083,
    3409667699771807100926442227560502437473577530647016541527007242390430407257932816217232045337784419656024205464531520560522777200969559729864380471633548452482808032347831694872052890942709431258397727,
    5389966138262726412121804704865111926951936906095784859787172163592664093661765448310841057276145446774003795976288602613545811452777869015166722808659902439368707012532,
    202962705456011415634969603752238982464848110083277363680403441562192555943534132976960278912997219927469892238185454429917034112538276460061472294630364769075378698,
    9618302949287967964029133847291636627538180848077692949898481925241893559022171206330579414113538411000923398109955240471387252917379,
    732680422565785696113739825897894144482270843659879101552414838786979323518093726466698565895126515871382377197156797903755985,
    4730249396074687827462954181007341322314947168008673401535974412411137029957316258820741580705752676294500602945037030,
    1059706987506707836111373122443170098272974408844760822447448882361116719512527321177762985974227876960707296,
    33935228800359904635348732759751553365234268086152728141126397429573447267133260,
    50217905397504512004967047743825275918398502190428910811963290528871870078648168,
    3273085833833831806684682766250706562763298455104743189886057759845,
    10603695708115582237205693377222573549674331428037135790,
    114661736237130274056046848032002412530083, 685231198450849419, 30864993099, 0]

private lemma block27225_2_2 : Block 27225 53599 2 2 1250 :=
  ⟨block27225_2_2d0, by decide +kernel⟩

private def block27225_3_2d0 : List ℕ :=
  [0,
    4477144258326873414205903711978065767901752363597789202138431102957846813095094896859842137483252957983318570327262378532863209450757291380362730991026420050173534419054814255153804922854959902706982577860274721824052017241140609060717126707087254962035024341622285593101207392182590091739981811914142360854890681862563399448732862997115826368557226192241930151854744719921215346013483453230931191260817163011400,
    0, 0,
    71494506790821798988631118120056583213032431965435684923701189275755916408520511125457293302374612726539008109719118851406739405399397959525100995030245246216750435121186128703903235683727898483134934599786168884674765009901246628689214949317405416614363026790876668904693046620812543485960300280442974004811631122717715790677185950505824006597912922888255094731906025827600864221829408930063495087003823904782784,
    0, 0,
    2042250104561721010487239642399597521800382723139022236053800110098364961052072896505567439726051753250666435000750395102816650202348118405820023406072079085426420358310749948255500044480398650335883020966091462899712497490282223088377722493421072074488505370121914213136960998773589977857940007878345637336124460685207628604029125923210121820179714133965492289265276244626073999794,
    0, 0, 0,
    14288893656706125997929359616856864267524695845544162035276057796361020025429294508544084645642582923772378993004704891724314495504299252657515376229809485894413542049495398132476458287689290267976061345424480968666610175596425356797041051273670308747012414520614214828194211776798516734853312514924104007462318241477772338943617853304480156409585758040112142894240,
    0, 0, 0, 0,
    13030716406388872184524840923411710777650530832574290332470365170491775580461360379331367444367493278733958988461842655659888300120666620800096827157961807993094223301949919940706306640681249259356335514906360889902845924298505897374909125482482921497671441870683824495883664247940261294396498396780968581932222854817882405405564011130985919196960797722,
    0, 0, 0, 0, 0, 0, 0,
    20473478891884128190325134589042732854966954805111808139349577091579730611224015492699660946773005045550905892893818061475055132276950919298241767185734407587028479659061916754277649658229053091084632282626379447823792768969717007393076347909105038726925298800277721161181077296831884516632962190774505681834159314253512950740231694,
    0, 0, 0, 0, 0, 0]

private lemma block27225_3_2 : Block 27225 53599 3 2 500 :=
  ⟨block27225_3_2d0, by decide +kernel⟩

private def block398601225_2_1d0 : List ℕ :=
  [
    682140452158120601711391173169109476933315873270913683076812604730735327874345809778574319535739734977,
    398447229793502765339458261779377405703700434423557704192720242737460717864889550297116068,
    11736915136359314876032273664319129233842883814053370438668359607001599762963016495558,
    26602521842830218710020810885634541683616907062234371552217271531322629194412128304208,
    1063211677505366814043058695065401099237581846285057363412427706891772207337,
    4478937311376800664119364671413248462938979012878466406673423985535744720963,
    7526195374021511586134410833666229321824828263477078472995702442792315853,
    4278488940908505526285548444194518072783982121268412327321357954888222,
    2625577367771727349134675209434996717765243039817784490683752431237668,
    87266114151789326371553063321954638700182628723903586538499164,
    9185236496945831159630967069686112330407182790188,
    235070452678341095617713649483135420386996753307116,
    444353998617734805087371270914769845517930496,
    7073882571912030907691911179800710042609369707347632,
    734408163392380137689122510225235636163182644038,
    905320920264398200845892607242610431127282802424831,
    3089159401279375222475360642180656122128337063865413,
    63324124421369044108913269784977121013416378498752,
    15358551600244313419186212733388924297323108119477,
    816455249954727521032045846504640526273666021011,
    928338571459802146506924598065735521719769038219,
    168943980487570463494508559993793867835041184836772945,
    294115230008270789024645954384928811092742539939361,
    1653564939252462605896430012525976717584225468475,
    5458495909817370319195526701587783967766205428, 9785774874827572171030317600361657972689573330,
    44879776102142235863809034087168600369367603830598,
    133981981613923479925318557480739302297053423985,
    28722754581667246628496468180390021343080632492,
    758501949155627603405150068469366638642257161657,
    8509519841318774549306938961620806466302970955, 3611936038909625755487875826680997760283645240,
    14557223871253132388386527819774129362207565316740,
    89573453924517397086911582968230560328500039,
    1378844139390869551236421386656909958662771630254,
    360112338540510437414727903706785804586371219132,
    19028079217818165769721859623033088523796428149,
    67035069466546406381850676107388422360350741332, 685627946893207021364507031783227961718972,
    57701620523687045152493284599342127348825917081,
    3960082423855670973319528372944613417214596515]

private lemma block398601225_2_1 : Block 398601225 785332951 2 1 625 :=
  ⟨block398601225_2_1d0, by decide +kernel⟩

private def cert2640825_1v1 : List ℕ :=
  [10102758187, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def cert2640825_1v2 : List ℕ :=
  [3684823873, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]

private def cert2640825_1v3 : List ℕ :=
  [1198811503, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def cert2640825_1v4 : List ℕ :=
  [14483559529, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def cert2640825_1v7 : List ℕ :=
  [18041639695, 13855027, 29250896, 44646764, 60042632, 75438500, 90834368, 106230236, 121626104,
    137021972, 152417840, 167813708, 183209576, 198605444, 214001312, 229397180, 244793048,
    260188916, 275584784, 290980652, 306376520, 321772388, 337168256, 352564124, 367959992,
    383355860, 398751728, 414147596, 429543464, 444939332, 460335200, 475731068, 491126936,
    506522804, 521918672, 537314540, 552710408, 568106276, 583502144, 598898012, 614293880,
    629689748, 645085616, 660481484, 675877352, 691273220, 706669088, 722064956, 737460824,
    752856692, 768252560, 783648428, 799044296, 814440164, 829836032, 845231900, 860627768,
    876023636, 891419504, 906815372, 922211240, 937607108, 953002976, 968398844, 983794712,
    999190580, 1014586448, 1029982316, 1045378184, 1060774052, 1076169920, 1091565788, 1106961656,
    1122357524, 1137753392, 1153149260, 1168545128, 1183940996, 1199336864, 1214732732, 1230128600,
    1245524468, 1260920336, 1276316204, 1291712072, 1307107940, 1322503808, 1337899676, 1353295544,
    1368691412]

private def cert2640825_1v8 : List ℕ :=
  [6508476931, 6650875, 28299511, 49948147, 71596783, 93245419, 114894055, 136542691, 158191327,
    179839963, 201488599, 223137235, 244785871, 266434507, 288083143, 309731779, 331380415,
    353029051, 374677687, 396326323, 417974959, 439623595, 461272231, 482920867, 504569503,
    526218139, 547866775, 569515411, 591164047, 612812683, 634461319, 656109955, 677758591,
    699407227, 721055863, 742704499, 764353135, 786001771, 807650407, 829299043, 850947679,
    872596315, 894244951, 915893587, 937542223, 959190859, 980839495, 1002488131, 1024136767,
    1045785403, 1067434039, 1089082675, 1110731311, 1132379947, 1154028583, 1175677219, 1197325855,
    1218974491, 1240623127, 1262271763, 1283920399, 1305569035, 1327217671, 1348866307, 1370514943,
    1392163579, 1413812215, 1435460851, 1457109487, 1478758123, 1500406759, 1522055395, 1543704031,
    1565352667, 1587001303, 1608649939, 1630298575, 1651947211, 1673595847, 1695244483, 1716893119]

private def cert2640825_1v11 : List ℕ :=
  [22359087379, 40565805, 87225513, 133885221, 180544929, 227204637, 273864345, 320524053,
    367183761, 413843469, 460503177, 507162885, 553822593, 600482301, 647142009, 693801717,
    740461425, 787121133, 833780841, 880440549, 927100257, 973759965, 1020419673, 1067079381,
    1113739089, 1160398797, 1207058505, 1253718213, 1300377921, 1347037629, 1393697337, 1440357045,
    1487016753, 1533676461, 1580336169, 1626995877, 1673655585, 1720315293, 1766975001, 1813634709,
    1860294417, 1906954125, 1953613833, 2000273541, 2046933249, 2093592957, 2140252665, 2186912373,
    2233572081, 2280231789, 2326891497, 2373551205, 2420210913, 2466870621, 2513530329]

private def cert2640825_1v12 : List ℕ :=
  [21874775017, 41432438, 91218530, 141004622, 190790714, 240576806, 290362898, 340148990,
    389935082, 439721174, 489507266, 539293358, 589079450, 638865542, 688651634, 738437726,
    788223818, 838009910, 887796002, 937582094, 987368186, 1037154278, 1086940370, 1136726462,
    1186512554, 1236298646, 1286084738, 1335870830, 1385656922, 1435443014, 1485229106, 1535015198,
    1584801290, 1634587382, 1684373474, 1734159566, 1783945658, 1833731750, 1883517842, 1933303934,
    1983090026, 2032876118, 2082662210, 2132448302, 2182234394, 2232020486, 2281806578, 2331592670,
    2381378762, 2431164854, 2480950946, 2530737038, 2580523130]

private def cert2640825_1v13 : List ℕ :=
  [6023960071, 11869417, 64781893, 117694369, 170606845, 223519321, 276431797, 329344273,
    382256749, 435169225, 488081701, 540994177, 593906653, 646819129, 699731605, 752644081,
    805556557, 858469033, 911381509, 964293985, 1017206461, 1070118937, 1123031413, 1175943889,
    1228856365, 1281768841, 1334681317, 1387593793, 1440506269, 1493418745, 1546331221, 1599243697,
    1652156173, 1705068649, 1757981125, 1810893601, 1863806077, 1916718553, 1969631029, 2022543505,
    2075455981, 2128368457, 2181280933, 2234193409, 2287105885, 2340018361, 2392930837, 2445843313,
    2498755789, 2551668265, 2604580741]

private def cert2640825_1v14 : List ℕ :=
  [2589070447, 5815253, 11762345, 17709437, 23656529, 29603621, 35550713, 41497805, 47444897,
    53391989, 59339081, 65286173, 71233265, 77180357, 83127449, 89074541, 95021633, 100968725,
    106915817, 112862909, 118810001, 124757093, 130704185, 136651277, 142598369, 148545461,
    154492553, 160439645, 166386737, 172333829, 178280921, 184228013, 190175105, 196122197,
    202069289, 208016381, 213963473, 219910565, 225857657, 231804749, 237751841, 243698933,
    249646025, 255593117, 261540209, 267487301, 273434393, 279381485, 285328577, 291275669,
    297222761, 303169853, 309116945, 315064037, 321011129, 326958221, 332905313, 338852405,
    344799497, 350746589, 356693681, 362640773, 368587865, 374534957, 380482049, 386429141,
    392376233, 398323325, 404270417, 410217509, 416164601, 422111693, 428058785, 434005877,
    439952969, 445900061, 451847153, 457794245, 463741337, 469688429, 475635521, 481582613,
    487529705, 493476797, 499423889, 505370981, 511318073, 517265165, 523212257, 529159349,
    535106441, 541053533, 547000625, 552947717, 558894809, 564841901, 570788993, 576736085,
    582683177, 588630269, 594577361, 600524453, 606471545, 612418637, 618365729, 624312821,
    630259913, 636207005, 642154097, 648101189, 654048281, 659995373, 665942465, 671889557,
    677836649, 683783741, 689730833, 695677925, 701625017, 707572109, 713519201, 719466293,
    725413385, 731360477, 737307569, 743254661, 749201753, 755148845, 761095937, 767043029,
    772990121, 778937213, 784884305, 790831397, 796778489, 802725581, 808672673, 814619765,
    820566857, 826513949, 832461041, 838408133, 844355225, 850302317, 856249409, 862196501,
    868143593, 874090685, 880037777, 885984869, 891931961, 897879053, 903826145, 909773237,
    915720329, 921667421, 927614513, 933561605, 939508697, 945455789, 951402881, 957349973,
    963297065, 969244157, 975191249, 981138341, 987085433, 993032525, 998979617, 1004926709,
    1010873801, 1016820893, 1022767985, 1028715077, 1034662169, 1040609261, 1046556353, 1052503445,
    1058450537, 1064397629, 1070344721, 1076291813, 1082238905, 1088185997, 1094133089, 1100080181,
    1106027273, 1111974365, 1117921457, 1123868549, 1129815641, 1135762733, 1141709825, 1147656917,
    1153604009, 1159551101, 1165498193, 1171445285, 1177392377, 1183339469, 1189286561, 1195233653,
    1201180745, 1207127837, 1213074929, 1219022021, 1224969113, 1230916205, 1236863297, 1242810389,
    1248757481, 1254704573, 1260651665, 1266598757, 1272545849, 1278492941, 1284440033, 1290387125,
    1296334217, 1302281309, 1308228401, 1314175493, 1320122585, 1326069677, 1332016769, 1337963861,
    1343910953, 1349858045, 1355805137, 1361752229, 1367699321, 1373646413, 1379593505, 1385540597,
    1391487689, 1397434781, 1403381873, 1409328965, 1415276057, 1421223149, 1427170241, 1433117333,
    1439064425, 1445011517, 1450958609, 1456905701, 1462852793, 1468799885, 1474746977, 1480694069,
    1486641161, 1492588253, 1498535345, 1504482437, 1510429529, 1516376621, 1522323713, 1528270805,
    1534217897, 1540164989, 1546112081, 1552059173, 1558006265, 1563953357, 1569900449, 1575847541,
    1581794633, 1587741725, 1593688817, 1599635909, 1605583001, 1611530093, 1617477185, 1623424277,
    1629371369, 1635318461, 1641265553, 1647212645, 1653159737, 1659106829, 1665053921, 1671001013,
    1676948105, 1682895197, 1688842289, 1694789381, 1700736473, 1706683565, 1712630657, 1718577749,
    1724524841, 1730471933, 1736419025, 1742366117, 1748313209, 1754260301, 1760207393, 1766154485,
    1772101577, 1778048669, 1783995761, 1789942853, 1795889945, 1801837037, 1807784129, 1813731221,
    1819678313, 1825625405, 1831572497, 1837519589, 1843466681, 1849413773, 1855360865, 1861307957,
    1867255049, 1873202141, 1879149233, 1885096325, 1891043417, 1896990509, 1902937601, 1908884693,
    1914831785, 1920778877, 1926725969, 1932673061, 1938620153, 1944567245, 1950514337, 1956461429,
    1962408521, 1968355613, 1974302705, 1980249797, 1986196889, 1992143981, 1998091073, 2004038165,
    2009985257, 2015932349, 2021879441, 2027826533, 2033773625, 2039720717, 2045667809, 2051614901,
    2057561993, 2063509085, 2069456177, 2075403269, 2081350361, 2087297453, 2093244545, 2099191637,
    2105138729, 2111085821, 2117032913, 2122980005, 2128927097, 2134874189, 2140821281, 2146768373,
    2152715465, 2158662557, 2164609649, 2170556741, 2176503833, 2182450925, 2188398017, 2194345109,
    2200292201, 2206239293, 2212186385, 2218133477, 2224080569, 2230027661, 2235974753, 2241921845,
    2247868937, 2253816029, 2259763121, 2265710213, 2271657305, 2277604397, 2283551489, 2289498581,
    2295445673, 2301392765, 2307339857, 2313286949, 2319234041, 2325181133, 2331128225, 2337075317,
    2343022409, 2348969501, 2354916593, 2360863685, 2366810777, 2372757869, 2378704961, 2384652053,
    2390599145, 2396546237, 2402493329, 2408440421, 2414387513, 2420334605, 2426281697, 2432228789,
    2438175881, 2444122973, 2450070065, 2456017157, 2461964249, 2467911341, 2473858433, 2479805525,
    2485752617, 2491699709, 2497646801, 2503593893, 2509540985, 2515488077, 2521435169, 2527382261,
    2533329353, 2539276445, 2545223537, 2551170629, 2557117721, 2563064813, 2569011905, 2574958997,
    2580906089, 2586853181, 2592800273, 2598747365, 2604694457, 2610641549, 2616588641, 2622535733,
    2628482825, 2634429917, 2640377009, 2646324101, 2652271193, 2658218285, 2664165377, 2670112469,
    2676059561, 2682006653, 2687953745, 2693900837, 2699847929, 2705795021, 2711742113, 2717689205,
    2723636297, 2729583389, 2735530481, 2741477573, 2747424665, 2753371757, 2759318849, 2765265941]

private def cert2640825_1v15 : List ℕ :=
  [15804039397, 36487559, 105031955, 173576351, 242120747, 310665143, 379209539, 447753935,
    516298331, 584842727, 653387123, 721931519, 790475915, 859020311, 927564707, 996109103,
    1064653499, 1133197895, 1201742291, 1270286687, 1338831083, 1407375479, 1475919875, 1544464271,
    1613008667, 1681553063, 1750097459, 1818641855, 1887186251, 1955730647, 2024275043, 2092819439,
    2161363835, 2229908231, 2298452627, 2366997023, 2435541419, 2504085815, 2572630211, 2641174607,
    2709719003, 2778263399]

private def cert2640825_1v16 : List ℕ :=
  [15382214023, 38184318, 116107866, 194031414, 271954962, 349878510, 427802058, 505725606,
    583649154, 661572702, 739496250, 817419798, 895343346, 973266894, 1051190442, 1129113990,
    1207037538, 1284961086, 1362884634, 1440808182, 1518731730, 1596655278, 1674578826, 1752502374,
    1830425922, 1908349470, 1986273018, 2064196566, 2142120114, 2220043662, 2297967210, 2375890758,
    2453814306, 2531737854, 2609661402, 2687584950, 2765508498]

private def cert2640825_1v17 : List ℕ :=
  [17181683269, 43575113, 124625045, 205674977, 286724909, 367774841, 448824773, 529874705,
    610924637, 691974569, 773024501, 854074433, 935124365, 1016174297, 1097224229, 1178274161,
    1259324093, 1340374025, 1421423957, 1502473889, 1583523821, 1664573753, 1745623685, 1826673617,
    1907723549, 1988773481, 2069823413, 2150873345, 2231923277, 2312973209, 2394023141, 2475073073,
    2556123005, 2637172937, 2718222869, 2799272801]

private def cert2640825_1v19 : List ℕ :=
  [15356225587, 42669644, 139351496, 236033348, 332715200, 429397052, 526078904, 622760756,
    719442608, 816124460, 912806312, 1009488164, 1106170016, 1202851868, 1299533720, 1396215572,
    1492897424, 1589579276, 1686261128, 1782942980, 1879624832, 1976306684, 2072988536, 2169670388,
    2266352240, 2363034092, 2459715944, 2556397796, 2653079648, 2749761500, 2846443352]

private def cert2640825_1v20 : List ℕ :=
  [2679484921, 7562233, 16635709, 25709185, 34782661, 43856137, 52929613, 62003089, 71076565,
    80150041, 89223517, 98296993, 107370469, 116443945, 125517421, 134590897, 143664373, 152737849,
    161811325, 170884801, 179958277, 189031753, 198105229, 207178705, 216252181, 225325657,
    234399133, 243472609, 252546085, 261619561, 270693037, 279766513, 288839989, 297913465,
    306986941, 316060417, 325133893, 334207369, 343280845, 352354321, 361427797, 370501273,
    379574749, 388648225, 397721701, 406795177, 415868653, 424942129, 434015605, 443089081,
    452162557, 461236033, 470309509, 479382985, 488456461, 497529937, 506603413, 515676889,
    524750365, 533823841, 542897317, 551970793, 561044269, 570117745, 579191221, 588264697,
    597338173, 606411649, 615485125, 624558601, 633632077, 642705553, 651779029, 660852505,
    669925981, 678999457, 688072933, 697146409, 706219885, 715293361, 724366837, 733440313,
    742513789, 751587265, 760660741, 769734217, 778807693, 787881169, 796954645, 806028121,
    815101597, 824175073, 833248549, 842322025, 851395501, 860468977, 869542453, 878615929,
    887689405, 896762881, 905836357, 914909833, 923983309, 933056785, 942130261, 951203737,
    960277213, 969350689, 978424165, 987497641, 996571117, 1005644593, 1014718069, 1023791545,
    1032865021, 1041938497, 1051011973, 1060085449, 1069158925, 1078232401, 1087305877, 1096379353,
    1105452829, 1114526305, 1123599781, 1132673257, 1141746733, 1150820209, 1159893685, 1168967161,
    1178040637, 1187114113, 1196187589, 1205261065, 1214334541, 1223408017, 1232481493, 1241554969,
    1250628445, 1259701921, 1268775397, 1277848873, 1286922349, 1295995825, 1305069301, 1314142777,
    1323216253, 1332289729, 1341363205, 1350436681, 1359510157, 1368583633, 1377657109, 1386730585,
    1395804061, 1404877537, 1413951013, 1423024489, 1432097965, 1441171441, 1450244917, 1459318393,
    1468391869, 1477465345, 1486538821, 1495612297, 1504685773, 1513759249, 1522832725, 1531906201,
    1540979677, 1550053153, 1559126629, 1568200105, 1577273581, 1586347057, 1595420533, 1604494009,
    1613567485, 1622640961, 1631714437, 1640787913, 1649861389, 1658934865, 1668008341, 1677081817,
    1686155293, 1695228769, 1704302245, 1713375721, 1722449197, 1731522673, 1740596149, 1749669625,
    1758743101, 1767816577, 1776890053, 1785963529, 1795037005, 1804110481, 1813183957, 1822257433,
    1831330909, 1840404385, 1849477861, 1858551337, 1867624813, 1876698289, 1885771765, 1894845241,
    1903918717, 1912992193, 1922065669, 1931139145, 1940212621, 1949286097, 1958359573, 1967433049,
    1976506525, 1985580001, 1994653477, 2003726953, 2012800429, 2021873905, 2030947381, 2040020857,
    2049094333, 2058167809, 2067241285, 2076314761, 2085388237, 2094461713, 2103535189, 2112608665,
    2121682141, 2130755617, 2139829093, 2148902569, 2157976045, 2167049521, 2176122997, 2185196473,
    2194269949, 2203343425, 2212416901, 2221490377, 2230563853, 2239637329, 2248710805, 2257784281,
    2266857757, 2275931233, 2285004709, 2294078185, 2303151661, 2312225137, 2321298613, 2330372089,
    2339445565, 2348519041, 2357592517, 2366665993, 2375739469, 2384812945, 2393886421, 2402959897,
    2412033373, 2421106849, 2430180325, 2439253801, 2448327277, 2457400753, 2466474229, 2475547705,
    2484621181, 2493694657, 2502768133, 2511841609, 2520915085, 2529988561, 2539062037, 2548135513,
    2557208989, 2566282465, 2575355941, 2584429417, 2593502893, 2602576369, 2611649845, 2620723321,
    2629796797, 2638870273, 2647943749, 2657017225, 2666090701, 2675164177, 2684237653, 2693311129,
    2702384605, 2711458081, 2720531557, 2729605033, 2738678509, 2747751985, 2756825461, 2765898937,
    2774972413, 2784045889, 2793119365, 2802192841, 2811266317, 2820339793, 2829413269, 2838486745,
    2847560221, 2856633697]

private def cert2640825_1v22 : List ℕ :=
  [25163923609, 75105051, 187418823, 299732595, 412046367, 524360139, 636673911, 748987683,
    861301455, 973615227, 1085928999, 1198242771, 1310556543, 1422870315, 1535184087, 1647497859,
    1759811631, 1872125403, 1984439175, 2096752947, 2209066719, 2321380491, 2433694263, 2546008035,
    2658321807, 2770635579]

private def cert2640825_1v24 : List ℕ :=
  [37060982905, 115938742, 240758050, 365577358, 490396666, 615215974, 740035282, 864854590,
    989673898, 1114493206, 1239312514, 1364131822, 1488951130, 1613770438, 1738589746, 1863409054,
    1988228362, 2113047670, 2237866978, 2362686286, 2487505594, 2612324902, 2737144210]

private def cert2640825_1v25 : List ℕ :=
  [33273854605, 106283471, 237355547, 368427623, 499499699, 630571775, 761643851, 892715927,
    1023788003, 1154860079, 1285932155, 1417004231, 1548076307, 1679148383, 1810220459, 1941292535,
    2072364611, 2203436687, 2334508763, 2465580839, 2596652915, 2727724991]

private def cert2640825_1v27 : List ℕ :=
  [25032160525, 82996762, 226574374, 370151986, 513729598, 657307210, 800884822, 944462434,
    1088040046, 1231617658, 1375195270, 1518772882, 1662350494, 1805928106, 1949505718, 2093083330,
    2236660942, 2380238554, 2523816166, 2667393778]

private def cert2640825_1v28 : List ℕ :=
  [13655585491, 45663933, 192367929, 339071925, 485775921, 632479917, 779183913, 925887909,
    1072591905, 1219295901, 1365999897, 1512703893, 1659407889, 1806111885, 1952815881, 2099519877,
    2246223873, 2392927869, 2539631865, 2686335861]

private def cert2640825_1v29 : List ℕ :=
  [17263130203, 59567488, 218777020, 377986552, 537196084, 696405616, 855615148, 1014824680,
    1174034212, 1333243744, 1492453276, 1651662808, 1810872340, 1970081872, 2129291404, 2288500936,
    2447710468, 2606920000]

private def cert2640825_1v31 : List ℕ :=
  [36145912375, 129841131, 307808967, 485776803, 663744639, 841712475, 1019680311, 1197648147,
    1375615983, 1553583819, 1731551655, 1909519491, 2087487327, 2265455163, 2443422999]

private def cert2640825_1v32 : List ℕ :=
  [36131687425, 132092634, 319439622, 506786610, 694133598, 881480586, 1068827574, 1256174562,
    1443521550, 1630868538, 1818215526, 2005562514, 2192909502, 2380256490]

private def cert2640825_1v33 : List ℕ :=
  [42890636623, 157673763, 348147135, 538620507, 729093879, 919567251, 1110040623, 1300513995,
    1490987367, 1681460739, 1871934111, 2062407483, 2252880855, 2443354227]

private def cert2640825_1v34 : List ℕ :=
  [4358630455, 16358199, 34810827, 53263455, 71716083, 90168711, 108621339, 127073967, 145526595,
    163979223, 182431851, 200884479, 219337107, 237789735, 256242363, 274694991, 293147619,
    311600247, 330052875, 348505503, 366958131, 385410759, 403863387, 422316015, 440768643,
    459221271, 477673899, 496126527, 514579155, 533031783, 551484411, 569937039, 588389667,
    606842295, 625294923, 643747551, 662200179, 680652807, 699105435, 717558063, 736010691,
    754463319, 772915947, 791368575, 809821203, 828273831, 846726459, 865179087, 883631715,
    902084343, 920536971, 938989599, 957442227, 975894855, 994347483, 1012800111, 1031252739,
    1049705367, 1068157995, 1086610623, 1105063251, 1123515879, 1141968507, 1160421135, 1178873763,
    1197326391, 1215779019, 1234231647, 1252684275, 1271136903, 1289589531, 1308042159, 1326494787,
    1344947415, 1363400043, 1381852671, 1400305299, 1418757927, 1437210555, 1455663183, 1474115811,
    1492568439, 1511021067, 1529473695, 1547926323, 1566378951, 1584831579, 1603284207, 1621736835,
    1640189463, 1658642091, 1677094719, 1695547347, 1713999975, 1732452603, 1750905231, 1769357859,
    1787810487, 1806263115, 1824715743, 1843168371, 1861620999, 1880073627, 1898526255, 1916978883,
    1935431511, 1953884139, 1972336767, 1990789395, 2009242023, 2027694651, 2046147279, 2064599907,
    2083052535, 2101505163, 2119957791, 2138410419, 2156863047, 2175315675, 2193768303, 2212220931,
    2230673559, 2249126187, 2267578815, 2286031443, 2304484071, 2322936699, 2341389327, 2359841955,
    2378294583, 2396747211, 2415199839, 2433652467, 2452105095, 2470557723]

private def cert2640825_1v35 : List ℕ :=
  [5659928389, 21345491, 227450783, 433556075, 639661367, 845766659, 1051871951, 1257977243,
    1464082535, 1670187827, 1876293119, 2082398411, 2288503703]

private def cert2640825_1v36 : List ℕ :=
  [41418395149, 159078597, 377689425, 596300253, 814911081, 1033521909, 1252132737, 1470743565,
    1689354393, 1907965221, 2126576049, 2345186877]

private def cert2640825_1v37 : List ℕ :=
  [35801803267, 138096605, 359833817, 581571029, 803308241, 1025045453, 1246782665, 1468519877,
    1690257089, 1911994301, 2133731513, 2355468725]

private def cert2640825_1v38 : List ℕ :=
  [38739757753, 150055153, 374918749, 599782345, 824645941, 1049509537, 1274373133, 1499236729,
    1724100325, 1948963921, 2173827517]

private def cert2640825_1v40 : List ℕ :=
  [21939887755, 86005381, 320248129, 554490877, 788733625, 1022976373, 1257219121, 1491461869,
    1725704617, 1959947365, 2194190113]

private def cert2640825_1v41 : List ℕ :=
  [309779503, 1223033, 241718549, 482214065, 722709581, 963205097, 1203700613, 1444196129,
    1684691645, 1925187161, 2165682677]

private def cert2640825_1v42 : List ℕ :=
  [20880905713, 83359613, 333234281, 583108949, 832983617, 1082858285, 1332732953, 1582607621,
    1832482289, 2082356957]

private def cert2640825_1v43 : List ℕ :=
  [11265017269, 45275996, 301403432, 557530868, 813658304, 1069785740, 1325913176, 1582040612,
    1838168048, 2094295484]

private def cert2640825_1v44 : List ℕ :=
  [29865701263, 121195051, 386701639, 652208227, 917714815, 1183221403, 1448727991, 1714234579,
    1979741167]

private def cert2640825_1data : List (List ℕ) :=
  [[], cert2640825_1v1, cert2640825_1v2, cert2640825_1v3, cert2640825_1v4, [], [], cert2640825_1v7,
    cert2640825_1v8, [], [], cert2640825_1v11, cert2640825_1v12, cert2640825_1v13,
    cert2640825_1v14, cert2640825_1v15, cert2640825_1v16, cert2640825_1v17, [], cert2640825_1v19,
    cert2640825_1v20, [], cert2640825_1v22, [], cert2640825_1v24, cert2640825_1v25, [],
    cert2640825_1v27, cert2640825_1v28, cert2640825_1v29, [], cert2640825_1v31, cert2640825_1v32,
    cert2640825_1v33, cert2640825_1v34, cert2640825_1v35, cert2640825_1v36, cert2640825_1v37,
    cert2640825_1v38, [], cert2640825_1v40, cert2640825_1v41, cert2640825_1v42, cert2640825_1v43,
    cert2640825_1v44]

private lemma cert2640825_1 : Check 2640825 5252702 1 0 700 :=
  ⟨cert2640825_1data, by decide +kernel⟩

private def cert2640825_2s0 : List (List ℕ) :=
  [[132391151887], [477088281499], [323211752935], [644589461791], [297919486663], [735274764235],
    [3702288486787], [4749810601411], [3453286727587], [3681852567607], [5890672731595],
    [4619378491639], [5438194478047], [4979821172659], [3538584363451], [1766012098531],
    [3412871655019], [317975537119], [9055318027975], [3593578915207], [10029860631967],
    [12974104989799], [12655530853015], [4788970130011], [1417273506595], [10456912827691], [],
    [11754003241663], [12066958498015], [603252337543], [2392325817403], [2589015904507],
    [9527308634803], [4266004719475], [17476470312247], [17440285893907], [10176045082855],
    [20631109465159], [19595900462419], [5491305261031], [], [13313087473471], [2147039641567],
    [37198792155631], [23780014987579], [42330006549979], [39847760614279], [7190198659207],
    [44369180844787], [48847910331595], [41737921284235], [17693097540463], [25925124258247],
    [51494968485235], [56775448323007], [25630160565979], [29629956392719], [5736047641459],
    [32805518197915], [62663084647867], [42014298924067], [46350249706051], [34466623138123],
    [74484494714443], [58215043597579], [58989352870207], [13501610857351], [67974672201655],
    [17083910006431], [60854076647239], [9322833780619], [], [103551464233795], [72175389939739],
    [59601221781847], [18188467989427], [52123880222815], [75827409591355], [9903231643195],
    [108135014054659], [28688947515187], [89249510732167], [99079045714651], [55714967207323],
    [8328350216971], [34792186512883], [93556051211179], [35498541654487], [130101373662331],
    [59830659674251], [55893236315935], [102647509646767], [161760021540007], [126009964584835],
    [149331237877963], [136147618770223], [75565720143103], [99383547718795], [140175815367967],
    [165198408463783], [141165408385555], [160201840404559], [104957842846579], [107699718451375],
    [131491791454783], [200020135877083], [54603163677463], [2363304532999], [228740659703431],
    [66162463081843], [229931647852519], [235244456917975], [119801482170547], [],
    [116597731487959], [9823817234431], [257044362412723], [75363095914087], [100113326120035],
    [80445675082651], [39909869380075], [154292857888891], [199371338021563], [22600523565895],
    [182512422117043], [176653022072311], [192916707950299], [193833710205895], [323576125719667],
    [43346099059867], [81193063062343], [48630081430795], [14639003068279], [70715428237339],
    [346929280615387], [142510410786115], [333642005783923], [268710602838631], [112651214958787],
    [106171174294711], [193136472136099], [354172288794199], [14335070365207], [314020838923747],
    [378927827240503], [333873779229967], [346679037049195], [325696101141679], [110650505112799],
    [395320724278183], [384596855924143], [16318711018591], [337701410243803], [344346374752339],
    [473314028182027], [343032108996091], [458574428527027], [257258773877851], [297223218700783],
    [308505178199107], [167169104744107], [242435981329651], [515115304240531], [159394927664863],
    [367360446989047], [142388329713235], [67590455907535], [357072380532415], [318177007209475],
    [78125861655979], [350652339906199], [580848678289615], [509034466146679], [300072133316587],
    [620934732342775], [636193298494279], [4755003006931], [602385199888063], [243697556437603],
    [92299462182055], [145663466531251], [441753178656931], [130934984978611], [200325042006811],
    [110893594414075], [437511007071175], [469247396023603], [], [602906210285815],
    [96152693296615], [280745451838447], [741519038522095], [164336362595983], [315184163983291],
    [310526507485279], [297505860329143], [150106858200643], [597402512875807], [667592427017527],
    [172011231906259], [460750563070051], [626369928917335], [173767203619615], [584684369018899],
    [390832010975011], [289955012746627], [219968216905663], [392370340441207], [864604845397483],
    [189800353243363], [370288038214399], [14658866663527], [184286690350627], [197473039976935],
    [312316647423727], [942879740063419], [118810993652395], [873487959923755], [1026954818637763],
    [613757294115883], [527436883611955], [646579191211363], [], [266037897187939],
    [226908953049811], [249032034582115], [618610542708139], [1091416704497827], [4753354199323],
    [814340247232219], [791572657577059], [], [433948190210095], [393630572638123],
    [279703358946799], [211453676837839], [117243750652855], [626456211423967], [987535880229775],
    [670752433612255], [149526274849219], [296979127240027], [735271161678943], [62822476075507],
    [1136604431504431], [581139623983531], [1327705388739307], [710259032275291],
    [1103084398223347], [1257425202186535], [354736751708467], [897692165034823],
    [1400065319107375], [361103743225843], [1078007572792291], [1399569304033231],
    [296123435587891], [513182853150619], [1251231599462359], [520381016224171], [285677631974191],
    [856674111287815], [509359634818651], [962179927003579], [1222561347986323], [665561850327679],
    [1154485038371407], [927924009935071], [1589443422900223], [1104478993424851],
    [698939464276243], [1350626327635015], [1247356777932127], [1668167930791903],
    [261600075006211], [893765036037031], [411886069446343], [1561340408329879], [213844947459007],
    [1392368321149579], [1645195002692935], [670499800577875], [152068223092507],
    [659794616141851], [690734181311371], [1184297257654123], [1669391892395875],
    [570216489617455], [1703840461005379], [146324921721847], [645083287022323],
    [1390449498607747], [691321090496551], [99457399137727], [], [640375177392043],
    [1150853333164711], [2027612365096831], [1924678566080047], [1523835312181879],
    [2042776229378047], [1055095656011623], [], [618715015495735], [1057864996954075],
    [2038310432424739], [1374101692901659], [2040462963088435], [1178326871319487],
    [1001484003711319], [1046860714898863], [2242085031943243], [245162455583095],
    [843287036825095], [2233049242516555], [1180007349604687], [313317834283651],
    [2171687019859879], [2203963640118739], [1311776396465971], [303947132061259],
    [2010905538618307], [1636695805792699], [1927634793337495], [1750402067066179],
    [690198009747439], [468957789162115], [944454935132347], [1925222242153267], [731419799110879],
    [283882692868699], [590450485675], [2120661259505251], [454762989967843], [1128012616476895],
    [], [1635912210817903], [2413807517864191], [572061134400163], [498152571801607],
    [2051521156227883], [2576698715947351], [2627217693388891], [1557584139885223],
    [176893728702091], [1287403655270167], [1448239388310019], [1726764863407123],
    [1028476198885627], [162267315743227], [433556292955255], [2468314995790291],
    [994397637246931], [474694128944107], [1964310952647271], [605751978485959], [319869502995463],
    [99066175024819], [1307452284407431], [1121624299437835], [170572201252471], [840722647500247],
    [1947228194229259], [1904654190222799], [2676925509644719], [2431572783119491],
    [2815577370658795], [2592917903721931], [1903841342540083], [1560871168777915],
    [1138667357154007], [2696804414902375], [1360542869988607], [2293098324151975],
    [2998014695510011], [1768575943517167], [2894999891484667], [1973092599369019],
    [1107984607185955], [1556335412343979], [77626361049427], [1016169271558183],
    [3030573169526095], [2037278711663203], [967026355680991], [2465814188943163],
    [3204622045080835], [2565310140705463], [2631711488906299], [1315186292347939],
    [2331368674335499], [3605333688945727], [844897903906687], [1796035271035219],
    [1659066872944951], [], [2311727428531399], [1366713171577891], [3591370788136567],
    [2818233262182655], [2890694713587871], [3421818001319911], [1676863578497347],
    [2030922433903855], [1750043844729811], [2170645733156503], [1327939308713347],
    [2094753999341347], [2417996027564203], [1228154933601523], [830951253998539],
    [1378574573579443], [3955621488690211], [3574734341528995], [1816962847509175],
    [1046582854556527], [3737084934104503], [588275585684599], [602949987531175],
    [659110302577183], [1122486199816363], [4259739830626807], [3441894974896711],
    [2766081641804695], [522732471687931], [1761196359136183], [3802446199456795],
    [3614482905016027], [2250489744611935], [2225378038127575], [4125785155612219],
    [1919255637469279], [171002661222115], [1941469763464627], [2025820651785907],
    [3603494366343943], [373893614235451], [2917198355453155], [4301163668625415], [],
    [2082851818656403], [2290081670546755], [1306046477907907], [2136233477148535],
    [4621612701382783], [3400445758966687], [3681417433603135], [1306185500306191],
    [4511056271068951], [1542256634429179]]

private def cert2640825_2s450 : List (List ℕ) :=
  [[2725245169352035], [435226567239367], [138003269536423], [489988053132307], [180364829903731],
    [1689228256700587], [613337099374759], [], [2537782305256963], [3229913263338679],
    [2626872629881039], [2882491117226947], [2881234680817543], [1688855802246043],
    [79397184208231], [3836037518909815], [735134728146967], [804016518856051], [3061741291214743],
    [2054321603044111], [4508705361258715], [1811430958330879], [2886465847563439],
    [226629483837775], [5076258445462303], [1768380411647371], [3788876626379671],
    [2433777224035411], [692073669906679], [1146717080240491], [2108467470734983],
    [2652540843846055], [41676510820219], [2578678321826791], [4417458848416807],
    [2618167371192391], [789171419334355], [5001126446928763], [3308592223506403],
    [4246091146911343], [4227440527184743], [3998931798396763], [1993999724388835],
    [4991531542578235], [3626535941261683], [1889003514319447], [776355963950107],
    [6042173602548595], [3723532476039331], [4609214935372195], [1427857779019303],
    [4982481866803387], [4233686168356495], [3172467152385343], [3742102822605487],
    [5956268453103343], [3117442835993767], [1987497611041987], [4329321766867339],
    [6022169719605223], [3136419849176083], [2230523516544667], [1315964703660427],
    [2083888440870247], [4153378795874911], [1828800474908467], [5373721954401907],
    [6652591266144595], [6645058685854327], [215508798953779], [2032942695629155],
    [2701383934411975], [], [6426632003088091], [2548685639115247], [7022516009608003],
    [882611207914291], [4685504000247319], [5599642513096027], [591615139882999],
    [5265958978908727], [2189155692740599], [6218325414588163], [4635000052424659],
    [2876201143576807], [3803903110643059], [5262229572497683], [1971130377630871],
    [7329363590775895], [5796836833266175], [6974488255606747], [1982113015685359],
    [770283593884435], [6098721675657319], [121188351225271], [5175853180839343],
    [129953934436831], [1095817264782559], [4337981009527783], [5404770220150039],
    [1117779745116175], [183494175636115], [3898052884152331], [6572732316398851],
    [7590854791261555], [7902123660429979], [1875694497362935], [3630579989650555],
    [622871352214519], [1800591158336443], [2374249935522775], [1207419929810707],
    [5912315531096167], [5429171900952235], [5285508251699635], [6445996650424207],
    [2934700905397591], [2534307458710099], [7814554070382235], [1262638979387167],
    [1771254282275935], [6345633181364479], [5499665675126239], [2514832932492619],
    [5473427260991071], [1446231750143083], [7701697293772087], [652715063856979],
    [6691233135715507], [3255792311366107], [3882604623785323], [2545398834276859],
    [7754604005632087], [6951336460372663], [4917150229332919], [730576175816755],
    [5366917036593067], [3217276564524079], [8776980876491899], [760426910057683],
    [5497991833974775], [4301387010776227], [7785197652557635], [2121406496040847],
    [3010834222975555], [5684519307171595], [3225013371958891], [], [1533329028610411],
    [823909496358223], [7663526635513039], [127836145876951], [4478518994215963],
    [4438342687006351], [3635387963093707], [6819702120015835], [7250574338470171],
    [5638795725136891], [2780649708599683], [8765352494630071], [5246486549796871],
    [5580684836505907], [4068254445005587], [9804448529417263], [118334106952147],
    [2296121878758775], [8105063087837059], [8537659368970951], [892715565310171],
    [2777392627143271], [4750273854943339], [962837534516383], [1315440730936819],
    [6574539602849359], [], [7946483835224083], [3636631489668403], [9651475355865415],
    [9386592815118943], [4633327454346823], [2199461989154371], [6483084043873315],
    [8542156168018855], [7381885885889335], [8457758321376631], [8202218049714943],
    [954524616777607], [6235443963960271], [3461892121389535], [324337579824031],
    [7113441518370559], [5495490114482071], [1473120262859071], [8867043804315715],
    [3128197417280695], [4396833543216367], [9395727182508571], [8981911876089007],
    [458904525114379], [2640945176317771], [472988887294555], [4797726841806775],
    [6364169696993539], [10668492678908563], [6654819938467591], [10664884487175979],
    [3006469683433231], [3239923630819675], [10401305198701411], [8262540896354119], [],
    [6571548261195019], [63723583474975], [9064265038644211], [512287964331067],
    [4143144508021747], [4815655938651751], [10484547174350719], [10861571110578043],
    [10590413316830719], [5218693270509223], [8584642196529163], [8723853507716575],
    [5433598361772667], [7217765942740663], [6498525274780879], [10867094157582331],
    [6025694860314487], [10251965837957215], [9089206173849223], [9610945325141539],
    [10217145483839611], [4743907559255743], [9831205842823579], [1668350924359267],
    [2650860606444523], [4759128380534539], [11678370755131879], [8083809292425679],
    [3305026088542963], [8122484057465719], [8261183906110543], [6887526078765067],
    [1700093010012499], [2723683611957739], [2044231916018671], [2116167523787011],
    [8546431829510047], [5327615299665163], [3455639701872031], [6289658035845907],
    [8912901715671283], [9667503579551227], [3226947797088163], [7107575897864983],
    [145368107926255], [2487381244843399], [7603496234100811], [13253133593227819],
    [13483040648502583], [12314231315999503], [116312824532227], [923457982385815],
    [4061412473993695], [13794891192346279], [9169240062087799], [5551119430929235],
    [6372559741349887], [9082170260145439], [12612066079611979], [207322917874339],
    [2877817782127087], [238148280655891], [5866003387122547], [10510970457021595],
    [6623621650850899], [7335430091522395], [7718799607478695], [11687329471062403],
    [3163521952704859], [10589381106086827], [5400001796947171], [8081448490479799],
    [2892735107467615], [8528085378878395], [5252288547340963], [3668865559195999],
    [3179548772056087], [5637474539301691], [12429650411892799], [760874374462603],
    [1422227798384983], [12459216258948883], [2981067014885191], [6779530989511975],
    [12770935893301315], [], [630189325567495], [6906904976786287], [655794564034339],
    [3082224037807699], [4112390840246539], [2564704511965507], [13338820266165643],
    [11576377573968859], [9749540012674135], [8301737350285387], [11920302942894091],
    [13368040725650059], [14422044681014875], [4595259253714543], [14169813808209403],
    [616762512309091], [9095049911654935], [3822506299618771], [11994025424082955],
    [15550513667939863], [937031622146911], [5014381209440611], [2561866918833007],
    [16231821265592311], [11932258736445055], [4348554314852911], [15891107461574587],
    [7035863265992047], [14296659015940543], [13891591076708599], [9642418796258539],
    [15741439966960999], [2055341399387803], [14024502211997971], [10303647893821375],
    [15841955240446927], [], [14200520994481243], [2758125909491899], [8884813549692907],
    [7386423481666975], [2537863919445667], [10566439649116255], [695314389356563],
    [11720937803944051], [801549100618807], [8220871927267231], [2644487905944607],
    [539527480759831], [9126145994430259], [5328474164414503], [480999083926915],
    [2788819362852595], [13604595531482911], [16228544145755671], [10168924441638523],
    [8386561732371127], [4836982125796423], [9921587213095279], [8935399567694875],
    [3081168753765355], [5541901253413543], [5911143009650587], [6111032195701399],
    [14347775545413979], [10964221666102447], [1169227331711623], [6080333515789411],
    [11041233877319563], [5439803372420839], [9036829376164507], [15383316232939831],
    [9461034375104635], [302923809089479], [15656727961879951], [14150785681266775],
    [7201624998644563], [3881785846958251], [10670923934404819], [700972990324735],
    [7241120976457831], [8260995657585715], [5766073068515047], [18381446722001059],
    [771674880766483], [1368873267482155], [9392861360799715], [8761259102495803],
    [656646444726799], [18930140237266927], [17626742640066151], [2515113533417587],
    [15857355615060247], [10577636639713747], [12397715728253347], [19719208816828903],
    [7016162739339931], [858656674000651], [639333950248303], [6830261791840027],
    [4343020343076199], [19036240186558459], [3495128597315623], [12623733624354703],
    [9717483738003631], [11680530592942387], [4888128575272051], [11899117276651795],
    [11058273528068167], [16487617495066867], [5187360605225047], [19305606285996223],
    [3180973072697011], [17705244550117447], [17653559435453671], [15129274156228747],
    [12743752795729027], [941794793367331], [11106393321573295], [18142325951497759],
    [14773340203497439], [13846010410163107], [5675831262881215], [15484267576408135],
    [17942639852127307], [8747098556074855], [15530298733358515], [5041586794083211],
    [12564937430718691], [19306734184032703], [12937663653424687], [4582355624843119],
    [3794816468678575], [18479540274723019], [14628628261046143], [21821873316185191],
    [2847516013030915], [8772712953016279], [10917624724175551], [14295652586516611],
    [5030812336127407], [1103301910200991], [4072122788086039], [12399812517921523],
    [19165311372156163], [12921318558598783], [15468433877825947], [16511489642159947],
    [2608936076792047], [1960544734937791], [14685082043527459], [19516418009099071],
    [14749283083091923]]

private def cert2640825_2s900 : List (List ℕ) :=
  [[6075684370682623], [], [13322252308520443], [10246726029792835], [5552109932114299],
    [20087342828335231], [2161832566908919], [5001476552270983], [729970781933803], [],
    [2026199154540283], [16609257143497783], [1045036730368975], [10365489910370263],
    [17046477009185947], [20189616579328555], [18692384397772675], [4092808014241591],
    [4449067080961183], [16594526306388535], [14797263322866175], [3905101715124955],
    [22089785397416839], [627893705229043], [4613314429434055], [5722665407764999],
    [14808807553367251], [12426343775835823], [14508556928972563], [16977854701099987],
    [18498934090085131], [18416080715854075], [4296407338490395], [10878486511545115],
    [23851352742583087], [2971407127155511], [6233753795911819], [3179265348415951],
    [24621191148896035], [16949540986652527], [13209942728930215], [5870484047155267],
    [5948169605578939], [12529045040840791], [7277249716668703], [21296225876810203],
    [3841892806488739], [8156113440442255], [6532424431750795], [21323773076980459],
    [20842541049829783], [4472042651626075], [23404579354184191], [1439542334859871],
    [8531017224499711], [3598620951106603], [9892141057153051], [22493078265258283],
    [15609119488536163], [8571850402991887], [4014811431820183], [23839355950955395],
    [3162265376996035], [26375421402791791], [13081460663527939], [4576926543278611],
    [7476935420007631], [15468928629679939], [20001335144092255], [21073765869723211],
    [11459494620380935], [25141830798107263], [18129216419807719], [20774143535428159],
    [21928087392565447], [10074591559866667], [10029062632745167], [10436937386533183],
    [23438804364332155], [15450620247482431], [7211522589781567], [13568895918637711],
    [4686136653625975], [7683117838484239], [16091148700806979], [11117073222470779],
    [17967587680538491], [], [16859883031956451], [638864167715299], [9528873207489955],
    [14403248780288971], [539829405137635], [2543349550542091], [7792876879108147],
    [11524652796838855], [14618327299201411], [3746877714707863], [22074970904172643],
    [26243940702748147], [25794743466531463], [14716698862697995], [11109395465531563],
    [26966367362952019], [27022135719370075], [10253649822526219], [22415597459787547],
    [17301646534030363], [4895061441915871], [25801383404848423], [4702414815487183],
    [7694285523484123], [15441442430488687], [409327546456411], [], [8694660060179503],
    [20537198931624523], [18123941258000467], [17990773959401839], [4180960412503051],
    [24872269284624595], [27461491806200155], [8169086513753995], [], [8715202501996855],
    [16199067107297167], [22983730497214519], [25243573176389719], [27165999949796947],
    [16223684951772187], [24273583573387051], [11135109801992779], [6659283642834883],
    [22468207769152723], [2233851271179859], [27769631864922175], [16727803405107475],
    [16405430051288107], [10759555433014819], [20838548524733431], [4166135858356375],
    [354830519677447], [29798793606835051], [14361006686008039], [6974705374341139],
    [22107115465226551], [28757942100033463], [28133121567098563], [20441269107289279],
    [11818182230255263], [17076274202065639], [10140364823048623], [19126149700097707],
    [13623380781039775], [11108317235631991], [19432754553936271], [18528060560869771],
    [28878746751004987], [22074196300583575], [9679234878606535], [8302101108345367],
    [21850786185373399], [14598244998440443], [3015051568146403], [2195928233011459],
    [18501224854146847], [10656691991448043], [28707329571181711], [4943890886001295],
    [7325543691544135], [9784573894116835], [], [22904363372880439], [20231934837105847],
    [32429927455704391], [8211756283171267], [30272534793009007], [1519339882615783],
    [10169294810506015], [8201139790888675], [4997559967937539], [6886842952180171],
    [24674520882849583], [10853873790208087], [33057510521378947], [15810556781026795],
    [5227140831483799], [13972115561180275], [28148839540826467], [5292579729966631],
    [12260773576542367], [6954345323298319], [4455845085039811], [25340167439021563],
    [8294301329897731], [12534397031983327], [35998869126051787], [15547628613750199],
    [3153005841862963], [3868650882133591], [23322443543153311], [21835999170825247],
    [15623961131468827], [21626320683043591], [17146274571489667], [15116081006731447],
    [20674431221317855], [36546199025182303], [34647042667101967], [14273583886175671],
    [28673830794653059], [17237431073734783], [29497969833270271], [133274960625307],
    [37160301875890447], [32320242256919443], [14654837494714519], [4640668498846447],
    [19715762604663595], [12654363843369175], [37840016828720647], [23390901031233859],
    [18791784979827451], [3790444283360155], [26224741256035135], [13191275562427939],
    [37640400131587843], [3884589733141111], [7155682966743511], [34241333890051255],
    [18278625439881055], [19066834839238831], [16222279829866819], [3749577269213743],
    [22346219965661743], [14068953714690295], [32353243529294251], [12919312828162843],
    [30319844038247107], [19486746684390451], [17696348837433739], [25177418270815507],
    [37822076664700651], [12412456891063471], [8003605011634759], [13074043028631691],
    [147227898580639], [39915481549466503], [35843144308922491], [37040939151173731],
    [25423888563370243], [12142299979998619], [5755025521572559], [9820267212691567],
    [7185586418603611], [19297082330278579], [31262172937651147], [25851049436315755],
    [40809461469043915], [20273503695861943], [14561336360130835], [35382832747484191],
    [40682036473067683], [37437586881079015], [20353086640874551], [35025701554004323],
    [10765946439166171], [5952705857885599], [1909859143303987], [21298259924107987],
    [34994429295046279], [18013660999495939], [14370768103480651], [40163123884478155],
    [14871102465104923], [41098242134995963], [11765893591379923], [27825311395780039],
    [26268163791034111], [16976070325843231], [18022647662135839], [41379912554171683],
    [26687126067040483], [17404258760934151], [13538360322108871], [33488666119567303],
    [16477751065855123], [820389893181919], [27469590689338939], [], [34897808326515439],
    [36032622316351903], [10019753338317703], [36507975847297147], [32218870725251683],
    [14435666312908003], [15177588828350587], [2543181788528803], [], [32243812026848923],
    [32608992708537499], [41648718120231139], [30781834772071303], [32690443420174759],
    [35656303654558267], [25187405107769755], [26213460140885539], [24392068748718091],
    [33719796054899131], [17522099180524339], [18050879087245327], [35747152122736867],
    [6079942376535955], [789194318587075], [13171061153802931], [20466497083500115],
    [5612233950594679], [37850008555113619], [23226639950630803], [16554801593778247],
    [3049030919056375], [831901820204071], [8972033633420323], [13775900052928267],
    [9318849433338775], [11403057556465999], [36701150184711499], [39228674715039595],
    [8779777122905107], [37033223936235535], [12446024473083511], [20254947408383095],
    [708238796507911], [1130882156577331], [5015647424032555], [18900200434068403],
    [38017835330047903], [1348551846540319], [5241940834520695], [8166503235288175],
    [22416372930251203], [18823665499034131], [37042231269862219], [19022652194885263],
    [11133681669514867], [30120218317070851], [14330998956218275], [13273437456649675],
    [22416762932387611], [14080052510288419], [16690921602794623], [15204956786115259],
    [35570232292030675], [22238981274211279], [41499228256271983], [26443083543310207],
    [10060620392420215], [40995261997125571], [20082860499638311], [1141714275719539],
    [34997705418999247], [24631724642982403], [48913310826700975], [16148203478493535],
    [13123339811921935], [8751632942038603], [26742348667954411], [34450430450195635],
    [47654763855241447], [31378828967073295], [3966612061179835], [16941424869146227],
    [7294277410381915], [46625474176025935], [16898491381780591], [2731002304914223],
    [274357477224751], [20528658489295639], [41746619012293063], [15372931354279375],
    [21773897804596771], [29132545571970355], [15060480189880819], [32951749764710407],
    [20288269238348311], [28566331222736227], [1860485670294799], [37772161265110435],
    [7431534011608267], [816223513588723], [1929072911967079], [18289492589482627],
    [44634321184352635], [17750033372166295], [4300274386559923], [36371609850315007],
    [46721590984717699], [42224933363580727], [50479695613168711], [38492318457189319],
    [49958780419877011], [11808192367340335], [35677259981484283], [19209319778151043],
    [36438390270584023], [6034915481092087], [24544559263051627], [11845594949751427],
    [17191435537062847], [22578819099507175], [1693360038994411], [29504533179504895],
    [31584426702758287], [28529659997173171], [16770371264382283], [25501776509629855],
    [3567186879625387], [16602745860592075], [13055902440542383], [15137547589078783],
    [22869185585885683], [11068625617055563], [10708197829104115], [43445591254943347],
    [43969936793477095], [1076195812795735], [31684220033970463], [38928732426412411],
    [42502065675606847], [47382162340091611], [7062847201210159], [47190817424303935],
    [32604188362304203], [40356275724057763], [17283673021489519], [41597886633909559],
    [49206434640861115], [10224370788473083], [26883566363005675], [8698253953220227],
    [9488902408909123], [17112882098871175], [47211046963826839], [3186841661429875],
    [3449215570690507], [33625469366408935], [43117631656773403], [356701565308771],
    [33714854458866835], [54076025106888943]]

private def cert2640825_2s1350 : List (List ℕ) :=
  [[30777377020673887], [38606169277517563], [10948876355391655], [18116376870430015],
    [25187080528165987], [18213640061543791], [12066197597253871], [31410141202599919],
    [45598964356988911], [36565358671136107], [20748701242568587], [32473893480886687],
    [53392714463473975], [23371622316372835], [55489749337388095], [48378838774073095],
    [57016335782852023], [41589342973658755], [17842616041959811], [36826241824573807],
    [57781061466029479], [32738442743873563], [1654480016463955], [20133688457592859],
    [40554680098288939], [30645610875847507], [18840415430176663], [35037045344550463],
    [21824340003854455], [46553608528551727], [6183931588826947], [43540678112906395],
    [28894223622992851], [38051282171439895], [31485651475442263], [28448644287355147],
    [54154398520498375], [37092644806355455], [45049522006734247], [15355420508196619],
    [56846347703743291], [39486687951221947], [33459642834445375], [31722024909748699],
    [42857854576559731], [9675264612464599], [43523767689569563], [43734175935840223],
    [48029949937501855], [42049290187520935], [5990982572446519], [19625397048511087],
    [25632429481199599], [19758363030880147], [32882836966457419], [13815689328721351],
    [47106126701687827], [10115986404692407], [58698085228871083], [37900045846635043], [],
    [45632555503240987], [33076722031411459], [51247077386929027], [25075723351623319],
    [60412581815352631], [46698283640094907], [12745294380183331], [16885308601381747],
    [28900268556952795], [12027164124971179], [33715559263287883], [17703696760966339],
    [3503175239982979], [18432519527763763], [37498494000144055], [11541551263485583],
    [47993807219300503], [8241941631253975], [31331044044301087], [23111741855502619],
    [13321170353909191], [48738667384805071], [13490771768974567], [29364789277991035],
    [48174066177155095], [4794113040271963], [12870741599251075], [45967354250100775],
    [32359895871384967], [56214288476936419], [44747421872631067], [47844055889738635],
    [46028642975794711], [17777147983602919], [8393484277195231], [38091128860087087],
    [6645317618611939], [27887437676367271], [18873851981029411], [7317009506069971],
    [28605714395384599], [25288571619659251], [45481180811078863], [46827031860439891],
    [32015911266147127], [56503223044278355], [12873345493488859], [17627423614698571],
    [33865223833713199], [46282573436281267], [18599409943583695], [45277401197246467],
    [43328326611938803], [35068839372797731], [10447282174810567], [17396404519994719],
    [9888812180752303], [9800699638658359], [7795012144351555], [56820055321457023],
    [52531264799058859], [34000020778529395], [1926924963888751], [11673965651502715],
    [21102746985522451], [10404959489525791], [41022611020573891], [13165582660815643],
    [24312601011782371], [38961705480072799], [47592810114814855], [13674054923441179],
    [5544771443160415], [55535280465743695], [23223645398803315], [5587175804096335],
    [66886796172521215], [635636034637843], [35460827344306879], [56424616963725571],
    [17445700572401467], [1396482373250287], [13763516918062711], [11251071923477215],
    [13184063383620439], [38979650733973903], [50159137406791627], [1082543801902543],
    [1950169466216239], [61120150446304279], [], [5503346946645619], [46093716713961547],
    [15383781058831567], [49611760107990511], [55624812919006027], [7376727061312351],
    [61992415979354827], [64040010415576267], [43178553927084115], [49129447349856967],
    [3146064149254135], [67292807109357811], [62322710288294971], [48300311964494167],
    [46756529511141055], [30689306412215131], [27898259351485531], [45206906274999163],
    [32959916285655487], [5583170069673331], [43479557714035675], [3523956177320119],
    [17058197069691835], [17718719413962067], [56273530405937083], [60769900099908631],
    [6473050642870303], [43751921675512663], [], [6842922226678315], [45110168087048695],
    [51703272134691367], [35375602296075595], [21131752785823999], [36334815258002683],
    [20179909902106411], [31966672788253855], [25393272242085547], [33287740727181595],
    [7088908385817511], [72807374510404627], [31527776778347791], [54569616580869223],
    [70935067597787395], [54000301321069903], [22070336883444403], [30155052284876131],
    [20342170309865623], [18796822933071019], [1299914999282803], [41104746313743331],
    [75379775613190771], [19290057903641491], [39832496184743035], [75540297471528703],
    [29307326982593419], [29794461670617499], [68806442881772563], [53367657392659075],
    [68224108867186735], [76201870453834171], [60320685384263215], [42776268819817639],
    [28906664194868611], [64215498969098107], [42723989464464235], [40472211209297515],
    [73404979285994995], [33037000330627651], [75491219717147215], [12725707549670539],
    [71862495066902299], [13930420930458775], [55895447521255855], [36667888007824327],
    [56582018180675395], [67712256962689711], [73345231541460715], [4460402091810715],
    [77101561444423951], [67307428858374751], [30750076030657495], [75036014724789883],
    [50105068261680391], [59818303720056919], [14044242175567255], [39776602086428491],
    [40391301946097239], [52051400764844359], [48416100991438867], [53290440617248711],
    [42578944239073939], [49116404177092891], [276380719281283], [33144365914506319],
    [21848137655001379], [46814674177922347], [74454192009803335], [18645660401315551],
    [45702995049829891], [77559096177700027], [14206274082869695], [72001877734848079],
    [63200575303846843], [6891458338832335], [53101136246065867], [60774546992294479],
    [17432301511174687], [30663168263743243], [21475335201271219], [74108022596290663],
    [47788087096971379], [7891567183805755], [15260399051174659], [1745616665829367],
    [5905569764381659], [25963297520187799], [45137956884753247], [71720314931048743],
    [60037848666227335], [33892015644093163], [34328369769168295], [9869263143291463], [],
    [11584072640737111], [23172196126321075], [10893181220749375], [49680774276369931],
    [60997777310115787], [35676365290796575], [49312905250807447], [33549336316566835],
    [83177955898028167], [74794626973611043], [45544485804338971], [59655089735111047],
    [47402250150949387], [29323093685155939], [56513123074517467], [2147887290606439],
    [11240795079366547], [69012306495508807], [82202648249799907], [67758603151087375],
    [32169727161852067], [41229023336222863], [12673099667128279], [23626131328576015],
    [56174580281209219], [61364611905736483], [59728062644524831], [74785675282584235],
    [70836127277030299], [44867976290836927], [15428507034814099], [67077128792785483],
    [53726223225762823], [56787826943927311], [23875872449775595], [58835135064266647],
    [26550716801200183], [55896043339796899], [86111209280614555], [75295667787727255],
    [63133451236450771], [82560717951075331], [80377283222415055], [74672723699317291],
    [73831086886045339], [73867523905951651], [], [67220258489095723], [19505902231547167],
    [22735004320290319], [28905975207022279], [8304915143104903], [8609013691697647], [],
    [40828081424392543], [45068064193840027], [30931779135734059], [43891377015676663],
    [59824152321227107], [12361945577922991], [47824661942135383], [12003814781420275],
    [21229076966211535], [73739157789423067], [81144368274960895], [45490085918656579],
    [82413130900225435], [20769714361840411], [19349136487153267], [19719841472339899],
    [41620800763654795], [45667485044985715], [53245163635279039], [71712445013240179],
    [78491833886825431], [62306673521102095], [52909189821054403], [82215876979550407],
    [12801033787134391], [4053055545912475], [19922090585261131], [59804789538310195],
    [62854920880428007], [9645048384199915], [77757411762312199], [91069230467395147],
    [71621888864253463], [13906969004425723], [38964236845646107], [64175024933022343],
    [83601738377641555], [43388759342452015], [35114225397147943], [84182230662596467],
    [26753118871871827], [30458219250411451], [91728612185551699], [73175441960549947],
    [76854310132070515], [36572886853893007], [64288063794376027], [27765086280107815],
    [36604107746993119], [14252304276862891], [37227270880367107], [82809946160625595],
    [7102714642174495], [21293816304142831], [16954862142611635], [50552022637150015],
    [67857949568506927], [88236069774530563], [19117864209014131], [35461733875548079],
    [4514375904940987], [12617176437883243], [9881329254457747], [73183883796856519],
    [69038832024816691], [26538968641322467], [31811710092058579], [89848692829842487],
    [60385098455173195], [85172079876548023], [16420964297250739], [6138478573928719],
    [83165467265483479], [39041612956058455], [48273546772580683], [49208006346695347],
    [84952738070316439], [26954327353863331], [29944341811470283], [88208814942320923],
    [62870859892655263], [57634392006558931], [56823759681694471], [23978126950055167],
    [97455693785204575], [16857876754011031], [74580727681189111], [56973217495272163],
    [80599121780870947], [67555394882083063], [82064929529151031], [93055700030653735],
    [88899617213913655], [75314841581821759], [42192658224195679], [9732676797292675],
    [76064248615810723], [8305242065614435], [4346260096411027], [46743333856061383],
    [55132811828619835], [84035015932984603], [30172505866963315], [32901088870113115],
    [47284675825764535], [88043940059518363], [16985567459384479], [23355431927958463],
    [7349919656050147], [42635305937392603], [62954382963758743], [26169003555383791],
    [88646027860206835], [41709163955042383], [34803486709159771], [45294673994812939],
    [61573549155783667], [83258044688114263], [22956077081295859], [70162605080267107]]

private def cert2640825_2s1800 : List (List ℕ) :=
  [[40146835615981651], [94534279343984083], [68454010024677223], [30973178217981007],
    [20652951997459735], [101658901460050075], [12135546050024191], [16819882873517215],
    [93452533764511615], [48192641759691475], [15398675748365239], [92937489681414919],
    [93314535394630999], [5445549279419803], [4933213136742655], [23858364211481815],
    [103898413476548611], [100148020951092031], [24591902373413419], [92829107141011651],
    [42560661109191103], [72605312263524055], [1070599016412307], [41836595083499287],
    [17889221940262411], [47745676205334283], [14545434042846415], [73020406426828603],
    [53311710183089815], [14528591600043571], [30265760285178751], [37531069516799359],
    [48686249967609571], [], [4021576181160367], [37655383846772395], [29232139398823831],
    [82960513612059115], [106894777276322911], [4797151354577719], [82004386032220891], [],
    [40911923936422879], [35607224825134267], [89597976799716247], [64456919656910071],
    [105939376706875447], [7793518920618559], [10587847317636691], [80630081567895295],
    [22470228157514911], [91648265573000095], [53644077770300119], [92800231452323215],
    [38827424107688143], [43335242125291447], [104823122003176627], [36686173172115175],
    [81182408935536007], [54963219147771043], [46804621081476763], [14436533266598839],
    [782477068286803], [8743910466214051], [40195883669571403], [46861794661906543],
    [32274552476352607], [37543131678505615], [38742310916204491], [76153340460447427],
    [85833017853134287], [5785075902208891], [3716504154641527], [108285754150152499],
    [79654748725575823], [47021595915126151], [55526697004243879], [34846015449604543],
    [40972229713093711], [43182585705775783], [101389688612261575], [77867369854767859],
    [26338965999861859], [24422366713429339], [99485265041292943], [90859037538103255],
    [103767246126986383], [19892420375279419], [103332338017108159], [111876605339309143],
    [90958737569600791], [60538309879536955], [92101576928070907], [54444728236730203],
    [106709246387439259], [40969558050212695], [80629104218902387], [99072784135224127],
    [45630758210513107], [608059698711775], [72771849507460447], [35003007936262615],
    [111787988735992291], [30168351129288871], [82006880716327939], [80350055587239223],
    [69392811289063231], [73014417928848775], [39868150492139575], [57099288089247931],
    [2599525344896407], [113163606968371243], [81448056368843599], [18802462176151747],
    [32360556273529495], [3520210495224259], [85824038874818875], [96603300227555011],
    [9912370174450531], [84047298063437815], [94696641765210895], [61373710532575543],
    [33857097264515683], [79230517671765427], [29813293010876551], [1886023775828551],
    [117077751945745567], [28440841569696187], [77692707914297431], [33906402947569735],
    [111150530868468487], [111142260140141743], [117457629465143251], [], [2413639178396035],
    [55009979478121819], [18663467523957895], [11825393467819219], [7513089309055999],
    [44007223597413679], [93742718546115451], [10644216405355999], [62665262611492507],
    [60026190589396819], [118911822355846171], [45062541141529459], [69618594124763287],
    [113405537408900251], [75231654193508311], [63239657173097875], [30628533455696143],
    [34950910590555367], [9134946389177095], [43978835730197071], [79052983290594643], [],
    [103758482614480507], [17374383987105091], [12654778994583667], [112596395509118935],
    [61549707067599067], [102689176213817551], [28884133147390711], [51623792916492295],
    [50537451541946779], [89036561847066619], [27983305544249239], [42471357894301123],
    [122448180072690763], [74332710538760563], [94649786990446591], [39235394394763639],
    [118239116213096299], [13365192329812975], [100733218608402655], [68324813178607603],
    [95918966491006303], [10780013085102319], [13202988956723239], [97079966145979399],
    [97453451345520811], [45128738871303235], [75170089555124155], [74864519342432695],
    [70220186118731443], [6966444405412123], [109241392413393739], [113854401942924091],
    [2021911889482867], [33993969344619019], [9664028821929631], [49314509349096727],
    [18277141245333835], [69178261533928051], [79086787261736767], [110038403283933763],
    [60697141846340875], [85908988102221295], [74059795139925415], [125759896268782687],
    [37462459483575319], [119555089967730799], [33394500713004139], [77131679912151379],
    [49672383504701899], [78208808120418571], [100738016119859815], [11662476556346779],
    [37578786706177543], [87255649229706427], [33709970109924439], [59297421611784283],
    [118182277417572799], [110914777591427119], [53138868435395647], [19574209562941363],
    [59109617672431363], [117780524611189435], [29561124148149631], [45130955814432259],
    [73179786563001619], [112529059562150827], [84390197788248319], [122825082181485079],
    [30686611019425603], [27455266862432767], [26332938312967015], [126149067260542783],
    [73185829550761855], [28943303914375999], [119388812298199567], [113002895696343655],
    [23601046922264779], [26488807469445199], [115437361030644811], [14388619770224263],
    [68770531321525027], [69184206977827531], [75994921609268839], [93874689420920731],
    [131021081754976207], [19647354489144439], [77559565061635339], [123828807617390731],
    [1165724035715215], [16873038105795139], [6383767745459239], [10607861571516631],
    [61883092498633555], [75061411717209751], [60675925606756975], [18347303650560775],
    [120396500651468203], [119283731508466891], [28628563753724491], [116398342740525931],
    [97422417198657259], [95002812901979767], [122065451031367435], [98946527140794223],
    [95604152933456539], [27444312429538015], [7460692888883119], [26361804253909819],
    [38446326913326259], [81986239414968247], [55699396491038155], [111784462255845775],
    [42828022937457535], [83975260055680807], [100121343456373051], [72965983644655483],
    [41598274667716531], [34747972913904763], [72527827394720167], [47120354402441695],
    [130734060889153675], [103426768386298963], [116413441412499415], [67112165245849375],
    [42958018295399239], [45935527398502435], [136181702941651711], [], [113008060269950539],
    [88179537758759143], [32283357551428771], [100330322897866891], [1951223439468955],
    [115999814851289791], [21518496158282131], [81991846727438551], [35607307596282739],
    [114549985949261839], [50285067574747315], [136628334941441935], [105031050662817547],
    [90047702800467631], [137463290171810215], [37670323661912155], [119957699371328323],
    [55096344627714475], [40501874229056935], [112213117790927983], [], [47386737350726503],
    [107281931385321799], [80743717123855027], [27585915845032435], [38046353560808611],
    [71900926419202255], [18756089716415395], [94289270554000867], [65848763018696491],
    [92899190080257247], [30956979485193367], [7193489323996567], [107434167351323551],
    [36155453389440127], [46220754882273211], [71072456207727739], [112893758759007403],
    [104414699020174159], [65694118467511711], [37500293921117539], [139840135084357663],
    [25270130911798375], [76329032346218647], [123204768116341255], [48369058541979715],
    [4434294219913111], [134840179933903663], [94946405916052303], [50439134174114239],
    [34150317785403619], [42856100471885383], [125060121868161811], [116105783074061887], [],
    [21795340325072035], [5090526042914383], [103461836343800491], [100335398185124575],
    [90279757077743839], [51885115668307135], [17578536191138119], [64761987716507503],
    [98443124474733019], [115265375253782707], [110380837015618591], [53606319186891115],
    [30999107912792251], [96849230179101523], [120614811755331343], [46106312730904927],
    [34416671978566207], [130963014266706295], [26516705229279679], [15672882783577651],
    [2908483484560375], [100904454384613807], [126809830538804239], [66450870720432235],
    [100288790390708623], [42715854179840095], [135447931338416743], [97712951339927527],
    [108906448888848643], [73371401650977763], [72606460780433455], [147940031105860375],
    [48974932408493071], [19424421160110787], [92742933980956135], [43864877697641683],
    [91841394423907291], [80504799788205655], [], [113977168494998803], [74771893792148779],
    [125245386356008459], [68632483525611163], [61082099966682775], [59581968245925799],
    [39147035206036087], [6921348331967959], [97297431818272207], [13574089713226711],
    [70494337398830935], [66578647226370931], [76454864432639851], [68786878869765571],
    [132200205015156055], [141314129707872907], [97831942732473919], [9731055317465227],
    [31660823627354083], [152982629583545491], [144098477531887327], [73212036041108203],
    [102531630714277447], [95591691899330335], [135871708089335047], [30082844634488167],
    [120947570242030135], [15969777735826195], [89674846642184707], [29797942795172983],
    [99438309835883635], [121902521834685223], [85895681459791351], [71191944584676871],
    [45623941596660919], [143509370720243851], [51257178236253007], [26366990931905479],
    [20196488308230067], [33342743930059939], [22219374773289835], [123406760415237847],
    [24003927230945131], [50227996934574607], [134435466055438711], [156416918559041515],
    [68283351854241595], [103370881528758643], [79343699943666943], [], [76909117429122283],
    [124217685298588975], [124515690996613795], [43087780931209879], [42182755279653727],
    [55881468630927955], [149725861726504603], [43528168562608507], [], [55436736089274031],
    [152623341544414099], [113115870149123251], [25648440216436447], [40136141358426691],
    [7076506094351731], [19995169304135083], [53946033597315511], [90413228590218451],
    [45298541632099891], [114681943307560675], [140924227203361207], [56281638512310031]]

private def cert2640825_2s2250 : List (List ℕ) :=
  [[34243672906459759], [131867734840797715], [63115832612850259], [2972176476369703],
    [9085845151588951], [60043372859045647], [44435163415284007], [124873970449139983],
    [28742256337890379], [59729788332374035], [37802999145424879], [], [129868382164992895],
    [81087067055270803], [16431816508408855], [142280743063324651], [139746573900842491],
    [103845581570746555], [111478136212147063], [20849157700476883], [141566792283320527],
    [150006567787538863], [39020538252987883], [142088585956816039], [57287775578037439],
    [26048873827068943], [54584393023310467], [166472629191216979], [63039527999501575],
    [26903763800802991], [130673983845830251], [59943044151045127], [59663195344103947],
    [131744935032636895], [6169984786595323], [141510704573345179], [144440820050936791],
    [167243415488224723], [136846267531406071], [118947997410252103], [107823000947203795],
    [52792558261642483], [113285399668114759], [130080988121854375], [21285976996713643],
    [70268377963948543], [155950909483714951], [141909661946507827], [1296420181522939],
    [47487277932160747], [109542356477197639], [158191187506242031], [101939359220970247],
    [2967370228380811], [143217328523049727], [134724387894260119], [7117462161169963],
    [76637865689876467], [102439226867743579], [134559169087252267], [78960962480901691],
    [148275340303418707], [77586886059473107], [41892804030766375], [60155668953587083],
    [1188414501588043], [85336474421626915], [169903950149086483], [169170141400551103],
    [114947946411162883], [39213290848533895], [118404290496778015], [96163658700242515],
    [55956900562610923], [44801402046206383], [141630644015645107], [38910290967396727],
    [9026499728014267], [15940394718355447], [143340045786307567], [163828420692312667],
    [33452787397718011], [98280114189357535], [4484846514213739], [110888497652733847],
    [106975592837841319], [8408456947158487], [], [170149646692380919], [8203979637035827],
    [123402153730249543], [114712368748813795], [80988596555751943], [9290728282273771],
    [121234563388077211], [124438330007373103], [4862383421088559], [59380002776215123],
    [21219196306491103], [128452897397846491], [72437308252041007], [59431055230303087],
    [170087379598505779], [117907292960188831], [164414386094358775], [110198796705080323],
    [106322369830036579], [146156635956122719], [], [29995141524278599], [33107164939982827],
    [74602605786945595], [59381644806972343], [167649544075758103], [144470940188226919],
    [170921650591403203], [61243931871735715], [19562871914369947], [105483697724060203],
    [99813175989989659], [150468521890437055], [25494783775631227], [33278183356611295],
    [88739339045086255], [46933707649314595], [117423520832150863], [125363987692567747],
    [38709273919061839], [62387175334916947], [19723249756411975], [43342287379264099],
    [92735566910827303], [105633748944280663], [26071540610252923], [89882654652443647],
    [170835431793483307], [74657215374150355], [168660394486639687], [4794981654449407],
    [135929229116759215], [30733747677293971], [97619074275320119], [73441466192460871],
    [30119217605608903], [77706687387463219], [86569941584839771], [20760794276260963], [],
    [144302889343526467], [132933072371668795], [163770461414788015], [6097542111674707],
    [30931571089139011], [68280648618428863], [96066310694673391], [182740141716987415],
    [138166085307296551], [110594316164285923], [126119496119002159], [101186389973646595],
    [165853514129154259], [40923496752650611], [164703672872772499], [63167878124868463],
    [82103887140933835], [31048850537483083], [119533171936334227], [95009919490144423],
    [117131983396444699], [106180873130067367], [48394611025358851], [121410915381219223],
    [161968140508694515], [107370021176873995], [121551922556889115], [68748231116920363],
    [142771547150127499], [99171094702459879], [154769415552205591], [35806302021564223],
    [158022995944949059], [68096901422840635], [34469013046823191], [134659849863500791],
    [23181404384792179], [111018316049853223], [85803283594463611], [50318782771261519],
    [164471453368963267], [113100799195148263], [32810238766267159], [167376117324010471],
    [191742225051034939], [61065102338565343], [32953920387618547], [158033134346122267],
    [43912023021755011], [119590361015951347], [33850193543170075], [15383972559303667],
    [16795222211047351], [], [69772839010024291], [104338331572496611], [179880832611515599],
    [13157594407289551], [490405590393643], [19619975460974779], [185671427594435647],
    [113763171619405639], [], [22968194656132615], [194566289979375043], [104709928715869843],
    [186329789244720115], [150897603833221123], [77196941220202927], [131711560541556235],
    [58454278111179283], [109073902317398575], [160504126171502947], [71356706227784167],
    [173563964452262155], [167585338023816871], [85575382297969999], [133673786442395791],
    [11166485655344611], [39083197702873759], [20685582040336063], [142372296222400567],
    [137107993878073759], [142273090478844343], [78460976273979307], [183899036867689795],
    [139334388747920251], [163258501087496683], [159773831569726159], [64439007941842003],
    [184114300943950255], [130453980549242695], [32325261846317815], [105261062307390355],
    [20094504037987663], [108567341547600499], [10083019093952695], [120434324562563071],
    [19133067524242219], [165189503279443519], [191153577365607319], [141044234481132175],
    [9393107725891411], [90315544885330783], [59027340179194291], [74106085096018735],
    [110330452455871279], [144079021026796003], [168134426920985611], [120754773927076087],
    [91448347241304631], [29441221097343031], [125715355821494359], [68525325577419355],
    [72825885036043735], [83654432121182743], [109232385167985367], [75520792907117863],
    [105475403232137023], [65655741776904463], [86823620127823195], [160545387921064255],
    [142201918793133271], [105494616220588015], [55744385847895987], [43889896878520387],
    [64367213794655923], [169233631762691815], [157349807770420819], [7154822405397955],
    [106544565275256439], [129763704164405683], [161216590509660463], [187876690634116243],
    [126460553793181675], [71726326483514851], [113634688261713403], [44785474262747395],
    [139735179812410219], [3234545707273675], [81682264714853671], [110777393783697103],
    [43891109428447747], [175264193473228099], [4318335348354211], [98074445741144839],
    [13797967773246547], [65206631681158531], [4134599254838791], [2599177828527715],
    [106483147457859607], [194143260456318139], [51116961360651127], [129869390251143967],
    [205500859569119095], [143419394137595587], [202511092585031791], [208975330475213815],
    [103773416454757723], [68174927271334423], [103863913352281987], [212074015978405795],
    [209106902302844071], [21927647393468035], [158682296149253923], [44761779099313711],
    [91797052107206023], [185673447982358107], [59114463935057731], [71022339486559651],
    [161831732862913423], [75258920477667847], [74949176188620715], [], [187526411929065211],
    [186145320250474327], [162246435430148323], [206512309339655155], [82903695316677055],
    [131420268030890395], [169058710476672307], [83726797515062059], [123551817921155047], [],
    [60422279356772383], [4869515526591151], [23115127616605123], [196334505536454079],
    [35503873379131627], [96484078053309055], [35878073894010343], [64345246519501543],
    [189839633233244971], [187110067916989891], [162001469554548619], [102200798831334067],
    [170544486090361975], [55799808152591287], [127185091200793663], [113690033192226031],
    [50941329536106235], [29285137934418451], [140591433142978591], [88096875511843531],
    [210803974887505147], [3791553518610943], [185045532227965207], [168226197609040027],
    [24922210406775571], [39550416051795979], [13838777317354567], [128275396746653431], [],
    [29909878341988171], [29081864120529595], [165364629740648587], [111646379061057667],
    [4565517680093479], [10574416449169435], [18278676063733171], [5073844663874491],
    [173364643145937223], [190129752184471591], [126717557790836251], [114192168376104319],
    [200510839182875995], [99663557089471867], [82240445259187195], [120578788210265179],
    [141258999280347307], [146197504517134543], [137898469643430463], [93213931055774323],
    [61801804139092243], [70997315591788555], [48565756615762171], [131013352794831943],
    [47964245531559823], [88218447190509343], [85439893365360991], [86776331283679759],
    [189671728489799719], [153578901498683263], [9458751352165663], [52275744526930975],
    [77572334589936223], [33590033126635903], [189376733265827671], [163868356039818607],
    [109361719846199983], [192103767594623971], [17449142809553239], [152003193238100887],
    [28793621612461519], [7042026335161231], [23336771981026135], [212034650048683183],
    [67269300354702919], [103648287283086331], [77587482950026519], [204402777052285879],
    [202420109342029987], [195885821051651803], [70168555359357319], [33487265811144751],
    [27241581111792079], [32233693779154303], [19510078528770295], [61597958000751811],
    [228948763103559115], [113290985788631359], [166446302708702503], [153302992945857631],
    [69018471970330747], [118037933289058099], [133828711742889811], [74627767010383147],
    [115635044419329079], [109556805666673723], [175329006101401651], [223574148524313619],
    [65238165999740983], [230256677024686915], [74051082772186111], [182753980233060595],
    [14925436366173691], [105889717276340671], [150541934639133139], [42958758555809959],
    [215570664729611419], [201891960539485003], [224501073076343611], [104474410643632999],
    [213530246292682027], [76221800328321295], [105015518645099155], [126083151697654495],
    [190413721024042783], [], [199040863465215895], [17390236651769815], [36041694371733871]]

private def cert2640825_2s2700 : List (List ℕ) :=
  [[226649036367884839], [118534703039188867], [80292892346333179], [8390276553859855],
    [127890545960034943], [], [157033526154281263], [52646098365903295], [193178161046646043],
    [141146377615938115], [105328986368234311], [69134932429330279], [48001500883418623],
    [181091052436964191], [63582825500072923], [225475598822239123], [107000489803914907],
    [169756336425488971], [210122183396765287], [211702672450550899], [237881295029370679],
    [114742512223627927], [42559094377416583], [66546255393310711], [100278742199377471],
    [172839710690910811], [18562076715463807], [82246172274570679], [32362718510437879],
    [231590281354860955], [118703094585234583], [137312173081068211], [160057002832108663],
    [39616483071197131], [3501365791283131], [13044362228903455], [160951532732803243],
    [54078618395148691], [165375546691452871], [146015981716529719], [72306630873810019],
    [220401230031606031], [102583087798002715], [64916951761786051], [581191690552783],
    [66809798073642943], [180091596293485027], [84893525067142387], [47901331775219071],
    [236525753812907227], [237858960490715803], [121669774449514999], [223660844048314675],
    [158885521628950915], [43781129305608871], [137992930018877719], [245639090199543919],
    [105763354841879599], [189601684334798227], [107029045913038075], [103123819591316815],
    [31781362119837943], [59808935018684923], [236960126189459719], [229410429912833479],
    [91469936851578811], [34080427699249999], [36297602458086019], [102252759496099675],
    [20105374422237799], [221426549889755407], [240048231920421451], [205923608626420927],
    [24557535370901947], [64470574221289567], [134828492385732979], [52662338861404759],
    [230845743190650739], [238681847447312887], [158335486541108143], [149968000808063911],
    [156010441587640915], [180804332168206303], [175939979107908919], [104736133028126035],
    [177507498247790407], [173429300194601011], [155001300803149495], [100436914350265543],
    [60044926843535827], [131168539674423955], [14410196386513531], [99527657502572671],
    [110907106349280103], [177170649083912479], [112766986609957387], [4489180739349847],
    [85924236018763927], [221780936086839943], [10141157962250443], [199038820392186079],
    [87352941704378527], [164242555633303711], [88846568935498207], [21405139147802659],
    [75506621221542883], [114483751905991267], [30543619661474875], [120404465979991243],
    [101539453775236843], [157674372628554979], [208530884897788303], [141605472935905399],
    [130591580491125583], [167398363209215923], [59592760593033427], [33668288224310755],
    [115119042042362131], [149043468167029207], [193130977946328823], [142897560594218515],
    [34177112542214959], [104675924097346015], [51804154710747415], [101573819727936775],
    [165511916815790875], [123454999660000975], [217206448386394807], [165670706233634743],
    [68399719053789895], [11423653634913787], [155704824467135911], [28529661286498747],
    [76090799442227719], [68839824691800619], [181570109483276455], [213900806523799819],
    [222577038410951023], [81859992580234159], [108092812907929315], [244847386057342699],
    [233479898626528495], [151947267759536719], [154836503573716651], [84497379967066399],
    [95280601445387131], [174976770534550147], [164198188268399875], [129336999755485075],
    [86134683584251135], [77021382272906563], [39809534897177095], [218550107775814963],
    [223570611315854587], [114256405276430503], [82787346584644591], [206087072667666439],
    [232074658358200963], [29704374688289527], [41678466490575751], [238040572179731875],
    [11303399831643775], [116656661730238459], [91183312568652259], [210099665050581811],
    [147387964346975731], [35490092490785083], [170044791761526739], [89088324910039267],
    [197534432978301619], [116655998624454391], [5409055297116655], [97099259837476915],
    [83365379276981419], [45218472067405879], [217422840564747967], [219034599422653519],
    [261474972908232883], [29007577569916135], [191027512036325395], [92411888228721895],
    [136768113597201235], [91947792805829251], [18276268050173947], [191783838258539503],
    [33204119489569099], [], [140657363788328515], [38437934187460147], [253429578307924855],
    [77218120168954507], [59201047117030375], [31132232242114063], [18723936386172067],
    [84522905631241807], [19875803043407371], [264692476864424575], [49717399225349395],
    [233953046592448891], [23347195343575651], [70788543418327351], [25908167632107415],
    [196170271862130871], [47539283073652519], [237291769690625791], [146923486621960939],
    [89483209521152491], [65145460428380707], [24443561245822279], [4210887554385367],
    [50776257471338575], [53665165786181539], [148896796243672999], [158763883700636251],
    [121015310847877867], [144032026192736719], [], [117016066575907531], [206300484736709563],
    [93438675971439079], [35320577432931667], [198974081682627955], [118598291976038155],
    [135006833251242283], [54951922051621627], [141775223307505351], [132815264085557215],
    [172690104161775475], [240561837885250711], [69178669093508059], [100109881655394031],
    [102551361183241303], [21928757665878715], [116871608472158143], [149694255330132559],
    [152038490037120331], [200224727355974059], [145164428743523611], [43770102007114855],
    [250006434059467831], [193784496635298199], [50370515903780935], [80963565507818443],
    [74198278030424983], [159755062340911003], [59858632575947251], [120329054484433579],
    [124224191706961963], [246315064923604363], [167004972381102487], [172340913686807587],
    [26872754416462831], [1259020956613435], [50057842162257451], [189022881233092915],
    [241329209483153215], [115778756812431091], [167872834957695991], [246255888268270483],
    [141754124981329963], [197651998306990207], [38188717320290539], [67170879471924103],
    [81459037447375711], [102149355062804107], [123256990582589287], [162266371774418647],
    [61181933652004999], [4397133064446523], [40978867200345355], [20595209272111195],
    [163687732276242679], [43449707192654263], [268416973062174619], [159280901139147055],
    [134820333441538327], [98152983491827387], [38127540621801499], [31759064639101339],
    [99644480092482019], [280557773328601087], [78237063437789407], [87650147057316967],
    [288879506264070415], [50543294243434003], [79448182422132799], [92722678598908975],
    [55753731444600655], [28561206490183075], [7876324882578475], [121927425483334699],
    [256863646586408815], [39186787258454119], [181214488534875811], [149803000531098427],
    [101663427971296027], [256624951981596283], [117105206104043971], [113606156914255783],
    [213572653523575747], [256375135952916583], [38915288653002211], [50314849740003283],
    [15893419630977247], [30038610961314727], [166875651259707475], [231293062202996539],
    [248912707465730407], [286187108947259587], [75404749098967663], [], [210070254243168391],
    [189648131548700143], [13923841838584099], [246118388329259539], [262960663152204487],
    [250014336393683467], [196809343695682411], [232652623307336395], [137223319932948979],
    [53274713395546927], [233778247353683323], [241909299013085503], [64480682592509971],
    [205701341189167111], [33125113388737147], [282885330133227427], [114564584699215723],
    [212860137872370487], [264795908001555211], [291512690799425071], [783548010052411],
    [128350936442355307], [276565785693998887], [133203721583660323], [204631271822006971],
    [72343395614119303], [6725578906641823], [243372077708908003], [200575328136292195],
    [80031030559486843], [69129814473220447], [91225726800352939], [132951309279132355],
    [178795418679299011], [270027811590860563], [190921225541445823], [53489307475388023],
    [60130468701944659], [155231123168267239], [244841484335848303], [287558780840608243],
    [278698086601978831], [], [194012619181355431], [57144995404665319], [54559807700319331],
    [71983303852641799], [195774127040479759], [2360826583837915], [153429266049491287],
    [103965562427041687], [64268643677817847], [275653127585963107], [4548847613725927],
    [203901529397896831], [266298894411697051], [251197272749438611], [161962263111452575],
    [258019991029825315], [268403346200048347], [130267994567849023], [275544342070891147],
    [22481606897136619], [85411444857523891], [250972768380416023], [273804898048721827],
    [64418175640755463], [200847199050156943], [154319995473399463], [266189488059486175],
    [251694307636785031], [185745089940263575], [185805438166042255], [88649959448495083],
    [226480449734916427], [225049056065394607], [199141850893008823], [223332246025990567],
    [56615260350281791], [104359245562256743], [272352508559463067], [294983010576316171],
    [4243148008238911], [250367320334438575], [93864562754244223], [52445750987879407],
    [15308560217313631], [252751661786983507], [120918820645817959], [216953624967488935],
    [132419931200253547], [187841770562687599], [54325059388139467], [7374049426504819],
    [270932375051817487], [226496563675559767], [158736933110732503], [51792831309135067],
    [55148086215078019], [282296362227275299], [172415540680693927], [15176625931670851],
    [214963593204932863], [237527202392388799], [154443045786209923], [157771783263867775],
    [152626958757450235], [202680303130806727], [], [226646234736227587], [64787370164291587],
    [118224152994521527], [144128339792108995], [118814783271531379], [141328223735686135],
    [187044742213306387], [2102345803679935], [200199171450178483], [103827996316958491],
    [252949293275502055], [51656863996524067], [150622697737108339], [241758549947681323],
    [251469400550537359], [198280344412807339], [132457115706601051], [21337884501891211],
    [127868954753726659], [21363981011040679], [264821810409065071], [216182666459055571], [],
    [112294349013547075], [298556022149370679], [227154627855832363], [75527396958835231],
    [4283548394572819], [17111504624568547], [293741627712914539]]

private def cert2640825_2s3150 : List (List ℕ) :=
  [[102776246557604635], [286614602407281367], [299125874019036355], [299890791180830299],
    [96836523681990943], [8869109717101159], [243252805553908915], [12955790581222939],
    [197059206381807907], [113500181154569731], [270381370561482667], [246670668799881139],
    [235884652671962743], [272769619797988867], [218159593968967891], [278778733232883223],
    [228707529822430003], [142525326144435739], [321463227234418327], [27476705349218491],
    [205126578877693999], [203579295901558231], [18688026378562171], [], [186178068821484163],
    [91955316384071155], [321088253459735743], [147694732373427283], [228756598136375863],
    [9935918286135727], [238311846159308755], [235598438982414799], [46596470018471683],
    [193299734125561939], [219000260120001943], [1613748171404167], [168344250219878527],
    [265975127196642859], [285624120802749955], [92156031475986223], [66696301816965403],
    [287553778410207415], [59233338937453111], [47675933409838927], [144163692708008563],
    [203898326714766835], [38998580278113787], [154658253531654511], [104051612062444015],
    [85359402938124151], [10855768537164895], [260121642331523611], [49199208620670907],
    [253971739394578927], [28269915208771387], [104840318586656503], [155560840741411519],
    [118360994325164287], [256461261481571491], [34247638620147691], [85459498493876707],
    [73261478744670847], [64437112525029379], [138085176268588963], [327591037578620155],
    [205555517045703259], [], [275739743655881551], [177917038523396167], [23279604381083815],
    [75488240565808687], [48951612185987179], [182885016324792163], [331047807412470247],
    [209363406159991855], [125548358749161727], [314213873610656779], [44168712825975355],
    [288322570925625139], [310340204478638443], [292614576802003003], [84191535726816247],
    [101904913026606799], [158036371843111483], [8590278825782347], [73305005189912647],
    [190476485999168839], [108155265370866499], [214449457071567463], [111553777156191547],
    [123820742356199011], [167945214554153395], [164840881921639435], [], [268612603598929039],
    [216318303659307739], [193399059533954215], [41563935728816551], [78471668911884607],
    [18444342038122267], [268112753352603763], [235150395786512767], [204242909475340075],
    [133200257446361935], [91777659749705119], [105964006753805155], [224669555109303991],
    [247725706766275831], [81524046573784375], [279614397180544147], [270014927343987655],
    [133496361439711159], [98358747826775083], [284037628967091511], [33369202730459611],
    [165420731757328231], [296842865888646487], [107209116493315663], [74084089981391683],
    [104874746696708935], [295557516031732039], [165650191494164239], [75795762819049795],
    [175110235367735887], [136060800419062423], [129498926976329047], [250839672879667099],
    [299333773059004195], [121550114392770919], [18668571277358251], [173135902686401299],
    [53664318097322515], [76835857112329555], [22652547212725987], [347160206345146147],
    [295602627321427759], [226958802765522223], [125310739978845751], [264908082500770363],
    [94691443538452135], [65957806928729059]]

private def cert2640825_2data : List (List ℕ) :=
  cert2640825_2s0 ++
  cert2640825_2s450 ++
  cert2640825_2s900 ++
  cert2640825_2s1350 ++
  cert2640825_2s1800 ++
  cert2640825_2s2250 ++
  cert2640825_2s2700 ++
  cert2640825_2s3150

private lemma cert2640825_2 : Check 2640825 5252702 2 0 60810 :=
  ⟨cert2640825_2data, by decide +kernel⟩

private def cert2640825_3data : List (List ℕ) :=
  [[], [254086420330705], [], [], [427182292361443], [], [], [12666797434309], [], [], [],
    [627274064856505], [], [], [], [], [968138395954573], [], [], [], [], [], [], [],
    [239873378387395], [], [], [], [], [], [], [], [2566968418127803], [], [], [],
    [15242402337769183], [], [], [], [6131585243392753], [], [1164279595295155], [],
    [6558808020516517], [], [], [], [], [17784210677190745], [], [], [], [27198702654186829], [],
    [], [], [], [], [], [], [], [], [], [91919899440304681], [], [], [46462375630991659], [], [],
    [92707787210242621], [], [], [], [], [], [], [], [], [137336181131034085],
    [109061517811497367], [], [], [], [], [], [164063935502158765], [], [], [154566019139895247],
    [], [171730590977816707], [], [], [], [], [], [], [20196597199322569], [], [],
    [219438286140699517], []]

private lemma cert2640825_3 : Check 2640825 5252702 3 0 1546 :=
  ⟨cert2640825_3data, by decide +kernel⟩

private def cert2410209675225_1data : List (List ℕ) :=
  [[], [1133382450468187], [602144603006377], [134082425142007], [1366675196087329], [], [],
    [1269036333464359], [1104349022864803], [], [], [973593676701619], [1623314542362481],
    [557276153310391], [], [359434616475313], [1594561647532447], [556073442838093], [],
    [642303540944083], [], [], [261605108040865], [], [2282959317040561], [2663788791780097], [],
    [1754825278369645], [1391353418459443], [1358743167462859], [], [3896403705026071],
    [478328381993797], [987618413699335], [], [1447984532824729], [4438677203609329],
    [3148327658882659], [1877529622800625], [], [4216332075776539], [3431129450215567],
    [3361077140074861], [2768161944561697], [3663975360926791]]

private lemma cert2410209675225_1 : Check 2410209675225 4794508858139 1 0 700 :=
  ⟨cert2410209675225_1data, by decide +kernel⟩

private def cert38664318825_1data : List (List ℕ) :=
  [[], [108998810931067], [70508899071001], [169883769363583], [165694462799449], [], [],
    [66553599975391], [140749361932147], [], [], [283817361395587], [48905640477457],
    [314977502681911], [16320766879903], [394374881277781], [43547061383863], [379492608930733],
    [], [375966576155491], [34469086874329], [], [159933133017985], [], [306011951997721],
    [392654928024733], [], [37275966341413], [133328979373699], [217330881921931], [],
    [467315716841671], [419973929452849], [361463599701439], [19847827225927], [537292881631813],
    [493201461505021], [798972853305331], [200564700345913], [], [784496631397819],
    [171575519007007], [708853375468153], [894622602438205], [700099155612799]]

private lemma cert38664318825_1 : Check 38664318825 76962629198 1 0 700 :=
  ⟨cert38664318825_1data, by decide +kernel⟩

private def cert38664318825_2data : List (List ℕ) :=
  [[4650685710548551], [34360412378483563], [11183491518557815], [38404227384965551],
    [22400471481985963], [38979981924280951], [49876063847028703], [18458184772416811],
    [49683839994845323], [65291439085175227], [55362434929842175], [93592562456335051],
    [85580300880966595], [42995297968417243], [87636428248251751], [101484998206483651],
    [50949979194382795], [67924849642778923], [99108249882358231], [2026364220069079],
    [38828373524675863], [63934147268953903], [16272543855264055], [231643369141429939],
    [170520606172545871], [82896554762849431], [], [249631509117478447], [51158809363248463],
    [187560799579666027], [295326107337753367]]

private lemma cert38664318825_2 : Check 38664318825 76962629198 2 0 502 :=
  ⟨cert38664318825_2data, by decide +kernel⟩

private def cert4678382577825_1data : List (List ℕ) :=
  [[], [17978070587616787], [9063524688701857], [3199314092424535], [13716553545167905], [], [],
    [31963907116122487], [10291285304755915], [], [], [20562188538574171], [44184546132522961],
    [1574988943885423], [2491462990015543], [9081209633553301], [45976265665067263],
    [42465755249759221], [], [38517600602692795], [5679934391583313], [], [17559226400199049], [],
    [28065794540168569], [63784475053074109], [], [29919727536101005], [31562320355273563],
    [2380148320812931], [], [83751747170991535], [80017685208856081], [80167789134270679],
    [3477857851209823], [29560338756314173], [94908177803997661], [16771035434897995],
    [44992592635853881], [], [12958112696374099], [42898097245485319], [44886638026354561],
    [20076857882929381], [83355050762849767]]

private lemma cert4678382577825_1 : Check 4678382577825 9312478606886 1 0 700 :=
  ⟨cert4678382577825_1data, by decide +kernel⟩

private def free27225_1x139 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], []]

private def free27225_1x151v0 : List ℕ :=
  [18567640519, 52108575, 117134763, 182160951, 247187139, 312213327, 377239515, 442265703,
    507291891, 572318079, 637344267, 702370455, 767396643, 832422831, 897449019, 962475207,
    1027501395, 1092527583, 1157553771, 1222579959, 1287606147, 1352632335, 1417658523, 1482684711,
    1547710899, 1612737087, 1677763275, 1742789463, 1807815651, 1872841839, 1937868027, 2002894215,
    2067920403, 2132946591, 2197972779, 2262998967, 2328025155, 2393051343, 2458077531, 2523103719,
    2588129907, 2653156095, 2718182283, 2783208471, 2848234659, 2913260847, 2978287035, 3043313223,
    3108339411, 3173365599, 3238391787, 3303417975, 3368444163, 3433470351, 3498496539, 3563522727,
    3628548915, 3693575103, 3758601291, 3823627479, 3888653667, 3953679855, 4018706043, 4083732231,
    4148758419, 4213784607, 4278810795, 4343836983]

private def free27225_1x151v1 : List ℕ :=
  [20827902457, 63319060, 136434664, 209550268, 282665872, 355781476, 428897080, 502012684,
    575128288, 648243892, 721359496, 794475100, 867590704, 940706308, 1013821912, 1086937516,
    1160053120, 1233168724, 1306284328, 1379399932, 1452515536, 1525631140, 1598746744, 1671862348,
    1744977952, 1818093556, 1891209160, 1964324764, 2037440368, 2110555972, 2183671576, 2256787180,
    2329902784, 2403018388, 2476133992, 2549249596, 2622365200, 2695480804, 2768596408, 2841712012,
    2914827616, 2987943220, 3061058824, 3134174428, 3207290032, 3280405636, 3353521240, 3426636844,
    3499752448, 3572868052, 3645983656, 3719099260, 3792214864, 3865330468, 3938446072, 4011561676,
    4084677280, 4157792884, 4230908488, 4304024092, 4377139696, 4450255300, 4523370904]

private def free27225_1x151v2 : List ℕ :=
  [22541890879, 82248923, 179632775, 277016627, 374400479, 471784331, 569168183, 666552035,
    763935887, 861319739, 958703591, 1056087443, 1153471295, 1250855147, 1348238999, 1445622851,
    1543006703, 1640390555, 1737774407, 1835158259, 1932542111, 2029925963, 2127309815, 2224693667,
    2322077519, 2419461371, 2516845223, 2614229075, 2711612927, 2808996779, 2906380631, 3003764483,
    3101148335, 3198532187, 3295916039, 3393299891, 3490683743, 3588067595, 3685451447, 3782835299,
    3880219151, 3977603003, 4074986855, 4172370707, 4269754559, 4367138411, 4464522263, 4561906115,
    4659289967, 4756673819, 4854057671]

private def free27225_1x151v3 : List ℕ :=
  [2048876395, 8178058, 121740742, 235303426, 348866110, 462428794, 575991478, 689554162,
    803116846, 916679530, 1030242214, 1143804898, 1257367582, 1370930266, 1484492950, 1598055634,
    1711618318, 1825181002, 1938743686, 2052306370, 2165869054, 2279431738, 2392994422, 2506557106,
    2620119790, 2733682474, 2847245158, 2960807842, 3074370526, 3187933210, 3301495894, 3415058578,
    3528621262, 3642183946, 3755746630, 3869309314, 3982871998, 4096434682, 4209997366, 4323560050,
    4437122734, 4550685418, 4664248102, 4777810786, 4891373470, 5004936154]

private def free27225_1x151v5 : List ℕ :=
  [29762015209, 131946810, 269777742, 407608674, 545439606, 683270538, 821101470, 958932402,
    1096763334, 1234594266, 1372425198, 1510256130, 1648087062, 1785917994, 1923748926, 2061579858,
    2199410790, 2337241722, 2475072654, 2612903586, 2750734518, 2888565450, 3026396382, 3164227314,
    3302058246, 3439889178, 3577720110, 3715551042, 3853381974, 3991212906, 4129043838, 4266874770,
    4404705702, 4542536634, 4680367566, 4818198498, 4956029430, 5093860362]

private def free27225_1x151v6 : List ℕ :=
  [15644852437, 73349371, 227359135, 381368899, 535378663, 689388427, 843398191, 997407955,
    1151417719, 1305427483, 1459437247, 1613447011, 1767456775, 1921466539, 2075476303, 2229486067,
    2383495831, 2537505595, 2691515359, 2845525123, 2999534887, 3153544651, 3307554415, 3461564179,
    3615573943, 3769583707, 3923593471, 4077603235, 4231612999, 4385622763, 4539632527, 4693642291,
    4847652055, 5001661819]

private def free27225_1x151v9 : List ℕ :=
  [34995298501, 191895945, 410621037, 629346129, 848071221, 1066796313, 1285521405, 1504246497,
    1722971589, 1941696681, 2160421773, 2379146865, 2597871957, 2816597049, 3035322141, 3254047233,
    3472772325, 3691497417, 3910222509, 4128947601, 4347672693, 4566397785, 4785122877]

private def free27225_1x151v10 : List ℕ :=
  [31288457983, 174075044, 400889552, 627704060, 854518568, 1081333076, 1308147584, 1534962092,
    1761776600, 1988591108, 2215405616, 2442220124, 2669034632, 2895849140, 3122663648, 3349478156,
    3576292664, 3803107172, 4029921680, 4256736188, 4483550696, 4710365204]

private def free27225_1x151v11 : List ℕ :=
  [17130477841, 96619999, 331523923, 566427847, 801331771, 1036235695, 1271139619, 1506043543,
    1740947467, 1975851391, 2210755315, 2445659239, 2680563163, 2915467087, 3150371011, 3385274935,
    3620178859, 3855082783, 4089986707, 4324890631, 4559794555, 4794698479]

private def free27225_1x151v12 : List ℕ :=
  [2523328777, 14930591, 39227099, 63523607, 87820115, 112116623, 136413131, 160709639, 185006147,
    209302655, 233599163, 257895671, 282192179, 306488687, 330785195, 355081703, 379378211,
    403674719, 427971227, 452267735, 476564243, 500860751, 525157259, 549453767, 573750275,
    598046783, 622343291, 646639799, 670936307, 695232815, 719529323, 743825831, 768122339,
    792418847, 816715355, 841011863, 865308371, 889604879, 913901387, 938197895, 962494403,
    986790911, 1011087419, 1035383927, 1059680435, 1083976943, 1108273451, 1132569959, 1156866467,
    1181162975, 1205459483, 1229755991, 1254052499, 1278349007, 1302645515, 1326942023, 1351238531,
    1375535039, 1399831547, 1424128055, 1448424563, 1472721071, 1497017579, 1521314087, 1545610595,
    1569907103, 1594203611, 1618500119, 1642796627, 1667093135, 1691389643, 1715686151, 1739982659,
    1764279167, 1788575675, 1812872183, 1837168691, 1861465199, 1885761707, 1910058215, 1934354723,
    1958651231, 1982947739, 2007244247, 2031540755, 2055837263, 2080133771, 2104430279, 2128726787,
    2153023295, 2177319803, 2201616311, 2225912819, 2250209327, 2274505835, 2298802343, 2323098851,
    2347395359, 2371691867, 2395988375, 2420284883, 2444581391, 2468877899, 2493174407, 2517470915,
    2541767423, 2566063931, 2590360439, 2614656947, 2638953455, 2663249963, 2687546471, 2711842979,
    2736139487, 2760435995, 2784732503, 2809029011, 2833325519, 2857622027, 2881918535, 2906215043,
    2930511551, 2954808059, 2979104567, 3003401075, 3027697583, 3051994091, 3076290599, 3100587107,
    3124883615, 3149180123, 3173476631, 3197773139, 3222069647, 3246366155, 3270662663, 3294959171,
    3319255679, 3343552187, 3367848695, 3392145203, 3416441711, 3440738219, 3465034727, 3489331235,
    3513627743, 3537924251, 3562220759, 3586517267, 3610813775, 3635110283, 3659406791, 3683703299,
    3707999807, 3732296315, 3756592823, 3780889331, 3805185839, 3829482347, 3853778855, 3878075363,
    3902371871, 3926668379, 3950964887, 3975261395, 3999557903, 4023854411, 4048150919, 4072447427,
    4096743935, 4121040443, 4145336951, 4169633459, 4193929967, 4218226475, 4242522983, 4266819491,
    4291115999, 4315412507, 4339709015, 4364005523, 4388302031, 4412598539, 4436895047, 4461191555,
    4485488063, 4509784571, 4534081079, 4558377587, 4582674095, 4606970603, 4631267111, 4655563619,
    4679860127]

private def free27225_1x151v13 : List ℕ :=
  [33408544675, 199774965, 475125969, 750476973, 1025827977, 1301178981, 1576529985, 1851880989,
    2127231993, 2402582997, 2677934001, 2953285005, 3228636009, 3503987013, 3779338017, 4054689021,
    4330040025, 4605391029]

private def free27225_1x151v14 : List ℕ :=
  [5108494081, 31437445, 331056697, 630675949, 930295201, 1229914453, 1529533705, 1829152957,
    2128772209, 2428391461, 2728010713, 3027629965, 3327249217, 3626868469, 3926487721, 4226106973]

private def free27225_1x151v15 : List ℕ :=
  [18669189787, 115897617, 423606285, 731314953, 1039023621, 1346732289, 1654440957, 1962149625,
    2269858293, 2577566961, 2885275629, 3192984297, 3500692965, 3808401633, 4116110301, 4423818969]

private def free27225_1x151v17 : List ℕ :=
  [38813268901, 250399035, 598554783, 946710531, 1294866279, 1643022027, 1991177775, 2339333523,
    2687489271, 3035645019, 3383800767, 3731956515, 4080112263]

private def free27225_1x151v18 : List ℕ :=
  [375266239, 2437188, 34823112, 67209036, 99594960, 131980884, 164366808, 196752732, 229138656,
    261524580, 293910504, 326296428, 358682352, 391068276, 423454200, 455840124, 488226048,
    520611972, 552997896, 585383820, 617769744, 650155668, 682541592, 714927516, 747313440,
    779699364, 812085288, 844471212, 876857136, 909243060, 941628984, 974014908, 1006400832,
    1038786756, 1071172680, 1103558604, 1135944528, 1168330452, 1200716376, 1233102300, 1265488224,
    1297874148, 1330260072, 1362645996, 1395031920, 1427417844, 1459803768, 1492189692, 1524575616,
    1556961540, 1589347464, 1621733388, 1654119312, 1686505236, 1718891160, 1751277084, 1783663008,
    1816048932, 1848434856, 1880820780, 1913206704, 1945592628, 1977978552, 2010364476, 2042750400,
    2075136324, 2107522248, 2139908172, 2172294096, 2204680020, 2237065944, 2269451868, 2301837792,
    2334223716, 2366609640, 2398995564, 2431381488, 2463767412, 2496153336, 2528539260, 2560925184,
    2593311108, 2625697032, 2658082956, 2690468880, 2722854804, 2755240728, 2787626652, 2820012576,
    2852398500, 2884784424, 2917170348, 2949556272, 2981942196, 3014328120, 3046714044, 3079099968,
    3111485892, 3143871816, 3176257740, 3208643664, 3241029588, 3273415512, 3305801436, 3338187360,
    3370573284, 3402959208, 3435345132, 3467731056, 3500116980, 3532502904, 3564888828, 3597274752,
    3629660676, 3662046600, 3694432524, 3726818448, 3759204372, 3791590296, 3823976220, 3856362144,
    3888748068, 3921133992, 3953519916, 3985905840, 4018291764, 4050677688, 4083063612, 4115449536,
    4147835460, 4180221384, 4212607308]

private def free27225_1x151v20 : List ℕ :=
  [41304363319, 275008147, 663610975, 1052213803, 1440816631, 1829419459, 2218022287, 2606625115,
    2995227943, 3383830771, 3772433599]

private def free27225_1x151v22 : List ℕ :=
  [20011026703, 136120813, 557081305, 978041797, 1399002289, 1819962781, 2240923273, 2661883765,
    3082844257, 3503804749, 3924765241]

private def free27225_1x151v23 : List ℕ :=
  [4648163419, 31925284, 469064608, 906203932, 1343343256, 1780482580, 2217621904, 2654761228,
    3091900552, 3529039876]

private def free27225_1x151 : List (List ℕ) :=
  [free27225_1x151v0, free27225_1x151v1, free27225_1x151v2, free27225_1x151v3, [],
    free27225_1x151v5, free27225_1x151v6, [], [], free27225_1x151v9, free27225_1x151v10,
    free27225_1x151v11, free27225_1x151v12, free27225_1x151v13, free27225_1x151v14,
    free27225_1x151v15, [], free27225_1x151v17, free27225_1x151v18, [], free27225_1x151v20, [],
    free27225_1x151v22, free27225_1x151v23]

private def free27225_1x157v0 : List ℕ :=
  [543138619, 1787616, 84095532, 166403448, 248711364, 331019280, 413327196, 495635112, 577943028,
    660250944, 742558860, 824866776, 907174692, 989482608, 1071790524, 1154098440, 1236406356,
    1318714272, 1401022188, 1483330104, 1565638020, 1647945936, 1730253852, 1812561768, 1894869684,
    1977177600, 2059485516, 2141793432, 2224101348, 2306409264, 2388717180, 2471025096, 2553333012,
    2635640928, 2717948844, 2800256760, 2882564676, 2964872592, 3047180508, 3129488424, 3211796340,
    3294104256, 3376412172, 3458720088, 3541028004, 3623335920, 3705643836, 3787951752, 3870259668,
    3952567584, 4034875500, 4117183416, 4199491332, 4281799248, 4364107164, 4446415080, 4528722996,
    4611030912, 4693338828]

private def free27225_1x157v1 : List ℕ :=
  [4309277773, 16810601, 125041109, 233271617, 341502125, 449732633, 557963141, 666193649,
    774424157, 882654665, 990885173, 1099115681, 1207346189, 1315576697, 1423807205, 1532037713,
    1640268221, 1748498729, 1856729237, 1964959745, 2073190253, 2181420761, 2289651269, 2397881777,
    2506112285, 2614342793, 2722573301, 2830803809, 2939034317, 3047264825, 3155495333, 3263725841,
    3371956349, 3480186857, 3588417365, 3696647873, 3804878381, 3913108889, 4021339397, 4129569905,
    4237800413, 4346030921, 4454261429, 4562491937, 4670722445, 4778952953, 4887183461, 4995413969]

private def free27225_1x157v2 : List ℕ :=
  [3978157681, 16883710, 142395946, 267908182, 393420418, 518932654, 644444890, 769957126,
    895469362, 1020981598, 1146493834, 1272006070, 1397518306, 1523030542, 1648542778, 1774055014,
    1899567250, 2025079486, 2150591722, 2276103958, 2401616194, 2527128430, 2652640666, 2778152902,
    2903665138, 3029177374, 3154689610, 3280201846, 3405714082, 3531226318, 3656738554, 3782250790,
    3907763026, 4033275262, 4158787498, 4284299734, 4409811970, 4535324206, 4660836442, 4786348678,
    4911860914, 5037373150]

private def free27225_1x157v4 : List ℕ :=
  [8898176683, 41696557, 193131385, 344566213, 496001041, 647435869, 798870697, 950305525,
    1101740353, 1253175181, 1404610009, 1556044837, 1707479665, 1858914493, 2010349321, 2161784149,
    2313218977, 2464653805, 2616088633, 2767523461, 2918958289, 3070393117, 3221827945, 3373262773,
    3524697601, 3676132429, 3827567257, 3979002085, 4130436913, 4281871741, 4433306569, 4584741397,
    4736176225, 4887611053, 5039045881, 5190480709]

private def free27225_1x157v5 : List ℕ :=
  [29547055807, 145994471, 314711027, 483427583, 652144139, 820860695, 989577251, 1158293807,
    1327010363, 1495726919, 1664443475, 1833160031, 2001876587, 2170593143, 2339309699, 2508026255,
    2676742811, 2845459367, 3014175923, 3182892479, 3351609035, 3520325591, 3689042147, 3857758703,
    4026475259, 4195191815, 4363908371, 4532624927, 4701341483, 4870058039, 5038774595]

private def free27225_1x157v8 : List ℕ :=
  [24745623439, 141949339, 379792807, 617636275, 855479743, 1093323211, 1331166679, 1569010147,
    1806853615, 2044697083, 2282540551, 2520384019, 2758227487, 2996070955, 3233914423, 3471757891,
    3709601359, 3947444827, 4185288295, 4423131763, 4660975231, 4898818699]

private def free27225_1x157v9 : List ℕ :=
  [1624941277, 9451050, 255935382, 502419714, 748904046, 995388378, 1241872710, 1488357042,
    1734841374, 1981325706, 2227810038, 2474294370, 2720778702, 2967263034, 3213747366, 3460231698,
    3706716030, 3953200362, 4199684694, 4446169026, 4692653358]

private def free27225_1x157v10 : List ℕ :=
  [25208844499, 148559584, 403684780, 658809976, 913935172, 1169060368, 1424185564, 1679310760,
    1934435956, 2189561152, 2444686348, 2699811544, 2954936740, 3210061936, 3465187132, 3720312328,
    3975437524, 4230562720, 4485687916, 4740813112]

private def free27225_1x157v11 : List ℕ :=
  [3458241643, 21337483, 47672815, 74008147, 100343479, 126678811, 153014143, 179349475, 205684807,
    232020139, 258355471, 284690803, 311026135, 337361467, 363696799, 390032131, 416367463,
    442702795, 469038127, 495373459, 521708791, 548044123, 574379455, 600714787, 627050119,
    653385451, 679720783, 706056115, 732391447, 758726779, 785062111, 811397443, 837732775,
    864068107, 890403439, 916738771, 943074103, 969409435, 995744767, 1022080099, 1048415431,
    1074750763, 1101086095, 1127421427, 1153756759, 1180092091, 1206427423, 1232762755, 1259098087,
    1285433419, 1311768751, 1338104083, 1364439415, 1390774747, 1417110079, 1443445411, 1469780743,
    1496116075, 1522451407, 1548786739, 1575122071, 1601457403, 1627792735, 1654128067, 1680463399,
    1706798731, 1733134063, 1759469395, 1785804727, 1812140059, 1838475391, 1864810723, 1891146055,
    1917481387, 1943816719, 1970152051, 1996487383, 2022822715, 2049158047, 2075493379, 2101828711,
    2128164043, 2154499375, 2180834707, 2207170039, 2233505371, 2259840703, 2286176035, 2312511367,
    2338846699, 2365182031, 2391517363, 2417852695, 2444188027, 2470523359, 2496858691, 2523194023,
    2549529355, 2575864687, 2602200019, 2628535351, 2654870683, 2681206015, 2707541347, 2733876679,
    2760212011, 2786547343, 2812882675, 2839218007, 2865553339, 2891888671, 2918224003, 2944559335,
    2970894667, 2997229999, 3023565331, 3049900663, 3076235995, 3102571327, 3128906659, 3155241991,
    3181577323, 3207912655, 3234247987, 3260583319, 3286918651, 3313253983, 3339589315, 3365924647,
    3392259979, 3418595311, 3444930643, 3471265975, 3497601307, 3523936639, 3550271971, 3576607303,
    3602942635, 3629277967, 3655613299, 3681948631, 3708283963, 3734619295, 3760954627, 3787289959,
    3813625291, 3839960623, 3866295955, 3892631287, 3918966619, 3945301951, 3971637283, 3997972615,
    4024307947, 4050643279, 4076978611, 4103313943, 4129649275, 4155984607, 4182319939, 4208655271,
    4234990603, 4261325935, 4287661267, 4313996599, 4340331931, 4366667263, 4393002595, 4419337927,
    4445673259, 4472008591, 4498343923, 4524679255, 4551014587, 4577349919, 4603685251, 4630020583,
    4656355915, 4682691247]

private def free27225_1x157v13 : List ℕ :=
  [302467363, 1937611, 326189719, 650441827, 974693935, 1298946043, 1623198151, 1947450259,
    2271702367, 2595954475, 2920206583, 3244458691, 3568710799, 3892962907, 4217215015]

private def free27225_1x157v14 : List ℕ :=
  [27152879905, 175435216, 508328188, 841221160, 1174114132, 1507007104, 1839900076, 2172793048,
    2505686020, 2838578992, 3171471964, 3504364936, 3837257908, 4170150880]

private def free27225_1x157v16 : List ℕ :=
  [42987981679, 288212433, 664309725, 1040407017, 1416504309, 1792601601, 2168698893, 2544796185,
    2920893477, 3296990769, 3673088061, 4049185353]

private def free27225_1x157v17 : List ℕ :=
  [4347797365, 29340821, 64317017, 99293213, 134269409, 169245605, 204221801, 239197997, 274174193,
    309150389, 344126585, 379102781, 414078977, 449055173, 484031369, 519007565, 553983761,
    588959957, 623936153, 658912349, 693888545, 728864741, 763840937, 798817133, 833793329,
    868769525, 903745721, 938721917, 973698113, 1008674309, 1043650505, 1078626701, 1113602897,
    1148579093, 1183555289, 1218531485, 1253507681, 1288483877, 1323460073, 1358436269, 1393412465,
    1428388661, 1463364857, 1498341053, 1533317249, 1568293445, 1603269641, 1638245837, 1673222033,
    1708198229, 1743174425, 1778150621, 1813126817, 1848103013, 1883079209, 1918055405, 1953031601,
    1988007797, 2022983993, 2057960189, 2092936385, 2127912581, 2162888777, 2197864973, 2232841169,
    2267817365, 2302793561, 2337769757, 2372745953, 2407722149, 2442698345, 2477674541, 2512650737,
    2547626933, 2582603129, 2617579325, 2652555521, 2687531717, 2722507913, 2757484109, 2792460305,
    2827436501, 2862412697, 2897388893, 2932365089, 2967341285, 3002317481, 3037293677, 3072269873,
    3107246069, 3142222265, 3177198461, 3212174657, 3247150853, 3282127049, 3317103245, 3352079441,
    3387055637, 3422031833, 3457008029, 3491984225, 3526960421, 3561936617, 3596912813, 3631889009,
    3666865205, 3701841401, 3736817597, 3771793793, 3806769989, 3841746185, 3876722381, 3911698577,
    3946674773, 3981650969, 4016627165, 4051603361, 4086579557, 4121555753, 4156531949, 4191508145,
    4226484341]

private def free27225_1x157v19 : List ℕ :=
  [49660501693, 343216308, 762517920, 1181819532, 1601121144, 2020422756, 2439724368, 2859025980,
    3278327592, 3697629204]

private def free27225_1x157v21 : List ℕ :=
  [15693541189, 110725554, 564590622, 1018455690, 1472320758, 1926185826, 2380050894, 2833915962,
    3287781030, 3741646098]

private def free27225_1x157 : List (List ℕ) :=
  [free27225_1x157v0, free27225_1x157v1, free27225_1x157v2, [], free27225_1x157v4,
    free27225_1x157v5, [], [], free27225_1x157v8, free27225_1x157v9, free27225_1x157v10,
    free27225_1x157v11, [], free27225_1x157v13, free27225_1x157v14, [], free27225_1x157v16,
    free27225_1x157v17, [], free27225_1x157v19, [], free27225_1x157v21]

private def free27225_1x163v0 : List ℕ :=
  [15181604467, 62776684, 181853848, 300931012, 420008176, 539085340, 658162504, 777239668,
    896316832, 1015393996, 1134471160, 1253548324, 1372625488, 1491702652, 1610779816, 1729856980,
    1848934144, 1968011308, 2087088472, 2206165636, 2325242800, 2444319964, 2563397128, 2682474292,
    2801551456, 2920628620, 3039705784, 3158782948, 3277860112, 3396937276, 3516014440, 3635091604,
    3754168768, 3873245932, 3992323096, 4111400260, 4230477424, 4349554588, 4468631752, 4587708916,
    4706786080, 4825863244, 4944940408, 5064017572]

private def free27225_1x163v1 : List ℕ :=
  [20692891903, 92667257, 230129045, 367590833, 505052621, 642514409, 779976197, 917437985,
    1054899773, 1192361561, 1329823349, 1467285137, 1604746925, 1742208713, 1879670501, 2017132289,
    2154594077, 2292055865, 2429517653, 2566979441, 2704441229, 2841903017, 2979364805, 3116826593,
    3254288381, 3391750169, 3529211957, 3666673745, 3804135533, 3941597321, 4079059109, 4216520897,
    4353982685, 4491444473, 4628906261, 4766368049, 4903829837, 5041291625, 5178753413]

private def free27225_1x163v3 : List ℕ :=
  [10615974277, 52231611, 217270335, 382309059, 547347783, 712386507, 877425231, 1042463955,
    1207502679, 1372541403, 1537580127, 1702618851, 1867657575, 2032696299, 2197735023, 2362773747,
    2527812471, 2692851195, 2857889919, 3022928643, 3187967367, 3353006091, 3518044815, 3683083539,
    3848122263, 4013160987, 4178199711, 4343238435, 4508277159, 4673315883, 4838354607, 5003393331,
    5168432055]

private def free27225_1x163v4 : List ℕ :=
  [30291738625, 156767735, 340191083, 523614431, 707037779, 890461127, 1073884475, 1257307823,
    1440731171, 1624154519, 1807577867, 1991001215, 2174424563, 2357847911, 2541271259, 2724694607,
    2908117955, 3091541303, 3274964651, 3458387999, 3641811347, 3825234695, 4008658043, 4192081391,
    4375504739, 4558928087, 4742351435, 4925774783, 5109198131]

private def free27225_1x163v7 : List ℕ :=
  [14052728113, 83904567, 340866411, 597828255, 854790099, 1111751943, 1368713787, 1625675631,
    1882637475, 2139599319, 2396561163, 2653523007, 2910484851, 3167446695, 3424408539, 3681370383,
    3938332227, 4195294071, 4452255915, 4709217759]

private def free27225_1x163v8 : List ℕ :=
  [33763418659, 204296593, 470450749, 736604905, 1002759061, 1268913217, 1535067373, 1801221529,
    2067375685, 2333529841, 2599683997, 2865838153, 3131992309, 3398146465, 3664300621, 3930454777,
    4196608933, 4462763089, 4728917245]

private def free27225_1x163v9 : List ℕ :=
  [6940026445, 42525155, 317871623, 593218091, 868564559, 1143911027, 1419257495, 1694603963,
    1969950431, 2245296899, 2520643367, 2795989835, 3071336303, 3346682771, 3622029239, 3897375707,
    4172722175, 4448068643, 4723415111]

private def free27225_1x163v10 : List ℕ :=
  [3012412453, 19292977, 47667133, 76041289, 104415445, 132789601, 161163757, 189537913, 217912069,
    246286225, 274660381, 303034537, 331408693, 359782849, 388157005, 416531161, 444905317,
    473279473, 501653629, 530027785, 558401941, 586776097, 615150253, 643524409, 671898565,
    700272721, 728646877, 757021033, 785395189, 813769345, 842143501, 870517657, 898891813,
    927265969, 955640125, 984014281, 1012388437, 1040762593, 1069136749, 1097510905, 1125885061,
    1154259217, 1182633373, 1211007529, 1239381685, 1267755841, 1296129997, 1324504153, 1352878309,
    1381252465, 1409626621, 1438000777, 1466374933, 1494749089, 1523123245, 1551497401, 1579871557,
    1608245713, 1636619869, 1664994025, 1693368181, 1721742337, 1750116493, 1778490649, 1806864805,
    1835238961, 1863613117, 1891987273, 1920361429, 1948735585, 1977109741, 2005483897, 2033858053,
    2062232209, 2090606365, 2118980521, 2147354677, 2175728833, 2204102989, 2232477145, 2260851301,
    2289225457, 2317599613, 2345973769, 2374347925, 2402722081, 2431096237, 2459470393, 2487844549,
    2516218705, 2544592861, 2572967017, 2601341173, 2629715329, 2658089485, 2686463641, 2714837797,
    2743211953, 2771586109, 2799960265, 2828334421, 2856708577, 2885082733, 2913456889, 2941831045,
    2970205201, 2998579357, 3026953513, 3055327669, 3083701825, 3112075981, 3140450137, 3168824293,
    3197198449, 3225572605, 3253946761, 3282320917, 3310695073, 3339069229, 3367443385, 3395817541,
    3424191697, 3452565853, 3480940009, 3509314165, 3537688321, 3566062477, 3594436633, 3622810789,
    3651184945, 3679559101, 3707933257, 3736307413, 3764681569, 3793055725, 3821429881, 3849804037,
    3878178193, 3906552349, 3934926505, 3963300661, 3991674817, 4020048973, 4048423129, 4076797285,
    4105171441, 4133545597, 4161919753, 4190293909, 4218668065, 4247042221, 4275416377, 4303790533,
    4332164689, 4360538845, 4388913001, 4417287157, 4445661313, 4474035469, 4502409625, 4530783781,
    4559157937, 4587532093, 4615906249, 4644280405, 4672654561, 4701028717]

private def free27225_1x163v11 : List ℕ :=
  [49363405543, 319244614, 640552642, 961860670, 1283168698, 1604476726, 1925784754, 2247092782,
    2568400810, 2889708838, 3211016866, 3532324894, 3853632922, 4174940950, 4496248978]

private def free27225_1x163v12 : List ℕ :=
  [34735211101, 230696232, 579581196, 928466160, 1277351124, 1626236088, 1975121052, 2324006016,
    2672890980, 3021775944, 3370660908, 3719545872, 4068430836, 4417315800]

private def free27225_1x163v13 : List ℕ :=
  [37780821679, 252963525, 611040801, 969118077, 1327195353, 1685272629, 2043349905, 2401427181,
    2759504457, 3117581733, 3475659009, 3833736285, 4191813561]

private def free27225_1x163v15 : List ℕ :=
  [21841385617, 151558957, 555597793, 959636629, 1363675465, 1767714301, 2171753137, 2575791973,
    2979830809, 3383869645, 3787908481, 4191947317]

private def free27225_1x163v16 : List ℕ :=
  [4080292051, 28492809, 66059277, 103625745, 141192213, 178758681, 216325149, 253891617,
    291458085, 329024553, 366591021, 404157489, 441723957, 479290425, 516856893, 554423361,
    591989829, 629556297, 667122765, 704689233, 742255701, 779822169, 817388637, 854955105,
    892521573, 930088041, 967654509, 1005220977, 1042787445, 1080353913, 1117920381, 1155486849,
    1193053317, 1230619785, 1268186253, 1305752721, 1343319189, 1380885657, 1418452125, 1456018593,
    1493585061, 1531151529, 1568717997, 1606284465, 1643850933, 1681417401, 1718983869, 1756550337,
    1794116805, 1831683273, 1869249741, 1906816209, 1944382677, 1981949145, 2019515613, 2057082081,
    2094648549, 2132215017, 2169781485, 2207347953, 2244914421, 2282480889, 2320047357, 2357613825,
    2395180293, 2432746761, 2470313229, 2507879697, 2545446165, 2583012633, 2620579101, 2658145569,
    2695712037, 2733278505, 2770844973, 2808411441, 2845977909, 2883544377, 2921110845, 2958677313,
    2996243781, 3033810249, 3071376717, 3108943185, 3146509653, 3184076121, 3221642589, 3259209057,
    3296775525, 3334341993, 3371908461, 3409474929, 3447041397, 3484607865, 3522174333, 3559740801,
    3597307269, 3634873737, 3672440205, 3710006673, 3747573141, 3785139609, 3822706077, 3860272545,
    3897839013, 3935405481, 3972971949, 4010538417, 4048104885, 4085671353, 4123237821, 4160804289,
    4198370757]

private def free27225_1x163v18 : List ℕ :=
  [24487269307, 174983236, 624983632, 1074984028, 1524984424, 1974984820, 2424985216, 2874985612,
    3324986008, 3774986404]

private def free27225_1x163 : List (List ℕ) :=
  [free27225_1x163v0, free27225_1x163v1, [], free27225_1x163v3, free27225_1x163v4, [], [],
    free27225_1x163v7, free27225_1x163v8, free27225_1x163v9, free27225_1x163v10,
    free27225_1x163v11, free27225_1x163v12, free27225_1x163v13, [], free27225_1x163v15,
    free27225_1x163v16, [], free27225_1x163v18, []]

private def free27225_1x181v0 : List ℕ :=
  [575936617, 2929804, 176240248, 349550692, 522861136, 696171580, 869482024, 1042792468,
    1216102912, 1389413356, 1562723800, 1736034244, 1909344688, 2082655132, 2255965576, 2429276020,
    2602586464, 2775896908, 2949207352, 3122517796, 3295828240, 3469138684, 3642449128, 3815759572,
    3989070016, 4162380460, 4335690904, 4509001348, 4682311792, 4855622236, 5028932680, 5202243124]

private def free27225_1x181v2 : List ℕ :=
  [17879455939, 98870790, 304721202, 510571614, 716422026, 922272438, 1128122850, 1333973262,
    1539823674, 1745674086, 1951524498, 2157374910, 2363225322, 2569075734, 2774926146, 2980776558,
    3186626970, 3392477382, 3598327794, 3804178206, 4010028618, 4215879030, 4421729442, 4627579854,
    4833430266, 5039280678, 5245131090]

private def free27225_1x181v3 : List ℕ :=
  [10224428023, 59149726, 286693450, 514237174, 741780898, 969324622, 1196868346, 1424412070,
    1651955794, 1879499518, 2107043242, 2334586966, 2562130690, 2789674414, 3017218138, 3244761862,
    3472305586, 3699849310, 3927393034, 4154936758, 4382480482, 4610024206, 4837567930, 5065111654]

private def free27225_1x181v6 : List ℕ :=
  [534572359, 3517768, 317834740, 632151712, 946468684, 1260785656, 1575102628, 1889419600,
    2203736572, 2518053544, 2832370516, 3146687488, 3461004460, 3775321432, 4089638404, 4403955376,
    4718272348]

private def free27225_1x181v7 : List ℕ :=
  [10229271301, 68139565, 393303193, 718466821, 1043630449, 1368794077, 1693957705, 2019121333,
    2344284961, 2669448589, 2994612217, 3319775845, 3644939473, 3970103101, 4295266729, 4620430357]

private def free27225_1x181v8 : List ℕ :=
  [28829722603, 194255555, 530265839, 866276123, 1202286407, 1538296691, 1874306975, 2210317259,
    2546327543, 2882337827, 3218348111, 3554358395, 3890368679, 4226378963, 4562389247]

private def free27225_1x181v9 : List ℕ :=
  [332329219, 2331082, 36821710, 71312338, 105802966, 140293594, 174784222, 209274850, 243765478,
    278256106, 312746734, 347237362, 381727990, 416218618, 450709246, 485199874, 519690502,
    554181130, 588671758, 623162386, 657653014, 692143642, 726634270, 761124898, 795615526,
    830106154, 864596782, 899087410, 933578038, 968068666, 1002559294, 1037049922, 1071540550,
    1106031178, 1140521806, 1175012434, 1209503062, 1243993690, 1278484318, 1312974946, 1347465574,
    1381956202, 1416446830, 1450937458, 1485428086, 1519918714, 1554409342, 1588899970, 1623390598,
    1657881226, 1692371854, 1726862482, 1761353110, 1795843738, 1830334366, 1864824994, 1899315622,
    1933806250, 1968296878, 2002787506, 2037278134, 2071768762, 2106259390, 2140750018, 2175240646,
    2209731274, 2244221902, 2278712530, 2313203158, 2347693786, 2382184414, 2416675042, 2451165670,
    2485656298, 2520146926, 2554637554, 2589128182, 2623618810, 2658109438, 2692600066, 2727090694,
    2761581322, 2796071950, 2830562578, 2865053206, 2899543834, 2934034462, 2968525090, 3003015718,
    3037506346, 3071996974, 3106487602, 3140978230, 3175468858, 3209959486, 3244450114, 3278940742,
    3313431370, 3347921998, 3382412626, 3416903254, 3451393882, 3485884510, 3520375138, 3554865766,
    3589356394, 3623847022, 3658337650, 3692828278, 3727318906, 3761809534, 3796300162, 3830790790,
    3865281418, 3899772046, 3934262674, 3968753302, 4003243930, 4037734558, 4072225186, 4106715814,
    4141206442, 4175697070, 4210187698, 4244678326, 4279168954, 4313659582, 4348150210, 4382640838,
    4417131466, 4451622094, 4486112722, 4520603350, 4555093978, 4589584606, 4624075234]

private def free27225_1x181v10 : List ℕ :=
  [12570158089, 88970263, 479213827, 869457391, 1259700955, 1649944519, 2040188083, 2430431647,
    2820675211, 3210918775, 3601162339, 3991405903, 4381649467]

private def free27225_1x181v11 : List ℕ :=
  [1950612427, 14146268, 436929800, 859713332, 1282496864, 1705280396, 2128063928, 2550847460,
    2973630992, 3396414524, 3819198056, 4241981588]

private def free27225_1x181v12 : List ℕ :=
  [19877158345, 145229788, 578859976, 1012490164, 1446120352, 1879750540, 2313380728, 2747010916,
    3180641104, 3614271292, 4047901480]

private def free27225_1x181v14 : List ℕ :=
  [63894324007, 482405155, 970268623, 1458132091, 1945995559, 2433859027, 2921722495, 3409585963,
    3897449431]

private def free27225_1x181v15 : List ℕ :=
  [5366115805, 40750526, 86087810, 131425094, 176762378, 222099662, 267436946, 312774230,
    358111514, 403448798, 448786082, 494123366, 539460650, 584797934, 630135218, 675472502,
    720809786, 766147070, 811484354, 856821638, 902158922, 947496206, 992833490, 1038170774,
    1083508058, 1128845342, 1174182626, 1219519910, 1264857194, 1310194478, 1355531762, 1400869046,
    1446206330, 1491543614, 1536880898, 1582218182, 1627555466, 1672892750, 1718230034, 1763567318,
    1808904602, 1854241886, 1899579170, 1944916454, 1990253738, 2035591022, 2080928306, 2126265590,
    2171602874, 2216940158, 2262277442, 2307614726, 2352952010, 2398289294, 2443626578, 2488963862,
    2534301146, 2579638430, 2624975714, 2670312998, 2715650282, 2760987566, 2806324850, 2851662134,
    2896999418, 2942336702, 2987673986, 3033011270, 3078348554, 3123685838, 3169023122, 3214360406,
    3259697690, 3305034974, 3350372258, 3395709542, 3441046826, 3486384110, 3531721394, 3577058678,
    3622395962, 3667733246, 3713070530, 3758407814, 3803745098, 3849082382, 3894419666, 3939756950,
    3985094234, 4030431518, 4075768802, 4121106086]

private def free27225_1x181 : List (List ℕ) :=
  [free27225_1x181v0, [], free27225_1x181v2, free27225_1x181v3, [], [], free27225_1x181v6,
    free27225_1x181v7, free27225_1x181v8, free27225_1x181v9, free27225_1x181v10,
    free27225_1x181v11, free27225_1x181v12, [], free27225_1x181v14, free27225_1x181v15, []]

private def free27225_1x193v1 : List ℕ :=
  [7384660111, 43373523, 276431727, 509489931, 742548135, 975606339, 1208664543, 1441722747,
    1674780951, 1907839155, 2140897359, 2373955563, 2607013767, 2840071971, 3073130175, 3306188379,
    3539246583, 3772304787, 4005362991, 4238421195, 4471479399, 4704537603, 4937595807, 5170654011]

private def free27225_1x193v2 : List ℕ :=
  [16072047331, 98503529, 355460837, 612418145, 869375453, 1126332761, 1383290069, 1640247377,
    1897204685, 2154161993, 2411119301, 2668076609, 2925033917, 3181991225, 3438948533, 3695905841,
    3952863149, 4209820457, 4466777765, 4723735073, 4980692381]

private def free27225_1x193v5 : List ℕ :=
  [26430675763, 183034543, 535588267, 888141991, 1240695715, 1593249439, 1945803163, 2298356887,
    2650910611, 3003464335, 3356018059, 3708571783, 4061125507, 4413679231, 4766232955]

private def free27225_1x193v6 : List ℕ :=
  [1485826369, 10408348, 374911624, 739414900, 1103918176, 1468421452, 1832924728, 2197428004,
    2561931280, 2926434556, 3290937832, 3655441108, 4019944384, 4384447660, 4748950936]

private def free27225_1x193v7 : List ℕ :=
  [16696257607, 118244077, 494696905, 871149733, 1247602561, 1624055389, 2000508217, 2376961045,
    2753413873, 3129866701, 3506319529, 3882772357, 4259225185, 4635678013]

private def free27225_1x193v8 : List ℕ :=
  [2644099231, 19458660, 58026936, 96595212, 135163488, 173731764, 212300040, 250868316, 289436592,
    328004868, 366573144, 405141420, 443709696, 482277972, 520846248, 559414524, 597982800,
    636551076, 675119352, 713687628, 752255904, 790824180, 829392456, 867960732, 906529008,
    945097284, 983665560, 1022233836, 1060802112, 1099370388, 1137938664, 1176506940, 1215075216,
    1253643492, 1292211768, 1330780044, 1369348320, 1407916596, 1446484872, 1485053148, 1523621424,
    1562189700, 1600757976, 1639326252, 1677894528, 1716462804, 1755031080, 1793599356, 1832167632,
    1870735908, 1909304184, 1947872460, 1986440736, 2025009012, 2063577288, 2102145564, 2140713840,
    2179282116, 2217850392, 2256418668, 2294986944, 2333555220, 2372123496, 2410691772, 2449260048,
    2487828324, 2526396600, 2564964876, 2603533152, 2642101428, 2680669704, 2719237980, 2757806256,
    2796374532, 2834942808, 2873511084, 2912079360, 2950647636, 2989215912, 3027784188, 3066352464,
    3104920740, 3143489016, 3182057292, 3220625568, 3259193844, 3297762120, 3336330396, 3374898672,
    3413466948, 3452035224, 3490603500, 3529171776, 3567740052, 3606308328, 3644876604, 3683444880,
    3722013156, 3760581432, 3799149708, 3837717984, 3876286260, 3914854536, 3953422812, 3991991088,
    4030559364, 4069127640, 4107695916, 4146264192, 4184832468, 4223400744, 4261969020, 4300537296,
    4339105572, 4377673848, 4416242124, 4454810400, 4493378676, 4531946952]

private def free27225_1x193v9 : List ℕ :=
  [40224288589, 298547648, 734748236, 1170948824, 1607149412, 2043350000, 2479550588, 2915751176,
    3351951764, 3788152352, 4224352940]

private def free27225_1x193v10 : List ℕ :=
  [44212833943, 335866208, 807915452, 1279964696, 1752013940, 2224063184, 2696112428, 3168161672,
    3640210916, 4112260160]

private def free27225_1x193v11 : List ℕ :=
  [31009278205, 237239956, 721238752, 1205237548, 1689236344, 2173235140, 2657233936, 3141232732,
    3625231528, 4109230324]

private def free27225_1x193v13 : List ℕ :=
  [54237304339, 428169390, 971915946, 1515662502, 2059409058, 2603155614, 3146902170, 3690648726]

private def free27225_1x193v14 : List ℕ :=
  [2227425121, 17682014, 68199842, 118717670, 169235498, 219753326, 270271154, 320788982,
    371306810, 421824638, 472342466, 522860294, 573378122, 623895950, 674413778, 724931606,
    775449434, 825967262, 876485090, 927002918, 977520746, 1028038574, 1078556402, 1129074230,
    1179592058, 1230109886, 1280627714, 1331145542, 1381663370, 1432181198, 1482699026, 1533216854,
    1583734682, 1634252510, 1684770338, 1735288166, 1785805994, 1836323822, 1886841650, 1937359478,
    1987877306, 2038395134, 2088912962, 2139430790, 2189948618, 2240466446, 2290984274, 2341502102,
    2392019930, 2442537758, 2493055586, 2543573414, 2594091242, 2644609070, 2695126898, 2745644726,
    2796162554, 2846680382, 2897198210, 2947716038, 2998233866, 3048751694, 3099269522, 3149787350,
    3200305178, 3250823006, 3301340834, 3351858662, 3402376490, 3452894318, 3503412146, 3553929974,
    3604447802, 3654965630, 3705483458, 3756001286, 3806519114, 3857036942, 3907554770, 3958072598,
    4008590426]

private def free27225_1x193 : List (List ℕ) :=
  [[], free27225_1x193v1, free27225_1x193v2, [], [], free27225_1x193v5, free27225_1x193v6,
    free27225_1x193v7, free27225_1x193v8, free27225_1x193v9, free27225_1x193v10,
    free27225_1x193v11, [], free27225_1x193v13, free27225_1x193v14]

private def free27225_1x199 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], []]

private def free27225_1x211v0 : List ℕ :=
  [32553188593, 213923457, 515001141, 816078825, 1117156509, 1418234193, 1719311877, 2020389561,
    2321467245, 2622544929, 2923622613, 3224700297, 3525777981, 3826855665, 4127933349, 4429011033,
    4730088717, 5031166401]

private def free27225_1x211v3 : List ℕ :=
  [28188102433, 207691446, 617600298, 1027509150, 1437418002, 1847326854, 2257235706, 2667144558,
    3077053410, 3486962262, 3896871114, 4306779966, 4716688818]

private def free27225_1x211v4 : List ℕ :=
  [32168833315, 239602563, 663115311, 1086628059, 1510140807, 1933653555, 2357166303, 2780679051,
    3204191799, 3627704547, 4051217295, 4474730043]

private def free27225_1x211v5 : List ℕ :=
  [1283745565, 9660084, 446776728, 883893372, 1321010016, 1758126660, 2195243304, 2632359948,
    3069476592, 3506593236, 3943709880, 4380826524]

private def free27225_1x211v6 : List ℕ :=
  [5215434709, 40693401, 85378149, 130062897, 174747645, 219432393, 264117141, 308801889,
    353486637, 398171385, 442856133, 487540881, 532225629, 576910377, 621595125, 666279873,
    710964621, 755649369, 800334117, 845018865, 889703613, 934388361, 979073109, 1023757857,
    1068442605, 1113127353, 1157812101, 1202496849, 1247181597, 1291866345, 1336551093, 1381235841,
    1425920589, 1470605337, 1515290085, 1559974833, 1604659581, 1649344329, 1694029077, 1738713825,
    1783398573, 1828083321, 1872768069, 1917452817, 1962137565, 2006822313, 2051507061, 2096191809,
    2140876557, 2185561305, 2230246053, 2274930801, 2319615549, 2364300297, 2408985045, 2453669793,
    2498354541, 2543039289, 2587724037, 2632408785, 2677093533, 2721778281, 2766463029, 2811147777,
    2855832525, 2900517273, 2945202021, 2989886769, 3034571517, 3079256265, 3123941013, 3168625761,
    3213310509, 3257995257, 3302680005, 3347364753, 3392049501, 3436734249, 3481418997, 3526103745,
    3570788493, 3615473241, 3660157989, 3704842737, 3749527485, 3794212233, 3838896981, 3883581729,
    3928266477, 3972951225, 4017635973, 4062320721, 4107005469, 4151690217, 4196374965, 4241059713,
    4285744461, 4330429209, 4375113957, 4419798705]

private def free27225_1x211v7 : List ℕ :=
  [20680936711, 162660929, 667797053, 1172933177, 1678069301, 2183205425, 2688341549, 3193477673,
    3698613797, 4203749921]

private def free27225_1x211v8 : List ℕ :=
  [17603644813, 141530429, 687478241, 1233426053, 1779373865, 2325321677, 2871269489, 3417217301,
    3963165113]

private def free27225_1x211v9 : List ℕ :=
  [27844655599, 225371940, 784923648, 1344475356, 1904027064, 2463578772, 3023130480, 3582682188,
    4142233896]

private def free27225_1x211 : List (List ℕ) :=
  [free27225_1x211v0, [], [], free27225_1x211v3, free27225_1x211v4, free27225_1x211v5,
    free27225_1x211v6, free27225_1x211v7, free27225_1x211v8, free27225_1x211v9, []]

private def free27225_1x223v2 : List ℕ :=
  [46299851821, 352981791, 801127395, 1249272999, 1697418603, 2145564207, 2593709811, 3041855415,
    3490001019, 3938146623, 4386292227]

private def free27225_1x223v3 : List ℕ :=
  [8167976023, 62926440, 525778836, 988631232, 1451483628, 1914336024, 2377188420, 2840040816,
    3302893212, 3765745608, 4228598004]

private def free27225_1x223v4 : List ℕ :=
  [16622449945, 129337904, 606897092, 1084456280, 1562015468, 2039574656, 2517133844, 2994693032,
    3472252220, 3949811408, 4427370596]

private def free27225_1x223v5 : List ℕ :=
  [4273851601, 34440233, 83202629, 131965025, 180727421, 229489817, 278252213, 327014609,
    375777005, 424539401, 473301797, 522064193, 570826589, 619588985, 668351381, 717113777,
    765876173, 814638569, 863400965, 912163361, 960925757, 1009688153, 1058450549, 1107212945,
    1155975341, 1204737737, 1253500133, 1302262529, 1351024925, 1399787321, 1448549717, 1497312113,
    1546074509, 1594836905, 1643599301, 1692361697, 1741124093, 1789886489, 1838648885, 1887411281,
    1936173677, 1984936073, 2033698469, 2082460865, 2131223261, 2179985657, 2228748053, 2277510449,
    2326272845, 2375035241, 2423797637, 2472560033, 2521322429, 2570084825, 2618847221, 2667609617,
    2716372013, 2765134409, 2813896805, 2862659201, 2911421597, 2960183993, 3008946389, 3057708785,
    3106471181, 3155233577, 3203995973, 3252758369, 3301520765, 3350283161, 3399045557, 3447807953,
    3496570349, 3545332745, 3594095141, 3642857537, 3691619933, 3740382329, 3789144725, 3837907121,
    3886669517, 3935431913, 3984194309, 4032956705, 4081719101, 4130481497, 4179243893, 4228006289,
    4276768685]

private def free27225_1x223v6 : List ℕ :=
  [13949378491, 113284909, 664378057, 1215471205, 1766564353, 2317657501, 2868750649, 3419843797,
    3970936945]

private def free27225_1x223v7 : List ℕ :=
  [14272010761, 118397292, 713610816, 1308824340, 1904037864, 2499251388, 3094464912, 3689678436]

private def free27225_1x223v8 : List ℕ :=
  [35336603059, 295055444, 904975760, 1514896076, 2124816392, 2734736708, 3344657024, 3954577340]

private def free27225_1x223 : List (List ℕ) :=
  [[], [], free27225_1x223v2, free27225_1x223v3, free27225_1x223v4, free27225_1x223v5,
    free27225_1x223v6, free27225_1x223v7, free27225_1x223v8, []]

private def free27225_1x229 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], []]

private def free27225_1x241 : List (List ℕ) :=
  [[], [], [], [], [], [], []]

private def free27225_1data : List (ℕ × List (List ℕ)) :=
  [(463,free27225_1x139), (435,free27225_1x151), (423,free27225_1x157), (413,free27225_1x163),
    (388,free27225_1x181), (375,free27225_1x193), (370,free27225_1x199), (360,free27225_1x211),
    (352,free27225_1x223), (349,free27225_1x229), (342,free27225_1x241)]

private lemma free27225_1 : Outer 27225 53599 1 270 :=
  ⟨free27225_1data, by decide +kernel⟩

private def free398601225_1x139 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], []]

private def free398601225_1x151 : List (List ℕ) :=
  [[188325706325527], [169345095958345], [95807724669679], [320059151039899], [],
    [145240610009401], [47007356413669], [], [], [405176408320981], [380622418536751],
    [554028067405153], [6709610230681], [504729414645811], [4041984593041], [24436589502763], [],
    [213196533197749], [60719612389903], [], [334341116058919], [], [82010138847487],
    [896778154781419], [], [589566453314659], [153324437458069]]

private def free398601225_1x157 : List (List ℕ) :=
  [[153304772159707], [28630474700029], [109223190491737], [], [454109075051179],
    [389770416931951], [], [], [294228446733439], [321672033127765], [435839249283475],
    [46417175198827], [], [424836139889539], [591258933929281], [], [569655954371935],
    [61484905904557], [], [20333118351805], [], [918362023238773], [961370092582297], [],
    [975863658815425]]

private def free398601225_1x163 : List (List ℕ) :=
  [[263006961210163], [364467225602383], [], [149844755346901], [199499824753105], [], [],
    [34818160535425], [69365787063043], [40943839468957], [922025306197], [524648224945831],
    [617481711670189], [621319606983583], [], [364094195416033], [29523237151795], [],
    [754984812216763], [], [750976487416147], [734554525535119], []]

private def free398601225_1x181 : List (List ℕ) :=
  [[473401483249633], [], [166401509113123], [445502955541927], [], [], [321025666044151],
    [521972592886165], [499196838398299], [18328973474899], [35567672384641], [376905273316987],
    [282461702901865], [], [420775496152087], [43751600437813], [], [124004973614653], []]

private def free398601225_1x193 : List (List ℕ) :=
  [[], [456079963020655], [546594638610259], [], [], [41439037329763], [308502918138385],
    [770066591288359], [64628862163279], [528052980619837], [412657932005767], [897670315283485],
    [], [160440382292995], [88351567259089], [], [109881620035441]]

private def free398601225_1x199 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free398601225_1x211 : List (List ℕ) :=
  [[209941761991105], [], [], [267947343989233], [725191615077859], [180722389488493],
    [39887869064677], [303648594217399], [467670123800317], [77812443460399], [],
    [724254534651601], [20665883012755], []]

private def free398601225_1x223 : List (List ℕ) :=
  [[], [], [514505202513853], [117738141907975], [622435365898345], [73495483600801],
    [949571035734571], [549583595841625], [270057465777187], [], [487183572655261],
    [28028313738343]]

private def free398601225_1x229 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], []]

private def free398601225_1x241 : List (List ℕ) :=
  [[], [], [], [], [], [], [], []]

private def free398601225_1data : List (ℕ × List (List ℕ)) :=
  [(508,free398601225_1x139), (474,free398601225_1x151), (460,free398601225_1x157),
    (448,free398601225_1x163), (419,free398601225_1x181), (404,free398601225_1x193),
    (398,free398601225_1x199), (387,free398601225_1x211), (377,free398601225_1x223),
    (373,free398601225_1x229), (366,free398601225_1x241)]

private lemma free398601225_1 : Outer 398601225 785332951 1 270 :=
  ⟨free398601225_1data, by decide +kernel⟩

private def free48230748225_1x139 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], []]

private def free48230748225_1x151 : List (List ℕ) :=
  [[38205962381089231], [24017071507910353], [15969200072257639], [23441436981568339], [],
    [39091386819969025], [11949572146385101], [], [], [64662941956901437], [35273571719682631],
    [34584518286452905], [4174632090507169], [74260126647879979], [59033635936882969],
    [71340019230460291], [], [51896877432313117], [649263366093319], [], [50231931476657023], [],
    [10600569801804055], [101059231705442371], [], [48936840636600859], [119139899744226301]]

private def free48230748225_1x157 : List (List ℕ) :=
  [[32926168389149779], [32700662369426173], [18770774559725665], [], [31952641081540771],
    [32802427624188967], [], [], [16876405093773559], [21108060922156405], [41554929709726075],
    [2506317951627283], [], [39509950209750043], [86848801640536681], [], [70865740782362455],
    [7186759413960709], [], [45502473892124317], [], [60483229168022413], [43588028670075697], [],
    [115745365218697153]]

private def free48230748225_1x163 : List (List ℕ) :=
  [[12432999267115099], [991685235235063], [], [26754318973250077], [15075210569689369], [], [],
    [66661359650199241], [1264139165804779], [78219283519193413], [742222007891197],
    [5951123338227967], [26105915076775957], [21610699995298567], [], [85765867608201769],
    [2099949561949963], [], [92157404330561875], [], [110431026660793915], [54926649721685239], []]

private def free48230748225_1x181 : List (List ℕ) :=
  [[18558797671250113], [], [5125418999295835], [40988662566896287], [], [], [49020425739169135],
    [84218089280033629], [44015794267104355], [6406543101409099], [15875442422260777],
    [22750493594259187], [95110866395149873], [], [109933160944577743], [8743179647655013], [],
    [100609626108089797], []]

private def free48230748225_1x193 : List (List ℕ) :=
  [[], [58891087090624519], [3064030544146219], [], [], [77242694356836283], [74009854508747065],
    [77447479231454095], [7612739918343319], [45399132335110381], [14074266093742447],
    [82930625642534869], [], [18556285830039259], [2159226897751873], [], [58150308077016745]]

private def free48230748225_1x199 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def free48230748225_1x211 : List (List ℕ) :=
  [[47504962483619209], [], [], [38619799339292473], [2608158454857259], [44521558971153877],
    [4047074830464493], [64821875344929151], [26777041176539653], [22196383517373175], [],
    [127433869379341081], [2343253605396283], []]

private def free48230748225_1x223 : List (List ℕ) :=
  [[], [], [79803021086987365], [19756630619514751], [46125207907825777], [3531200252125033],
    [113095975139623363], [124741586020011745], [99845938824788347], [], [135581567388411973],
    [9400273608044383]]

private def free48230748225_1x229 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], []]

private def free48230748225_1x241 : List (List ℕ) :=
  [[], [], [], [], [], [], [], []]

private def free48230748225_1data : List (ℕ × List (List ℕ)) :=
  [(508,free48230748225_1x139), (474,free48230748225_1x151), (460,free48230748225_1x157),
    (448,free48230748225_1x163), (419,free48230748225_1x181), (404,free48230748225_1x193),
    (398,free48230748225_1x199), (387,free48230748225_1x211), (377,free48230748225_1x223),
    (373,free48230748225_1x229), (366,free48230748225_1x241)]

private lemma free48230748225_1 : Outer 48230748225 95025291907 1 270 :=
  ⟨free48230748225_1data, by decide +kernel⟩

private lemma fixed2640825 : Base 2640825 5252702 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert2640825_1,
    .inr ⟨60810,by decide,cert2640825_2⟩, .inr ⟨rfl,rfl,cert2640825_3⟩⟩

private lemma fixed2410209675225 : Base 2410209675225 4794508858139 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert2410209675225_1,
    .inl (by decide), .inl (by decide)⟩

private lemma fixed38664318825 : Base 38664318825 76962629198 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert38664318825_1,
    .inr ⟨502,by decide,cert38664318825_2⟩, .inl (by decide)⟩

private lemma fixed4678382577825 : Base 4678382577825 9312478606886 :=
  ⟨by decide,by decide,by decide,by decide,by decide,cert4678382577825_1,
    .inl (by decide), .inl (by decide)⟩

private lemma family27225 : Family 27225 53599 :=
  ⟨by decide,by decide,by decide,by decide,by decide,free27225_1,
    .inl ⟨rfl,rfl,block27225_2_1,block27225_3_1,block27225_4_1,block27225_2_2,block27225_3_2⟩⟩

private lemma family398601225 : Family 398601225 785332951 :=
  ⟨by decide,by decide,by decide,by decide,by decide,free398601225_1,
    .inr (.inl ⟨rfl,rfl,block398601225_2_1⟩)⟩

private lemma family48230748225 : Family 48230748225 95025291907 :=
  ⟨by decide,by decide,by decide,by decide,by decide,free48230748225_1,
    .inr (.inr rfl)⟩

private lemma fixed_cases {x c e : ℕ} (hx : x.Prime) (xl : 97 ≤ x)
    (xo : x = 97) (hc : 2 ≤ c) (he : 1 ≤ e)
    (hn : core x 2 c e * 160 * 160 * 160 < 10^21)
    (h₃ : ¬3 ∣ sigma 1 (core x 2 c e)) (h₅ : ¬5 ∣ sigma 1 (core x 2 c e)) :
    Base (core x 2 c e) (sigma 1 (core x 2 c e)) := by
  have ll {d f : ℕ} (cd : d ≤ c) (fe : f ≤ e) : core 97 2 d f * 160 * 160 * 160 < 10^21 := by
    have cmp : core 97 2 d f ≤ core x 2 c e := by
      apply le_trans _ (Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd le_rfl cd fe))
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cmp))) hn
  have eu : e ≤ 5 := by
    by_contra! ge
    exact (by decide : ¬core 97 2 2 6 * 160 * 160 * 160 < 10^21) (ll hc ge)
  have cu : c ≤ 9 := by
    by_contra! ge
    exact (by decide : ¬core 97 2 10 1 * 160 * 160 * 160 < 10^21) (ll ge he)
  rw [sigma_prefix hx xl,sig5_2,sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow hx] at h₃ h₅ ⊢
  have table : ∀ x ∈ [97], ∀ c ∈ [2,3,4,5,6,7,8,9], ∀ e ∈ [1,2,3,4,5],
      let B := 13*31*(∑ i ∈ range (c+1), 11^i)*(∑ i ∈ range (e+1), x^i)
      core x 2 c e * 160 * 160 * 160 < 10^21 → ¬3 ∣ B → ¬5 ∣ B →
      (x=97 ∧ c=2 ∧ e=1) ∨
      (x=97 ∧ c=2 ∧ e=4) ∨
      (x=97 ∧ c=6 ∧ e=1) ∨
      (x=97 ∧ c=8 ∧ e=1) := by decide +kernel
  have ok := table x (by simpa using xo) c (by simp;omega) e (by simp;omega) hn h₃ h₅
  rcases ok with ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩
  · exact fixed2640825
  · exact fixed2410209675225
  · exact fixed38664318825
  · exact fixed4678382577825

private def Cases (x b : ℕ) := x = 97 ∨ 139 ≤ x ∧ b = 2

private lemma bounds {x b c e p q r i j k : ℕ}
    (hb : 2 ≤ b) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (xp : x+2 ≤ p) (pq : p < q) (qr : q < r)
    (case' : Cases x b) (hd : ∀ u ∈ (core x b c e*p^i*q^j*r^k).properDivisors, u.Deficient)
    (hc : 2 ≤ c) : b = 2 ∧ 141 ≤ p ∧ (x = 97 → 160 ≤ p) := by
  rcases case' with rfl|⟨xl,rfl⟩
  · have cmp {a : ℕ} (ab : a ≤ b) := prefix_bound hx (by decide) hp (by omega) (q := q^j) (r := r^k)
        (lt_of_lt_of_le (by omega) (Nat.le_self_pow hj.ne' _))
        (lt_of_lt_of_le (by omega) (Nat.le_self_pow hk.ne' _)) hi hd ab hc he
    have bb : b = 2 := by
      by_contra! ge
      have h₀ := cmp (by omega : 3 ≤ b)
      rw [sig5_3,sig11_2,pow_one,sigma_prime hx,core,pow_one] at h₀
      omega
    have h₀ := cmp hb
    rw [sig5_2,sig11_2,pow_one,sigma_prime hx,core,pow_one] at h₀
    omega
  exact ⟨rfl,by omega,by omega⟩

private lemma gaps {x b c e p q r i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 97 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (case' : Cases x b)
    (bound : 2 ≤ c → b = 2 ∧ 141 ≤ p ∧ (x = 97 → 160 ≤ p))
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
  obtain ⟨rfl,pl,strong⟩ := bound hc'
  rcases case' with eq|⟨xm,_⟩
  · have smalln := lower_size xl hi hj hk pq qr hn le_rfl le_rfl le_rfl (strong eq)
    have check := fixed_cases hx xl eq hc' he smalln bad₃ bad₅
    exact fixed check hi hj hk hp hq hr op oq or' (by omega) pq qr hn hg h
  have smalln := lower_size xl hi hj hk pq qr hn le_rfl le_rfl le_rfl (by omega : 139 ≤ p)
  have cu : c ≤ 9 := by
    by_contra! ge
    have lower : core 139 2 10 1 ≤ core x 2 c e := by
      apply le_trans _ (Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd le_rfl ge he))
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xm 1)
    exact (by decide : ¬core 139 2 10 1 * 139 * 139 * 139 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lower))) smalln)
  rw [sigma_prefix hx xl,sig5_2,sigma_one_apply_prime_pow (by decide : Nat.Prime 11)] at h bad₃ bad₅
  have z : Family (9*5^2*11^c) (13*31*(∑ i ∈ range (c+1),11^i)) := by
    have table : ∀ v ∈ [2,3,4,5,6,7,8,9],
        let B := 13*31*(∑ i ∈ range (v+1),11^i)
        ¬3 ∣ B → ¬5 ∣ B → v=2 ∨ v=6 ∨ v=8 := by decide +kernel
    rcases table c (by simp;omega) (fun d => bad₃ (dvd_mul_of_dvd_left d _))
        (fun d => bad₅ (dvd_mul_of_dvd_left d _)) with rfl|rfl|rfl
    · exact family27225
    · exact family398601225
    · exact family48230748225
  exact free z he hi hj hk hx hp hq hr ox op oq or' xm xp pq qr hn hg h

private lemma exclude {x b c e p q r i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 97 ≤ x) (xp : x+2 ≤ p) (pq : p < q) (qr : q < r)
    (case' : Cases x b)
    (hn : core x b c e * p^i * q^j * r^k < 10^21)
    (hw : (core x b c e * p^i * q^j * r^k).Weird)
    (hd : ∀ u ∈ (core x b c e * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have bound := bounds hb he hi hj hk hx hp xp pq qr case' hd
  have lo (cl : 2 ≤ c) : b = 2 ∧ 141 ≤ p := ⟨(bound cl).1,(bound cl).2.1⟩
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
    · exact cover_large hb hc he hi hj hk hx hp hq hr xl (by omega) pq qr lo hn hd hl hs eq hu
    have hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22 := by
      by_contra! bad
      exact gaps hb hc he hi hj hk hx hp hq hr ox op oq or' xl (by omega) pq qr case' bound hn (by omega) eq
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

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1.H4 := by
  constructor
  · intro xs ys h _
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
    have hb' : 2 = b := hb.2.2.2 rfl
    have hc' : 2 ≤ c := hc.2.2.1
    intro n hn hw hdef
    have hn' : n = core x b c e * p ^ i * q ^ j * r ^ k := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    rw [hn'] at hn hw hdef
    exact exclude (by omega) (by omega) he hi hj hk hx hp hq hr ox op oq or' (by omega) xp
      (by omega) (by omega) (.inr ⟨xl,hb'.symm⟩) hn hw hdef
  · intro xs ys h _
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
    obtain rfl : 97 = d := hd.2.1
    obtain rfl : 2 = u := ha.2.2.2 rfl
    intro n hn hw hdef
    have hn' : n = core 97 b c e * p ^ i * q ^ j * r ^ k := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    have hc' : 2 ≤ c := hc.2.2.1
    rw [hn'] at hn hw hdef
    exact exclude hb.2.2.1 (by omega) hd.2.2.1 hi hj hk (by decide) hp hq hr (by decide) op oq or'
      (by decide) (by omega) (by omega) (by omega) (.inl rfl) hn hw hdef
