import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1

-- Credit: @para1lel

/-!
The free exponents before 67 can be handled using a common interval of
subset sums, starting from the divisors of 2475. When extending this
interval to powers of 5 or 11 we reserve a set of representatives prime
to that radix. For new primes the quotient may be decreased by one to
avoid a gap in the seed interval. If the last prime is too large for
this argument, deficiency before adjoining that prime bounds the excess.

For the three gaps in the seed interval, congruences and deficiency of
proper divisors force the exponents of 5 and 11 both to be two. Large
first primes then use the supplied hypothesis. The remaining prime
products are checked by finite congruence and discriminant certificates.
-/

namespace Bridge67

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

private def core (b c e : ℕ) := 9 * 5^b * 11^c * 67^e

private lemma prefix_dvd {a b c d e f : ℕ} (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    core a c e ∣ core b d f :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ ab))
    (Nat.pow_dvd_pow _ cd)) (Nat.pow_dvd_pow _ ef)

private lemma prefix_good {b c e : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) : Good (core b c e) := by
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
  apply good.mul hd (by decide) _ (by omega) e
  apply (by decide : Nat.Prime 67).coprime_iff_not_dvd.mp
  exact ((show Nat.Coprime 67 9 by decide).mul_right
    ((show Nat.Coprime 67 5 by decide).pow_right b) |>.mul_right
      ((show Nat.Coprime 67 11 by decide).pow_right c))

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

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 67 < p) (b c e : ℕ) :
    p.Coprime (core b c e) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h | h) | h) | h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_prefix (b c e : ℕ) : sigma 1 (core b c e) =
    13 * sigma 1 (5^b) * sigma 1 (11^c) * sigma 1 (67^e) := by
  have hs : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  have hb := sigma_mul ((by decide : Nat.Coprime 9 5).pow_right b) hs rfl
  have hc := sigma_mul (((by decide : Nat.Coprime 9 11).mul_left
    ((by decide : Nat.Coprime 5 11).pow_left b)).pow_right c) hb rfl
  exact sigma_mul ((((by decide : Nat.Coprime 9 67).mul_left
    ((by decide : Nat.Coprime 5 67).pow_left b)).mul_left
      ((by decide : Nat.Coprime 11 67).pow_left c)).pow_right e) hc rfl

private lemma sig5_2 : sigma 1 (5^2) = 31 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig5_3 : sigma 1 (5^3) = 156 :=
  (sigma_one_apply_prime_pow (i := 3) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig11_1 : sigma 1 (11^1) = 12 :=
  (sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_2 : sigma 1 (11^2) = 133 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_3 : sigma 1 (11^3) = 1464 :=
  (sigma_one_apply_prime_pow (i := 3) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_4 : sigma 1 (11^4) = 16105 :=
  (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_5 : sigma 1 (11^5) = 177156 :=
  (sigma_one_apply_prime_pow (i := 5) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_6 : sigma 1 (11^6) = 1948717 :=
  (sigma_one_apply_prime_pow (i := 6) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig67_1 : sigma 1 (67^1) = 68 :=
  (sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 67)).trans (by decide)

private lemma sig67_2 : sigma 1 (67^2) = 4557 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 67)).trans (by decide)

private lemma sig67_3 : sigma 1 (67^3) = 305320 :=
  (sigma_one_apply_prime_pow (i := 3) (by decide : Nat.Prime 67)).trans (by decide)

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma prefix_bound {a b c d e f p q r : ℕ}
    (hp : p.Prime) (pl : 67 < p) (hq : 1 < q) (hr : 0 < r)
    {i : ℕ} (hi : 0 < i)
    (hd : ∀ u ∈ (core b d f * p^i * q * r).properDivisors, u.Deficient)
    (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    13 * sigma 1 (5^a) * sigma 1 (11^c) * sigma 1 (67^e) * (p+1) < 2 * core a c e * p := by
  have hdiv := Nat.mul_dvd_mul (prefix_dvd ab cd ef) (dvd_pow_self p hi.ne')
  have ha : 0 < core b d f * p^i := by have := hp.pos; unfold core; positivity
  have hl : core a c e * p < core b d f * p^i * q * r := lt_of_le_of_lt (Nat.le_of_dvd ha hdiv)
    (lt_of_lt_of_le (lt_mul_of_one_lt_right ha hq) (Nat.le_mul_of_pos_right _ hr))
  have hs := deficient_bound hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _) hl
  rw [sigma_mul (prefix_coprime hp pl a c e).symm (sigma_prefix a c e) (sigma_prime hp),
    ← mul_assoc] at hs
  exact hs

private lemma lower_size {a b c d e f p q r i j k : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (pq : p < q) (qr : q < r)
    (hn : core b d f * p^i * q^j * r^k < 10^21) (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f)
    {x : ℕ} (hx : x ≤ p) : core a c e * x * x * x < 10^21 := by
  have hl := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd ab cd ef)
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl
    (hx.trans (Nat.le_self_pow hi.ne' _))) ((hx.trans pq.le).trans (Nat.le_self_pow hj.ne' _)))
      (((hx.trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' _))) hn

private lemma restrictions {b c e p q r i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (pl : 67 < p) (pq : p < q) (qr : q < r)
    (hn : core b c e * p^i * q^j * r^k < 10^21)
    (hd : ∀ u ∈ (core b c e * p^i * q^j * r^k).properDivisors, u.Deficient) :
    118 ≤ p ∧ (2 ≤ c → b = 2 ∧ 1067 ≤ p ∧ c ≤ 5 ∧ e ≤ 3) := by
  have ql : 1 < q^j := lt_of_lt_of_le (by omega) (Nat.le_self_pow hj.ne' q)
  have rl : 0 < r^k := lt_of_lt_of_le (by omega) (Nat.le_self_pow hk.ne' r)
  have cmp : ∀ {a d f : ℕ}, a ≤ b → d ≤ c → f ≤ e →
      13 * sigma 1 (5^a) * sigma 1 (11^d) * sigma 1 (67^f) * (p+1) < 2 * core a d f * p :=
    fun ha hd' hf => prefix_bound hp pl ql rl hi hd ha hd' hf
  constructor
  · have h := cmp hb hc he
    rw [sig5_2,sig11_1,sig67_1,core] at h
    norm_num at h
    omega
  intro h₂
  have h := cmp hb h₂ he
  rw [sig5_2,sig11_2,sig67_1,core] at h
  norm_num at h
  refine ⟨?_,by omega,?_,?_⟩
  · by_contra! h₃
    have h' := cmp (by omega : 3 ≤ b) h₂ he
    rw [sig5_3,sig11_2,sig67_1,core] at h'
    norm_num at h'
    omega
  · by_contra! h₆
    have h' := cmp hb (by omega : 6 ≤ c) he
    simp only [sig5_2,sig11_6,sig67_1,core] at h'
    norm_num at h'
    exact (by decide : ¬core 2 6 1 * 5382 * 5382 * 5382 < 10^21)
      (lower_size hi hj hk pq qr hn hb h₆ he (by omega))
  · by_contra! h₄
    have h' := cmp hb h₂ (by omega : 2 ≤ e)
    rw [sig5_2,sig11_2,sig67_2,core] at h'
    norm_num at h'
    exact (by decide : ¬core 2 2 4 * 1393 * 1393 * 1393 < 10^21)
      (lower_size hi hj hk pq qr hn hb h₂ h₄ (by omega))

private lemma radix_one {m p q r A B C t : ℕ}
    (hm : 165825 ∣ m) (mp : 0 < m) (hsize : m*p*p*p < 10^21)
    (ht : 0 < t) (h : sigma 1 m * A * B * C = 2 * (m*q*r) + t)
    (ha : 50000 < p → 50000^3 * (A*B*C) ≤ 50001^3 * (q*r)) : 9*(2*p+23) ≤ 8*m := by
  have hl := Nat.le_of_dvd mp hm
  by_cases hh : 331650 ≤ m
  · have ph : p < 144500 := by
      by_contra! ph
      exact (by decide : ¬331650*144500*144500*144500 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hh ph) ph) ph) hsize)
    omega
  obtain ⟨w,he⟩ := hm
  have hm' : m = core 2 1 1 := by change m = 165825; omega
  have sm : sigma 1 m = 328848 := by
    rw [hm', sigma_prefix, sig5_2, sig11_1, sig67_1]
  rw [sm, show m = 165825 from hm'] at h
  by_contra! bad
  have hu := ha (by omega)
  linarith only [h, hu, Nat.zero_le (q*r), ht]

private lemma last {m r k t : ℕ} (hgood : Good m) (hm : 2475 ∣ m)
    (hbig : 2000000000 ≤ m) (hr : r.Prime) (hrm : r.Coprime m) (hk : 0 < k)
    (hn : m*r^k < 10^21) (hd : ∀ u ∈ (m*r^k).properDivisors, u.Deficient)
    (hm3 : m < 10^11 → 3 ∣ sigma 1 m)
    (he : sigma 1 (m*r^k) = 2*(m*r^k)+t) (ht : 23 ≤ t)
    (hbound : 9*t ≤ 8*(m*r^k)) : Represents (m*r^k) t := by
  by_cases hl : 9*(2*r+23) ≤ 8*m
  · obtain ⟨hi,h,hh⟩ := hgood.mul hm hr.pos (hr.coprime_iff_not_dvd.mp hrm) hl k
    exact h t ht (by omega)
  have rl : 800000000 ≤ r := by omega
  have mm : m < 10^11 := by
    by_contra! ml
    exact (by decide : ¬10^11*40000000000 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul ml ((by omega : 40000000000 ≤ r).trans (Nat.le_self_pow hk.ne' r))) hn)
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

/- In the two small even excess cases, isolating two odd primes q < r
leaves a·q·r+c = b·(q+1)/2·(r+1)/2. The row starts with the least
solution z to a·z+c ≡ 0 modulo b. Subsequent entries are square-root
bounds for each possible product in this progression, in increasing order.
An empty row certifies the divisibility obstruction. -/
private abbrev nonSquare (a b c z w : ℕ) : Prop :=
  let s := 4 * ((a*z+c)/b) - z - 1
  s*s < 4*z ∨ (w*w+4*z < s*s ∧ s*s < (w+1)*(w+1)+4*z)

private def checkProgression (a b c d : ℕ) : ℕ → List ℕ → Bool
  | z, [] => decide (10^21 ≤ a*z)
  | z, w :: ws => decide (nonSquare a b c z w) && checkProgression a b c d (z+d) ws

private def row (a b c : ℕ) : List ℕ → Bool
  | [] => decide (¬b.gcd a ∣ c)
  | z :: ws =>
    let d := b / b.gcd a
    decide (z < d ∧ (a*z+c) % b = 0) && checkProgression a b c d z ws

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
    (hd : b ∣ a*t+c) : ∃ w, nonSquare a b c t w := by
  cases ws with
  | nil =>
    simp only [row, decide_eq_true_eq] at h
    exact False.elim (h ((Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right b a) t)).mpr ((Nat.gcd_dvd_left b a).trans hd)))
  | cons z ws =>
    simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
    have h₁ : a*z+c ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero h.1.2)
    have h₂ := Nat.modEq_zero_iff_dvd.mpr hd
    have h₃ : a*z ≡ a*t [MOD b] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl c) (h₁.trans h₂.symm)
    have he : z = t % (b/b.gcd a) :=
      (Nat.mod_eq_of_lt h.1.1).symm.trans (Nat.ModEq.cancel_left_div_gcd hb h₃)
    exact progression_sound h.2 ht (t/(b/b.gcd a)) (by rw [he, Nat.mod_add_div])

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

private def coeff (p : ℕ) (square : Bool) :=
  if square then 1824075 * (p^2) else 1824075 * p

private def modulus (p : ℕ) (square : Bool) :=
  if square then 7289464 * (1+p+p*p) else 7289464 * (p+1)

private def rows (square : Bool) (c : ℕ) : List ℕ → List (List ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, ws :: data => row (coeff p square) (modulus p square) c ws && rows square c ps data

private lemma rows_sound {square : Bool} {p c : ℕ} {ps : List ℕ} {data : List (List ℕ)}
    (h : rows square c ps data = true) (hp : p ∈ ps) :
    ∃ ws, row (coeff p square) (modulus p square) c ws = true := by
  induction ps generalizing data with
  | nil => simp at hp
  | cons u us ih =>
    cases data with
    | nil => simp [rows] at h
    | cons w ws =>
      simp only [rows, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨w, h.1⟩
      · exact ih h.2 hp

private def sieve (n : ℕ) : List ℕ :=
  ((List.range n).map fun i => 1067 + 2*i).filter fun p =>
    decide (p.gcd 961380175077106319535 = 1)

private lemma sieve_mem {p n : ℕ} (hp : p.Prime) (ho : Odd p)
    (lo : 1067 ≤ p) (hi : p < 1067 + 2*n) : p ∈ sieve n := by
  apply List.mem_filter.mpr
  rw [Nat.odd_iff] at ho
  refine ⟨List.mem_map.mpr ⟨(p - 1067) / 2, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
  apply decide_eq_true
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59
  simp only [hp.dvd_mul]
  intro h
  rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private def single1Row1 : List ℕ :=
  [2493617955, 0, 0, 182963, 337763, 484361, 628523, 771615, 914139, 1056327, 1198296, 1340118, 1481833,
    1623471, 1765050, 1906582, 2048078, 2189544, 2330987, 2472409, 2613815, 2755206, 2896586, 3037955,
    3179315, 3320668, 3462013, 3603352, 3744686, 3886016, 4027340, 4168661, 4309979, 4451293, 4592605,
    4733914, 4875221, 5016525, 5157827, 5299128, 5440427, 5581724, 5723020, 5864315, 6005608, 6146900,
    6288191, 6429481, 6570770, 6712058, 6853346, 6994632, 7135918, 7277203, 7418488, 7559772, 7701055,
    7842338, 7983620, 8124902, 8266183, 8407464, 8548744, 8690024, 8831304]

private def single1Row3 : List ℕ :=
  [2782018553, 0, 132012, 329232, 515572, 699779, 883189, 1066212, 1249019, 1431693, 1614279, 1796803,
    1979283, 2161730, 2344152, 2526554, 2708940, 2891313, 3073675, 3256029, 3438375, 3620715, 3803050,
    3985380, 4167706, 4350028, 4532348, 4714664, 4896979, 5079291, 5261601, 5443909, 5626216, 5808521,
    5990825, 6173128, 6355430, 6537731, 6720031, 6902330, 7084628, 7266926, 7449222, 7631519, 7813814,
    7996110, 8178404, 8360698, 8542992, 8725286, 8907579, 9089871, 9272163, 9454455, 9636747, 9819038,
    10001330, 10183620, 10365911, 10548201, 10730492, 10912781, 11095071, 11277361]

private def single1Row7 : List ℕ :=
  [7065798465, 248814, 597723, 944750, 1291412, 1637941, 1984407, 2330838, 2677248, 3023643, 3370029,
    3716407, 4062781, 4409150, 4755516, 5101880, 5448242, 5794602, 6140961, 6487319, 6833675, 7180031,
    7526386, 7872741, 8219094, 8565448, 8911801, 9258154, 9604506, 9950858, 10297210, 10643561, 10989912,
    11336264, 11682614, 12028965, 12375316, 12721666, 13068016, 13414367, 13760717, 14107067, 14453417,
    14799766, 15146116, 15492466, 15838815, 16185165, 16531514, 16877864, 17224213, 17570562, 17916911,
    18263261, 18609610, 18955959, 19302308, 19648657, 19995006, 20341355, 20687704]

private def single1Row8 : List ℕ :=
  [6774869663, 274759, 664014, 1051874, 1439467, 1826963, 2214412, 2601836, 2989245, 3376643, 3764035,
    4151421, 4538803, 4926183, 5313560, 5700935, 6088309, 6475682, 6863054, 7250425, 7637795, 8025165,
    8412534, 8799903, 9187271, 9574639, 9962007, 10349374, 10736741, 11124108, 11511475, 11898841, 12286208,
    12673574, 13060940, 13448306, 13835672, 14223037, 14610403, 14997769, 15385134, 15772500, 16159865,
    16547230, 16934596, 17321961, 17709326, 18096691, 18484056, 18871421, 19258786, 19646151, 20033516,
    20420881, 20808245, 21195610, 21582975, 21970340, 22357704, 22745069]

private def single1Row11 : List ℕ :=
  [5851173997, 382635, 975719, 1568319, 2160833, 2753317, 3345787, 3938249, 4530707, 5123161, 5715613,
    6308064, 6900513, 7492962, 8085410, 8677857, 9270304, 9862751, 10455197, 11047643, 11640089, 12232535,
    12824980, 13417426, 14009871, 14602316, 15194761, 15787206, 16379651, 16972096, 17564541, 18156986,
    18749430, 19341875, 19934320, 20526764, 21119209, 21711653, 22304098, 22896542, 23488987, 24081431,
    24673875, 25266320, 25858764, 26451208, 27043653, 27636097, 28228541, 28820986, 29413430, 30005874,
    30598319, 31190763, 31783207, 32375651, 32968096]

private def single1Row13 : List ℕ :=
  [2603780623, 192709, 909361, 1624991, 2340537, 3056057, 3771567, 4487071, 5202572, 5918071, 6633568,
    7349064, 8064559, 8780054, 9495549, 10211043, 10926537, 11642030, 12357524, 13073017, 13788510, 14504003,
    15219496, 15934989, 16650482, 17365974, 18081467, 18796960, 19512452, 20227945, 20943437, 21658930,
    22374422, 23089914, 23805407, 24520899, 25236391, 25951884, 26667376, 27382868, 28098361, 28813853,
    29529345, 30244837, 30960330, 31675822, 32391314, 33106806, 33822298, 34537790, 35253283, 35968775,
    36684267, 37399759, 38115251, 38830743]

private def single1Row17 : List ℕ :=
  [4601907469, 464071, 1384903, 2305527, 3226121, 4146706, 5067286, 5987863, 6908439, 7829015, 8749589,
    9670163, 10590737, 11511310, 12431883, 13352456, 14273029, 15193602, 16114174, 17034747, 17955320,
    18875892, 19796464, 20717037, 21637609, 22558182, 23478754, 24399326, 25319898, 26240471, 27161043,
    28081615, 29002187, 29922760, 30843332, 31763904, 32684476, 33605048, 34525620, 35446193, 36366765,
    37287337, 38207909, 39128481, 40049053, 40969625, 41890197, 42810769, 43731342, 44651914, 45572486,
    46493058, 47413630]

private def single1Row18 : List ℕ :=
  [2683824657, 285868, 1288896, 2291553, 3294177, 4296792, 5299403, 6302012, 7304619, 8307226, 9309832,
    10312438, 11315043, 12317648, 13320253, 14322858, 15325462, 16328067, 17330672, 18333276, 19335881,
    20338485, 21341089, 22343694, 23346298, 24348902, 25351507, 26354111, 27356715, 28359319, 29361923,
    30364528, 31367132, 32369736, 33372340, 34374944, 35377548, 36380152, 37382756, 38385361, 39387965,
    40390569, 41393173, 42395777, 43398381, 44400985, 45403589, 46406193, 47408797, 48411401, 49414005,
    50416610]

private def single1Row23 : List ℕ :=
  [6944829945, 882220, 2048965, 3215654, 4382332, 5549006, 6715677, 7882348, 9049018, 10215687, 11382357,
    12549026, 13715694, 14882363, 16049032, 17215700, 18382369, 19549037, 20715705, 21882374, 23049042,
    24215710, 25382378, 26549047, 27715715, 28882383, 30049051, 31215719, 32382387, 33549056, 34715724,
    35882392, 37049060, 38215728, 39382396, 40549064, 41715732, 42882400, 44049068, 45215737, 46382405,
    47549073, 48715741, 49882409, 51049077, 52215745, 53382413, 54549081, 55715749, 56882417]

private def single1Row30 : List ℕ :=
  [5148939959, 827292, 2363163, 3898988, 5434805, 6970620, 8506434, 10042248, 11578060, 13113873, 14649686,
    16185498, 17721311, 19257123, 20792935, 22328748, 23864560, 25400372, 26936184, 28471996, 30007808,
    31543621, 33079433, 34615245, 36151057, 37686869, 39222681, 40758493, 42294305, 43830117, 45365929,
    46901741, 48437553, 49973365, 51509178, 53044990, 54580802, 56116614, 57652426, 59188238, 60724050,
    62259862, 63795674, 65331486, 66867298, 68403110]

private def single1Row33 : List ℕ :=
  [7026476267, 1184106, 2801984, 4419837, 6037685, 7655532, 9273377, 10891222, 12509067, 14126912,
    15744756, 17362601, 18980445, 20598289, 22216134, 23833978, 25451822, 27069666, 28687510, 30305354,
    31923199, 33541043, 35158887, 36776731, 38394575, 40012419, 41630263, 43248107, 44865951, 46483795,
    48101639, 49719483, 51337327, 52955171, 54573015, 56190859, 57808704, 59426548, 61044392, 62662236,
    64280080, 65897924, 67515768, 69133612, 70751456]

private def single1Row36 : List ℕ :=
  [2560928549, 451431, 2192431, 3933335, 5674232, 7415126, 9156020, 10896913, 12637806, 14378698, 16119591,
    17860483, 19601375, 21342268, 23083160, 24824052, 26564944, 28305836, 30046729, 31787621, 33528513,
    35269405, 37010297, 38751189, 40492081, 42232973, 43973865, 45714757, 47455649, 49196541, 50937433,
    52678325, 54419217, 56160109, 57901001, 59641894, 61382786, 63123678, 64864570, 66605462, 68346354,
    70087246, 71828138, 73569030]

private def single1Row37 : List ℕ :=
  [4938898291, 898189, 2680140, 4462057, 6243969, 8025879, 9807788, 11589697, 13371606, 15153514, 16935423,
    18717331, 20499239, 22281148, 24063056, 25844964, 27626872, 29408780, 31190688, 32972596, 34754505,
    36536413, 38318321, 40100229, 41882137, 43664045, 45445953, 47227861, 49009769, 50791677, 52573585,
    54355493, 56137401, 57919309, 59701217, 61483125, 63265033, 65046941, 66828849, 68610757, 70392665,
    72174573, 73956481, 75738390]

private def single1Row41 : List ℕ :=
  [5327445609, 1128132, 3279210, 5430267, 7581321, 9732374, 11883427, 14034480, 16185532, 18336584,
    20487637, 22638689, 24789741, 26940793, 29091845, 31242897, 33393950, 35545002, 37696054, 39847106,
    41998158, 44149210, 46300262, 48451314, 50602366, 52753418, 54904470, 57055522, 59206574, 61357626,
    63508678, 65659730, 67810782, 69961834, 72112886, 74263938, 76414990, 78566042, 80717094, 82868146]

private def single1Row44 : List ℕ :=
  [9252028691, 2164640, 4602813, 7040980, 9479145, 11917310, 14355474, 16793639, 19231803, 21669967,
    24108131, 26546295, 28984459, 31422624, 33860788, 36298952, 38737116, 41175280, 43613444, 46051608,
    48489772, 50927936, 53366100, 55804264, 58242428, 60680592, 63118756, 65556920, 67995084, 70433248,
    72871412, 75309576, 77747740, 80185904, 82624068, 85062232, 87500396, 89938560]

private def single1Row49 : List ℕ :=
  [2930085659, 714213, 3316477, 5918710, 8520939, 11123168, 13725397, 16327625, 18929853, 21532082,
    24134310, 26736538, 29338766, 31940994, 34543222, 37145450, 39747678, 42349906, 44952134, 47554362,
    50156590, 52758818, 55361047, 57963275, 60565503, 63167731, 65769959, 68372187, 70974415, 73576643,
    76178871, 78781099, 81383327, 83985555, 86587783, 89190011, 91792239]

private def single1Row51 : List ℕ :=
  [5672018945, 1406495, 4049754, 6693001, 9336246, 11979491, 14622736, 17265980, 19909224, 22552468,
    25195713, 27838957, 30482201, 33125445, 35768689, 38411933, 41055177, 43698421, 46341665, 48984909,
    51628153, 54271397, 56914641, 59557885, 62201129, 64844373, 67487617, 70130861, 72774105, 75417349,
    78060593, 80703838, 83347082, 85990326, 88633570, 91276814, 93920058]

private def single1 : List (List ℕ) :=
  [[], single1Row1, [], single1Row3, [], [], [], single1Row7, single1Row8, [], [], single1Row11, [],
    single1Row13, [], [], [], single1Row17, single1Row18, [], [], [], [], single1Row23, [], [], [], [], [],
    [], single1Row30, [], [], single1Row33, [], [], single1Row36, single1Row37, [], [], [], single1Row41, [],
    [], single1Row44, [], [], [], [], single1Row49, [], single1Row51]

private lemma single1_ok : rows false 1 (sieve 194) single1 = true := by
  decide +kernel

private def single11Row1 : List ℕ :=
  [3636987009, 0, 0, 206480, 359161, 505245, 649201, 792190, 934655, 1076805, 1218750, 1360554, 1502257,
    1643885, 1785456, 1926983, 2068474, 2209937, 2351376, 2492796, 2634199, 2775589, 2916967, 3058335,
    3199694, 3341045, 3482390, 3623728, 3765061, 3906390, 4047714, 4189035, 4330352, 4471666, 4612977,
    4754286, 4895592, 5036896, 5178198, 5319498, 5460797, 5602094, 5743390, 5884684, 6025977, 6167269,
    6308560, 6449850, 6591139, 6732427, 6873714, 7015001, 7156287, 7297572, 7438856, 7580140, 7721423,
    7862706, 8003988, 8145269, 8286551, 8427831, 8569112, 8710392, 8851671]

private def single11Row3 : List ℕ :=
  [6678183235, 0, 231447, 420716, 605715, 789452, 972643, 1155546, 1338281, 1520907, 1703461, 1885962,
    2068424, 2250858, 2433270, 2615663, 2798043, 2980410, 3162768, 3345118, 3527461, 3709799, 3892131,
    4074459, 4256783, 4439104, 4621422, 4803737, 4986051, 5168362, 5350671, 5532978, 5715285, 5897589,
    6079893, 6262195, 6444496, 6626797, 6809096, 6991395, 7173693, 7355990, 7538286, 7720582, 7902878,
    8085173, 8267467, 8449761, 8632055, 8814348, 8996641, 9178933, 9361225, 9543517, 9725809, 9908100,
    10090391, 10272682, 10454972, 10637262, 10819552, 11001842, 11184132, 11366421]

private def single11Row7 : List ℕ :=
  [4377196347, 130752, 483024, 830327, 1177067, 1523629, 1870111, 2216552, 2562967, 2909367, 3255755,
    3602136, 3948511, 4294881, 4641249, 4987613, 5333976, 5680336, 6026695, 6373053, 6719410, 7065766,
    7412122, 7758476, 8104831, 8451184, 8797537, 9143890, 9490243, 9836595, 10182946, 10529298, 10875649,
    11222001, 11568351, 11914702, 12261053, 12607403, 12953754, 13300104, 13646454, 13992804, 14339154,
    14685504, 15031854, 15378203, 15724553, 16070902, 16417252, 16763601, 17109950, 17456300, 17802649,
    18148998, 18495347, 18841696, 19188045, 19534395, 19880743, 20227092, 20573441]

private def single11Row8 : List ℕ :=
  [783348469, 0, 379745, 768295, 1156049, 1543607, 1931087, 2318528, 2705948, 3093353, 3480749, 3868139,
    4255524, 4642906, 5030284, 5417661, 5805036, 6192410, 6579782, 6967154, 7354525, 7741895, 8129264,
    8516633, 8904002, 9291370, 9678738, 10066105, 10453473, 10840840, 11228207, 11615573, 12002940, 12390306,
    12777672, 13165038, 13552404, 13939770, 14327136, 14714502, 15101867, 15489233, 15876598, 16263963,
    16651329, 17038694, 17426059, 17813424, 18200789, 18588154, 18975519, 19362884, 19750249, 20137614,
    20524979, 20912344, 21299708, 21687073, 22074438, 22461803, 22849167]

private def single11Row11 : List ℕ :=
  [5478623775, 356320, 949469, 1542076, 2134593, 2727078, 3319548, 3912011, 4504468, 5096923, 5689375,
    6281826, 6874275, 7466724, 8059172, 8651619, 9244066, 9836513, 10428959, 11021405, 11613851, 12206297,
    12798742, 13391188, 13983633, 14576078, 15168523, 15760968, 16353413, 16945858, 17538303, 18130747,
    18723192, 19315637, 19908081, 20500526, 21092971, 21685415, 22277860, 22870304, 23462749, 24055193,
    24647637, 25240082, 25832526, 26424970, 27017415, 27609859, 28202303, 28794748, 29387192, 29979636,
    30572081, 31164525, 31756969, 32349413, 32941857]

private def single11Row13 : List ℕ :=
  [3011831429, 227105, 943547, 1659169, 2374713, 3090232, 3805742, 4521246, 5236746, 5952245, 6667742,
    7383238, 8098734, 8814228, 9529723, 10245217, 10960711, 11676204, 12391698, 13107191, 13822684, 14538177,
    15253670, 15969163, 16684656, 17400148, 18115641, 18831134, 19546626, 20262119, 20977611, 21693104,
    22408596, 23124088, 23839581, 24555073, 25270565, 25986058, 26701550, 27417042, 28132535, 28848027,
    29563519, 30279011, 30994504, 31709996, 32425488, 33140980, 33856472, 34571964, 35287457, 36002949,
    36718441, 37433933, 38149425, 38864917]

private def single11Row17 : List ℕ :=
  [6811303519, 696331, 1617052, 2537664, 3458255, 4378838, 5299417, 6219995, 7140570, 8061145, 8981719,
    9902293, 10822867, 11743440, 12664013, 13584586, 14505159, 15425732, 16346305, 17266877, 18187450,
    19108022, 20028595, 20949167, 21869739, 22790312, 23710884, 24631456, 25552029, 26472601, 27393173,
    28313745, 29234317, 30154890, 31075462, 31996034, 32916606, 33837178, 34757750, 35678323, 36598895,
    37519467, 38440039, 39360611, 40281183, 41201755, 42122327, 43042899, 43963472, 44884044, 45804616,
    46725188, 47645760]

private def single11Row18 : List ℕ :=
  [2973843339, 318782, 1321757, 2324412, 3327036, 4329651, 5332261, 6334870, 7337477, 8340084, 9342690,
    10345296, 11347901, 12350506, 13353111, 14355716, 15358321, 16360925, 17363530, 18366134, 19368739,
    20371343, 21373947, 22376552, 23379156, 24381760, 25384365, 26386969, 27389573, 28392177, 29394781,
    30397386, 31399990, 32402594, 33405198, 34407802, 35410406, 36413010, 37415614, 38418219, 39420823,
    40423427, 41426031, 42428635, 43431239, 44433843, 45436447, 46439051, 47441655, 48444259, 49446863,
    50449468]

private def single11Row22 : List ℕ :=
  [42499601, 0, 90302, 193376, 295935, 398378, 500775, 603150, 705513, 807868, 910217, 1012563, 1114907,
    1217249, 1319589, 1421928, 1524266, 1626603, 1728940, 1831276, 1933611, 2035947, 2138282, 2240616,
    2342951, 2445285, 2547619, 2649953, 2752287, 2854621, 2956954, 3059288, 3161621, 3263954, 3366287,
    3468620, 3570954, 3673287, 3775619, 3877952, 3980285, 4082618, 4184951, 4287284, 4389616, 4491949,
    4594281, 4696614, 4798947, 4901279, 5003612, 5105944, 5208277, 5310609, 5412942, 5515274, 5617607,
    5719939, 5822271, 5924604, 6026936, 6129268, 6231601, 6333933, 6436265, 6538598, 6640930, 6743262,
    6845595, 6947927, 7050259, 7152591, 7254924, 7357256, 7459588, 7561920, 7664253, 7766585, 7868917,
    7971249, 8073581, 8175914, 8278246, 8380578, 8482910, 8585242, 8687575, 8789907, 8892239, 8994571,
    9096903, 9199235, 9301568, 9403900, 9506232, 9608564, 9710896, 9813228, 9915560, 10017892, 10120225,
    10222557, 10324889, 10427221, 10529553, 10631885, 10734217, 10836549, 10938882, 11041214, 11143546,
    11245878, 11348210, 11450542, 11552874, 11655206, 11757538, 11859870, 11962203, 12064535, 12166867,
    12269199, 12371531, 12473863, 12576195, 12678527, 12780859, 12883191, 12985523, 13087855, 13190188,
    13292520, 13394852, 13497184, 13599516, 13701848, 13804180, 13906512, 14008844, 14111176, 14213508,
    14315840, 14418172, 14520504, 14622836, 14725169, 14827501, 14929833, 15032165, 15134497, 15236829,
    15339161, 15441493, 15543825, 15646157, 15748489, 15850821, 15953153, 16055485, 16157817, 16260149,
    16362481, 16464813, 16567146, 16669478, 16771810, 16874142, 16976474, 17078806, 17181138, 17283470,
    17385802, 17488134, 17590466, 17692798, 17795130, 17897462, 17999794, 18102126, 18204458, 18306790,
    18409122, 18511454, 18613786, 18716118, 18818450, 18920782, 19023115, 19125447, 19227779, 19330111,
    19432443, 19534775, 19637107, 19739439, 19841771, 19944103, 20046435, 20148767, 20251099, 20353431,
    20455763, 20558095, 20660427, 20762759, 20865091, 20967423, 21069755, 21172087, 21274419, 21376751,
    21479083, 21581415, 21683747, 21786079, 21888411, 21990743, 22093075, 22195407, 22297739, 22400072,
    22502404, 22604736, 22707068, 22809400, 22911732, 23014064, 23116396, 23218728, 23321060, 23423392,
    23525724, 23628056, 23730388, 23832720, 23935052, 24037384, 24139716, 24242048, 24344380, 24446712,
    24549044, 24651376, 24753708, 24856040, 24958372, 25060704, 25163036, 25265368, 25367700, 25470032,
    25572364, 25674696, 25777028, 25879360, 25981692, 26084024, 26186356, 26288688, 26391020, 26493352,
    26595684, 26698016, 26800348, 26902680, 27005012, 27107345, 27209677, 27312009, 27414341, 27516673,
    27619005, 27721337, 27823669, 27926001, 28028333, 28130665, 28232997, 28335329, 28437661, 28539993,
    28642325, 28744657, 28846989, 28949321, 29051653, 29153985, 29256317, 29358649, 29460981, 29563313,
    29665645, 29767977, 29870309, 29972641, 30074973, 30177305, 30279637, 30381969, 30484301, 30586633,
    30688965, 30791297, 30893629, 30995961, 31098293, 31200625, 31302957, 31405289, 31507621, 31609953,
    31712285, 31814617, 31916949, 32019281, 32121613, 32223945, 32326277, 32428609, 32530941, 32633273,
    32735605, 32837937, 32940269, 33042601, 33144933, 33247265, 33349597, 33451929, 33554261, 33656593,
    33758925, 33861257, 33963589, 34065921, 34168253, 34270585, 34372917, 34475250, 34577582, 34679914,
    34782246, 34884578, 34986910, 35089242, 35191574, 35293906, 35396238, 35498570, 35600902, 35703234,
    35805566, 35907898, 36010230, 36112562, 36214894, 36317226, 36419558, 36521890, 36624222, 36726554,
    36828886, 36931218, 37033550, 37135882, 37238214, 37340546, 37442878, 37545210, 37647542, 37749874,
    37852206, 37954538, 38056870, 38159202, 38261534, 38363866, 38466198, 38568530, 38670862, 38773194,
    38875526, 38977858, 39080190, 39182522, 39284854, 39387186, 39489518, 39591850, 39694182, 39796514,
    39898846, 40001178, 40103510, 40205842, 40308174, 40410506, 40512838, 40615170, 40717502, 40819834,
    40922166, 41024498, 41126830, 41229162, 41331494, 41433826, 41536158, 41638490, 41740822, 41843154,
    41945486, 42047818, 42150150, 42252482, 42354814, 42457146, 42559478, 42661810, 42764142, 42866474,
    42968806, 43071138, 43173470, 43275802, 43378134, 43480466, 43582798, 43685130, 43787462, 43889794,
    43992126, 44094458, 44196790, 44299122, 44401454, 44503786, 44606118, 44708450, 44810782, 44913114,
    45015446, 45117778, 45220110, 45322442, 45424774, 45527106, 45629438, 45731770, 45834102, 45936434,
    46038766, 46141098, 46243430, 46345762, 46448094, 46550426, 46652758, 46755090, 46857422, 46959754,
    47062086, 47164419, 47266751, 47369083, 47471415, 47573747, 47676079, 47778411, 47880743, 47983075,
    48085407, 48187739, 48290071, 48392403, 48494735, 48597067, 48699399, 48801731, 48904063, 49006395,
    49108727, 49211059, 49313391, 49415723, 49518055, 49620387, 49722719, 49825051, 49927383, 50029715,
    50132047, 50234379, 50336711, 50439043, 50541375, 50643707, 50746039, 50848371, 50950703, 51053035,
    51155367, 51257699, 51360031, 51462363, 51564695, 51667027, 51769359, 51871691, 51974023, 52076355,
    52178687, 52281019, 52383351, 52485683, 52588015, 52690347, 52792679, 52895011, 52997343, 53099675,
    53202007, 53304339, 53406671, 53509003, 53611335, 53713667, 53815999, 53918331, 54020663, 54122995,
    54225327, 54327659, 54429991, 54532323, 54634655, 54736987, 54839319, 54941651, 55043983, 55146315,
    55248647, 55350979, 55453311, 55555643, 55657975, 55760307]

private def single11Row23 : List ℕ :=
  [4198277939, 527054, 1693879, 2860575, 4027255, 5193930, 6360602, 7527273, 8693943, 9860613, 11027282,
    12193951, 13360620, 14527289, 15693958, 16860626, 18027295, 19193963, 20360631, 21527300, 22693968,
    23860636, 25027304, 26193973, 27360641, 28527309, 29693977, 30860645, 32027313, 33193982, 34360650,
    35527318, 36693986, 37860654, 39027322, 40193990, 41360658, 42527326, 43693994, 44860663, 46027331,
    47193999, 48360667, 49527335, 50694003, 51860671, 53027339, 54194007, 55360675, 56527343]

private def single11Row30 : List ℕ :=
  [130414621, 0, 1544764, 3080601, 4616421, 6152237, 7688051, 9223865, 10759678, 12295491, 13831304,
    15367116, 16902929, 18438741, 19974553, 21510365, 23046178, 24581990, 26117802, 27653614, 29189426,
    30725239, 32261051, 33796863, 35332675, 36868487, 38404299, 39940111, 41475923, 43011735, 44547547,
    46083359, 47619171, 49154983, 50690796, 52226608, 53762420, 55298232, 56834044, 58369856, 59905668,
    61441480, 62977292, 64513104, 66048916, 67584728, 69120540]

private def single11Row31 : List ℕ :=
  [483212623, 67467, 211534, 355020, 498426, 641806, 785175, 928537, 1071895, 1215251, 1358606, 1501959,
    1645311, 1788662, 1932013, 2075364, 2218714, 2362064, 2505414, 2648763, 2792113, 2935462, 3078811,
    3222160, 3365509, 3508858, 3652207, 3795556, 3938904, 4082253, 4225601, 4368950, 4512299, 4655647,
    4798996, 4942344, 5085692, 5229041, 5372389, 5515737, 5659086, 5802434, 5945782, 6089131, 6232479,
    6375827, 6519175, 6662524, 6805872, 6949220, 7092568, 7235917, 7379265, 7522613, 7665961, 7809309,
    7952657, 8096006, 8239354, 8382702, 8526050, 8669398, 8812746, 8956094, 9099443, 9242791, 9386139,
    9529487, 9672835, 9816183, 9959531, 10102879, 10246228, 10389576, 10532924, 10676272, 10819620, 10962968,
    11106316, 11249664, 11393012, 11536360, 11679708, 11823056, 11966405, 12109753, 12253101, 12396449,
    12539797, 12683145, 12826493, 12969841, 13113189, 13256537, 13399885, 13543233, 13686581, 13829929,
    13973277, 14116625, 14259973, 14403322, 14546670, 14690018, 14833366, 14976714, 15120062, 15263410,
    15406758, 15550106, 15693454, 15836802, 15980150, 16123498, 16266846, 16410194, 16553542, 16696890,
    16840238, 16983586, 17126934, 17270282, 17413630, 17556978, 17700326, 17843675, 17987023, 18130371,
    18273719, 18417067, 18560415, 18703763, 18847111, 18990459, 19133807, 19277155, 19420503, 19563851,
    19707199, 19850547, 19993895, 20137243, 20280591, 20423939, 20567287, 20710635, 20853983, 20997331,
    21140679, 21284027, 21427375, 21570723, 21714071, 21857419, 22000767, 22144115, 22287463, 22430811,
    22574159, 22717507, 22860855, 23004203, 23147551, 23290899, 23434247, 23577595, 23720944, 23864292,
    24007640, 24150988, 24294336, 24437684, 24581032, 24724380, 24867728, 25011076, 25154424, 25297772,
    25441120, 25584468, 25727816, 25871164, 26014512, 26157860, 26301208, 26444556, 26587904, 26731252,
    26874600, 27017948, 27161296, 27304644, 27447992, 27591340, 27734688, 27878036, 28021384, 28164732,
    28308080, 28451428, 28594776, 28738124, 28881472, 29024820, 29168168, 29311516, 29454864, 29598212,
    29741560, 29884908, 30028256, 30171604, 30314952, 30458300, 30601648, 30744996, 30888344, 31031692,
    31175040, 31318388, 31461736, 31605084, 31748432, 31891780, 32035128, 32178476, 32321824, 32465172,
    32608520, 32751868, 32895216, 33038564, 33181912, 33325260, 33468608, 33611956, 33755304, 33898652,
    34042000, 34185348, 34328696, 34472044, 34615392, 34758740, 34902088, 35045436, 35188784, 35332133,
    35475481, 35618829, 35762177, 35905525, 36048873, 36192221, 36335569, 36478917, 36622265, 36765613,
    36908961, 37052309, 37195657, 37339005, 37482353, 37625701, 37769049, 37912397, 38055745, 38199093,
    38342441, 38485789, 38629137, 38772485, 38915833, 39059181, 39202529, 39345877, 39489225, 39632573,
    39775921, 39919269, 40062617, 40205965, 40349313, 40492661, 40636009, 40779357, 40922705, 41066053,
    41209401, 41352749, 41496097, 41639445, 41782793, 41926141, 42069489, 42212837, 42356185, 42499533,
    42642881, 42786229, 42929577, 43072925, 43216273, 43359621, 43502969, 43646317, 43789665, 43933013,
    44076361, 44219709, 44363057, 44506405, 44649753, 44793101, 44936449, 45079797, 45223145, 45366493,
    45509841, 45653189, 45796537, 45939885, 46083233, 46226581, 46369929, 46513277, 46656625, 46799973,
    46943321, 47086669, 47230017, 47373365, 47516713, 47660061, 47803409, 47946757, 48090105, 48233453,
    48376801, 48520149, 48663497, 48806845, 48950193, 49093541, 49236889, 49380237, 49523585, 49666933,
    49810281, 49953629, 50096977, 50240325, 50383673, 50527021, 50670369, 50813717, 50957065, 51100413,
    51243761, 51387109, 51530457, 51673805, 51817153, 51960501, 52103849, 52247197, 52390545, 52533893,
    52677241, 52820589, 52963937, 53107285, 53250633, 53393981, 53537329, 53680677, 53824025, 53967373,
    54110721, 54254069, 54397417, 54540765, 54684113, 54827461, 54970809, 55114157, 55257505, 55400853,
    55544201, 55687549, 55830897, 55974245, 56117593, 56260941, 56404289, 56547637, 56690985, 56834333,
    56977681, 57121029, 57264377, 57407725, 57551073, 57694421, 57837769, 57981117, 58124465, 58267813,
    58411161, 58554509, 58697857, 58841205, 58984553, 59127901, 59271249, 59414597, 59557945, 59701293,
    59844641, 59987989, 60131337, 60274685, 60418033, 60561381, 60704729, 60848077, 60991425, 61134773,
    61278121, 61421469, 61564817, 61708165, 61851513, 61994861, 62138209, 62281557, 62424905, 62568253,
    62711601, 62854949, 62998297, 63141645, 63284993, 63428341, 63571689, 63715037, 63858385, 64001733,
    64145081, 64288429, 64431777, 64575125, 64718473, 64861821, 65005169, 65148517, 65291865, 65435213,
    65578561, 65721909, 65865257, 66008605, 66151953, 66295301, 66438649, 66581997, 66725345, 66868693,
    67012041, 67155389, 67298737, 67442085, 67585433, 67728781, 67872129, 68015477, 68158825, 68302173,
    68445521, 68588869, 68732217, 68875565, 69018913, 69162261, 69305610, 69448958, 69592306, 69735654,
    69879002, 70022350, 70165698, 70309046]

private def single11Row33 : List ℕ :=
  [1247550489, 200238, 1818389, 3436251, 5054101, 6671948, 8289794, 9907640, 11525485, 13143329, 14761174,
    16379019, 17996863, 19614707, 21232551, 22850396, 24468240, 26086084, 27703928, 29321772, 30939616,
    32557461, 34175305, 35793149, 37410993, 39028837, 40646681, 42264525, 43882369, 45500213, 47118057,
    48735901, 50353745, 51971589, 53589433, 55207277, 56825122, 58442966, 60060810, 61678654, 63296498,
    64914342, 66532186, 68150030, 69767874, 71385718]

private def single11Row36 : List ℕ :=
  [8896871223, 1596134, 3337046, 5077944, 6818840, 8559733, 10300627, 12041519, 13782412, 15523305,
    17264197, 19005089, 20745982, 22486874, 24227766, 25968658, 27709550, 29450442, 31191335, 32932227,
    34673119, 36414011, 38154903, 39895795, 41636687, 43377579, 45118471, 46859363, 48600255, 50341147,
    52082039, 53822931, 55563823, 57304715, 59045608, 60786500, 62527392, 64268284, 66009176, 67750068,
    69490960, 71231852, 72972744, 74713636]

private def single11Row37 : List ℕ :=
  [5925840241, 1079870, 2861812, 4643728, 6425639, 8207549, 9989458, 11771367, 13553276, 15335184,
    17117093, 18899001, 20680909, 22462818, 24244726, 26026634, 27808542, 29590450, 31372358, 33154267,
    34936175, 36718083, 38499991, 40281899, 42063807, 43845715, 45627623, 47409531, 49191439, 50973347,
    52755255, 54537163, 56319071, 58100979, 59882887, 61664795, 63446703, 65228611, 67010519, 68792427,
    70574335, 72356243, 74138151, 75920060]

private def single11Row41 : List ℕ :=
  [8231705459, 1748276, 3899342, 6050398, 8201452, 10352505, 12503557, 14654610, 16805662, 18956715,
    21107767, 23258819, 25409871, 27560923, 29711975, 31863028, 34014080, 36165132, 38316184, 40467236,
    42618288, 44769340, 46920392, 49071444, 51222496, 53373548, 55524600, 57675652, 59826704, 61977756,
    64128808, 66279860, 68430912, 70581964, 72733016, 74884068, 77035120, 79186172, 81337224, 83488276]

private def single11Row44 : List ℕ :=
  [8350544977, 1952892, 4391066, 6829233, 9267399, 11705564, 14143728, 16581893, 19020057, 21458221,
    23896385, 26334549, 28772713, 31210878, 33649042, 36087206, 38525370, 40963534, 43401698, 45839862,
    48278026, 50716190, 53154354, 55592518, 58030682, 60468846, 62907010, 65345174, 67783338, 70221502,
    72659666, 75097830, 77535994, 79974158, 82412322, 84850486, 87288650, 89726814]

private def single11Row49 : List ℕ :=
  [565510633, 131054, 2733521, 5335755, 7937985, 10540214, 13142443, 15744671, 18346899, 20949128,
    23551356, 26153584, 28755812, 31358040, 33960268, 36562496, 39164724, 41766952, 44369180, 46971408,
    49573636, 52175864, 54778093, 57380321, 59982549, 62584777, 65187005, 67789233, 70391461, 72993689,
    75595917, 78198145, 80800373, 83402601, 86004829, 88607057, 91209285]

private def single11Row51 : List ℕ :=
  [9397805115, 2335674, 4978925, 7622172, 10265417, 12908661, 15551906, 18195150, 20838394, 23481639,
    26124883, 28768127, 31411371, 34054615, 36697859, 39341103, 41984347, 44627591, 47270835, 49914079,
    52557323, 55200567, 57843811, 60487055, 63130299, 65773543, 68416787, 71060031, 73703275, 76346519,
    78989763, 81633008, 84276252, 86919496, 89562740, 92205984]

private def single11 : List (List ℕ) :=
  [[], single11Row1, [], single11Row3, [], [], [], single11Row7, single11Row8, [], [], single11Row11, [],
    single11Row13, [], [], [], single11Row17, single11Row18, [], [], [], single11Row22, single11Row23, [], [],
    [], [], [], [], single11Row30, single11Row31, [], single11Row33, [], [], single11Row36, single11Row37, [],
    [], [], single11Row41, [], [], single11Row44, [], [], [], [], single11Row49, [], single11Row51]

private lemma single11_ok : rows false 11 (sieve 194) single11 = true := by
  decide +kernel

private def double1Part0 : List (List ℕ) :=
  [[], [], [1220172344341], [], [4567040921805], [5503214865389], [], [], [], [], [9063502213293], [],
    [4804121951845], [], [6598852061653], [806605597101], [5591194556629], [], [], [9877792519125],
    [10098286720485], [5244007393061], [], [], [], [8902318034357], [10095265214989], [], [5345219505813],
    [4737239858189], [], [], [11289748242541], [], [2262791157765], [11959663524973], [], [], [3610132601197],
    [10529443484229], [4043596526045], [], [], [8930465104741], [], [10841786455597], [], [7592262518405],
    [12116282926597], [], [2503968485653], [], [], [], [12945438265749], [], [13752143975685], [],
    [3050261230413], [10837352283477], [], [1110979018117], [], [], [], [3251603007141], [1266507926101], [],
    [10921273082597], [], [16172108374701], [], [782619237797], [12226594863325], [], [5326483512885],
    [2579010706501], [], [], [], [], [], [20229226943477], [], [], [19040452914829], [], [12981500440397],
    [19481187903253], [], [15037310447645], [], [], [], [], [], [], [15304245893165], [], [],
    [10992821540069], [18015278706197], [], [3663032469501], [], [], [14110521577661], [], [8480318299165],
    [], [14617749287133], [16593290527677], [13865149571213], [], [15287022433717], [], [1321830244997], [],
    [21707237859677], [10790805722261], [], [], [18136671295741], [], [17404283113349], [], [],
    [21290611514525], [], [], [], [1950228496949], [8219265629725], [30365957981413], [], [30207954828085],
    [], [3760219076557], [21042252723061], [], [3055518202197], [], [], [16209987991917], [], [9474279868805],
    [], [], [], [27650829896709], [23492875501829], [], [1480068881189], [], [32935001595933], [],
    [151367583261], [], [6553152787669], [], [], [], [23949772249941], [25164383710997], [], [786308592389],
    [24881787688981], [], [], [12759578811181], [35265072342141], [], [], [6796951044813], [], [],
    [37677952995997], [26104886140653], [9694216017013], [32484522425045], [37351980873101], [], [],
    [31993377244965], [16035916145373], [], [], [41397365275573], [], [], [40885182444501], [],
    [22427493499773], [26742151190341], [], [], [44771009983269], [20609881023997], [], [20999689082741], [],
    [36901593576781], [5310581838141], [], [37040586454805], [], [11949565315565], [], [], [],
    [46351079383237], [], [3567651868541], [10309989601845], [], [8008189267853], [], [], [4609332771357], [],
    [49809671357141], [], [33209924859221], [], [50632314477925], [52318491245093], [], [], [40154861479949],
    [], [44619632848005], [], [10467424437853], [], [], [], [7554941294773], [29136257629981], [],
    [8182813729565], [12216567702981], [40659291604613], [], [18785078612229], [38313589923741], [],
    [44725452845], [52336043585061], [47001231711965], [], [62161018995925], [], [62409610764213], [],
    [26194252760437], [], [33988522089693], [], [], [], [], [47548577098445], [57583478602557], [], [], [],
    [44185984321653], [], [7995202738365], [], [], [], [57128840663565], [59435309042861], [4532754502517],
    [], [22982025562957], [], [43216933986397], [], [60368430476765], [], [], [51753310193149], [], [], [],
    [], [33603382881157], [47789648294013], [], [], [13292978164773], [11368932539677], [], [82129524367285],
    [], [65469357313261], [], [42234693339893], [27031122150469], [], [36613691173701], [], [57070915758629],
    [], [15380927916541], [], [57693133052693], [], [], [], [76989316589541], [], [42618638041453],
    [58306735814645], [], [], [51397640702029], [], [], [31618165699557], [], [78916060998773], [], [],
    [75146024653173], [57777067185869], [], [], [], [39713294707133], [56404661861845], [], [30733617511357],
    [], [], [72950288886389], [], [10335993908749], [], [], [], [], [62244725151341], [77793506538845], [],
    [84249587162005], [], [28524543945341], [12000796949461], [82226920213661], [], [33397373738333], [],
    [10315783524325], [], [106165292227469], [], [81425425337693], [], [], [61831455856021],
    [101371008228885], [], [], [86551907845149], [], [], [48895696984301], [], [76774354181181],
    [102274221139317], [], [75528842794541], [33993442294453], [44840081344533], [], [], [], [], [],
    [11316899378413], [45347761226605], [], [779153796725], [], [], [], [53262778827149], [],
    [43393499938869], [112261390316437], [], [41535637779733], [], [], [], [75596484951613], [30914187426965],
    [], [28695453521181], [], [104949699191525], [], [89044024950485], [60877516576901], [],
    [126850764559917], [], [47792374037533], [87951041929805], [], [], [120679995937261], [29443758375965],
    [], [17904509732429], [], [], [59217705612245], [17012119524965], [26171045391133], [116470638841941],
    [37184484210317], [], [], [], [], [], [90023121121421], [58167026822845], [47172548350101], [], [],
    [51592278911613], [], [], [121395460578621], [], [83668101891597], [129912300570461], [], [], [],
    [96168076216805], [], [], [], [], [51009777220797], [], [6017298244445], [123957070350189], [], [], [],
    [138575041925029], [80972567777181], [73228878930773], [72440619956165], [96206957743501], [], [],
    [124152225657501], [108347264861701], [129886539293045], [], [], [152615405178333], [], [72899342551677],
    [36422402534941], [], [], [81543367808573], [], [], [], [14401480885693], [123511819039005],
    [88653858367245], [], [], [], [24059136883325], [8123282494085], [], [15421351195269], [52495402304533],
    [], [], [37311263393757], [], [184788804637], [], [], [], [151084119905661], [80717853721445], [],
    [112459915837197], [], [9944254064821], [], [63529875604541], [], [157341879290461], [], [95790447862493],
    [187550283916637], [27181630176837], [], [], [], [], [169431301509797], [16485182468285], [],
    [12617002895789], [], [73909493365557], [132964643520469], [], [], [], [125580567550709], [],
    [151991938878709], [29524093386637], [139820292222245], [53155891773389], [], [], [160105812252069],
    [130398507387501], [146575599332277], [], [], [52267386698533], [], [43150584508237], [9313776141269],
    [96878784786717], [197362760758677], [139798734208957], [], [], [207208174415325], [], [45490839117293],
    [], [], [45634277153421], [], [], [201946981639917], [169350974099429], [], [137550065946949],
    [86216613323133], [], [160853566114421], [136936395654677], [], [], [], [], [69788983071125], [], [],
    [119734933934517], [], [39501045301317], [164809637655437], [], [5117678638117], [], [],
    [203645303158029], [], [], [], [10789472971773], [], [], [198960951941533], [], [19175789463277],
    [158457891746173], [], [198958455862333], [], [], [], [], [111398216878605], [], [105645811991557],
    [162735892017821], [143783919163125], [], [], [], [59464383725157], [242212920707565], [], [],
    [188105314353717], [105730300746517], [], [84084333720029], [], [], [219246564240637], [11302979624445],
    [], [], [192444911620925], [155533787752493], [], [213880954091797], [75789309341189], [168195783861789],
    [], [13049786463621], [149390156701077], [], [], [194629821872597], [143076599889221], [], [], [], [],
    [194435382457301], [], [70991414269989], [203062098188605], [], [69025476672501], [], [267424725750437],
    [], [168810239741821], [], [68265171147557], [252333092061965], [], [219251600877693], [], [],
    [94099987893413], [], [], [], [181355276386549], [140486719894085], [101376450678093], [], [], [],
    [188576779004053], [89003454231453], [], [31824512083437], [6620432189269], [], [206661806653573],
    [81944778622909], [], [], [206846027660485], [243003318804669], [], [], [], [], [7463021858885], [], [],
    [], [202289862482853], [], [], [4008245106829], [], [183042809720685], [101639700177749], [],
    [69903745000477], [193756649538805], [], [], [278093973046749], [], [44468348227301], [190220822866861],
    [176877899000925], []]

private def double1Part700 : List (List ℕ) :=
  [[], [152077040459805], [14972244103269], [], [], [], [], [194287849196213], [59732433487109], [], [], [],
    [7642459612133], [], [90883685720693], [], [], [193858981075325], [], [], [13365496577565], [],
    [122310698551725], [192922139741677], [], [196222779901133], [], [235625257733221], [], [67502912765685],
    [], [19698423663085], [], [156889235164189], [], [150483018623845], [], [], [118863899562869], [],
    [283721885285221], [74738467563245], [], [], [124979851327693], [304463601898861], [51260058309029], [],
    [266347250507421], [], [], [318720099632941], [312707573033133], [165675225247773], [], [],
    [196857294679989], [284800596512557], [326797182079877], [], [248428521160333], [], [327643688926469], [],
    [], [298605108559077], [], [350599497362021], [313722865043829], [60252370132701], [225345937978349], [],
    [71822047728693], [], [143430296391325], [], [], [103719249844789], [304916350758141], [],
    [272947015894181], [], [], [281289088898053], [], [], [4843236864877], [174205164606605],
    [323532968289485], [], [], [273599105291189], [], [265672056179941], [], [281671538980613], [],
    [351799659730693], [], [], [205124249320205], [], [], [], [], [348290015599805], [369147471120669],
    [310367961455277], [], [], [305787160760765], [66219703640989], [], [117635895918301], [],
    [349694523102021], [], [16777658662133], [61133531990317], [], [], [20922070613205], [],
    [131345113193237], [], [156158458936413], [], [146105749086629], [272270972513181], [282784262497197], [],
    [], [], [417262316849957], [], [], [251829604984453], [384106568596749], [], [], [341537448816661], [],
    [], [20886699185077], [], [170137473365205], [], [], [186419181846701], [265101364912597], [], [], [],
    [355905431702813], [], [], [197797241619661], [293993394912237], [348736494442341], [407204341035173],
    [103962389152485], [271419867323261], [164111320384325], [], [], [399275571485117], [], [196088142421429],
    [189222877578117], [55857591945109], [332269158918093], [], [], [], [279732993247469], [218558482667325],
    [], [], [], [396820822739165], [371728158262765], [], [13932337000805], [], [], [], [18756649253093],
    [129357904952541], [], [], [], [2745837238077], [390879514366213], [], [328044894830869], [],
    [473133990304757], [47615935486325], [446563099214837], [], [195266811762469], [], [], [293915617790933],
    [], [], [], [484681013569213], [], [346358013633197], [], [329961892366741], [31181160744541],
    [11251038574485], [], [], [208562495728117], [], [4756374139653], [], [311915150187933], [], [], [], [],
    [293132354573533], [306271383801661], [55731762670629], [], [], [474509298179573], [], [],
    [61136095626205], [68989869374229], [], [], [128590843268725], [147522734862821], [], [], [],
    [477176875538261], [], [379412941959981], [], [], [284716178450917], [], [427920676542509],
    [251890466309389], [], [306580850099389], [], [165230989083789], [], [489983113361293], [], [],
    [421056731473493], [], [271495733940485], [], [], [295954742299877], [312650640869717], [],
    [330625462650125], [], [249266276079813], [84945836629141], [], [], [], [], [], [438885029289341], [],
    [321155953357725], [], [204208274992469], [], [236076659435069], [], [115983589196509], [334196096894645],
    [], [467218804140301], [410509716890045], [], [471431131750389], [344468481567013], [], [31355830485397],
    [], [], [], [], [5461884720661], [], [400622240854037], [], [296985111509861], [278444062812989],
    [550801318425685], [], [], [180761144087205], [], [], [248429314048949], [], [281934385083245],
    [237643603235709], [406072327205709], [], [507975596898213], [], [439033610004373], [], [368267146559917],
    [], [], [], [], [], [487056996555981], [], [], [535579505759485], [196212279816157], [463215970191453],
    [279442127608061], [], [], [], [285170890790021], [101887388575269], [], [227537831132981],
    [19793556157381], [79298817060637], [], [301185418279189], [], [], [439840463028189], [],
    [76060778378917], [], [73103777857389], [], [], [194694238507789], [], [75815967846237], [], [],
    [336536902580821], [473393582646925], [], [], [], [], [], [14636301679053], [121478571836149], [],
    [513326426902973], [], [300361204812437], [], [169559309246645], [], [218036557690269], [34728714817893],
    [32992919148573], [390933448903493], [292956792091829], [], [445407839390317], [], [130928466253213],
    [645802787670605], [], [], [457407562297125], [], [86270467795221], [], [], [], [174246557436061],
    [521688134618773], [], [], [], [], [], [], [323712963932805], [], [165944196484709], [420766085169909],
    [], [], [], [], [95395999615405], [22402083628069], [674073910992669], [], [], [], [15802499517565],
    [140662178899357], [201729175840181], [], [], [], [653673713649045], [356379243474677], [281211995109701],
    [701391361370797], [], [342775432214781], [], [], [229705550533077], [], [], [25172185147413],
    [120413985799061], [], [374511020479861], [], [], [], [], [42839117080437], [], [133901095700013],
    [41680857994821], [], [], [55387467080077], [], [], [316596688282565], [476288619768765], [], [],
    [299093638461845], [], [], [69487988895813], [], [], [621837542296589], [292684146492181], [], [],
    [173751667884269], [], [385329380805557], [39779910516365], [], [495493667090845], [636566705793653],
    [563581631520221], [], [92815154451885], [227173948779165], [], [2246013967749], [648036669275637],
    [513957111319165], [], [333301491826357], [], [571442765271685], [280909886291149], [], [416409988736565],
    [], [647156952957325], [], [289597496525461], [221014148798285], [330020319978429], [], [],
    [354242491442565], [508490651575301], [], [330517352514901], [623128675297117], [], [205286595375389], [],
    [727030596751717], [], [603541641393997], [], [648467606957981], [588480302048533], [], [], [],
    [741618094772141], [], [427334887204973], [607195561425589], [680308902472517], [], [], [],
    [37304044974061], [], [207183088455325], [122453880491269], [], [757721467010493], [], [244979636174565],
    [], [], [], [], [256177914494445], [], [15044524284333], [389103834885317], [], [606184200452589], [], [],
    [130909091092141], [25797892969981], [], [], [418686839715045], [], [144212954499437], [],
    [355962300460437], [], [], [813127228041789], [379673306212077], [674573016353605], [], [], [],
    [822805140333805], [], [732206555698005], [], [], [], [213477088903301], [], [221603780763669], [],
    [144794723420717], [], [235563641184437], [851847042427461], [223038376710677], [], [], [],
    [500937280588093], [460626957188613], [397428002298645], [], [383512282682821], [], [], [527330804050669],
    [], [352075936807005], [], [], [521991415478917], [350073284127117], [], [392413025205221], [], [],
    [796216383204133], [], [], [], [108139313193085], [], [325489907519341], [277595708372013], [],
    [182043434696157], [], [], [694507198594229], [], [], [535480833980293], [555973256565877],
    [351217418151325], [], [], [666585768263189], [], [], [572093468389749], [], [451467149290125], [],
    [119868471654693], [], [], [472192833992813], [756656235602053], [134155361408165], [], [368916450142869],
    [], [], [348768645743565], [], [], [], [800492900095341], [22806142683173], [905939816114989], [], [], [],
    [691348249407805], [], [203263147637493], [225513268224957], [], [798978142081957], [370628203965557], [],
    [610496619163325], [], [307712798584245], [], [143957166546325], [444632804025157], [527469687859301],
    [761640305510493], [692310409530381], [], [208818999783141], [], [847292103919581], [], [561231456353349],
    [], [862629117318597], [], [], [], [825925937027901], [], [669256327264605], [], [574685534700821],
    [66257867976229], [855175396853693], [71338238884477], [916103089126165], [], [], [304747060089149], [],
    [], [], [], [94508344932853], [], [], [245120946186357], [], [122507678670765], [115133096079237], [],
    [981370761215333], [], [365043729669309], [123249706443069], [], [], [], [399340540147541], [],
    [747516872470301], [986929682508213]]

private def double1Part1400 : List (List ℕ) :=
  [[272597225050925], [], [319176446073253], [965553711595653], [], [770627284270213], [], [],
    [271914085634173], [], [], [], [100443376877877], [469140804484565], [], [676410415971517],
    [910738890119077], [], [], [1048513713735269], [469267094733237], [], [774149111573885], [],
    [986743679517277], [], [1044855567839765], [834120224252229], [], [1045067555309461], [222151263437813],
    [], [543149310968613], [], [637128205497685], [1088015558487877], [], [163481576673173], [], [], [],
    [813454132891837], [], [223581494149093], [239718504596205], [], [345237814033573], [], [633823996688517],
    [], [143852730829485], [], [], [183260488941701], [], [], [474252998629989], [], [], [176331458163229],
    [], [], [636163931194189], [602965026480325], [], [], [892491833010237], [621072490891677], [], [],
    [304906556901061], [649324358146453], [484344059270573], [], [], [], [510557707523741], [], [], [], [],
    [873192039682133], [], [], [846389369783173], [], [353104338098861], [493302118824093], [550904352084117],
    [94500011756013], [7787494034221], [534158918881733], [], [], [1158565560629797], [], [636901056678109],
    [], [], [559169229320565], [], [], [], [], [592528718853125], [1037814932425893], [], [292073097718485],
    [1144421721301085], [], [776021716322429], [], [], [752709886415885], [], [], [], [], [],
    [387193416693557], [], [695489367738861], [76122277623845], [], [381615145996853], [], [239653243236909],
    [794807037754117], [382155838354869], [], [], [], [744297086713549], [858847204037149], [],
    [283970843562349], [], [358440859377261], [], [1004901454144829], [18875054956581], [1036107989975701],
    [], [301659262443117], [], [], [], [455524241690741], [371646677304901], [664445225396893],
    [706177632971557], [], [592431005212317], [], [103253408596229], [], [], [], [992974363892405],
    [1188502518752309], [995938328827837], [], [689330055436469], [], [432088425359485], [],
    [187025374247421], [], [524579126076501], [], [], [475301268093333], [], [], [], [415448272387917], [],
    [667201541869117], [], [277912859608165], [], [61922155149445], [], [837175677859373], [], [], [],
    [317724048327957], [734390883280333], [], [89352550914021], [1143593215524637], [381210875581261],
    [1011248505494541], [], [], [1142626065492413], [103561233884461], [202365909686237], [],
    [87266605099589], [615462505952117], [], [557755729738605], [], [], [607121527890629], [1092301637394973],
    [], [], [], [324599608105533], [252984991363765], [], [], [907496516216877], [936958011123893], [],
    [470599174571077], [], [], [1247956122901053], [], [], [1112717792188173], [14578978146533], [],
    [1368661628448421], [], [], [1101959092029477], [20047562390693], [], [1247520621187469],
    [1193788249457221], [], [1304446717427173], [], [491206956513045], [], [], [1078503953318797], [],
    [688570741282717], [432262718914613], [], [], [648219626083557], [], [1294061748476005],
    [1211734818980405], [], [1379522610344989], [453837981335693], [], [607907279652021], [],
    [227299918128317], [], [599695868459413], [], [], [], [88639308173629], [], [538076405796837], [], [], [],
    [1077963023500501], [933841128068565], [273227942449677], [634590078770549], [], [557004307368477], [],
    [1154685475772853], [], [], [783362437405309], [484794421381693], [], [487617953003005], [], [],
    [337265981322717], [1259211232065365], [], [485068565632789], [], [615664335405997], [116606422127317],
    [], [570202857257941], [28731432634621], [], [75373439447109], [], [], [], [545466507433685], [],
    [1437290431907861], [], [240272865781093], [], [], [527670565119557], [], [835431971985525],
    [419191642907901], [448228352629517], [], [], [], [777904337940413], [], [150487295302781], [], [],
    [447559378730365], [], [310388689950813], [], [], [749553134240581], [], [210349531303901],
    [491584621556685], [], [], [1270977286366989], [1124146080943917], [1293973174656221], [], [],
    [1272738106335373], [], [1155005448760301], [1080697867021069], [], [819665920855605], [1072122530362397],
    [], [1445831568555853], [144303988466965], [], [], [65439960478381], [], [782474357980157], [],
    [43193639000413], [], [], [717671212771229], [1000891348377877], [], [], [696686774410941],
    [762966530461133], [1237997278795245], [1187713728164085], [], [404992457014333], [], [1009433432789165],
    [], [], [698983013061549], [], [], [910529609931429], [759018288228245], [], [], [], [745423542110869],
    [], [506633082023213], [423012495065597], [], [1313111755734917], [884386006189909], [], [],
    [913964517997445], [213518417220765], [], [], [201382334236397], [1066162249530061], [1558614219974157],
    [155652434936893], [], [], [221915525260189], [395583020449693], [], [], [1025603344299341], [], [],
    [838353356944109], [1089701073955877], [679449129757429], [], [800471046248781], [904531916469677], [],
    [267035596132749], [1035935066310805], [], [1261214398491221], [], [1068776390227461], [1455095049700533],
    [], [], [], [814817195841157], [], [426734242836725], [], [859100248615069], [], [], [1399286986383501],
    [], [261556534126149], [925993119133493], [], [], [1142259828045013], [], [168161003218085], [],
    [1634221802423229], [], [], [1332360717032365], [], [], [253846715351029], [], [942054520373637], [], [],
    [302068708622077], [112898973626925], [], [], [154724270323069], [], [1317506308981757], [], [],
    [363558545403549], [], [1295967971795957], [684233408905637], [434193157010749], [], [],
    [976476826738181], [], [580832709376541], [], [1121297457831141], [], [], [1288985991934037],
    [78875299929229], [], [], [], [], [1734979527085461], [], [202588835959893], [751471250401749], [],
    [1525001833530901], [], [], [], [77535721573357], [1511677698158253], [], [995212217662141], [], [], [],
    [379735592823277], [], [534548923885829], [], [398840091551117], [1179009346379525], [1248953148777757],
    [1479525084505837], [], [960818768475285], [479848373819029], [624441285311413], [980026314715437], [],
    [], [], [1363233166550933], [], [1263972510365], [], [], [1165159479143749], [10236012003661], [], [], [],
    [], [], [1269228429176741], [], [], [], [176366736014181], [640946962283701], [], [], [46203599652685],
    [230939104936181], [1680856742359021], [89537217157797], [], [1316100466989349], [], [1808561211425405],
    [], [356037898048341], [], [1640301680492005], [], [1362416104527861], [1184583153921485],
    [335110072043869], [], [], [], [1229827040103605], [], [890125817568333], [], [], [772822163968693], [],
    [], [29549512031917], [], [528679023063189], [476583470797293], [854973199453693], [1904899824759557],
    [3924522317285], [], [1462777686980693], [], [1081096104628637], [983410875331981], [], [], [],
    [159706643361501], [100410211325429], [], [], [1340119895923469], [], [1061029239078765], [], [], [],
    [695092648754965], [], [], [383643929193909], [1621181972727133], [1484344183948797], [],
    [1081486690486509], [], [], [1739451994477637], [], [933486749280949], [1736815977070557],
    [20327233799501], [621902044052453], [], [1459348512475901], [], [], [766014566034829], [586453077661365],
    [], [], [1588154360415901], [], [], [879559936227045], [445458578947549], [1566509956919445], [],
    [949957171187589], [1380582701616877], [], [], [1043719594913253], [], [1356501510035069],
    [1830246378861253], [], [], [649958796470549], [], [], [], [], [], [30432807108933], [1707466080778309],
    [], [], [462488648576597], [574479278718677], [1872725090273061], [594174426079197], [863977319347085],
    [], [], [], [], [848743069604709], [], [778383463441485], [1036715689020317], [], [1962038480879557], [],
    [], [], [2041809868238229], [1353724375334117], [1880329450936149], [], [], [166181920748469], [], [], [],
    [], [725449617176997], [], [560098790432485], [706922900328781], [], [171710316355597], [], [], [],
    [936331150411821], [], [405179288827333], [2099185499767725], [], [454413511252837], [],
    [1442768175546157], [525926950557301], [], [1429307019011373], [1214369459364661], [], [],
    [749328417441141], [399715836679269], [], [], [77640745142357], [], [1492969445471125], [],
    [128784086484997], [199163798220733], [], [], [], [603816063924205], [], [], []]

private def double1Part2100 : List (List ℕ) :=
  [[2124725920537517], [1830274489384829], [1735851056696749], [], [532810568109461], [], [126631055452653],
    [], [], [415112903298309], [], [2138312302301957], [2205575835016669], [], [1100925311847549], [], [],
    [1289657362237541], [], [345323816396821], [], [], [1514660496407645], [], [58012676254349],
    [2028575880734189], [1042530120271125], [], [], [], [414144679022549], [114989920576165], [], [], [], [],
    [], [2212549354938149], [1954287880679517], [], [], [912025096274277], [], [1648130004896357], [],
    [873150932564685], [], [372604482071317], [], [672281768120917], [], [872690754396845], [463874238761429],
    [], [], [505959396316541], [], [431077027650197], [], [732823035330053], [2031303677401941], [], [], [],
    [802420155314221], [403818213800909], [], [1864240062197701], [583861407512141], [], [],
    [1510885938938781], [], [], [], [], [744972835572453], [], [181055564648965], [1832672420389597],
    [429922719312565], [], [1985446642214069], [], [], [28439446196013], [758892307168413], [],
    [1086807158883997], [], [], [], [1175413409039357], [1819522129554517], [], [], [1820917134320373],
    [1823839675798341], [], [2170667833124797], [], [1644029888178789], [], [1349985252652109], [],
    [558938377098317], [], [], [], [], [], [1477669288785045], [], [938294503836493], [1976651069505621], [],
    [], [], [1178944957330509], [], [675835674067053], [1318478170994717], [], [], [], [], [934132587944421],
    [], [2401068913088445], [], [1168601592392765], [1154369344611293], [326070079869397], [1567837000674157],
    [], [], [], [409287941128373], [], [1369863945058773], [696063085734733], [2360134526262533],
    [1533269010538453], [], [706342898375901], [], [], [1211946391389053], [218444502386645],
    [75385167076061], [2063610043569653], [], [], [1854261433704413], [], [612741425113277], [], [],
    [562377181487357], [], [], [1664920754818781], [1239132450193189], [], [], [], [], [15313743316541],
    [112669738134397], [], [], [], [], [756168613620621], [1775616177927325], [1550952974612485], [], [], [],
    [1373300580316229], [], [], [], [1826078550994589], [1612536572962453], [2282358726474413], [], [],
    [471333496458845], [1373551052062325], [2043366087918109], [], [38495013506333], [], [2202295106453301],
    [1310632325588997], [], [], [], [31279928063733], [2120061034067749], [1636484092423941], [],
    [1967687701718045], [], [233836276593629], [], [79972210596549], [79750165726965], [2452711886419189], [],
    [1045730919908461], [], [], [2410045075907789], [2440770857458685], [], [2593018152040581], [], [],
    [2387692623081517], [2038876984287925], [], [1357274870215389], [601046696247597], [1855055872017645], [],
    [1750968259068269], [], [], [2396443932081869], [1890393769422637], [], [], [], [], [2337606489911461],
    [682174713786989], [2200745658809613], [], [], [1949634725429389], [1649088851854069], [],
    [1799341013037693], [], [], [], [1256497894363757], [], [], [], [], [850086013717085], [],
    [104697100247605], [], [], [473576686487677], [], [739833271390309], [], [], [1655015364760981], [], [],
    [220486647665357], [], [2642223892371173], [1567949293663525], [1243317504366605], [], [],
    [2209233037747357], [678810389158117], [], [482967123224029], [], [676152423035269], [],
    [1056772054446037], [], [], [1541080767785317], [801972312699253], [2466380179358821], [], [], [], [],
    [1833268520360597], [], [], [2419738743796589], [], [], [1082206740073245], [], [], [623843122404101],
    [1017610052773621], [1185559991940085], [2093461376853173], [1991318706776605], [], [], [],
    [1746274857740493], [1407525640583109], [2693895992079381], [2381507654233949], [273245693786005], [], [],
    [1144852978311517], [], [2433654673273085], [], [], [], [2148422565464797], [304548080232973], [], [],
    [49007834653797], [], [521976800375925], [], [640634767656229], [], [], [], [1208800697479653], [],
    [2335486879586269], [], [148192270564525], [2261775213166853], [], [], [], [2841270724950621], [], [],
    [1400767930194925], [102712023713981], [], [2442483475625997], [], [1809047707596709], [],
    [2236101439142917], [], [2705080083644573], [342193878819813], [14646914163069], [], [469339783751221],
    [], [], [1239670224663821], [], [], [], [2365608759169589], [2345507038029693], [], [], [190975681526381],
    [2395159970093581], [], [], [], [1736071639500869], [2008347521527765], [], [], [2501447173172317], [],
    [], [], [2196150094820125], [2362422545543653], [], [2500828567545349], [], [1001467991823421], [], [],
    [2433877939555341], [], [278205654661933], [844948252482589], [], [], [1120224040701253],
    [996238003532621], [1408491588576845], [], [353817109437413], [2698240393586701], [], [], [],
    [1449831565122709], [], [1984251309438509], [2393087100113573], [], [1004294174798101], [997799305513485],
    [], [1957315700170053], [], [], [], [954608543922109], [], [560928157425901], [], [1531178944858869], [],
    [2989419598977069], [], [1063472785705949], [], [1603974160981909], [], [], [981456297225605],
    [1413084842959093], [], [], [], [435629380438293], [], [], [], [], [1869036993653653], [1544765461407101],
    [], [468187582388469], [], [2552353298639997], [1499554150673365], [1541272425849525], [931601354891213],
    [], [], [2459636036763757], [2853379202863213], [], [], [], [], [2875290875986661], [],
    [3103076113683453], [1430254469561613], [1354402071538717], [], [977474687486485], [1984176125705885], [],
    [], [], [2144099340527997], [], [515697665837205], [1280177540583805], [], [1917780438163757],
    [1909697615504005], [], [2157539683454293], [], [494998161714461], [2057510308993053], [],
    [3047422850020645], [], [], [2227994624578133], [], [2138153608792437], [], [], [], [2694831143664341],
    [], [1226897077452805], [], [1788296646761749], [], [], [2834343111156637], [], [], [],
    [2223719025671981], [2868570987217085], [881644339202261], [], [], [1914979001708797], [2356821831838325],
    [], [], [2214653196430317], [], [296203353009077], [], [1648074797191877], [], [], [], [2337402198342053],
    [2867527179858309], [2369039416046309], [], [2589110697411685], [119594910766957], [], [], [], [],
    [1126893493226997], [992752275261141], [], [1616431044858285], [], [2003710281666645], [],
    [1201205912273365], [2549164716517317], [353495398970605], [114352932921485], [], [402395219786229],
    [968567868667157], [], [], [3184799341131973], [560990850802829], [], [1525420086346141], [],
    [2289097540866541], [3301410062168405], [2674471580707517], [], [], [700536782478189], [], [],
    [1756966273510125], [941739287950781], [], [2306048680428293], [], [], [328653966301373],
    [712529231807165], [], [3150731482712845], [58763079888637], [], [], [1307481328544061], [],
    [1328891257880805], [], [], [], [1404964690435781], [], [3253544924895597], [], [], [], [231606017100629],
    [], [463950715909309], [868608137651533], [], [], [], [], [], [], [322277108608661], [2577253214190077],
    [], [867234622147613], [], [41259948511269], [370098715311349], [], [2367378740820413], [], [],
    [2292824672345885], [], [1856109742750413], [], [2115862673148789], [], [], [2170206439350333], [],
    [1002149362973293], [1222133683799101], [778677474789885], [1056639228719653], [], [], [],
    [3153658029684125], [443294480148957], [], []]

private def double1 : List (List ℕ) :=
  double1Part0 ++ double1Part700 ++ double1Part1400 ++ double1Part2100

private lemma double1_ok : rows true 1 (sieve 10467) double1 = true := by
  decide +kernel

private def double11Part0 : List (List ℕ) :=
  [[], [], [4737425193679], [], [6336398068615], [7276513064287], [], [], [], [], [3043657754303], [],
    [3505401624735], [], [1357638966319], [8872661568111], [9586010280159], [], [], [603482575895],
    [1961303893415], [2587724651951], [], [], [], [5416893488135], [3979810896647], [], [10763549851655],
    [3625634746863], [], [], [710781288031], [], [12428948527967], [4640826068863], [], [], [12686747621343],
    [6770172890935], [3224774673319], [], [], [11343641010407], [], [426400673583], [], [8618451546095],
    [12439568098935], [], [12185824245391], [], [], [], [14405988650023], [], [6111831819903], [],
    [1033947736639], [4478305463999], [], [12220769199287], [], [], [], [583387663687], [13931587187111], [],
    [12121073563975], [], [13389984641463], [], [8608811615767], [2637810168439], [], [1659518671599],
    [9250450092127], [], [], [], [], [], [19833794863767], [], [], [20403208182887], [], [14980520913823],
    [19867994733695], [], [12075366080391], [], [], [], [], [], [], [5309831343879], [], [], [1317953599199],
    [4259401064231], [], [15412543140263], [], [], [2027082816079], [], [16197266412071], [], [4645694817039],
    [24386974685295], [19900993966103], [], [4988732859575], [], [14540132694967], [], [11657237982911],
    [4446107679495], [], [], [24993309935663], [], [15887094692647], [], [], [24440220510039], [], [], [],
    [21452513466439], [27972837141807], [18199086062023], [], [14637664850455], [], [9231174187063],
    [3967672004287], [], [554650271423], [], [], [11161620102727], [], [2801032948159], [], [], [],
    [19983340292215], [8414293265535], [], [16280757693079], [], [32074944430695], [], [1665043415871], [],
    [34406877272767], [], [], [], [32582574247863], [4644878474799], [], [8649394516279], [34316830446167],
    [], [], [19432934334215], [23294889354519], [], [], [33423952969991], [], [], [38615729664599],
    [35334796251999], [21855055084119], [16514822823911], [25549432328983], [], [], [2601047676631],
    [15095397407], [], [], [7943207448823], [], [], [29306695729743], [], [10910391620743], [9876710196167],
    [], [], [7453223396519], [30888233415679], [], [32446421898855], [], [5156619448335], [7861612882679], [],
    [47083422568719], [], [28018906348991], [], [], [], [36018189542975], [], [39244170553951],
    [7168849026967], [], [34496244173271], [], [], [50702660484927], [], [43173039831], [], [33707242781239],
    [], [50843869768943], [8287539622983], [], [], [41228918397495], [], [27230485211383], [],
    [56451227340535], [], [], [], [23416889038591], [18295114756071], [], [28812204986967], [11477318488327],
    [15305272317375], [], [19218125117775], [43534765386927], [], [491979981295], [63548477519575],
    [2789624199743], [], [27938059980535], [], [25414533259223], [], [21588694374439], [], [36709681574263],
    [], [], [], [], [37878159807591], [7216138051191], [], [], [], [55504993363095], [], [14811622310567], [],
    [], [], [34432474105039], [55328478538415], [49860299527687], [], [25850731307831], [], [12989927996015],
    [], [45246812288831], [], [], [13778906996791], [], [], [], [], [47569652092759], [40838906890479], [],
    [], [64538797568255], [42787610471623], [], [74830447529815], [], [50190568518639], [], [41389716721583],
    [42532211833823], [], [55799787316055], [], [16384437255135], [], [81544921178503], [], [12585262419519],
    [], [], [], [30540416986719], [], [13737521575623], [2114146415967], [], [], [11849750617631], [], [],
    [67290831331071], [], [20901091240735], [], [], [63468961029319], [61294568110207], [], [], [],
    [46365954539967], [30883237260503], [], [42321506138183], [], [], [3463601119943], [], [12848523895255],
    [], [], [], [], [65865337052479], [27992031803711], [], [93727614516903], [], [103527160658255],
    [26554911778639], [52861453554815], [], [45999279834247], [], [5341323449983], [], [79746675555039], [],
    [17092654147007], [], [], [10980523259159], [108251116244703], [], [], [51619768460287], [], [],
    [83492882138319], [], [32378468911463], [74546157604959], [], [11332819363815], [21667804987247],
    [22155464110727], [], [], [], [], [], [3528879356551], [13570974268879], [], [8570691763975], [], [], [],
    [89149838713647], [], [103689024320943], [110700358734671], [], [78901080456719], [], [], [],
    [55813674381071], [80736193629719], [], [54852342208303], [], [105328196251799], [], [56303975736111],
    [8376527049791], [], [65343729480767], [], [124466701086647], [28588141988727], [], [], [96602662951703],
    [49594746583919], [], [59046426395655], [], [], [93677783621127], [46554011510943], [5954087585967],
    [5570257116735], [124016197012223], [], [], [], [], [], [121234743846943], [58930199325247],
    [79696680260655], [], [], [125958490618887], [], [], [145254270801247], [], [25404728550015],
    [72336208652839], [], [], [], [139005792614023], [], [], [], [], [90797010641223], [], [66190280688895],
    [102867400877167], [], [], [], [91403252238191], [92585000991271], [3305849652143], [151790107963287],
    [83271522441119], [], [], [59051297899135], [39812915865967], [108845361747911], [], [], [8012863703183],
    [], [131913962255039], [64817891039823], [], [], [51096454007063], [], [], [], [158416289742623],
    [144715212325319], [103838672415175], [], [], [], [88234681220391], [89356107434935], [],
    [169634863147959], [43025441054207], [], [], [50673439004431], [], [2032676851007], [], [], [],
    [19498884934983], [156177341250999], [], [134215815518175], [], [109386794713031], [], [140798592925975],
    [], [48707399760263], [], [112565241140663], [176346158824527], [109436142282143], [], [], [], [],
    [125419910193535], [181337007151135], [], [138787031853679], [], [29571528776039], [88427735173231], [],
    [], [], [184372002632887], [], [72229297299015], [122968003476295], [118993309735551], [178354585312991],
    [], [], [124620542850775], [204194115437919], [173861299772879], [], [], [160225816694919], [],
    [57137027379423], [102451537553959], [7777447424647], [50496735203927], [50136175331479], [], [],
    [139882750554095], [], [70620145103135], [], [], [70296113185087], [], [], [39147144336767],
    [113213999747735], [], [197939295570407], [65876410456895], [], [524569023047], [173864432318743], [], [],
    [], [], [91283260467439], [], [], [184888260189727], [], [206607332116415], [207289040754039], [],
    [56294465019287], [], [], [144704899329591], [], [], [], [118684202689503], [], [], [61916825635895], [],
    [210933684096047], [74998610153767], [], [25879999761815], [], [], [], [], [6258607794295], [],
    [180726221899159], [69129637403895], [103460512828503], [], [], [], [156288958077223], [170131671132575],
    [], [], [65594868931591], [159199558773895], [], [168969702832087], [], [], [129930923542775],
    [124332775868895], [], [], [67956499572191], [167940226095199], [], [19551774398159], [51267572918623],
    [20854620558743], [], [143547651099831], [53246583436983], [], [], [8190834196583], [238235550664271], [],
    [], [], [], [246633317405583], [], [238156807970695], [54140167012959], [], [211181173611607], [],
    [190439253853287], [], [196485739230959], [], [195283277057543], [255834348461383], [], [167579980369567],
    [], [], [188638639974847], [], [], [], [282337098755351], [115473326225375], [255568142551671], [], [],
    [], [57141408863647], [111219267067191], [], [59693593925495], [72824754081959], [], [232911000521359],
    [25288557696167], [], [], [215531639220511], [19750563035943], [], [], [], [], [82093240447735], [], [],
    [], [102698073164735], [], [], [44090696175119], [], [170421504774303], [194807709616495], [],
    [148899926585583], [267775011901367], [], [], [243118301650311], [], [175698995902863], [208268821893599],
    [58050288262671], []]

private def double11Part700 : List (List ℕ) :=
  [[], [94090119971095], [164694685135959], [], [], [], [], [200979894844951], [10496750642951], [], [], [],
    [84067055733463], [], [17608805763247], [], [], [157659472694671], [], [], [147020462353215], [],
    [10015375127183], [111930047191583], [], [141114466197631], [], [229994614799407], [], [62938854382039],
    [], [216682660293935], [], [11835174478839], [], [279353076328759], [], [], [270117616354015], [],
    [3360272042063], [128120961139967], [], [], [330150799178087], [209773400734439], [212014564387071], [],
    [105319180202239], [], [], [317390600178263], [245762047980231], [44918178527143], [], [],
    [21409221805527], [264304332294831], [3003633300807], [], [209874336331399], [], [349349211408991], [],
    [], [361912305078295], [], [178351857343911], [134938485008703], [293085342838679], [256921713424351], [],
    [44418516593239], [], [78968989655839], [], [], [11187184235135], [336449191327135], [],
    [348759745356207], [], [], [46270160355831], [], [], [53275605513647], [382166864428527],
    [78549198829687], [], [], [284811119630943], [], [193137250775167], [], [355680532347279], [],
    [326122769016047], [], [], [274780515760295], [], [], [], [], [206050012964407], [13158011839439],
    [170859665916463], [], [], [99562576159199], [319750020105031], [], [64061796172919], [],
    [139107104633199], [], [184554245283463], [259204564950343], [], [], [230142776745255], [],
    [195104219289535], [], [46192763622815], [], [351512820822175], [60488065997687], [171488928256439], [],
    [], [], [371176934995047], [], [], [214887455676071], [386295156095463], [], [], [323131018624935], [],
    [], [229753691035847], [], [141170937286727], [], [], [309471293560719], [296287731851543], [], [], [],
    [405589771215359], [], [], [404761051586863], [120329520332423], [272235428486167], [17574368026983],
    [249882380245447], [296282049555439], [6841939628247], [], [], [320901630420055], [], [344821266640231],
    [261018731738519], [158633846172751], [454671982409735], [], [], [], [321474654107071], [100871286787255],
    [], [], [], [187788664079719], [364730852675439], [], [153255707008855], [], [], [], [206323141784023],
    [5282294625975], [], [], [], [30204209618847], [8593808795711], [], [266032581645295], [],
    [408266596533207], [43444756400127], [101785460779287], [], [212385217754167], [], [], [312617454376471],
    [], [], [], [406716076931503], [], [352522405664103], [], [167122964063215], [342992768189951],
    [123761424319335], [], [], [298308796050919], [], [52320115536183], [], [419854372685775], [], [], [], [],
    [169537452676175], [309678837593999], [102433144399535], [], [], [91452911516823], [], [],
    [155270560587463], [240924975794975], [], [], [374143227091479], [59998424035135], [], [], [],
    [507298536117343], [], [475176081840407], [], [], [475272645080847], [], [450582389300783],
    [106716507241959], [], [157521285641327], [], [201094795378935], [], [526929574184807], [], [],
    [290966509918439], [], [269767410020975], [], [], [519903623153087], [151890260929783], [],
    [340506777244063], [], [538267415963735], [382728083807887], [], [], [], [], [], [371608827295775], [],
    [181438515336783], [], [561451544394415], [], [347318366433471], [], [144902047346703], [274153384897591],
    [], [22505360589143], [530385123059559], [], [47961592196703], [354670593021671], [], [344914135339367],
    [], [], [], [], [60080731927271], [], [334571291155503], [], [346336056424511], [134549075905319],
    [194299955132695], [], [], [217229626618863], [], [], [364896564351591], [], [137553220788455],
    [236785081564223], [295464985781495], [], [217471813518111], [], [43134414559911], [], [437448773758463],
    [], [], [], [], [], [488620327749007], [], [], [384929880916727], [320448562623383], [187927553651647],
    [2694823670951], [], [], [], [49630952667071], [502506179719535], [], [23446862701863], [217729117731191],
    [249997393418503], [], [189456640423839], [], [], [442525533723815], [], [207083803558735], [],
    [172115629222967], [], [], [240668632141703], [], [197870607940535], [], [], [500919575573871],
    [79191076906191], [], [], [], [], [], [160999318469583], [42720022541271], [], [459221911464287], [],
    [57741415757567], [], [560047014994871], [], [438260373762615], [382015862996823], [362922110634303],
    [360083479769191], [592413003065127], [], [273499503832663], [], [115169016977199], [470268188523615], [],
    [], [364595346198191], [], [278926470421583], [], [], [], [566532052855887], [331112650624551], [], [],
    [], [], [], [], [138934537892335], [], [453230535270215], [496670641207095], [], [], [], [],
    [357324950384503], [246422919908759], [460368631364879], [], [], [], [173827494693215], [147837988192431],
    [117280110581695], [], [], [], [141665143234775], [391496656010927], [263502160328343], [632110427624287],
    [], [220304525255671], [], [], [388848949626303], [], [], [276894036621543], [605849352104127], [],
    [517407830502111], [], [], [], [], [471230287884807], [], [14581841123359], [458489437943031], [], [],
    [609262137880847], [], [], [530803504058967], [67432056044279], [], [], [320641407872007], [], [],
    [20254195346111], [], [], [103360264290631], [221822152138375], [], [], [408866764752575], [],
    [473734106255567], [437579015680015], [], [160899300071431], [193390272557551], [139961426078015], [],
    [260859786657623], [213230132545239], [], [24706153645239], [231051534286719], [282641038824247], [],
    [590054338970599], [], [111763747370103], [769315243004663], [], [703671027750655], [], [116037016044407],
    [], [69650049876679], [91500266563879], [507062845054463], [], [], [755374335249239], [83415899378607],
    [], [479854101734983], [513587286090303], [], [671120727482735], [], [25629249854407], [],
    [254272065737871], [], [719135147371007], [44588331194151], [], [], [], [75943261782111], [],
    [650540091142343], [184159267366023], [168221297857471], [], [], [], [410344494714671], [],
    [640461969281391], [526789070088511], [], [123618601028303], [], [223018045309359], [], [], [], [],
    [329431211104551], [], [165489767127663], [99875460076367], [], [802530269600855], [], [],
    [600195265843879], [283776822669791], [], [], [368891679706735], [], [736178137455543], [],
    [499796329224839], [], [], [367014275017199], [741655747157519], [543204683211063], [], [], [],
    [425962228609375], [], [274730894729919], [], [], [], [609922485391943], [], [693580366528663], [],
    [718796812709223], [], [839476496494583], [592512356890151], [695940814616759], [], [], [],
    [214790921522831], [649150002488623], [829802283309767], [], [672871958134039], [], [], [453016311252671],
    [], [300011505450719], [], [], [365226504512999], [262472912471279], [], [712667060979639], [], [],
    [605837751311231], [], [], [], [279789748447303], [], [848228472526007], [315522718019031], [],
    [169285717566703], [], [], [267523049840903], [], [], [343529738930951], [557119086243095],
    [153721526251999], [], [], [812865004217055], [], [], [687006249850647], [], [269662620903415], [],
    [376276753536239], [], [], [462827392310183], [745173400903671], [526457967090303], [], [253087082272391],
    [], [], [15456370090223], [], [], [], [172088230908663], [250867569514903], [342617801519839], [], [], [],
    [833704732257367], [], [295236558060727], [535948879993999], [], [1215022107599], [167284341117351], [],
    [838862856776143], [], [443498170563951], [], [599019196504543], [944785510961239], [864357968937791],
    [461250829613887], [681084815320055], [], [313731972388327], [], [367898578590423], [], [186929334762855],
    [], [481342287503535], [], [], [], [1004481305644255], [], [283993895770919], [], [248650241096599],
    [728836547738519], [269742039104695], [784720627729247], [921355459327007], [], [], [290984080974583], [],
    [], [], [], [12961492661935], [], [], [632675758133431], [], [314716161224183], [232554248679983], [],
    [424703679846183], [], [901237808096583], [316621569874055], [], [], [], [215331082251015], [],
    [897544037282247], [381255295131863]]

private def double11Part1400 : List (List ℕ) :=
  [[901477529434271], [], [355853874117647], [93624540097703], [], [21254671848567], [], [],
    [866597327469039], [], [], [], [37362092005055], [886253339508423], [], [1022715219082415],
    [381889895023391], [], [], [784272431606439], [857936683498151], [], [968751860438151], [],
    [19655284117327], [], [648219091414935], [490630972785463], [], [597137406121591], [259662325782935], [],
    [503926914802783], [], [430685166335063], [994566041248807], [], [698789269625151], [], [], [],
    [100288576390623], [], [245314278096039], [420664907142367], [], [463544355676559], [], [277973656659495],
    [], [465615879638087], [], [], [894766203789519], [], [], [723703660293431], [], [], [812028597359671],
    [], [], [192875615576927], [956385448461855], [], [], [709224486902623], [1133714035493287], [], [],
    [1065980576663175], [272016766602551], [743030753763087], [], [], [], [1009417146358815], [], [], [], [],
    [330002350056167], [], [], [8677937208951], [], [389414161574455], [762254325592031], [224328724224127],
    [1039500129316143], [85662434376431], [6876319490543], [], [], [973154097413287], [], [1114818924771639],
    [], [], [231933641081455], [], [], [], [], [554215274762015], [671410492872591], [], [820645589411287],
    [605426156637615], [], [140137301764983], [], [], [1056195450301183], [], [], [], [], [],
    [620290551297535], [], [359162298882399], [837345053862295], [], [545376593955007], [], [194471489423455],
    [181021867352863], [530947504648287], [], [], [], [814502598043007], [821893155657895], [],
    [656996725226943], [], [229159276788615], [], [1141620798186335], [207625604522391], [225318485934335],
    [], [828760600059391], [], [], [], [4312835990823], [329833666441439], [1033625243700663],
    [230738998829639], [], [212741408519527], [], [1135787494558519], [], [], [], [781023373329671],
    [384871218429879], [795161667308895], [], [1215199721833919], [], [925573905815303], [],
    [779164012856759], [], [644001149228615], [], [], [78721353845447], [], [], [], [693774193904151], [],
    [861475124143527], [], [463611888538119], [], [681143706643895], [], [50077767005367], [], [], [],
    [868765091570263], [178554748381439], [], [982878060054231], [698145435677975], [229327339143335],
    [543663745344079], [], [], [634474841303911], [1139173572729071], [897618593023143], [],
    [959932656095479], [98501459477567], [], [779091769190927], [], [], [1303129585875927],
    [1245892414127871], [], [], [], [868721115975439], [78578164138647], [], [], [475820042664599],
    [774806574342687], [], [1084386694995215], [], [], [62894210658863], [], [], [1289026493904847],
    [160368759611863], [], [1330706948690311], [], [], [1093830014257111], [220523186297623], [],
    [1294880318224951], [671296526879663], [], [467864523236263], [], [1220835657027663], [], [],
    [691003998730191], [], [585385835188647], [554283626262271], [], [], [111208509587887], [],
    [184122709967335], [650771021169727], [], [1075572631960399], [758814566939287], [], [1027828230162023],
    [], [1083072812200935], [], [908217606159751], [], [], [], [975032389909919], [], [196142044704311], [],
    [], [], [372948080104935], [214593118493087], [126975986874463], [1218510517286247], [],
    [345375682023839], [], [1128340663694599], [], [], [1359070408888839], [966872259004391], [],
    [990512211116039], [], [], [789452150725423], [698047279420399], [], [940174474293935], [],
    [886705320300175], [1282670643400487], [], [356764534873543], [316045758980831], [], [829107833918199],
    [], [], [], [34722527892807], [], [859113153032151], [], [1146640348671775], [], [], [1300240764814351],
    [], [158869833720471], [88122285266055], [403751301587143], [], [], [], [987155242266983], [],
    [138879452981799], [], [], [358558083697271], [], [368684127645679], [], [], [593129609933871], [],
    [779649164423463], [797226511590183], [], [], [115823960654247], [31052780052271], [345879638784055], [],
    [], [89375899912295], [], [309366000731759], [1023582503389255], [], [1224315895606495],
    [875580106292631], [], [294538394185663], [25102680265711], [], [], [719839565262191], [],
    [763964938370807], [], [475130029004543], [], [], [1578651569069727], [1528481247089495], [], [],
    [1327207676388863], [465749512291223], [924636119379439], [361190632787143], [], [1273835569029999], [],
    [1545011698484383], [], [], [1290419550291791], [], [], [394896933857607], [318781633701935], [], [], [],
    [143250154622319], [], [735216290018167], [1425369769828079], [], [1512325204766711], [21500736499511],
    [], [], [299894734256263], [721776879860711], [], [], [585665294611575], [311845206600535],
    [810093150405887], [76090536539671], [], [], [797112171396631], [1060868218559439], [], [],
    [1370537630560159], [], [], [936280968333959], [377629456247343], [834900400387303], [],
    [493176902598631], [1631240252489207], [], [1268379165279287], [1373268164043767], [], [489473800604519],
    [], [27081403315487], [901431093012735], [], [], [], [531671038730607], [], [1313562126027479], [],
    [992155040937399], [], [], [131851473100983], [], [1178863133113727], [1687953522969503], [], [],
    [639633242914207], [], [143491929148671], [], [886872230252399], [], [], [952150479068463], [], [],
    [1075311552857071], [], [44469522969063], [], [], [1599034415396599], [1241888709896175], [], [],
    [1701966973553759], [], [638156796054431], [], [], [522044989313935], [], [314811201826631],
    [550738314028215], [1285503615483855], [], [], [236872032722503], [], [1116619266589207], [],
    [1756567870798599], [], [], [53466436935911], [867628299221519], [], [], [], [], [1318970915720951], [],
    [447797664730079], [1132524087324551], [], [711969595765679], [], [], [], [852892937306927],
    [503751642520551], [], [189302593771919], [], [], [], [569097063775743], [], [463917418256575], [],
    [770985283599359], [292913120845791], [1052642107787191], [1765634167167471], [], [1480084577925775],
    [1640000159348823], [1407209831101247], [1670635694899687], [], [], [], [375831987112487], [],
    [13903697614015], [], [], [1785373255851527], [112596132040271], [], [], [], [], [], [1023406831418607],
    [], [], [], [83366495489567], [1472034427622015], [], [], [508239596179535], [672477483438543],
    [1666145668170023], [984909388735767], [], [1343260518979375], [], [1089413073736335], [],
    [152654389876855], [], [1093735590694127], [], [1774025564887967], [1696923417450847], [1795887211686727],
    [], [], [], [256361327585919], [], [297459935477143], [], [], [888953754481831], [], [],
    [325044632351087], [], [80933000229423], [1416560478504895], [1735976009536831], [1767886461123207],
    [43169745490135], [], [707667315180647], [], [337836998156815], [1181892764395671], [], [], [],
    [1756773076976511], [1104512324579719], [], [], [1101688902306711], [], [1914422066986855], [], [], [],
    [1757480243013743], [], [], [288646936183735], [128608031168231], [579049331026591], [], [58911961490847],
    [], [], [1351896756046399], [], [367809959519679], [1271018416863495], [223599571794511],
    [874617052600639], [], [119559906617759], [], [], [442163181822127], [458642876992719], [], [],
    [1455351281875455], [], [], [1633158530995703], [873231016184271], [1101087448282279], [],
    [360677189084239], [1041635217608599], [], [], [1362936026658223], [], [735933766318215],
    [1854703153122335], [], [], [1048114216982143], [], [], [], [], [], [334760878198263], [306479689147631],
    [], [], [972863407034039], [138684252660511], [2044975134486639], [346504353247191], [1245310572018159],
    [], [], [], [], [1036462570839671], [], [250696221892847], [1007084622238967], [], [759289182343207], [],
    [], [], [1562787112634999], [252613874124351], [1849546162066671], [], [], [1828001128233159], [], [], [],
    [], [1652915020307295], [], [1937112556345671], [1435723114723847], [], [1888813479911567], [], [], [],
    [1809952865792783], [], [197188109421159], [1777165240494335], [], [729788455921383], [],
    [919309878841591], [1510446973069527], [], [729282559433399], [479836189857527], [], [],
    [1789982550705807], [92115163437415], [], [], [854048196565927], [], [1313891011382239], [],
    [1416624951334967], [26380649039911], [], [], [], [103415559180839], [], [], []]

private def double11Part2100 : List (List ℕ) :=
  [[1501088247398367], [435573270110887], [1573392948860463], [], [1471572018384887], [],
    [1392941609979183], [], [], [158665239789703], [], [1468339752020007], [2193021272624719], [],
    [1053180219915799], [], [], [881242238841319], [], [1579537923412783], [], [], [1085334208524471], [],
    [638139438797839], [32427942439359], [319229917429855], [], [], [], [83903557824215], [1264889126337815],
    [], [], [], [], [], [1826144093179719], [1222620444937191], [], [], [1002904271680055], [],
    [46049023917335], [], [550642618143407], [], [1833603214868239], [], [576812399229743], [],
    [496188183284559], [544727012630615], [], [], [992183985775727], [], [159177478275479], [],
    [1177740325023967], [1680431688055119], [], [], [], [1910679910566215], [2135130570562695], [],
    [2014316874995127], [1793161688724383], [], [], [384397076995655], [], [], [], [], [1208580880587807], [],
    [1991611211138615], [1467151625547711], [52955971862967], [], [768831943031071], [], [],
    [312833908156143], [1310005668445431], [], [201645607016727], [], [], [], [1144877233122167],
    [1146685651932903], [], [], [1086430448583367], [1080721594081975], [], [134668446770287], [],
    [1442345510806511], [], [556831408951711], [], [1377659378273279], [], [], [], [], [], [1875837884973783],
    [], [722864266376815], [132531342041055], [], [], [], [906858393989239], [], [187719931227687],
    [759388827343], [], [], [], [], [581622412069943], [], [2129295808748975], [], [705402467473175],
    [532872006785303], [1150535475391615], [181363312034791], [], [], [], [2057929648555791], [],
    [383849607526551], [309557795990231], [1438948533127143], [2133181306999991], [], [388926877141815], [],
    [], [989793644673623], [2402889526253095], [829236837836671], [441318822836527], [], [],
    [572950583261759], [], [1780948266712943], [], [], [1217256950746703], [], [], [843786362549367],
    [1143547132438959], [], [], [], [], [168451176481951], [1239367119478367], [], [], [], [],
    [762431222449287], [1891073151758311], [1900818854520647], [], [], [], [2399862619395359], [], [], [],
    [2240632672228935], [2421495599553911], [2116601145349687], [], [], [69373216774991], [2304433102200815],
    [1976502828383487], [], [423445148569663], [], [1103075642473983], [1563093050613247], [], [], [],
    [344079208701063], [65292554203007], [2477969934986727], [], [907188050214911], [], [2572199042529919],
    [], [879694316562039], [877251822996615], [909439401215959], [], [1068265504027279], [], [],
    [340754631263199], [645579622901295], [], [2287120264224071], [], [], [2577410626049159],
    [1359051493251591], [], [1753836907349719], [1331055197032063], [1912354866863159], [], [755732341119495],
    [], [], [2493824995566631], [2219383103527399], [], [], [], [], [1756433044024655], [2173402704366815],
    [175683930599607], [], [], [43543773535695], [2078092491956087], [], [1018666625270759], [], [], [],
    [369436809195767], [], [], [], [], [1254494975277319], [], [1151668102723655], [], [], [2497044716633143],
    [], [2706816930905415], [], [], [1880716999179287], [], [], [2425353124318927], [], [1721679197088423],
    [831605618408423], [2725821747077679], [], [], [2373090311671551], [1978008930710823], [],
    [2563091438533687], [], [1935184558883463], [], [612709789245319], [], [], [393391016749799],
    [537339887137247], [2261790077380175], [], [], [], [], [776155881705903], [], [], [1641325360838071], [],
    [], [769757167883807], [], [], [1288176301702247], [38671783693735], [1872429401767207],
    [676916115382919], [2335252189903351], [], [], [], [2353050882195711], [1427550753434959],
    [1453640851938071], [819809525930407], [184340352755263], [], [], [1280382271097695], [],
    [1284926664716119], [], [], [], [910055776620735], [506250408452311], [], [], [539086181191767], [],
    [36897393095671], [], [1335211500271815], [], [], [], [1831674202164407], [], [2732327423896383], [],
    [1630114976209775], [1893720987028727], [], [], [], [2417426166807791], [], [], [955354224048615],
    [1129832260853791], [], [789004452463335], [], [2493047914707815], [], [1360550744851191], [],
    [675241993558383], [854321358633599], [161116055793759], [], [2247680916637183], [], [],
    [1948140815054703], [], [], [], [2575126472561543], [2325935522580127], [], [], [2100732496790191],
    [2787800953404879], [], [], [], [1395907675932871], [1428475568324671], [], [], [885350594681255], [], [],
    [], [415487334683391], [2230362209930007], [], [735602357477711], [], [2075732987302679], [], [],
    [2903243728035535], [], [71273974137799], [316835170738343], [], [], [316863816255895],
    [1949091868288087], [468651737558135], [], [879928779371295], [2556104077123463], [], [], [],
    [843364317722559], [], [655130593717911], [2099288092457687], [], [1952284465276655], [1875488439256743],
    [], [271441032137999], [], [], [], [1362878727849383], [], [71178431695647], [], [1559586337356319], [],
    [2298936452471039], [], [2501283127727095], [], [2306549279321439], [], [], [1566783857483599],
    [152887874228703], [], [], [], [1708319129113775], [], [], [], [], [1949678386932695], [1466264097443591],
    [], [2041220339569967], [], [63772950553959], [905686011564255], [1355540303415535], [883111459669687],
    [], [], [2040525103048431], [99712392560863], [], [], [], [], [250063509490791], [], [2737549921427663],
    [25577275061623], [2318113815822559], [], [1311538175108591], [2922754525472911], [], [], [],
    [1467684877709879], [], [2507578799133407], [1406984803601599], [], [2039336689438975],
    [1939468788527591], [], [1449493014849487], [], [2259802465672839], [297957095813159], [],
    [1560073523190055], [], [], [2083520722554879], [], [1056744221409743], [], [], [], [679563938811343], [],
    [615813380359063], [], [340148978129687], [], [], [2081711963970791], [], [], [], [1766117476887063],
    [2342047447971607], [3202788134633975], [], [], [1512345006035855], [3100930483360527], [], [],
    [1498208494613351], [], [3258236883099847], [], [1761072221784287], [], [], [], [2731648127812959],
    [1980663378667167], [3040658263265871], [], [2143311169941399], [1315544018436527], [], [], [], [],
    [2480412076420911], [988088027655615], [], [1217774216253895], [], [2154062484469143], [],
    [3253095459070799], [1465423042616503], [564658179378823], [1257882262136335], [], [1093210313661647],
    [649222982992015], [], [], [1645283363479783], [2830276091947671], [], [57773462906631], [],
    [1703863141105303], [2721756553617975], [2529159273661151], [], [], [972122673182335], [], [],
    [2473369543136215], [241532737302919], [], [1732454955282399], [], [], [235130236355031],
    [1062617469883919], [], [763166171238175], [646393878775007], [], [], [794145983081279], [],
    [1014544321860599], [], [], [], [1828670008835799], [], [1629526610969087], [], [], [],
    [2547666188106919], [], [1670447606067607], [2681073646387839], [], [], [], [], [], [], [91124788859823],
    [703163362910111], [], [2612680102003247], [], [453859433623959], [603821037734815], [],
    [1743596419476519], [], [], [883400240006007], [], [3014047306386583], [], [2367754125844407], [], [],
    [2931096772971951], [], [541568496447767], [2955649930586519], [1565907219577711], [1106456832123551], [],
    [], [], [3019548696221287], [1355351579240279], [], []]

private def double11 : List (List ℕ) :=
  double11Part0 ++ double11Part700 ++ double11Part1400 ++ double11Part2100

private lemma double11_ok : rows true 11 (sieve 10467) double11 = true := by
  decide +kernel

private lemma obstruction {p q r c : ℕ} {square : Bool}
    (hp : p.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r) (qr : q < r)
    (pl : 1067 ≤ p) (pu : p < (if square then 22000 else 1455)) (hc : c = 1 ∨ c = 11)
    (hn : coeff p square * (q*r) < 10^21)
    (h : modulus p square * (q+1)*(r+1) = 4*(coeff p square * (q*r) + c)) : False := by
  obtain ⟨ws, good⟩ : ∃ ws, row (coeff p square) (modulus p square) c ws = true := by
    cases square <;> simp at pu <;> rcases hc with rfl | rfl
    · exact rows_sound single1_ok (sieve_mem hp op pl (by omega))
    · exact rows_sound single11_ok (sieve_mem hp op pl (by omega))
    · exact rows_sound double1_ok (sieve_mem hp op pl (by omega))
    · exact rows_sound double11_ok (sieve_mem hp op pl (by omega))
  let a := coeff p square
  let b := modulus p square
  have bp : 0 < b := by unfold b modulus; split <;> positivity
  obtain ⟨u, hq⟩ : ∃ u : ℕ, q+1 = 2*u := ⟨q/2+1, by rw [Nat.odd_iff] at oq; omega⟩
  obtain ⟨v, hr⟩ : ∃ v : ℕ, r+1 = 2*v := ⟨r/2+1, by rw [Nat.odd_iff] at or'; omega⟩
  have hdiv : a*(q*r)+c = b*(u*v) := by
    rw [hq, hr] at h
    change b*(2*u)*(2*v) = 4*(a*(q*r)+c) at h
    linarith only [h]
  obtain ⟨w, hw⟩ := row_sound good bp hn ⟨_, hdiv⟩
  have he : 4 * ((a*(q*r)+c) / b) - q*r - 1 = q+r := by
    rw [hdiv, Nat.mul_div_cancel_left _ bp]
    have hs : 4*(u*v) = (q+1)*(r+1) := by rw [hq, hr]; ring
    rw [hs, show (q+1)*(r+1) = q*r+(q+r)+1 by ring]
    omega
  apply no_square (w := w) qr
  rw [← he]
  exact hw

private lemma single {p q r c : ℕ} (hp : p.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 1067 ≤ p) (pu : p < 1455) (qr : q < r) (hc : c = 1 ∨ c = 11)
    (hn : 1824075*p*q*r < 10^21)
    (h : 3644732*(p+1)*(q+1)*(r+1) = 2*(1824075*p*q*r)+2*c) : False := by
  apply obstruction (square := false) hp op oq or' qr pl pu hc
  · simpa only [coeff, Bool.false_eq_true, if_false, mul_assoc] using hn
  · change 7289464*(p+1)*(q+1)*(r+1) = 4*(1824075*p*(q*r)+c)
    linarith only [h]

private lemma double {p q r c : ℕ} (hp : p.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 1067 ≤ p) (ql : 1067 ≤ q) (qr : q < r) (hc : c = 1 ∨ c = 11)
    (hn : 1824075*p^2*q*r < 10^21)
    (h : 3644732*sigma 1 (p^2)*(q+1)*(r+1) = 2*(1824075*p^2*q*r)+2*c) : False := by
  have pu : p < 22000 := by
    by_contra! ph
    exact (by decide : ¬1824075*22000^2*1067*1067 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ph 2)) ql) (ql.trans qr.le)) hn)
  have hs : sigma 1 (p^2) = 1+p+p*p := by
    rw [sigma_one_apply_prime_pow hp]
    simp [sum_range_succ, pow_two]
  rw [hs] at h
  apply obstruction (square := true) hp op oq or' qr pl pu hc
  · simpa only [coeff, if_true, mul_assoc] using hn
  · change 7289464*(1+p+p*p)*(q+1)*(r+1) = 4*(1824075*p^2*(q*r)+c)
    linarith only [h]

private lemma small_tail {p q r i j k t : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 1067 ≤ p) (pu : p < 1455) (pq : p < q) (qr : q < r)
    (hn : 1824075 * p^i * q^j * r^k < 10^21) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (h : 3644732 * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (1824075 * p^i * q^j * r^k) + t) : False := by
  have su : i+j+k ≤ 4 := by
    by_contra! large
    have h₁ : 1824075 * 1067 ^ (i+j+k) < 10^21 := by
      rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pl i))
        (Nat.pow_le_pow_left (pl.trans pq.le) j)) (Nat.pow_le_pow_left (by omega : 1067 ≤ r) k)) hn
    exact (by decide : ¬1824075 * 1067 ^ 5 < 10 ^ 21)
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) large)) h₁)
  have even : 2 ∣ 3644732 * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  obtain ⟨c, hc, rfl⟩ : ∃ c : ℕ, (c = 1 ∨ c = 11) ∧ t = 2*c := by
    by_cases ht' : t = 2
    · exact ⟨1, Or.inl rfl, ht'⟩
    exact ⟨11, Or.inr rfl, by omega⟩
  have opts : i=1 ∧ j=1 ∧ k=1 ∨ i=2 ∧ j=1 ∧ k=1 ∨ i=1 ∧ j=2 ∧ k=1 ∨
      i=1 ∧ j=1 ∧ k=2 := by omega
  rcases opts with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simp only [pow_one, sigma_prime hp, sigma_prime hq, sigma_prime hr] at hn h
  · exact single hp op oq or' pl pu qr hc hn h
  · exact double hp op oq or' pl (pl.trans pq.le) qr hc hn h
  · rw [mul_right_comm _ p] at hn
    rw [mul_right_comm _ p, mul_right_comm _ (p+1)] at h
    exact double hq oq op or' (pl.trans pq.le) pl (pq.trans qr) hc hn h
  · rw [mul_right_comm _ q, mul_right_comm _ p] at hn
    rw [mul_right_comm _ q, mul_right_comm _ p, mul_right_comm _ (q+1), mul_right_comm _ (p+1)] at h
    exact double hr or' op oq (by omega) pl pq hc hn h

private lemma gaps {b c e p q r i j k t : ℕ}
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pq : p < q) (qr : q < r) (bound : 2 ≤ c → b = 2 ∧ 1067 ≤ p ∧ c ≤ 5 ∧ e ≤ 3)
    (hex : ¬(b = 2 ∧ c = 2 ∧ 1455 ≤ p))
    (hn : core b c e * p^i * q^j * r^k < 10^21) (hg : t = 2 ∨ t = 7 ∨ t = 22)
    (h : sigma 1 (core b c e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (core b c e * p^i * q^j * r^k) + t) : False := by
  have cut {v : ℕ} (hv : v = 3 ∨ v = 5) (hd : v ∣ core b c e)
      (hs : v ∣ sigma 1 (core b c e)) : False := by
    have h₁ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs
      (sigma 1 (p^i))) (sigma 1 (q^j))) (sigma 1 (r^k))
    have h₂ := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hd (p^i)) (q^j)) (r^k)) 2
    rw [h] at h₁
    have := (Nat.dvd_add_iff_right h₂).mpr h₁
    rcases hv with rfl | rfl <;> omega
  have h₃ : 3 ∣ core b c e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _
  by_cases c1 : c = 1
  · apply cut (Or.inl rfl) h₃
    rw [sigma_prefix,c1,sig11_1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
  obtain ⟨rfl,pl,cu,eu⟩ := bound (by omega)
  have h₅ : 5 ∣ core 2 c e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (by decide : 5 ∣ 9 * 5^2) _) _
  have casesC : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases casesC with rfl | rfl | rfl | rfl
  · have casesE : e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases casesE with rfl | rfl | rfl
    · rw [sigma_prefix,sig5_2,sig11_2,sig67_1] at h
      exact small_tail hi hj hk hp hq hr op oq or' pl (by omega) pq qr hn hg h
    · apply cut (Or.inl rfl) h₃
      rw [sigma_prefix,sig67_2]
      exact dvd_mul_of_dvd_right (by decide) _
    · apply cut (Or.inr rfl) h₅
      rw [sigma_prefix,sig67_3]
      exact dvd_mul_of_dvd_right (by decide) _
  · apply cut (Or.inl rfl) h₃
    rw [sigma_prefix,sig11_3]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
  · apply cut (Or.inr rfl) h₅
    rw [sigma_prefix,sig11_4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
  · apply cut (Or.inl rfl) h₃
    rw [sigma_prefix,sig11_5]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _

private lemma cover_large {b c e p q r i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pl : 118 ≤ p) (pq : p < q) (qr : q < r)
    (bound : 2 ≤ c → b = 2 ∧ 1067 ≤ p ∧ c ≤ 5 ∧ e ≤ 3)
    (hn : core b c e * p^i * q^j * r^k < 10^21)
    (hd : ∀ u ∈ (core b c e * p^i * q^j * r^k).properDivisors, u.Deficient)
    (ht : 23 ≤ t) (hs : sigma 1 (core b c e * p^i * q^j * r^k) =
      2*(core b c e * p^i * q^j * r^k)+t)
    (h : sigma 1 (core b c e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (core b c e * p^i * q^j * r^k) + t)
    (hu : 9*t ≤ 8*(core b c e * p^i * q^j * r^k)) :
    Represents (core b c e * p^i * q^j * r^k) t := by
  have hdv : 165825 ∣ core b c e := prefix_dvd hb hc he
  have h2475 : 2475 ∣ core b c e := (by decide : 2475 ∣ 165825).trans hdv
  have mp : 0 < core b c e := by unfold core; positivity
  have hm := Nat.le_of_dvd mp hdv
  have sp : 9*(2*p+23) ≤ 8 * core b c e := by
    apply radix_one (q := p^i*q^j) (r := r^k) hdv mp
      (lower_size hi hj hk pq qr hn le_rfl le_rfl le_rfl le_rfl) (by omega : 0 < t)
      (A := sigma 1 (p^i)) (B := sigma 1 (q^j)) (C := sigma 1 (r^k))
    · simpa only [mul_assoc] using h
    · intro ph
      have h' := Nat.mul_le_mul (Nat.mul_le_mul (upper_one hp 50000 ph i)
        (upper_one hq 50000 (by omega) j)) (upper_one hr 50000 (by omega) k)
      linarith only [h']
  have cp := prefix_coprime hp (by omega) b c e
  have cq := (prefix_coprime hq (by omega) b c e).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := ((prefix_coprime hr (by omega) b c e).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have gp := (prefix_good (e := e) hb hc).mul h2475 hp.pos (hp.coprime_iff_not_dvd.mp cp) sp i
  have hl := Nat.mul_le_mul hm (pl.trans (Nat.le_self_pow hi.ne' p))
  have qu : q < 7200000 := by
    by_contra! qh
    exact (by decide : ¬165825*118*7200000*7200000 < 10^21)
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
    have p₁ := (bound cl).2.1
    have cm : 1824075 ≤ core b c e := Nat.le_of_dvd mp (prefix_dvd hb cl he)
    exact (by decide : ¬1824075*1067*1067 < 10^11) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul cm (p₁.trans (Nat.le_self_pow hi.ne' _)))
        ((p₁.trans pq.le).trans (Nat.le_self_pow hj.ne' _))) smallm)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i), sigma_prefix, c1, sig11_1]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (by decide) _) _) _) _

private lemma exclude {b c e p q r i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 69 ≤ p) (pq : p < q) (qr : q < r) (hex : ¬(b = 2 ∧ c = 2 ∧ 1455 ≤ p))
    (hn : core b c e * p^i * q^j * r^k < 10^21)
    (hw : (core b c e * p^i * q^j * r^k).Weird)
    (hd : ∀ u ∈ (core b c e * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  obtain ⟨pl',bound⟩ := restrictions hb hc he hi hj hk hp (by omega) pq qr hn hd
  have cp := prefix_coprime hp (by omega) b c e
  have cq := (prefix_coprime hq (by omega) b c e).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := ((prefix_coprime hr (by omega) b c e).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core b c e * p^i * q^j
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
    have upper := Nat.mul_le_mul ms.le (upper_one hr 100 (by omega) k)
    change sigma 1 m * (100 * sigma 1 (r^k)) ≤ 2 * m * (101 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq, upper, Nat.zero_le (m*r^k)]
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i)] at eq
  have hrep : Represents (m*r^k) t := by
    by_cases hl : 23 ≤ t
    · exact cover_large hb hc he hi hj hk hp hq hr pl' pq qr bound hn hd hl hs eq hu
    have hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22 := by
      by_contra! bad
      exact gaps hc he hi hj hk hp hq hr op oq or' pq qr bound hex hn (by omega) eq
    have hm : 2475 ∣ core b c e := prefix_dvd hb hc (Nat.zero_le _)
    exact small (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm _) _) _)
      (by omega) hg
  obtain ⟨s,ds,st⟩ := hrep
  apply represented_excess hw hs _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨ds u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩

end Bridge67

open Bridge67

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro tail xs ys h hpair
  obtain ⟨slot, hy, hl⟩ := h
  obtain ⟨⟨p, i⟩, ⟨q, j⟩, ⟨r, k⟩, rfl⟩ := List.length_eq_three.mp hl
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨pl, pl', hp, op, hi, pq, ql, hq, oq, hj, qr, rl, hr, or', hk, hnil⟩ := hy
  obtain ⟨⟨a, u⟩, xs, ha, s₁, rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨f, b⟩, xs, hb, s₂, rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨g, c⟩, xs, hc, s₃, rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨d, e⟩, xs, hd, s₄, rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  have hx := List.forall₂_nil_left_iff.mp s₄
  obtain rfl := hx
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = f := hb.2.1
  obtain rfl : 11 = g := hc.2.1
  have td : 67 = d := hd.2.1
  subst d
  obtain rfl : 2 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  by_cases hex : b = 2 ∧ c = 2 ∧ 1455 ≤ p
  · obtain ⟨rfl,rfl,pp⟩ := hex
    apply tail [(3,2),(5,2),(11,2),(67,e)] [(p,i),(q,j),(r,k)] _ hpair hn hw hdef
    exact ⟨.cons ha (.cons ⟨hb.1,rfl,le_rfl,fun _ => rfl⟩
      (.cons ⟨hc.1,rfl,le_rfl,fun _ => rfl⟩ (.cons hd .nil))),
      ⟨pp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
  have hn' : n = core b c e * p ^ i * q ^ j * r ^ k := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hi hj hk hp hq hr op oq or' pl
    (by omega) (by omega) hex hn hw hdef
