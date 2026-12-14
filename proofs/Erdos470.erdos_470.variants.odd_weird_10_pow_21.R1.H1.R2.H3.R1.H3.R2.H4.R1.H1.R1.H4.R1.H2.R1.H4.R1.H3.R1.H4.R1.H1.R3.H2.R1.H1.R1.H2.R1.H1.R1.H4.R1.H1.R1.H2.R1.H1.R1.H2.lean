import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1

-- Credit: @para1lel

/-
Excesses not represented by sums from 2475 must be 2, 7 or 22. Thus
131 and 137 must occur at least twice. Deficiency of the minimum prefix
times three free primes gives an AM–GM bound on their product, leaving
at most one square when the fixed prime is 127, none otherwise.

For a square among the four free primes, eliminate the product of the
other three by Euclidean descent. Otherwise expand the three largest
successors modulo 72. In the 127 case, the remaining product may span
several periods. The table checks each progression, excluding multiples
of primes up to 47 and of 941 (which is 5 modulo 6), and testing the
second prime and its successor. The other cases use Euclidean descent.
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

private def core (b c s e : ℕ) := 9 * 5^b * 11^c * s^e

private lemma prefix_dvd {a b c d s e f : ℕ} (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    core a c s e ∣ core b d s f :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ ab))
    (Nat.pow_dvd_pow _ cd)) (Nat.pow_dvd_pow _ ef)

private lemma prefix_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) : Good (9 * 5^b * 11^c) := by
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
  exact ⟨_,h₂,by rw [← hm]; ring⟩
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

private lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 11 < p) (b c : ℕ) :
    p.Coprime (9 * 5^b * 11^c) := by
  apply hp.coprime_iff_not_dvd.mpr
  simp only [hp.dvd_mul]
  rintro ((h|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma prefix_coprime {s p : ℕ} (hp : p.Prime) (hl : 11 < p) (hs : s.Prime)
    (sp : s < p) (b c e : ℕ) : p.Coprime (core b c s e) :=
  (base_coprime hp hl b c).mul_right (((Nat.coprime_primes hp hs).mpr sp.ne').pow_right e)

private lemma sigma_prefix {s : ℕ} (hs' : s.Prime) (sl : 11 < s) (b c e : ℕ) :
    sigma 1 (core b c s e) = 13 * sigma 1 (5^b) * sigma 1 (11^c) * sigma 1 (s^e) := by
  have hs : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  have hb := sigma_mul ((by decide : Nat.Coprime 9 5).pow_right b) hs rfl
  have hc := sigma_mul (((by decide : Nat.Coprime 9 11).mul_left
    ((by decide : Nat.Coprime 5 11).pow_left b)).pow_right c) hb rfl
  exact sigma_mul ((base_coprime hs' sl b c).symm.pow_right e) hc rfl

private lemma sig5_2 : sigma 1 (5^2) = 31 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig5_3 : sigma 1 (5^3) = 156 :=
  (sigma_one_apply_prime_pow (i := 3) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig11_2 : sigma 1 (11^2) = 133 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_3 : sigma 1 (11^3) = 1464 :=
  (sigma_one_apply_prime_pow (i := 3) (by decide : Nat.Prime 11)).trans (by decide)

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

private lemma deficit {s x p q : ℕ} (hs : s.Prime) (hx : x.Prime) (hp : p.Prime)
    (hq : q.Prime) (sl : 111 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q)
    {b d e f i j k r : ℕ} (hf : 0 < f) (hi : 0 < i) (hj : 0 < j)
    (hdef : ∀ u ∈ (core b d s e*x^f*p^i*q^j*r^k).properDivisors, u.Deficient)
    (lt : core b d s e*x^f*p^i*q^j < core b d s e*x^f*p^i*q^j*r^k)
    {u v : ℕ} (ub : u ≤ b) (dd : 2 ≤ d) (ve : v ≤ e) :
    sigma 1 (core u 2 s v)*(x+1)*(p+1)*(q+1) < 2*(core u 2 s v*x*p*q) := by
  have sm : core u 2 s v*x*p*q ∣ core b d s e*x^f*p^i*q^j := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (prefix_dvd ub dd ve) (dvd_pow_self _ hf.ne'))
      (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have xp₀ := hx.pos
  have pp₀ := hp.pos
  have qp₀ := hq.pos
  have sp₀ := hs.pos
  have pos : 0 < core b d s e*x^f*p^i*q^j := by unfold core; positivity
  have hd := deficient_bound hdef (dvd_mul_of_dvd_left sm (r^k))
    (lt_of_le_of_lt (Nat.le_of_dvd pos sm) lt)
  have cx := prefix_coprime hx (by omega) hs (by omega) u 2 v
  have cp := (prefix_coprime hp (by omega) hs (by omega) u 2 v).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) hs (by omega) u 2 v).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq] at hd
  exact hd


private lemma clean_base {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p) :
    Nat.Coprime p 614889782588491410 := by
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47
  intro h
  have drop (a b : ℕ) (small : b < 129) (pos : 0 < b) (h : p ∣ a*b) : p ∣ a :=
    (hp.dvd_mul.mp h).resolve_right (Nat.not_dvd_of_pos_of_lt pos (small.trans_le hl))
  have h := drop _ 47 (by decide) (by decide) h
  have h := drop _ 43 (by decide) (by decide) h
  have h := drop _ 41 (by decide) (by decide) h
  have h := drop _ 37 (by decide) (by decide) h
  have h := drop _ 31 (by decide) (by decide) h
  have h := drop _ 29 (by decide) (by decide) h
  have h := drop _ 23 (by decide) (by decide) h
  have h := drop _ 19 (by decide) (by decide) h
  have h := drop _ 17 (by decide) (by decide) h
  have h := drop _ 13 (by decide) (by decide) h
  have h := drop _ 11 (by decide) (by decide) h
  have h := drop _ 7 (by decide) (by decide) h
  have h := drop _ 5 (by decide) (by decide) h
  have h := drop _ 3 (by decide) (by decide) h
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma clean {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p) (m : (p+1)%3=2) :
    Nat.Coprime p 578611285415770416810 := by
  have ne : p ≠ 941 := by omega
  exact (clean_base hp hl).mul_right ((Nat.coprime_primes hp
    (by norm_num : Nat.Prime 941)).mpr ne)

private def start (i : Fin 666) : ℕ :=
  [0,0,7390410841,3426338047,21946634557,4895405443,0,0,
   14822842213,19968444715,37140763561,0,28720982029,15009589843,0,33366986167,
   0,7103452411,0,0,0,0,9850268257,40274625799,
   62203261189,15585992395,0,43300747759,0,0,55156208305,0,
   0,48894496411,22862365081,0,0,9572396227,0,58521644455,
   0,0,0,1131186319,49454558029,0,0,30232518391,
   1713505909,0,91626445369,0,4417286173,84904938595,9562005409,40233766471,
   0,0,0,17246687023,24198828781,0,0,0,
   47685996565,42945393115,0,60162015103,50319389629,94183957507,0,0,
   3033218533,0,116221591081,54907076047,0,0,83279608465,125042675767,
   23855037877,0,45397187449,65572846111,0,108389868451,0,4433942407,
   51707047813,54182028619,76575660745,0,13224931885,32761605235,32971425073,0,
   0,0,0,79866186943,134967519997,0,180934578049,23520649255,
   80591489317,0,0,0,152721229261,122398328851,0,0,
   0,186497969851,0,15561738079,0,0,10267840033,0,
   154643021509,0,86184285193,0,57630614893,51123987379,0,95658434071,
   0,93701167195,223858241881,0,33971348029,0,215795328193,33046845799,
   0,122002116139,0,0,0,0,161101088017,104655196855,
   94905540661,186089359867,0,0,47528074717,0,0,0,
   0,157702056907,0,152701468399,0,151448128243,42543604657,142731591511,
   42630144469,0,0,28734371647,146200662397,55394568643,0,20263318183,
   0,0,206810976745,0,0,81242566291,32016617041,0,
   0,284558605627,284376236857,233992614367,165037723933,0,0,0,
   276981845317,255907172107,0,104595104815,0,0,0,0,
   268384128277,34394658523,0,42019304575,0,58453321987,51748288321,195967118311,
   0,0,201204667177,0,25585301389,0,0,319171614007,
   339779922613,0,0,0,39466276957,343163228323,0,322210192519,
   0,0,265435295689,138865330543,339687197485,0,322144731697,357771256279,
   0,186510000667,0,0,0,63311665219,230820158593,0,
   289138122277,251612004331,294860041321,243894052879,0,267184286995,0,12762916471,
   0,0,343519759801,313294367839,164025152413,0,0,0,
   354924782533,0,72181512457,0,0,0,310845745009,253997589271,
   0,351304236379,190584048217,0,0,0,0,112732012135,
   352486399333,418825956139,0,291369995599,211683012109,69588012115,103663869457,0,
   278921246005,0,0,212145260959,0,15402288931,67071194209,0,
   0,0,0,243389469679,276862526893,0,0,0,
   406992094933,245111871643,130519841689,0,0,0,0,36659926951,
   0,316637445739,301341128425,367414911631,291077294413,0,402542173009,235786070263,
   0,0,0,463439734495,0,177949285987,247973712289,0,
   41387255365,36621796363,178926366601,0,0,446406483763,0,264095090071,
   367202908693,0,0,0,0,295309000195,0,343999910119,
   87877795813,0,43753112617,0,432556930189,377050028755,291702405265,16996244023,
   0,0,277919593849,286038328351,409170945373,0,0,0,
   0,93287911243,0,414759358063,0,276066750067,0,0,
   551030949205,104406480667,21793786393,0,0,0,25203299713,0,
   521116048165,0,320935735657,533701180687,0,416219374099,0,437036018551,
   282306706165,254814314683,0,0,3187169437,17270224099,521376332833,373984725703,
   0,170259122827,0,425460364207,0,0,137809925233,0,
   331287667861,0,0,3979793407,146579023933,255718519939,121623363265,0,
   0,305700274219,561152908969,207519490639,0,379844872531,124388800273,0,
   362730830389,0,286256986105,0,307627241437,631251774499,0,22989075463,
   447700788229,0,501412273993,0,461448840877,0,0,115628034391,
   0,0,0,151769665855,0,0,0,418550709415,
   580624386469,0,0,0,260431688269,461068189843,35614044241,0,
   543997753717,365242029883,0,0,0,0,302655446689,328944631111,
   13403303749,0,265311463561,253330099759,65620156909,345106330675,0,0,
   0,575365949659,135097718233,0,303866845885,685336238851,690162596161,0,
   0,541851426475,0,675524844751,41927617933,0,0,137550831415,
   403221021877,364000348795,0,515675961631,623224405597,0,215263892449,0,
   409634634373,332555508811,0,0,0,663362329459,16219213873,0,
   0,0,472219795225,0,251164200445,30517504579,0,0,
   236817801253,564802095595,0,0,501647613133,312119842579,0,721142165623,
   0,0,606076160953,320783951455,0,0,0,602767372231,
   0,697174669195,0,228522903727,126064177261,480258380467,0,0,
   56316925333,0,461662420057,445055764735,0,135060177283,0,394504022119,
   83722309477,0,540209935273,99218237263,0,0,0,153110618551,
   0,132975540475,487188714745,0,0,778671739171,722243710561,0,
   0,662577150667,515961277513,0,10917593005,0,438145489585,776785661527,
   501871062229,803530138267,0,637182965311,209463587965,799164362947,527368789249,0,
   0,0,356705242345,353817070735,0,0,411519993169,517415858935,
   0,0,777000907321,225071100127,788843546653,0,0,0,
   0,489716020747,0,0,0,106472442163,0,803841298327,
   0,64203439579,0,0,863732688829,0,798074315329,426409859815,
   387411701221,400680276907,0,815541043663,0,0,0,0,
   61159504309,236653733755,651602071417,0,0,823727767459,479671097569,887600270215,
   593534227333,0,0,0,0,526839582835,0,233132060887,
   0,0,551673787417,0,0,717128470339,132845063041,16333050919,
   0,0,96116575081,672802580239,842457808333,0,600262889425,0,
   69919828213,111918426811,0,0,449427325597,583593920227,0,0,
   360032398021,36109753483,0,10043153839,0,0,182364795505,310370955799,
   807670060693,0,30099147097,0,0,0,0,535823363431,
   248453000293,203064721963,961689861289,0,932869293325,723076967251,130523613457,0,
   0,242200806907,0,18914068639,301870124509,0,110216246113,476154207751,
   1010579091973,0][i.val]!

private def primeBlock (i : ℕ) := ((List.range 32).map (fun j => 133 + 6*(32*i+j))).prod

private def screen (x z : ℕ) : Bool :=
  decide (z < x^3 ∨ 10^21 ≤ 3457575*x*z ∨ ¬Nat.Coprime (x*z) 578611285415770416810) ||
    (List.range 68).all (fun i =>
      decide (Nat.gcd z (primeBlock i) < 129) ||
        (List.range 32).all (fun j =>
          let p := 133 + 6*(32*i+j)
          !decide (p ∣ z) || !decide (2*6860672*(x+1)*(p+1) ∣ 3457575*x*z+1)))

private def row (x u : ℕ) : Bool :=
  let b := 6860672*(x+1)
  let a := 3457575*x+34*b
  let c := 1+34*b
  let m := 36*b
  !decide (Nat.gcd a m ∣ c) ||
    (decide (Nat.Coprime m a ∧ u < m ∧ m ∣ a*u+c) &&
      (List.range 70).all (fun k => screen x (u+m*k)))

private lemma sieve (i : Fin 666) : row (133+6*i.val) (start i) = true := by
  revert i
  decide +kernel

private lemma split_index {p : ℕ} (pl : 129 ≤ p) (pu : p < 13100) (hp : p%6=1) :
    ∃ j : ℕ, 133+6*j=p ∧ j<2162 := by
  exact ⟨(p-133)/6,by omega,by omega⟩

private lemma expansion {p q r : ℕ} (hp : p % 6 = 1) (hq : q % 6 = 1) (hr : r % 6 = 1) :
    ∃ w : ℕ, (p+1)*(q+1)*(r+1) + 72*w = 4*(p*q*r+1) := by
  obtain ⟨a,rfl⟩ : ∃ a, p = 1+6*a := ⟨p/6,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q = 1+6*b := ⟨q/6,by omega⟩
  obtain ⟨c,rfl⟩ : ∃ c, r = 1+6*c := ⟨r/6,by omega⟩
  refine ⟨a*b+a*c+b*c + 9*a*b*c, ?_⟩
  ring

private lemma residue {x z y w b : ℕ} (he : b*y=2*(3457575*x*z)+2)
    (hw : y + 72*w = 4*(z+1)) : 36*b ∣ (3457575*x+34*b)*z+(1+34*b) := by
  apply (Nat.dvd_add_iff_left (dvd_mul_right (36*b) w)).mpr
  exact ⟨z+1,by linarith only [he, congrArg (fun z => b*z) hw]⟩

private lemma lift_mod {a m c u z : ℕ} (hd : m ∣ a*z+c)
    (h : Nat.Coprime m a ∧ u < m ∧ m ∣ a*u+c) : z=u+m*(z/m) := by
  have he : a*z+c ≡ a*u+c [MOD m] :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr h.2.2).symm
  have hz : z % m = u := (show z % m = u % m from Nat.ModEq.cancel_left_of_coprime h.1
    (Nat.ModEq.add_right_cancel' c he)).trans (Nat.mod_eq_of_lt h.2.1)
  exact (Nat.mod_add_div z m).symm.trans (by rw [hz])

private lemma sieve_sound {x p z : ℕ} (xl : 129 ≤ x) (xu : x < 4124) (hx : x % 6 = 1)
    (pl : 129 ≤ p) (pu : p < 13100) (hp : p % 6 = 1) (zl : x^3 ≤ z)
    (hn : 3457575*x*z < 10^21) (cp : Nat.Coprime (x*z) 578611285415770416810)
    (dz : p ∣ z) (ds : 2*6860672*(x+1)*(p+1) ∣ 3457575*x*z+1)
    (hd : 36*(6860672*(x+1)) ∣ (3457575*x+34*(6860672*(x+1)))*z+(1+34*(6860672*(x+1)))) :
    False := by
  let i : Fin 666 := ⟨(x-133)/6,by omega⟩
  have xi : 133+6*i.val = x := by unfold i; simp only; omega
  obtain ⟨j,pj,hj⟩ := split_index pl pu hp
  let m₁ := j/32
  let m₂ := j%32
  have hi : m₁ < 68 := by unfold m₁; omega
  have hj' : m₂ < 32 := Nat.mod_lt j (by decide)
  have pj' : 133 + 6*(32*m₁+m₂) = p := by unfold m₁ m₂; omega
  have dvd : p ∣ primeBlock m₁ := by
    apply List.dvd_prod
    exact List.mem_map.mpr ⟨m₂,List.mem_range.mpr hj',pj'⟩
  have cut := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ((pow_pos (by omega : 0 < x) 3).trans_le zl)) (Nat.dvd_gcd dz dvd)
  have h := sieve i
  rw [xi] at h
  let b := 6860672*(x+1)
  let m := 36*b
  let a := 3457575*x+34*b
  let c := 1+34*b
  have dg : Nat.gcd a m ∣ c := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a m) z)).mpr (dvd_trans (Nat.gcd_dvd_right a m) hd)
  simp only [row, Bool.or_eq_true, Bool.not_eq_true',decide_eq_false_iff_not,
    Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨room,all⟩ := h.resolve_left (not_not.mpr dg)
  let k := z/m
  have hz : z = start i + m*k := lift_mod hd room
  have hk : k < 70 := by
    by_contra! ge
    have mm : 36*(6860672*130) ≤ m := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have low : 36*(6860672*130)*70 ≤ z := (Nat.mul_le_mul mm ge).trans
      ((Nat.le_add_left _ (start i)).trans hz.ge)
    exact (by decide : ¬3457575*129*(36*(6860672*130)*70) < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ xl) low) hn)
  have ok : screen x z = true := hz.symm ▸ List.all_eq_true.mp all k (List.mem_range.mpr hk)
  rw [screen, Bool.or_eq_true,decide_eq_true_eq] at ok
  have test := ok.resolve_left (fun h => h.elim (not_lt.mpr zl) (fun t => t.elim (not_le.mpr hn) (fun d => d cp)))
  have hit := List.all_eq_true.mp test m₁ (List.mem_range.mpr hi)
  rw [Bool.or_eq_true,decide_eq_true_eq] at hit
  have hh := List.all_eq_true.mp (hit.resolve_left (not_lt.mpr (pl.trans cut))) m₂
    (List.mem_range.mpr hj')
  simp only [pj',dz,ds,decide_true,Bool.not_true,Bool.or_self] at hh
  exact Bool.false_ne_true hh

private lemma six {x : ℕ} (hx : x.Prime) (xl : 99 ≤ x) (h : (x+1)%3=2) : x%6=1 := by
  have := hx.eq_two_or_odd
  omega

private lemma prime_residue {a : ℕ} (ha : a.Prime) (al : 99 ≤ a) (hh : ¬3 ∣ a+1) :
    (a+1)%3=2 := by
  have ne : ¬3 ∣ a := fun h => (by omega : 3 ≠ a)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp h)
  omega

private lemma small_gap {n s t : ℕ} (h : s=2*n+t)
    (ht : t=2 ∨ t=7 ∨ t=22) (dn : 3 ∣ n) (ds : 2 ∣ s)
    (sm : s%3=2) : t=2 := by omega

private lemma not_three {n s t : ℕ} (h : s=2*n+t) (ht : t=2 ∨ t=7 ∨ t=22)
    (dn : 3 ∣ n) : ¬3 ∣ s := by omega

private lemma mod_prod {a b c d : ℕ} (ha : a%3=2) (hb : b%3=2) (hc : c%3=2) (hd : d%3=2) :
    (6860672*a*b*c*d)%3=2 := by
  rw [Nat.mul_mod _ d, Nat.mul_mod _ c, Nat.mul_mod _ b, Nat.mul_mod _ a, ha,hb,hc,hd]

private lemma forbidden {x p q r t : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 129 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : 3457575*x*p*q*r < 10^21)
    (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (eq : 6860672*(x+1)*(p+1)*(q+1)*(r+1) = 2*(3457575*x*p*q*r)+t) : False := by
  have h₃ : 3 ∣ 3457575*x*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 3457575) _) _) _) _
  have even : 2 ∣ 6860672*(x+1)*(p+1)*(q+1)*(r+1) := by
    apply dvd_mul_of_dvd_right
    have := hr.eq_two_or_odd
    omega
  have bad : ¬3 ∣ 6860672*(x+1)*(p+1)*(q+1)*(r+1) := not_three eq ht h₃
  have mx := prime_residue hx (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mp := prime_residue hp (by omega) (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mq := prime_residue hq (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have mr := prime_residue hr (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  have sm : (6860672*(x+1)*(p+1)*(q+1)*(r+1))%3 = 2 :=
    mod_prod mx mp mq mr
  have tt := small_gap eq ht h₃ even sm
  rw [tt] at eq
  have xu : x < 4124 := by
    by_contra! ge
    exact (by decide : ¬3457575*4124*4124*4124*4124 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ ge) (by omega)) (by omega)) (by omega)) hn)
  have pu : p < 13100 := by
    by_contra! ge
    exact (by decide : ¬3457575*129*13100*13100*13100 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ xl) ge) (by omega)) (by omega)) hn)
  have hp₆ := six hp (by omega) mp
  obtain ⟨w,hw⟩ := expansion hp₆ (six hq (by omega) mq) (six hr (by omega) mr)
  have eq' : (6860672*(x+1))*((p+1)*(q+1)*(r+1)) = 2*(3457575*x*(p*q*r))+2 := by
    simpa only [← mul_assoc] using eq
  have even_q : 2 ∣ q+1 := by have := hq.eq_two_or_odd; omega
  have even_r : 2 ∣ r+1 := by have := hr.eq_two_or_odd; omega
  have dv : 2*6860672*(x+1)*(p+1) ∣ 3457575*x*(p*q*r)+1 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [mul_add 2 _ 1, mul_one, ← eq',show 2*(2*6860672*(x+1)*(p+1)) =
      6860672*(x+1)*((p+1)*(2*2)) by ring,mul_assoc (p+1)]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul even_q even_r))
  have cp := (clean hx xl mx).mul_left (((clean hp (by omega) mp).mul_left (clean hq (by omega) mq)).mul_left
    (clean hr (by omega) mr))
  have zl : x^3 ≤ p*q*r := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul xp.le (by omega)) (by omega)
  exact sieve_sound xl xu (six hx (by omega) mx) (by omega) pu hp₆ zl
    (by simpa only [← mul_assoc] using hn) cp (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) dv
    (residue eq' hw)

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

private def simple (a b t : ℕ) := smallmod b (10^21/a) 25 b a 0 t

private lemma simple_sound {a b z t : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a*z < 10^21)
    (hd : b ∣ a*z+t) (h : simple a b t = true) : False := by
  have hz : z ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hu : b ∣ b*z + 0 := by rw [add_zero]; exact dvd_mul_right _ _
  exact smallmod_sound hb hz _ _ _ _ _ hu hd h

private lemma square_sieve : (List.range 1917).all (fun i =>
    let x := 131+6*i
    let a := 3457575*x^2
    let b := 2*6860672*(x*x+x+1)
    simple a b 11) = true := by
  decide +kernel

private lemma large_gap {n s t : ℕ} (h : s=2*n+t)
    (ht : t=2 ∨ t=7 ∨ t=22) (dn : 3 ∣ n) (ds : 2 ∣ 2*n+t)
    (sm : s%3=1) : t=22 := by omega

private lemma repeated {x p q r t : ℕ} (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 129 ≤ x) (pl : 129 ≤ p) (ql : 129 ≤ q) (rl : 129 ≤ r)
    (hn : 3457575*x^2*p*q*r < 10^21) (ht : t=2 ∨ t=7 ∨ t=22)
    (he : 6860672*sigma 1 (x^2)*sigma 1 p*sigma 1 q*sigma 1 r = 2*(3457575*x^2*p*q*r)+t) :
    False := by
  rw [sigma_prime hp,sigma_prime hq,sigma_prime hr] at he
  have op : 2 ∣ p+1 := by have := hp.eq_two_or_odd; omega
  have oq : 2 ∣ q+1 := by have := hq.eq_two_or_odd; omega
  have even := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right op (6860672*sigma 1 (x^2))) (q+1)) (r+1)
  rw [he] at even
  have sx : sigma 1 (x^2) = x*x+x+1 := by
    rw [sigma_one_apply_prime_pow hx]
    simp only [sum_range_succ,range_zero,sum_empty,pow_zero,pow_one]
    ring
  have d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide : 3 ∣ 3457575) (x^2)) p) q) r
  have bad := not_three he ht d
  rw [sx] at he bad
  have xm : x%6=5 := by
    have no3 : ¬3 ∣ x := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hx).mp h
      omega
    have := hx.eq_two_or_odd
    by_contra! ne
    have xm : x%3=1 := by omega
    have ds : 3 ∣ x*x+x+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (x*x),Nat.mul_mod x x,xm]
    exact bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right ds _) _) _) _)
  have mp := prime_residue hp (by omega) (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mq := prime_residue hq (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have mr := prime_residue hr (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  have sm : (x*x+x+1)%3=1 := by
    have xm' : x%3=2 := by omega
    rw [Nat.add_mod,Nat.add_mod (x*x),Nat.mul_mod x x,xm']
  have mod : (6860672*(x*x+x+1)*(p+1)*(q+1)*(r+1))%3=1 := by
    rw [Nat.mul_mod _ (r+1), Nat.mul_mod _ (q+1), Nat.mul_mod _ (p+1),
      Nat.mul_mod _ (x*x+x+1), sm,mp,mq,mr]
  have tt := large_gap he ht d even mod
  rw [tt] at he
  have xu : x < 11630 := by
    by_contra! ge
    exact (by decide : ¬3457575*11630^2*129*129*129 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ge _)) pl) ql) rl) hn)
  obtain ⟨j,hj,ex⟩ : ∃ j, j < 1917 ∧ 131+6*j=x := ⟨(x-131)/6,by omega,by omega⟩
  have test := List.all_eq_true.mp square_sieve j (List.mem_range.mpr hj)
  rw [ex] at test
  have dv := dvd_mul_of_dvd_left (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (dvd_refl (6860672*(x*x+x+1))) op) oq) (r+1)
  rw [he,show 6860672*(x*x+x+1)*2*2 = 2*(2*6860672*(x*x+x+1)) by ring] at dv
  have hn' : 3457575*x^2*(p*q*r) < 10^21 := by simpa only [← mul_assoc] using hn
  have xt := hx.pos
  rw [show 2*(3457575*x^2*p*q*r)+22 = 2*(3457575*x^2*(p*q*r)+11) by ring] at dv
  exact simple_sound (by positivity) (by positivity) hn'
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv) test

private lemma remaining {L A B x p q r : ℕ} (hx : x.Prime) (hp : p.Prime) (hq : q.Prime)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : B*(x+1)*(p+1)*(q+1) < 2*(A*x*p*q)) (pb : 0 < B) (hl : 2*A*L ≤ B*(L+1)) :
    (3*L)^4 ≤ x*p*q*r := by
  have h : L*(x*p+x*q+p*q) ≤ x*p*q := by
    apply Nat.le_of_mul_le_mul_left _ pb
    linarith only [Nat.mul_le_mul_right (x*p*q) hl,Nat.mul_le_mul_left L hd.le,
      Nat.zero_le (B*(1+x+p+q)*L)]
  have ht : (3*L)^3 ≤ x*p*q := by
    rw [mul_pow]; exact triple_lower hx.pos hp.pos hq.pos h
  have hr : 3*L ≤ r := by
    by_contra! ge
    exact (Nat.pow_lt_pow_left ge (by decide : 3≠0)).not_ge
      (le_trans ht (by rw [show r^3=r*r*r by ring]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) qr.le))
  rw [show 4=3+1 by rfl,pow_succ]
  exact Nat.mul_le_mul ht hr

private lemma force {s x p q r d e f i j k v P M : ℕ}
    (sl : 127 ≤ s) (xl : 129 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (dd : d=2 ∨ 6 ≤ d) (ee : v ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (prod : P ≤ x*p*q*r) (hl : 10^21 ≤ core 2 2 s v*P*M)
    (hn : core 2 d s e*x^f*p^i*q^j*r^k < 10^21) (mm : M ≤ 14641) :
    d=2 ∧ s^(e-v)<M ∧ 129^(f-1+(i-1)+(j-1)+(k-1))<M := by
  let w := 11^(d-2)*s^(e-v)*x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)
  have eq : core 2 d s e*x^f*p^i*q^j*r^k = core 2 2 s v*(x*p*q*r)*w := by
    unfold core w
    rw [show 11^d = 11^2*11^(d-2) by rw [← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ d)],
      show s^e = s^v*s^(e-v) by rw [← pow_add,Nat.add_sub_of_le ee],
      show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
      show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
      show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
      show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
    ring
  rw [eq] at hn
  have wu : w < M := by
    by_contra! ge
    exact hn.not_ge (hl.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ prod) ge))
  have wp : 0 < w := by
    have hs : 0 < s := by omega
    have hx : 0 < x := by omega
    have hp : 0 < p := by omega
    have hq : 0 < q := by omega
    have hr : 0 < r := by omega
    unfold w
    positivity
  have part {a : ℕ} (h : a ∣ w) : a < M := lt_of_le_of_lt (Nat.le_of_dvd wp h) wu
  have d' : d=2 := by
    have h : 11^(d-2) < M := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _)
    by_contra! ne
    exact (by decide : ¬11^4 < 14641) (lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 11) (by omega : 4 ≤ d-2)) (h.trans_le mm))
  have e' : s^(e-v) < M := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
  have tail : x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1) < M := by
    apply part
    unfold w
    rw [mul_assoc (11^(d-2)*s^(e-v)),mul_assoc (11^(d-2)*s^(e-v)),mul_assoc (11^(d-2)*s^(e-v))]
    exact dvd_mul_left _ _
  refine ⟨d',e',lt_of_le_of_lt ?_ tail⟩
  simp only [pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_left xl _) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)

private def ok (A B x : ℕ) :=
  let b := B*(x+1)
  smallmod (36*b) (10^21/(A*x)) 27 (36*b) (A*x+34*b) 0 (11+34*b)

private lemma check131 (x : ℕ) (xl : 133 ≤ x) (xu : x < 1210) (mx : x%6=1) :
    ok 467208225 926887507 x = true := by
  have h : ∀ i : Fin 180, ok 467208225 926887507 (133+6*i.val)=true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i : Fin 180, x=133+6*i.val := ⟨⟨(x-133)/6,by omega⟩,by simp only; omega⟩
  exact h i

private lemma check137 (x : ℕ) (xl : 139 ≤ x) (xu : x < 1183) (mx : x%6=1) :
    ok 510986025 1013396293 x = true := by
  have h : ∀ i : Fin 174, ok 510986025 1013396293 (139+6*i.val)=true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i : Fin 174, x=139+6*i.val := ⟨⟨(x-139)/6,by omega⟩,by simp only; omega⟩
  exact h i

private lemma residue11 {A x z y w b : ℕ} (he : b*y=2*(A*x*z)+22)
    (hw : y + 72*w = 4*(z+1)) : 36*b ∣ (A*x+34*b)*z+(11+34*b) := by
  apply (Nat.dvd_add_iff_left (dvd_mul_right (36*b) w)).mpr
  exact ⟨z+1,by linarith only [he,congrArg (fun z => b*z) hw]⟩

private lemma lifted {A B L U x p q r t : ℕ}
    (pa : 0 < A) (pb : 0 < B) (a₃ : 3 ∣ A) (b₃ : B%3=1) (ll : 99 ≤ L)
    (bound : 10^21 ≤ A*U*U*U*U)
    (check : ∀ x, L ≤ x → x < U → x%6=1 → ok A B x = true)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : L ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : A*x*p*q*r < 10^21)
    (ht : t=2 ∨ t=7 ∨ t=22)
    (eq : B*(x+1)*(p+1)*(q+1)*(r+1) = 2*(A*x*p*q*r)+t) : False := by
  have h₃ : 3 ∣ A*x*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a₃ _) _) _) _
  have even : 2 ∣ B*(x+1)*(p+1)*(q+1)*(r+1) := by
    apply dvd_mul_of_dvd_right
    have := hr.eq_two_or_odd
    omega
  have bad : ¬3 ∣ B*(x+1)*(p+1)*(q+1)*(r+1) := not_three eq ht h₃
  have mx := prime_residue hx (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mp := prime_residue hp (by omega) (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mq := prime_residue hq (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have mr := prime_residue hr (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  have sm : (B*(x+1)*(p+1)*(q+1)*(r+1))%3 = 1 := by
    rw [Nat.mul_mod _ (r+1),Nat.mul_mod _ (q+1),Nat.mul_mod _ (p+1),Nat.mul_mod _ (x+1),
      mx,mp,mq,mr,b₃]
  have tt := large_gap eq ht h₃ (by rwa [← eq]) sm
  rw [tt] at eq
  have xu : x < U := by
    by_contra! ge
    exact hn.not_ge (bound.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ ge) (by omega)) (by omega)) (by omega)))
  obtain ⟨w,hw⟩ := expansion (six hp (by omega) mp) (six hq (by omega) mq) (six hr (by omega) mr)
  have eq' : (B*(x+1))*((p+1)*(q+1)*(r+1)) = 2*(A*x*(p*q*r))+22 := by
    simpa only [← mul_assoc] using eq
  have h := check x xl xu (six hx (by omega) mx)
  let m := 36*(B*(x+1))
  have px := hx.pos
  have hz : p*q*r ≤ 10^21/(A*x) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
    rw [mul_comm]
    simpa only [← mul_assoc] using hn.le)
  have h₁ : m ∣ m*(p*q*r)+0 := by rw [add_zero]; exact dvd_mul_right _ _
  exact smallmod_sound (by unfold m; positivity) hz _ _ _ _ _ h₁ (residue11 eq' hw) h

private lemma sigma127 : sigma 1 (core 2 2 127 1) = 6860672 := by
  rw [sigma_prefix (by decide : Nat.Prime 127) (by decide),sig5_2,sig11_2,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 127)]
  decide

private lemma sigma131 : sigma 1 (core 2 2 131 2) = 926887507 := by
  rw [sigma_prefix (by decide : Nat.Prime 131) (by decide),sig5_2,sig11_2,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 131)]
  decide

private lemma sigma137 : sigma 1 (core 2 2 137 2) = 1013396293 := by
  rw [sigma_prefix (by decide : Nat.Prime 137) (by decide),sig5_2,sig11_2,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 137)]
  decide

private lemma at127 {d e x p q r f i j k t : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl' : 129 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (dd : d=2 ∨ 6 ≤ d) (he : 1 ≤ e) (ne : e ≠ 2)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hd : sigma 1 (core 2 2 127 1)*(x+1)*(p+1)*(q+1) < 2*(core 2 2 127 1*x*p*q))
    (hn : core 2 d 127 e*x^f*p^i*q^j*r^k < 10^21)
    (gaps : t=2 ∨ t=7 ∨ t=22)
    (eq : sigma 1 (core 2 d 127 e)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(core 2 d 127 e*x^f*p^i*q^j*r^k)+t) : False := by
  rw [sigma127] at hd
  change 6860672*(x+1)*(p+1)*(q+1) < 2*(3457575*x*p*q) at hd
  have prod := remaining (L:=125) hx hp hq xp pq qr hd (by decide) (by decide)
  obtain ⟨rfl,es,deg'⟩ := force (M:=14641) (by decide) xl' xp pq qr dd he hf hi hj hk prod
    (by decide) hn (by decide)
  have e₁ : e=1 := by
    by_contra! bad
    exact (by decide : ¬127^2 < 14641) (lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 127) (by omega : 2 ≤ e-1)) es)
  subst e
  have deg : f+i+j+k ≤ 5 := by
    by_contra! bad
    exact (by decide : ¬129^2 < 14641) (lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 129) (by omega : 2 ≤ f-1+(i-1)+(j-1)+(k-1))) deg')
  rw [sigma127] at eq
  change 3457575*x^f*p^i*q^j*r^k < 10^21 at hn
  change 6860672*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
    2*(3457575*x^f*p^i*q^j*r^k)+t at eq
  have cases : (f=1 ∧ i=1 ∧ j=1 ∧ k=1) ∨ (f=2 ∧ i=1 ∧ j=1 ∧ k=1) ∨
      (f=1 ∧ i=2 ∧ j=1 ∧ k=1) ∨ (f=1 ∧ i=1 ∧ j=2 ∧ k=1) ∨ (f=1 ∧ i=1 ∧ j=1 ∧ k=2) := by omega
  rcases cases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    simp only [pow_one] at hn eq
  · rw [sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at eq
    exact forbidden hx hp hq hr xl' xp pq qr hn gaps eq
  · exact repeated hx hp hq hr xl' (by omega) (by omega) (by omega) hn gaps eq
  · exact repeated hp hx hq hr (by omega) xl' (by omega) (by omega)
      (by convert hn using 1; ring) gaps (by convert eq using 1 <;> ring)
  · exact repeated hq hx hp hr (by omega) xl' (by omega) (by omega)
      (by convert hn using 1; ring) gaps (by convert eq using 1 <;> ring)
  · exact repeated hr hx hp hq (by omega) xl' (by omega) (by omega)
      (by convert hn using 1; ring) gaps (by convert eq using 1 <;> ring)

private lemma no_repeat {s x p q r d e f i j k L : ℕ}
    (sl : 131 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (dd : d=2 ∨ 6 ≤ d) (ee : 2 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (prod : L ≤ x*p*q*r) (hl : 10^21 ≤ core 2 2 s 2*L*129)
    (hn : core 2 d s e*x^f*p^i*q^j*r^k < 10^21) :
    d=2 ∧ e=2 ∧ f=1 ∧ i=1 ∧ j=1 ∧ k=1 := by
  obtain ⟨de,es,deg⟩ := force (by omega) (by omega) xp pq qr dd ee hf hi hj hk prod hl hn (by decide)
  have e₂ : e=2 := by
    by_contra! bad
    have := Nat.le_self_pow (by omega : e-2 ≠ 0) s
    omega
  have sum : f-1+(i-1)+(j-1)+(k-1)=0 := by
    by_contra! bad
    exact deg.not_ge (Nat.le_self_pow bad 129)
  omega

private lemma at131 {d e x p q r f i j k t : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 133 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (dd : d=2 ∨ 6 ≤ d) (he : 2 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hd : sigma 1 (core 2 2 131 2)*(x+1)*(p+1)*(q+1) < 2*(core 2 2 131 2*x*p*q))
    (hn : core 2 d 131 e*x^f*p^i*q^j*r^k < 10^21)
    (gaps : t=2 ∨ t=7 ∨ t=22)
    (eq : sigma 1 (core 2 d 131 e)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(core 2 d 131 e*x^f*p^i*q^j*r^k)+t) : False := by
  rw [sigma131] at hd
  change 926887507*(x+1)*(p+1)*(q+1) < 2*(467208225*x*p*q) at hd
  have prod := remaining (L:=123) hx hp hq xp pq qr hd (by decide) (by decide)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := no_repeat (by decide) (by omega) xp pq qr dd he hf hi hj hk
    prod (by decide) hn
  rw [sigma131] at eq
  simp only [pow_one,sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at eq
  simp only [pow_one] at hn
  exact lifted (A:=467208225) (B:=926887507) (L:=133) (U:=1210) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) check131 hx hp hq hr xl xp pq qr hn gaps eq

private lemma at137 {d e x p q r f i j k t : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 139 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (dd : d=2 ∨ 6 ≤ d) (he : 2 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hd : sigma 1 (core 2 2 137 2)*(x+1)*(p+1)*(q+1) < 2*(core 2 2 137 2*x*p*q))
    (hn : core 2 d 137 e*x^f*p^i*q^j*r^k < 10^21)
    (gaps : t=2 ∨ t=7 ∨ t=22)
    (eq : sigma 1 (core 2 d 137 e)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(core 2 d 137 e*x^f*p^i*q^j*r^k)+t) : False := by
  rw [sigma137] at hd
  change 1013396293*(x+1)*(p+1)*(q+1) < 2*(510986025*x*p*q) at hd
  have prod := remaining (L:=118) hx hp hq xp pq qr hd (by decide) (by decide)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := no_repeat (by decide) (by omega) xp pq qr dd he hf hi hj hk
    prod (by decide) hn
  rw [sigma137] at eq
  simp only [pow_one,sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at eq
  simp only [pow_one] at hn
  exact lifted (A:=510986025) (B:=1013396293) (L:=139) (U:=1183) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) check137 hx hp hq hr xl xp pq qr hn gaps eq

private lemma exclude {b d e s x p q r f i j k : ℕ}
    (bb : b=2) (dd : 2 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hs₀ : s.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (cases₀ : s=127 ∨ s=131 ∨ s=137) (sx : s+2 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core b d s e * x^f * p^i * q^j * r^k < 10^21)
    (hw : (core b d s e * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core b d s e * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have sl : 127 ≤ s := by omega
  have su : s < 138 := by omega
  have hb : 2 ≤ b := by omega
  have hd : 1 ≤ d := by omega
  have xl : 111 ≤ x := by omega
  have cx := prefix_coprime hx (by omega) hs₀ (by omega) b d e
  have cp := (prefix_coprime hp (by omega) hs₀ (by omega) b d e).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) hs₀ (by omega) b d e).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) hs₀ (by omega) b d e).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core b d s e * x^f * p^i * q^j
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have dh : 2475 ∣ 9*5^b*11^d := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 5 hb)) (Nat.pow_dvd_pow 11 hd)
  have lb : 2475 ≤ 9*5^b*11^d := Nat.le_of_dvd (by positivity) dh
  have sl₀ : 111 ≤ s := by omega
  have lm : 274725 ≤ core b d s e := Nat.mul_le_mul lb (sl₀.trans (Nat.le_self_pow (by omega : e ≠ 0) s))
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬274725*111*111*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 5000000000 := by
    by_contra! ge
    exact (by decide : ¬274725*111*111*111*5000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have xu : x < 10000 := by
    by_contra! ge
    have xx := ge.trans (Nat.le_self_pow hf.ne' x)
    have pp := (ge.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
    have qq := ((ge.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
    have rr := (((ge.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬274725*10000*10000*10000*10000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul lm xx) pp) qq) rr) hn)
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
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have dv : 2475 ∣ core b d s e := dvd_mul_of_dvd_left dh _
  have dx := dvd_mul_of_dvd_left dv (x^f)
  have dp := dvd_mul_of_dvd_left dx (p^i)
  have dq := dvd_mul_of_dvd_left dp (q^j)
  have dr := dvd_mul_of_dvd_left dq (r^k)
  have g : Good (core b d s e) := (prefix_good hb hd).mul dh hs₀.pos
    (hs₀.coprime_iff_not_dvd.mp (base_coprime hs₀ (by omega) b d)) (by omega) e
  have gx := g.mul dv hx.pos (hx.coprime_iff_not_dvd.mp cx) (by omega) f
  have gp := gx.mul dx hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) i
  have gq := gp.mul dp hq.pos (hq.coprime_iff_not_dvd.mp cq) (by omega) j
  have gr : Good (m*r^k) := gq.mul dq hr.pos (hr.coprime_iff_not_dvd.mp cr) (by omega) k
  have gaps : t = 2 ∨ t = 7 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m*r^k) t := by
      by_cases hl : 23 ≤ t
      · obtain ⟨hi',cover,hhi⟩ := gr
        exact cover t hl (by omega)
      exact small dr (by omega) exc
    obtain ⟨s,ds,st⟩ := hrep
    apply represented_excess hw hs _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨ds u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩
  have nd {v : ℕ} (ha : v ∣ core b d s e) (ht : ¬v ∣ t) : ¬v ∣ sigma 1 (core b d s e) := by
    intro hv
    have ha' : v ∣ 2*(core b d s e*x^f*p^i*q^j*r^k) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _) _) _) _
    apply ht
    apply (Nat.dvd_add_iff_right ha').mpr
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _) _) _
  have ds : 3 ∣ core b d s e := dvd_trans (by decide : 3 ∣ 2475) dv
  have n3 := nd ds (by omega)
  have n5 := nd (dvd_trans (by decide : 5 ∣ 2475) dv) (by omega)
  subst b
  rw [sigma_prefix hs₀ (by omega)] at n3 n5
  have dc : d=2 ∨ 6 ≤ d := by
    have c₃ : d ≠ 3 := by
      intro t'
      rw [t',sig11_3] at n3
      exact n3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
    have c₄ : d ≠ 4 := by
      intro t'
      rw [t',sigma_one_apply_prime_pow (by decide : Nat.Prime 11)] at n5
      exact n5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
    have c₅ : d ≠ 5 := by
      intro t'
      rw [t',sigma_one_apply_prime_pow (by decide : Nat.Prime 11)] at n3
      exact n3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
    omega
  have lt : m < m*r^k := lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))
  have defn (v : ℕ) (ve : v ≤ e) := deficit hs₀ hx hp hq sl₀ (by omega) xp pq hf hi hj hdef lt
    (le_refl 2) dd ve
  rcases cases₀ with rfl|rfl|rfl
  · have ne : e ≠ 2 := by
      intro he'
      rw [he',sigma_one_apply_prime_pow (by decide : Nat.Prime 127)] at n3
      exact n3 (dvd_mul_of_dvd_right (by decide) _)
    exact at127 hx hp hq hr sx xp pq qr dc he ne hf hi hj hk (defn _ he) hn gaps eq
  · have ee : 2 ≤ e := by
      by_contra! bad
      rw [show e=1 by omega,pow_one,sigma_prime hs₀] at n3
      exact n3 (dvd_mul_of_dvd_right (by decide) _)
    exact at131 hx hp hq hr sx xp pq qr dc ee hf hi hj hk (defn _ ee) hn gaps eq
  · have ee : 2 ≤ e := by
      by_contra! bad
      rw [show e=1 by omega,pow_one,sigma_prime hs₀] at n3
      exact n3 (dvd_mul_of_dvd_right (by decide) _)
    exact at137 hx hp hq hr sx xp pq qr dc ee hf hi hj hk (defn _ ee) hn gaps eq

private lemma uniform (s : ℕ) (hc₀ : s=127 ∨ s=131 ∨ s=137) :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,2,true),(5,2,true),(11,2,false),(s,1,false)] (s+2) 4 (10^21) := by
  intro closes xs ys h _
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
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 11 = w := hc.2.1
  have sy : s = y := hd.2.1
  subst y
  obtain rfl : 2 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c s d * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude (hb.2.2.2 rfl).symm hc.2.2.1 hd.2.2.1 hf hi hj hk hd.1 hx hp hq hr hc₀ xl
    (by omega) (by omega) (by omega) hn hw hdef

end FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact ⟨FourPrimes.uniform 127 (by decide),FourPrimes.uniform 131 (by decide),
    FourPrimes.uniform 137 (by decide)⟩
